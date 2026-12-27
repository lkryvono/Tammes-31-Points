import Tammes.Unroll
import Tammes.BigCutK

/-! # The colour test of a finished map, all faces at once (kernel part, Init only)

The state `w` has the third vertex of the dart from `x` to `y` in the byte `32 y + x` (eight times its label). From this table, 32 times 32 bytes, the colours of the third vertices, the same table with rows and columns
exchanged and the values at the next two darts of every face are computed with operations on the whole table. Then every dart has its key (12 bits, the colours of the three corners and of the three
vertices behind the sides); the test takes the 58 keys at the places of the list `F` and adds the entries of the table `Q`. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.ColB
open Tammes.Big.C (force)

def pw (k : Nat) : Nat := Nat.shiftLeft 1 k
/-- `n` lanes of `w` bits, each 1 -/
def on (w n : Nat) : Nat := Nat.div (Nat.sub (pw (Nat.mul w n)) 1) (Nat.sub (pw w) 1)
def sm (n : Nat) (f : Nat → Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i s => Nat.add s (f i)) n
/-- the sum of `2^(256 y + 8 x)` over the pairs with `p y x` -/
def pos (p : Nat → Nat → Bool) : Nat := sm 32 fun y => sm 32 fun x => Bool.rec (motive := fun _ => Nat) 0 (pw (Nat.add (Nat.mul 256 y) (Nat.mul 8 x))) (p y x)
def bit (k i : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight k i) 1) 1

structure Ct where
  (ins r8 c3 c15 m0 m1 m2 m3 m4 rep32 col0 repr row0 cmp sel mE mO o57 h57 o58 x55 y33 y0f : Nat)
def trm (i : Nat) : Nat := Nat.mul 255 (pos fun y x => and (bit x i) (Bool.not (bit y i)))
def ct (n nf : Nat) : Ct where
  ins := Nat.mul 248 (pos fun y x => and (and (Nat.ble 1 y) (Nat.ble y n)) (and (Nat.ble 1 x) (Nat.ble x n)))
  r8 := on 8 1024
  c3 := Nat.mul 3 (on 8 1024)
  c15 := Nat.mul 15 (on 8 1024)
  m0 := trm 0
  m1 := trm 1
  m2 := trm 2
  m3 := trm 3
  m4 := trm 4
  rep32 := on 8 32
  col0 := Nat.mul 255 (on 256 32)
  repr := on 256 32
  row0 := Nat.sub (pw 256) 1
  cmp := sm 32 fun y => sm 32 fun x => Nat.shiftLeft (Nat.sub 127 (Nat.mul 4 x)) (Nat.add (Nat.mul 256 y) (Nat.mul 8 x))
  sel := Nat.mul 128 (pos fun y x => and (Nat.ble 1 x) (Nat.blt x y))
  mE := Nat.mul 255 (on 16 512)
  mO := Nat.mul 65280 (on 16 512)
  o57 := on 16 (Nat.sub nf 1)
  h57 := Nat.mul 32768 (on 16 (Nat.sub nf 1))
  o58 := Nat.mul 49167 (on 16 nf)
  x55 := sm n fun v => pw (Nat.mul 2 (Nat.add v 1))
  y33 := Nat.mul 3 (on 4 48)
  y0f := Nat.mul 15 (on 8 24)

/-- `b` where `m` is set, `a` elsewhere -/
def mux (a b m : Nat) : Nat := Nat.xor a (Nat.land (Nat.xor a b) m)
/-- the leaf with the number whose bits are given by the masks -/
def tree (m leaf : Nat → Nat) (d : Nat) : Nat → Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun v => leaf v) (fun d ih v => mux (ih v) (ih (Nat.add v (pw d))) (m d)) d
def tr1 (d m A : Nat) : Nat := force (Nat.land (Nat.xor A (Nat.shiftRight A d)) m) fun t => Nat.xor A (Nat.xor t (Nat.shiftLeft t d))
def tr (K : Ct) (A : Nat) : Nat := tr1 3968 K.m4 (tr1 1984 K.m3 (tr1 992 K.m2 (tr1 496 K.m1 (tr1 248 K.m0 A))))
/-- the byte of the bit `i` of the labels -/
def bm (K : Ct) (w i : Nat) : Nat := Nat.mul 255 (Nat.land (Nat.shiftRight w (Nat.add 3 i)) K.r8)
/-- the colours of the labels in `w`; `C`: two bits for a colour -/
def cols (K : Ct) (C : Nat) (m : Nat → Nat) : Nat :=
  force (tree (fun i => m (Nat.add i 2)) (fun j => Nat.mul K.r8 (Nat.land (Nat.shiftRight C (Nat.mul 8 j)) 255)) 3 0) fun X =>
  force (mux X (Nat.shiftRight X 4) (m 1)) fun X => Nat.land (mux X (Nat.shiftRight X 2) (m 0)) K.c3
/-- the entry of the row `y` of `A` at the place `w y x` -/
def gat (K : Ct) (m : Nat → Nat) (s : Nat) (leaf : Nat → Nat → Nat) (A : Nat) : Nat :=
  force (Nat.lor A (Nat.shiftRight A s)) fun P => force (tree m (leaf P) 4 0) fun X => Nat.land (mux X (Nat.shiftRight X 4) (m 4)) K.c15
/-- the keys (13 bits, the last is 1 for the first dart of a face) in fields of 16 bits, first the even labels `x`, then the odd ones; five zeros in front -/
def keys (K : Ct) (C w : Nat) (k : Nat → Bool) : Bool :=
  force (Nat.land w K.ins) fun w => (fun m : Nat → Nat =>
  force (cols K C m) fun D => force (tr K D) fun DT =>
  force (Nat.add (Nat.mul 4 D) DT) fun E => force (Nat.add (Nat.mul 4 DT) D) fun ET =>
  force (gat K m 124 (fun P v => Nat.mul K.rep32 (Nat.land (Nat.shiftRight P (Nat.mul 8 v)) K.col0)) ET) fun E2 =>
  force (gat K m 4092 (fun P v => Nat.mul K.repr (Nat.land (Nat.shiftRight P (Nat.mul 256 v)) K.row0)) ET) fun E3 =>
  force (Nat.land (Nat.add (Nat.shiftRight w 1) K.cmp) K.sel) fun g => force (Nat.mul 255 (Nat.shiftRight g 7)) fun gm =>
  force (Nat.land (Nat.add E (Nat.mul 16 E3)) gm) fun L => force (Nat.lor (Nat.land E2 gm) (Nat.shiftRight g 3)) fun H =>
  k (Nat.shiftLeft (Nat.lor (Nat.lor (Nat.land L K.mE) (Nat.shiftLeft (Nat.land H K.mE) 8)) (Nat.shiftLeft (Nat.lor (Nat.land (Nat.shiftRight L 8) K.mE) (Nat.land H K.mO)) 8192)) 5))
  (bm K w)
/-- the sum of the entries; `Q`: the table after 4096 zeros -/
def tsum (nf Q F T : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun i s =>
  Nat.add (Nat.land (Nat.shiftRight Q (Nat.land (Nat.shiftRight T (Nat.land (Nat.shiftRight F (Nat.mul 16 i)) 65535)) 262112)) 4294967295) s) nf
/-- the places are increasing multiples of 16 below 16384 -/
def incr (K : Ct) (nf F : Nat) : Bool :=
  and (Nat.beq (Nat.land F K.o58) 0) (Nat.beq (Nat.land (Nat.sub (Nat.sub (Nat.lor (Nat.shiftRight F 16) K.h57) (Nat.land F (Nat.sub (pw (Nat.mul 16 (Nat.sub nf 1))) 1))) K.o57) K.h57) K.h57)
/-- the sum of the weights of the vertices is less than `r`; `a`, `b`, `c`, `d`: `V1 - V0`, `V2 - V0`, `V3 + V0`, `V1 + V2` -/
def vtest (K : Ct) (n V0 a b c d C r : Nat) : Bool :=
  force (Nat.land C K.x55) fun l => force (Nat.land (Nat.shiftRight C 1) K.x55) fun h =>
  force (Nat.add l (Nat.add (Nat.shiftLeft h 64) (Nat.shiftLeft (Nat.land l h) 128))) fun Y =>
  force (Nat.add (Nat.land Y K.y33) (Nat.land (Nat.shiftRight Y 2) K.y33)) fun Y =>
  force (Nat.mul (Nat.land (Nat.add Y (Nat.shiftRight Y 4)) K.y0f) 72340172838076673) fun Z =>
  force (Nat.land (Nat.shiftRight Z 184) 255) fun e =>
  Nat.blt (Nat.add (Nat.mul n V0) (Nat.add (Nat.mul a (Nat.land (Nat.shiftRight Z 56) 255)) (Nat.add (Nat.mul b (Nat.land (Nat.shiftRight Z 120) 255)) (Nat.mul c e)))) (Nat.add r (Nat.mul d e))
def colB (K : Ct) (n nf Q V0 a b c d : Nat) (C F w : Nat) : Bool :=
  and (incr K nf F) (keys K C w fun T => vtest K n V0 a b c d C (tsum nf Q F T))
end Tammes.ColB
