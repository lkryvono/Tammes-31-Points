import Tammes.SlimQK

/-! # The check PACK without a list of faces (worker A), Init only

The check PACK of Tammes/BigCutK.lean reads a list of the known faces and goes through it. But the state `S` itself holds all known faces: its byte `32 v + u` is 8 times the third vertex of the face at
the dart `u v`. Here all 1024 bytes are treated at once: each row of the certificate is turned into a number with the byte 1 at all darts whose face is touched by the row, and the sum of the amounts at
all known darts is compared with `3 m` in one step. The list is not needed any more: the certificate consists of the rows, `m` and `z`.

The rows are those of `pack`; the sum of all amounts and `3 m` are at most 127. Soundness: Tammes/SlimPok.lean. -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Tammes.WriteOut
open Tammes.StarK (Vl f64 f40)

/-- the number stays a term, the kernel computes it once -/
abbrev lz {α : Type} (e : Nat) (f : Nat → α) : α := f e
/-- constants: ones in 1024 bytes; 31 in the bytes `32 v + u` with `u, v ≥ 1`; ones in the bytes `32 v`; ones in 32 bytes -/
structure Pt where
  (o1 t31 oc o32 : Nat)
def Pc0 : Pt := ⟨on 8 1024, Nat.mul 31 (Nat.mul (Nat.sub (on 8 32) 1) (Nat.sub (on 256 32) 1)), on 256 32, on 8 32⟩
eval_lits Pc := Pc0
theorem Pc_eq : Pc = Pc0 := by by_kernel_rfl

/-- the neighbour that follows `y`; `T` is the state without its first `8 x + 3` bits -/
def nx (T y : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul 256 y)) 31
def m8 (y : Nat) : Nat := pw (Nat.mul 8 y)
def m256 (y : Nat) : Nat := pw (Nat.mul 256 y)
/-- bit 5 of a byte: the third vertex is `y` -/
def zz (o1 t y : Nat) : Nat := Nat.sub (Nat.mul o1 32) (Nat.xor t (Nat.mul o1 y))
/-- 8 times the degree minus 4, at the place `i` of the code -/
def cd8 (S0 y i : Nat) : Nat := Nat.shiftLeft (Nat.land (Nat.shiftRight S0 (Nat.mul 8 y)) 24) (Nat.mul 2 i)
def lor8 (f : Nat → Nat) (a b c d e g h i : Nat) : Nat := Nat.lor (Nat.lor (Nat.lor (f a) (f b)) (Nat.lor (f c) (f d))) (Nat.lor (Nat.lor (f e) (f g)) (Nat.lor (f h) (f i)))
/-- the bytes of the darts whose face is touched -/
def dm (c : Pt) (M H G : Nat) : Nat := Nat.lor (Nat.land (Nat.shiftRight G 5) c.o1) (Nat.lor (Nat.mul c.oc M) (Nat.mul c.o32 H))
/-- the rows. `S0`: the bytes 1 to 31 of the state, `KM`: ones in the bytes of the vertices with a degree, `t`: the third vertices; the sums: amounts at the darts, amounts at the vertices and all amounts
(from bit 256 on), prices -/
def loopP (c : Pt) (V : Vl) (z n S S0 KM t RW r : Nat) (k : Nat → Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun L W P => k L W P) (fun R ih L W P =>
    lz (fd RW (Nat.mul 24 R) 16777215) fun e => lz (fd e 2 31) fun x => lz (fd e 7 31) fun y => lz (Nat.shiftRight e 12) fun a =>
    (fun put : Nat → Nat → Nat → Nat → Bool =>
      Nat.rec (motive := fun _ => Bool)
        (an (idk n x) (put (m8 x) (m256 x) (zz c.o1 t x) (lz (dg S0 x) fun d => ite (Nat.blt 0 d) (f64 V.L (Nat.sub d 4)) z)))
        (fun k _ => Nat.rec (motive := fun _ => Bool)
          (an (Nat.blt 0 (Nat.add (th S x y) (th S y x))) (lz (Nat.lor (m8 x) (m8 y)) fun M => an (Nat.beq (Nat.land M KM) M)
            (put M (Nat.lor (m256 x) (m256 y)) (Nat.lor (zz c.o1 t x) (zz c.o1 t y)) (f64 V.D (Nat.add (Nat.mul 4 (Nat.sub (dg S0 x) 4)) (Nat.sub (dg S0 y) 4))))))
          (fun _ _ => lz (Nat.shiftRight S (Nat.add (Nat.mul 8 x) 3)) fun T =>
            lz (nx T y) fun y1 => lz (nx T y1) fun y2 => lz (nx T y2) fun y3 => lz (nx T y3) fun y4 => lz (nx T y4) fun y5 => lz (nx T y5) fun y6 =>
            lz (Nat.lor (lor8 m8 x y y1 y2 y3 y4 y5 y6) (m8 (nx T y6))) fun M => an (Nat.beq (Nat.land M KM) M)
              (put M (lor8 m256 x y y1 y2 y3 y4 y5 y6) (lor8 (zz c.o1 t) x y y1 y2 y3 y4 y5 y6)
                (lz (dg S0 x) fun d => f40 (V.R (Nat.sub d 4)) (Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.add (cd8 S0 y 0) (cd8 S0 y1 1)) (Nat.add (cd8 S0 y2 2) (cd8 S0 y3 3)))
                  (Nat.add (Nat.add (cd8 S0 y4 4) (cd8 S0 y5 5)) (cd8 S0 y6 6))) 3) (Nat.sub (pw (Nat.mul 2 d)) 1)))))
          k) (Nat.land e 3)) fun M H G p =>
      ih (Nat.add L (Nat.mul a (dm c M H G))) (Nat.add W (Nat.mul a (Nat.add M 115792089237316195423570985008687907853269984665640564039457584007913129639936))) (Nat.add P (Nat.mul a p))) r 0 0 0
/-- ones in the bytes of the closed vertices: assigned, and all their faces are known; `K`: ones at the known darts -/
def clo (c : Pt) (S0 KM K : Nat) : Nat :=
  Nat.land (Nat.shiftRight (Nat.sub (Nat.mul KM 32) (Nat.land (Nat.xor (Nat.mod K 115792089237316195423570985008687907853269984665640564039457584007913129639935)
    (Nat.land (Nat.shiftRight S0 3) (Nat.mul c.o32 7))) (Nat.mul KM 7))) 5) c.o32
/-- **The check PACK without a list of faces**: `r` rows `RW`, scale `m`, price `z` of a vertex whose degree is not known; `B` the budget -/
def packS (c : Pt) (V : Vl) (B S r RW m z : Nat) : Bool :=
  lz (nn S) fun n => lz (Nat.land S 115792089237316195423570985008687907853269984665640564039457584007913129639680) fun S0 =>
  lz (Nat.land (Nat.shiftRight S0 7) c.o32) fun KM => lz (Nat.land (Nat.shiftRight S 3) c.t31) fun t =>
  loopP c V z n S S0 KM t RW r fun L W P => lz (Nat.mul 3 m) fun q =>
  an (Nat.ble (Nat.shiftRight W 256) 127) <| an (Nat.ble q 127) <|
  lz (Nat.land (Nat.shiftRight (Nat.add t (Nat.mul c.o1 127)) 7) c.o1) fun K => lz (Nat.mul K 128) fun K7 =>
  an (Nat.beq (Nat.land (Nat.sub (Nat.mul K (Nat.add 128 q)) (Nat.land L (Nat.mul K 127))) K7) K7) <|
  an (Nat.beq (Nat.land (Nat.sub (Nat.mul c.o32 (Nat.add 128 m)) (Nat.land W (Nat.mul (Nat.sub c.o32 (clo c S0 KM K)) 127))) (Nat.mul c.o32 128)) (Nat.mul c.o32 128)) <|
  Nat.blt (Nat.add (Nat.mul q B) (Nat.mul m (Nat.mul (Nat.sub n (Nat.mod KM 255)) z))) (Nat.add P (Nat.mul m (sm4 fun j => Nat.mul (qu S j) (mn (f64 V.L j) z))))

-- written out for the kernel
unroll pk1 := packS Pc using [an => an, lz => lz]
abstract_const pk2 := pk1 for lz
unroll packSF := packS Pc using [an => an]
theorem pk_1 : pk2 @lz = packS Pc := by by_kernel_rfl
theorem pk_2 : packSF = pk2 @lz := by by_kernel_rfl
theorem packSF_eq : packSF = packS Pc := by rw [pk_2, pk_1]
end Tammes.Big.C.Sl
