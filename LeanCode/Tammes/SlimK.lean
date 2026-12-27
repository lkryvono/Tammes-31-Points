import Tammes.JointCutK

/-! # Kernel check of the cut JOINT, all known faces at once (worker A)

The check of Tammes/JointK.lean with the same data; its part for the known faces takes most of the time, and here all known faces are done in one pass. A lane has `W = 50 g` bits and belongs to one
side (first, second, third) and one face, four faces in a block; the numbers of the sides are collected in the lanes with a few operations on long numbers. Each table holds, for one part `i` and `g`
levels, `g` numbers of 50 bits; a product with a table gives the values of all sides at these levels. The parts `i + j + k = m` are compared at once for all faces and `g` levels.

`g`: the levels in a table; `Q`: constants (masks). All loops except those over the blocks of faces have a fixed length and are written out for the kernel (`unroll`). -/

noncomputable section
namespace Tammes.Big.C.Sl
open Tammes.StarK (Vl f64 f40)
open Jn (Jc ya rng rngOK jok jvb jub rpr rlm)

/-- eight numbers: `2^18 + upper`, `2^18 - lower` of the four functions, or their factors -/
structure T8 where
  (AU AL NU NL QU QL XU XL : Nat)
deriving DecidableEq
/-- `n` lanes of `w` bits, each 1 -/
def on (w n : Nat) : Nat := Nat.div (Nat.sub (pw (Nat.mul w n)) 1) (Nat.sub (pw w) 1)

/-! ## A block of four known faces: `F` is its part of the list -/
def cd4 (F j : Nat) : Nat := Nat.land (Nat.shiftRight F (Nat.mul 58 j)) 1023
/-- eight times the code `32 y + x`, `x`, `y`, `z`, and the codes of the other two darts -/
def c8 (F j : Nat) : Nat := Nat.mul 8 (cd4 F j)
def x8 (F j : Nat) : Nat := Nat.land (c8 F j) 248
def y8 (F j : Nat) : Nat := Nat.land (Nat.shiftRight (cd4 F j) 2) 248
def z8 (S F j : Nat) : Nat := Nat.land (Nat.shiftRight S (c8 F j)) 248
def d1 (S F j : Nat) : Nat := Nat.add (Nat.mul 32 (z8 S F j)) (y8 F j)
def d2 (S F j : Nat) : Nat := Nat.add (Nat.mul 32 (x8 F j)) (z8 S F j)
def quad (W : Nat) (h : Nat → Nat) : Nat := Nat.add (h 0) (Nat.add (Nat.shiftLeft (h 1) W) (Nat.add (Nat.shiftLeft (h 2) (Nat.mul 2 W)) (Nat.shiftLeft (h 3) (Nat.mul 3 W))))
def dart (S F j : Nat) : Nat := Nat.add (pw (c8 F j)) (Nat.add (pw (d1 S F j)) (pw (d2 S F j)))
def bnd (F j : Nat) : Nat := Nat.land (Nat.shiftRight F (Nat.add (Nat.mul 58 j) 10)) 281474976710655
/-- the darts of the faces (a byte for each dart) and the bounds -/
def loop1 (W S FL nc : Nat) (k : Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun T M => k T M) (fun q ih T M => (fun F =>
    ih (Nat.add T (Nat.add (Nat.add (dart S F 0) (dart S F 1)) (Nat.add (dart S F 2) (dart S F 3)))) (Nat.add (Nat.shiftLeft M (Nat.mul 4 W)) (quad W fun j => bnd F j)))
      (Nat.shiftRight FL (Nat.mul 232 q))) nc 0 0
/-- the record of the dart at the byte `d / 8`: 107 bits, and one bit if both darts are known -/
def ge (RK EN d : Nat) : Nat := Nat.land (Nat.shiftRight EN (Nat.mul 117 (Nat.land (Nat.shiftRight RK d) 127))) 324518553658426726783156020576255
def vt (VT a : Nat) : Nat := Nat.land (Nat.shiftRight VT (Nat.mul 8 a)) 18446744073709551615
/-- the records of the three sides and the data of the three vertices -/
def loop2 (W S FL nc RK EN VT : Nat) (k : Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun A B C X Y Z => k A B C X Y Z) (fun q ih A B C X Y Z => (fun F =>
    ih (Nat.add (Nat.shiftLeft A (Nat.mul 4 W)) (quad W fun j => ge RK EN (c8 F j))) (Nat.add (Nat.shiftLeft B (Nat.mul 4 W)) (quad W fun j => ge RK EN (d1 S F j)))
      (Nat.add (Nat.shiftLeft C (Nat.mul 4 W)) (quad W fun j => ge RK EN (d2 S F j))) (Nat.add (Nat.shiftLeft X (Nat.mul 4 W)) (quad W fun j => vt VT (x8 F j)))
      (Nat.add (Nat.shiftLeft Y (Nat.mul 4 W)) (quad W fun j => vt VT (y8 F j))) (Nat.add (Nat.shiftLeft Z (Nat.mul 4 W)) (quad W fun j => vt VT (z8 S F j)))) (Nat.shiftRight FL (Nat.mul 232 q))) nc 0 0 0 0 0 0

/-! ## 32 times 32 bytes, rows and columns exchanged -/
def tr1 (d m A : Nat) : Nat := (fun t => Nat.xor A (Nat.xor t (Nat.shiftLeft t d))) (Nat.land (Nat.xor A (Nat.shiftRight A d)) m)
/-- constants: the masks of the five steps; ones in all bytes, in the bytes `32 v + u` with `u < v`; the bits 0 to 106 and the bit 107 of 127 records; the numbers of the vertices -/
structure Ct where
  (m0 m1 m2 m3 m4 ob ut r107 r1 num : Nat)
def tr (Q : Ct) (A : Nat) : Nat := tr1 3968 Q.m4 (tr1 1984 Q.m3 (tr1 992 Q.m2 (tr1 496 Q.m1 (tr1 248 Q.m0 A))))

/-! ## Lanes -/
/-- the numbers with 27 bits at the bit `p`; their positive and negative parts (`2^26` is the sign) -/
def fg (E o p : Nat) : Nat := Nat.land (Nat.shiftRight E p) (Nat.mul o 134217727)
def ngt (o g : Nat) : Nat := (fun s => Nat.land g (Nat.sub s (Nat.shiftRight s 26))) (Nat.land g (Nat.mul o 67108864))
def pst (o g : Nat) : Nat := Nat.sub (Nat.sub g (Nat.land g (Nat.mul o 67108864))) (ngt o g)
/-- `P - Q`, or 0 if it is negative, in every lane; `H`: the bit 49 of the lanes -/
def psub (H P Q : Nat) : Nat := (fun D => (fun m => Nat.land D (Nat.sub m (Nat.shiftRight m 49))) (Nat.land D H)) (Nat.sub (Nat.add P H) Q)
def has (A H : Nat) : Bool := Nat.beq (Nat.land A H) H

/-! ## The parts `i + j + k = m` -/
def blk (v t : T8) : Nat :=
  Nat.add (Nat.add (Nat.add (Nat.mul v.AU t.AU) (Nat.mul v.AL t.AL)) (Nat.add (Nat.mul v.NU t.NU) (Nat.mul v.NL t.NL)))
    (Nat.add (Nat.add (Nat.mul v.QU t.QU) (Nat.mul v.QL t.QL)) (Nat.add (Nat.mul v.XU t.XU) (Nat.mul v.XL t.XL)))
/-- the values of one side at the part of the row `R`, all levels: `h` takes the side from the product -/
def rowS (s : Nat) (h : Nat → Nat) (v : T8) (R : List T8) : Nat := List.rec (motive := fun _ => Nat) 0 (fun t _ ih => Nat.add (Nat.shiftLeft ih s) (h (blk v t))) R
/-- the same number in every block -/
def rep (s Z : Nat) (R : List T8) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.add (Nat.shiftLeft ih s) Z) R
def mapR (h : List T8 → Nat) (T : List (List T8)) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun a _ ih => List.cons (h a) ih) T
def revR (T : List (List T8)) : List (List T8) := List.rec (motive := fun _ => List (List T8) → List (List T8)) (fun R => R) (fun a _ ih R => ih (List.cons a R)) T []
/-- `z - (b + c)` for the pairs of the two lists, joined by `land` to `acc` -/
def prs (z : Nat) (R : List Nat) : Nat → List Nat → Nat :=
  List.rec (motive := fun _ => Nat → List Nat → Nat) (fun acc _ => acc)
    (fun c _ ih acc bs => List.rec (motive := fun _ => Nat) acc (fun b bs _ => ih (Nat.land acc (Nat.sub z (Nat.add b c))) bs) bs) R
def prss (Bs Zs : List Nat) : Nat → List Nat → Nat :=
  List.rec (motive := fun _ => Nat → List Nat → Nat) (fun acc _ => acc) (fun z _ ih acc Cs => List.rec (motive := fun _ => Nat) acc (fun _ t _ => ih (prs z Cs acc Bs) t) Cs) Zs
/-- `T`: the rows of the parts `0, 1, …`; `one = 2^s - 1`; the bits `H` of `Z - (sum of the three sides)` -/
def core (T : List (List T8)) (R0 : List T8) (s one Z H AU AL NU NL QU QL XU XL : Nat) : Bool :=
  (fun X H => has (prss (mapR (rowS s (fun P => Nat.land (Nat.shiftRight P s) one) ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩) T)
      (mapR (fun R => Nat.sub X (rowS s (fun P => Nat.land P one) ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩ R)) T) H
      (mapR (rowS s (fun P => Nat.shiftRight P (Nat.mul 2 s)) ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩) (revR T))) H) (rep s Z R0) (rep s H R0)

/-! ## All known faces -/
/-- the table of the vertices, 64 bits each: weight, star, rings, number -/
def vtab (Q : Ct) (S WL YS r RR : Nat) : Nat :=
  Nat.add (sm 32 fun x => Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight WL (Nat.mul 66 x)) 8388607) (Nat.mul 64 x)) (Nat.shiftLeft (Nat.land (Nat.shiftRight YS (Nat.mul 16 x)) 65535) (Nat.add (Nat.mul 64 x) 26)))
    (Nat.add Q.num (sm r fun i => rng S RR i fun _ x L => Nat.shiftLeft (ms 64 (List.cons x L)) (Nat.add 46 i)))
/-- the amounts of the rings that meet the set of vertices of the lane -/
def rgs (o O r RR : Nat) : Nat := sm r fun i => Nat.mul (Nat.land (Nat.shiftRight RR (Nat.add (Nat.mul 32 i) 10)) 65535) (Nat.land (Nat.shiftRight O (Nat.add 46 i)) o)
/-- the operations on the lanes. `nc`: blocks of four faces, `nf` of the faces are not filled in; `E0 E1 E2`: the records of the sides, `X Y Z`: the data of the vertices, `M`: the bounds;
`C`: the comparison `core`, `K`: the largest load of an unknown face -/
def simd (g : Nat) (J : Jc) (C : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (nc nf r RR K M E0 E1 E2 X Y Z : Nat) (k : Bool) : Bool :=
  force (Nat.mul (Nat.mul 4 (Nat.mul 50 g)) nc) fun s => force (Nat.sub (pw s) 1) fun one => force (on (Nat.mul 50 g) (Nat.mul 4 nc)) fun o1 => force (on (Nat.mul 50 g) nf) fun on1 =>
  force (Nat.add o1 (Nat.add (Nat.shiftLeft o1 s) (Nat.shiftLeft o1 (Nat.mul 2 s)))) fun o =>
  force (Nat.mul o1 31) fun o31 => force (Nat.mul on1 32) fun h32 =>
  force (Nat.land (Nat.shiftRight X 56) o31) fun xs => force (Nat.land (Nat.shiftRight Y 56) o31) fun ys => force (Nat.land (Nat.shiftRight Z 56) o31) fun zs =>
  an (has (Nat.sub (Nat.add ys o31) xs) h32) <| an (has (Nat.sub (Nat.add zs o31) xs) h32) <|
  -- the sign of the transfer is changed at the sides to the smaller label
  force (Nat.shiftLeft (Nat.sub (Nat.mul o1 32) (Nat.land (Nat.sub (Nat.add zs o31) ys) (Nat.mul o1 32))) 101) fun fl =>
  force (Nat.add E0 (Nat.add (Nat.shiftLeft (Nat.xor E1 fl) s) (Nat.shiftLeft (Nat.xor E2 (Nat.mul o1 81129638414606681695789005144064)) (Nat.mul 2 s)))) fun E =>
  force (Nat.land (Nat.shiftRight E 107) o) fun Fl =>
  force (Nat.land E (Nat.mul o 67108863)) fun a => force (fg E o 26) fun gb => force (fg E o 53) fun gc => force (fg E o 80) fun gt =>
  force (pst o gb) fun bp => force (ngt o gb) fun bn => force (pst o gc) fun cp => force (ngt o gc) fun cn =>
  force (Nat.shiftLeft o 40) fun H4 =>
  an (has (Nat.sub (Nat.add (Nat.add H4 (Nat.mul 2 a)) (Nat.mul 3 bp)) (Nat.mul 3 bn)) H4) <|
  an (has (Nat.sub (Nat.add (Nat.add H4 a) (Nat.add (Nat.mul 3 bp) (Nat.mul 9 cp))) (Nat.add (Nat.mul 3 bn) (Nat.mul 9 cn))) H4) <|
  force (Nat.add X (Nat.add (Nat.shiftLeft Y s) (Nat.shiftLeft Z (Nat.mul 2 s)))) fun V1 =>
  force (Nat.add Y (Nat.add (Nat.shiftLeft Z s) (Nat.shiftLeft X (Nat.mul 2 s)))) fun V2 =>
  force (Nat.add Z (Nat.add (Nat.shiftLeft X s) (Nat.shiftLeft Y (Nat.mul 2 s)))) fun V3 =>
  force (Nat.add V1 V2) fun s2 => force (Nat.lor V1 V2) fun o2 => force (Nat.mul o 1048575) fun m20 =>
  force (Nat.add (Nat.land (Nat.shiftRight (Nat.add s2 V3) 26) m20) (rgs o (Nat.lor o2 V3) r RR)) fun f =>
  force (Nat.add (Nat.land (Nat.add (Nat.land (Nat.shiftRight s2 26) m20) (rgs o o2 r RR)) (Nat.mul Fl 1048575)) (Nat.mul K (Nat.sub o Fl))) fun e =>
  force (Nat.shiftLeft o 49) fun H5 =>
  force (Nat.mul J.S (Nat.add a (Nat.mul 2 f))) fun pa => force (Nat.mul J.S (Nat.add (Nat.land s2 (Nat.mul o 67108863)) (Nat.mul (Nat.mul 2 K) o))) fun na =>
  force (Nat.add (Nat.mul J.S cp) (Nat.mul J.q e)) fun pc => force (Nat.add (Nat.mul J.S cn) (Nat.mul J.q f)) fun nq =>
  force (psub H5 pa na) fun AU => force (psub H5 na pa) fun AL => force (psub H5 pc nq) fun QU => force (psub H5 nq pc) fun QL =>
  force (Nat.mul J.S bp) fun NU => force (Nat.mul J.S bn) fun NL => force (Nat.mul J.S (pst o gt)) fun XU => force (Nat.mul J.S (ngt o gt)) fun XL =>
  force (Nat.add (Nat.add AU AL) (Nat.add (Nat.add NU NL) (Nat.add (Nat.add QU QL) (Nat.add XU XL)))) fun ss =>
  an (Nat.beq (Nat.land ss (Nat.mul o (Nat.sub (pw (Nat.mul 50 g)) 268435456))) 0) <|
  force (Nat.add (Nat.land ss one) (Nat.add (Nat.land (Nat.shiftRight ss s) one) (Nat.shiftRight ss (Nat.mul 2 s)))) fun sf =>
  force (Nat.add M (Nat.add (Nat.mul J.b (Nat.land f one)) (Nat.mul 262144 sf))) fun Zf =>
  an (Nat.beq (Nat.land Zf (Nat.mul o1 (Nat.sub (pw (Nat.mul 50 g)) 562949953421312))) 0) <|
  an (C s one (Nat.mul (Nat.add Zf (Nat.mul o1 492581209243648)) (on 50 g)) (Nat.mul (Nat.mul on1 562949953421312) (on 50 g)) AU AL NU NL QU QL XU XL) k
/-- `k` gets the numbers of the known faces at the vertices, and the sum of the bounds -/
def faces (g : Nat) (J : Jc) (C : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (Q : Ct) (S FL0 nf EN0 CC WL YS r RR K : Nat) (k : Nat → Nat → Bool) : Bool :=
  an (Nat.ble nf 80) <|
  force (Nat.shiftRight (Nat.add nf 3) 2) fun nc => force (Nat.sub (Nat.mul 4 nc) nf) fun du => force (Nat.mod FL0 (pw (Nat.mul 58 nf))) fun FL =>
  loop1 (Nat.mul 50 g) S FL nc fun T0 M => force (Nat.sub T0 (Nat.mul 3 du)) fun T =>
  force (tr Q T) fun Tt => force (Nat.land T Tt) fun B => force (Nat.mul B 127) fun B7 =>
  force (Nat.land (Nat.mul (Nat.land B Q.ut) Q.ob) (Nat.land B7 (Nat.mul Q.ut 127))) fun R0 => force (Nat.lor R0 (tr Q R0)) fun RK =>
  force (Nat.lor CC (Nat.shiftLeft (Nat.lor (Nat.land EN0 Q.r107) Q.r1) 117)) fun EN =>
  an (Nat.beq (Nat.land S 248) 0) <| an (Nat.blt CC 1208925819614629174706176) <|
  an (Nat.beq (Nat.land T (Nat.mul Q.ob 254)) 0) <| an (Nat.beq (Nat.land (Nat.add RK (Nat.mul Q.ob 127)) (Nat.mul Q.ob 128)) (Nat.mul B 128)) <|
  loop2 (Nat.mul 50 g) S FL nc RK EN (vtab Q S WL YS r RR) fun E0 E1 E2 X Y Z => simd g J C nc nf r RR K M E0 E1 E2 X Y Z
    (k (Nat.mod T 115792089237316195423570985008687907853269984665640564039457584007913129639935) (Nat.mod M (Nat.sub (pw (Nat.mul 50 g)) 1)))

/-- **The check JOINT**, the arguments of `Jn.joint`, all known faces at once -/
def jointS (g : Nat) (C : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (Q : Ct) (V : Vl) (J : Jc) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H m YS r RR : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble r 8) <| an (all r fun i => rngOK S n RR i) <| an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <| an (Nat.ble m 65535) <|
  force (Nat.shiftLeft G.one 47) fun hi => force (rlm S RR r) fun RL => force (Nat.mul 3 m) fun K =>
  faces g J C Q S FL nf EN CC WL YS r RR K fun c sM =>
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (all n fun i => vok G S c WL LN s (Nat.add i 1)) <|
  an (all n fun i => jok S c YS RL m (Nat.add i 1)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u => force (Nat.mul J.o J.S) fun S0 =>
  Nat.blt
    (Nat.add (Nat.mul J.o (Nat.add sM (Nat.mul nf (Nat.mul J.b K)))) (Nat.add (Nat.mul K J.B)
      (Nat.add (Nat.mul S0 (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655)) (tp (sm n fun i => wt WL (Nat.add i 1))))))
        (Nat.add (sm n fun i => jvb V S0 S c WL ET YS (Nat.add i 1)) (Nat.mul u (jub V S0 S UL ET m))))))
    (Nat.add (Nat.mul J.o (Nat.mul 70368744177664 nf)) (Nat.add
      (Nat.mul S0 (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u))))) (rpr V S RR r)))
end Tammes.Big.C.Sl
