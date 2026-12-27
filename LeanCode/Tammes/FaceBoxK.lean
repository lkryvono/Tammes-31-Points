module

public import Tammes.StarK
public import Tammes.CertBlkK

/-! # Better lower bounds for stars by box trees, the kernel part (worker B), Init only

A row of `Tammes/StarK.lean` proves the cost of a star, of two adjacent stars or of a star with its second ring for all lengths of the sides at once. Here the lengths are divided: a tree
(`Tr`) splits the coordinate `x` of an edge at `c / 1024`, and every leaf has its own row, whose face bounds are needed only at the nodes that count for the intervals of the three sides
(`ins`, as in `Tammes/CertBlkK.lean`). A box `Z` has 24 bits for every edge, `lo + 4096 hi` in units of `1 / 1024`; `lo = 0` and `hi = 3072` mean no condition.
Places of the edges, `d` the degree of the centre: star and ring `W i` (centre to neighbour `i`): `16 i`; star: outer edge of face `i`: `16 i + 1`; ring: `Z i` (neighbours `i`, `i + 1`): `16 i + 1`,
`U i j`: `16 i + 2 + j`, outer edge of the face `j` at the neighbour `i`: `16 i + 9 + j`; pair: `E`: 0, `V i`: `4 i + 1`, `U i`: `4 i + 2`, outer edges: `4 i + 3`, `4 i + 4`. -/

@[expose] public noncomputable section
namespace Tammes.BoxK
open FaceK (force and2 all)
open StarK (Sb Bk Pm fE sv sum5 rv nth nthL sumL lng sumLL cnt wt z0 score low lowd cT on lvs lv0 lv1 lv2)
open CertK.Blk (an rd)
set_option linter.unusedVariables false

/-- a block of `Tammes/StarK.lean` with the lanes of the interval tests of the three sides; `h35`: `2^35`, `fu`: `2^35 + 2^17` in every lane -/
structure Bb where
  (k : Bk) (ra rb rc h35 fu : Nat)
/-- highest bit of a lane: the node counts for the three intervals -/
def ins (f0 f1 f2 : Nat) (b : Bb) : Nat :=
  (fun p => Nat.shiftLeft (Nat.land (Nat.land p (Nat.shiftLeft p 18)) b.h35) 6) (an f0 b.k.one b.ra (an f1 b.k.one b.rb (an f2 b.k.one b.rc b.fu)))
def loop (g : Bk → Nat) (f0 f1 f2 : Nat) (L : List Bb) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun b _ ih =>
    Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.land (g b.k) (ins f0 f1 f2 b)) 0) ih) ih (Nat.beq (ins f0 f1 f2 b) 0)) L
/-- **three sides** as `StarK.fc`, only at the nodes that count for the intervals `f0 f1 f2` -/
def fc (L : List Bb) (f0 f1 f2 a0 E0 a1 E1 a2 E2 M : Nat) : Bool :=
  force (fE E0 0) fun n0 => force (fE E0 16) fun q0 => force (fE E0 32) fun p0 => force (fE E0 48) fun m0 =>
  force (fE E1 0) fun n1 => force (fE E1 16) fun q1 => force (fE E1 32) fun p1 => force (fE E1 48) fun m1 =>
  force (fE E2 0) fun n2 => force (fE E2 16) fun q2 => force (fE E2 32) fun p2 => force (fE E2 48) fun m2 =>
  force (Nat.add (sum5 a0 n0 q0 p0 m0) (Nat.add (sum5 a1 n1 q1 p1 m1) (sum5 a2 n2 q2 p2 m2))) fun A => force (Nat.add M (Nat.mul 262144 A)) fun T =>
  and2 (and2 (Nat.blt A 2097152) (Nat.beq (Nat.add (Nat.mul p0 m0) (Nat.add (Nat.mul p1 m1) (Nat.mul p2 m2))) 0)) (and2 (Nat.ble 1099511627776 T) (force (Nat.sub 3298534883327 T) fun D =>
    loop (fun k => sv k.c a2 n2 q2 p2 m2 (sv k.b a1 n1 q1 p1 m1 (sv k.a a0 n0 q0 p0 m0 (Nat.mul D k.one)))) f0 f1 f2 L))
/-- `k` corners pay at the sides with the numbers `k0, k1, k2` (only for the proofs, see `fx`) -/
def fk (P : Pm) (L : List Bb) (f0 f1 f2 a0 E0 a1 E1 a2 E2 M k k0 k1 k2 : Nat) : Bool :=
  force (Nat.mul P.e k0) fun e0 => force (Nat.mul P.e k1) fun e1 => force (Nat.mul P.e k2) fun e2 =>
  and2 (and2 (Nat.ble e0 a0) (and2 (Nat.ble e1 a1) (Nat.ble e2 a2)))
    (force (Nat.sub a0 e0) fun a0 => force (Nat.sub a1 e1) fun a1 => force (Nat.sub a2 e2) fun a2 => force (Nat.add M (Nat.mul (Nat.mul P.e P.an) k)) fun M => fc L f0 f1 f2 a0 E0 a1 E1 a2 E2 M)
/-! The tests for all choices of the corners that pay, in one pass: a corner between the sides `u`, `v` that pays changes the sum of a node by `c - e (u.A + v.A)`, `c = e (2^19 - an)`. -/
def tst (G I : Nat) : Bool := Nat.beq (Nat.land G I) 0
def dn (e c one : Nat) (u v : Sb) (G : Nat) : Nat := Nat.sub (Nat.add G (Nat.mul c one)) (Nat.mul e (Nat.add u.A v.A))
/-- `w1`, `w2`: the corners 1, 2 are free -/
def cor (e c : Nat) (w1 w2 : Bool) (k : Bk) (G I : Nat) : Bool :=
  and2 (Bool.rec (motive := fun _ => Bool) true (force (dn e c k.one k.a k.b G) fun H => and2 (tst H I) (Bool.rec (motive := fun _ => Bool) true (tst (dn e c k.one k.b k.c H) I) w2)) w1)
    (Bool.rec (motive := fun _ => Bool) true (tst (dn e c k.one k.b k.c G) I) w2)
def loopx (e c : Nat) (w1 w2 : Bool) (g : Bk → Nat) (f0 f1 f2 : Nat) (L : List Bb) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun b _ ih => force (ins f0 f1 f2 b) fun I =>
    Bool.rec (motive := fun _ => Bool) (and2 (force (g b.k) fun G => and2 (tst G I) (Nat.rec (motive := fun _ => Bool) true (fun _ _ => cor e c w1 w2 b.k G I) e)) ih) ih (Nat.beq I 0)) L
/-- the side 1 is added last and by itself: for outer faces it is the same closed term for all leaves, so the kernel computes it only once -/
def fx (P : Pm) (L : List Bb) (w1 w2 : Bool) (f0 f1 f2 a0 E0 a1 E1 a2 E2 M : Nat) : Bool :=
  force (fE E0 0) fun n0 => force (fE E0 16) fun q0 => force (fE E0 32) fun p0 => force (fE E0 48) fun m0 =>
  force (fE E1 0) fun n1 => force (fE E1 16) fun q1 => force (fE E1 32) fun p1 => force (fE E1 48) fun m1 =>
  force (fE E2 0) fun n2 => force (fE E2 16) fun q2 => force (fE E2 32) fun p2 => force (fE E2 48) fun m2 =>
  force (Nat.add (sum5 a0 n0 q0 p0 m0) (Nat.add (sum5 a1 n1 q1 p1 m1) (sum5 a2 n2 q2 p2 m2))) fun A => force (Nat.add M (Nat.mul 262144 A)) fun T => force (Nat.mul P.e (Nat.sub 524288 P.an)) fun c =>
  and2 (and2 (Nat.blt A 2097152) (Nat.beq (Nat.add (Nat.mul p0 m0) (Nat.add (Nat.mul p1 m1) (Nat.mul p2 m2))) 0)) (and2 (Nat.ble 1099511627776 T)
  (and2 (Nat.rec (motive := fun _ => Bool) true (fun _ _ => and2 (and2 (Nat.ble T 3298534883327) (and2 (Nat.ble P.an 524288) (Nat.ble (Nat.add 1099511627776 (Nat.mul c 2)) T)))
      (and2 (Nat.ble P.e a0) (and2 (Nat.ble (Nat.mul P.e 2) a1) (Nat.ble P.e a2)))) P.e)
    (force (Nat.sub 3298534883327 T) fun D =>
      loopx P.e c w1 w2 (fun k => Nat.add (sv k.c a2 n2 q2 p2 m2 (sv k.a a0 n0 q0 p0 m0 (Nat.mul D k.one))) (sv k.b a1 n1 q1 p1 m1 0)) f0 f1 f2 L)))
/-- the corner 1 is free -/
def f1 (P : Pm) (L : List Bb) (f0 f1 f2 a0 E0 a1 E1 a2 E2 M : Nat) : Bool := fx P L true false f0 f1 f2 a0 E0 a1 E1 a2 E2 M
/-- the corner 2 is free -/
def f2 (P : Pm) (L : List Bb) (f0 f1 f2 a0 E0 a1 E1 a2 E2 M : Nat) : Bool := fx P L false true f0 f1 f2 a0 E0 a1 E1 a2 E2 M
/-- the corners 1 and 2 are free -/
def f4 (P : Pm) (L : List Bb) (f0 f1 f2 a0 E0 a1 E1 a2 E2 M : Nat) : Bool := fx P L true true f0 f1 f2 a0 E0 a1 E1 a2 E2 M

/-- the interval of the edge with the place `p` -/
def fld (Z p : Nat) : Nat := Nat.land (Nat.shiftRight Z (Nat.mul 24 p)) 16777215

/-- a leaf for one star: the multiplier, the edges from the centre, the bounds of the faces -/
structure Ls where
  (m : Nat) (W M : List Nat)
def lsOK (P : Pm) (L : List Bb) (n s : Nat) (r : Ls) (Z : Nat) : Bool :=
  force (Nat.add n 4) fun d => and2 (Nat.beq (lng r.M) d) (wt P false r.m z0 fun a => wt P false z0 z0 fun o =>
  and2 (all d fun i => force (Nat.mod (Nat.add i 1) d) fun j =>
      force (fld Z (Nat.mul 16 i)) fun i0 => force (fld Z (Nat.add (Nat.mul 16 i) 1)) fun i1 => force (fld Z (Nat.mul 16 j)) fun i2 =>
      force (nth r.W i) fun A => force (rv (nth r.W j)) fun B => force (nth r.M i) fun M => f4 P L i0 i1 i2 a A o P.bd a B M)
    (score P s r.m 1 (sumL r.M) d (low n) (lowd n)))

/-- a leaf for two adjacent stars; the fields as in `StarK.Pr` -/
structure Lp where
  (m0 m1 E : Nat) (V U : List Nat) (M0 M1 : Nat) (MV MU : List Nat)
def lpOK (P : Pm) (L : List Bb) (n k s : Nat) (r : Lp) (Z : Nat) : Bool :=
  wt P false r.m0 z0 fun a => wt P false r.m1 z0 fun c => wt P false r.m0 r.m1 fun x => wt P false z0 z0 fun o => force (rv r.E) fun E' => force (fld Z 0) fun iE =>
  and2 (force (nth r.U (Nat.add k 2)) fun A => force (rv (nth r.V 0)) fun B => force (fld Z (Nat.add (Nat.mul 4 (Nat.add k 2)) 2)) fun i0 => force (fld Z 1) fun i1 =>
    f1 P L i0 i1 iE c A a B x r.E r.M0)
  (and2 (force (nth r.V (Nat.add n 2)) fun A => force (rv (nth r.U 0)) fun B => force (fld Z (Nat.add (Nat.mul 4 (Nat.add n 2)) 1)) fun i0 => force (fld Z 2) fun i1 =>
    f1 P L i0 i1 iE a A c B x E' r.M1)
  (and2 (all (Nat.add n 2) fun i => force (nth r.V i) fun A => force (rv (nth r.V (Nat.add i 1))) fun B => force (nth r.MV i) fun M =>
    force (fld Z (Nat.add (Nat.mul 4 i) 1)) fun i0 => force (fld Z (Nat.add (Nat.mul 4 i) 3)) fun i1 => force (fld Z (Nat.add (Nat.mul 4 (Nat.add i 1)) 1)) fun i2 =>
    f4 P L i0 i1 i2 a A o P.bd a B M)
  (and2 (all (Nat.add k 2) fun i => force (nth r.U i) fun A => force (rv (nth r.U (Nat.add i 1))) fun B => force (nth r.MU i) fun M =>
    force (fld Z (Nat.add (Nat.mul 4 i) 2)) fun i0 => force (fld Z (Nat.add (Nat.mul 4 i) 4)) fun i1 => force (fld Z (Nat.add (Nat.mul 4 (Nat.add i 1)) 2)) fun i2 =>
    f4 P L i0 i1 i2 c A o P.bd c B M)
  (and2 (and2 (Nat.beq (lng r.MV) (Nat.add n 2)) (Nat.beq (lng r.MU) (Nat.add k 2)))
    (score P s (Nat.add r.m0 r.m1) 2 (Nat.add (Nat.add r.M0 r.M1) (Nat.add (sumL r.MV) (sumL r.MU))) (Nat.add (Nat.add n k) 6) (Nat.add (low n) (low k)) (Nat.add (lowd n) (lowd k)))))))

/-- a leaf for a star with its second ring; the fields as in `StarK.Rw` -/
structure Lr where
  (m0 : Nat) (m W Z : List Nat) (U : List (List Nat)) (MC MO : List Nat) (MF : List (List Nat))
def ringFace (P : Pm) (L : List Bb) (w : List Nat) (r : Lr) (Z d i : Nat) : Bool :=
  force (Nat.mod (Nat.add i 1) d) fun j => force (nth w i) fun n => force (nth r.m i) fun x => force (nth r.m j) fun y =>
  wt P false r.m0 x fun a0 => wt P false x y fun a1 => wt P false r.m0 y fun a2 => wt P false x z0 fun ax => wt P false y z0 fun ay => wt P false z0 z0 fun o =>
  force (Nat.mul 16 i) fun k => force (Nat.mul 16 j) fun l => force (fld Z (Nat.add k 1)) fun iZ =>
  force (nth r.W i) fun A => force (nth r.Z i) fun B => force (rv (nth r.W j)) fun C => force (nth r.MC i) fun M =>
  and2 (force (fld Z k) fun i0 => force (fld Z l) fun i2 => fc L i0 iZ i2 a0 A a1 B a2 C M)
  (and2 (force (rv B) fun B => force (nth (nthL r.U i) n) fun A => force (rv (nth (nthL r.U j) 0)) fun C => force (nth r.MO i) fun M =>
    force (fld Z (Nat.add k (Nat.add 2 n))) fun i1 => force (fld Z (Nat.add l 2)) fun i2 => f2 P L iZ i1 i2 a1 B ax A ay C M)
  (and2 (Nat.beq (lng (nthL r.MF i)) n)
    (all n fun h => force (nth (nthL r.U i) h) fun A => force (rv (nth (nthL r.U i) (Nat.add h 1))) fun B => force (nth (nthL r.MF i) h) fun M =>
      force (fld Z (Nat.add k (Nat.add 2 h))) fun i0 => force (fld Z (Nat.add k (Nat.add 9 h))) fun i1 => force (fld Z (Nat.add k (Nat.add 3 h))) fun i2 =>
      f4 P L i0 i1 i2 ax A o P.bd ax B M)))
def lrOK (P : Pm) (L : List Bb) (w : List Nat) (s : Nat) (r : Lr) (Z : Nat) : Bool :=
  force (lng w) fun d =>
  and2 (and2 (Nat.ble 4 d) (and2 (Nat.beq (lng r.m) d) (and2 (Nat.beq (lng r.MC) d) (and2 (Nat.beq (lng r.MO) d) (Nat.beq (List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) r.MF) d)))))
  (and2 (all d fun i => ringFace P L w r Z d i)
    (score P s (Nat.add r.m0 (sumL r.m)) (Nat.add d 1) (Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF)) (Nat.add (Nat.mul 2 d) (sumL w))
      (Nat.add (low (Nat.sub d 4)) (cnt low w)) (Nat.add (lowd (Nat.sub d 4)) (cnt lowd w))))

/-! ### Trees -/
inductive Tr (α : Type) where
  | lf (a : α)
  | nd (p c : Nat) (a b : Tr α)
/-- `x ≤ c` for the edge `p` -/
def cutH (Z p c : Nat) : Nat := force (Nat.add (Nat.mul 24 p) 12) fun t => Nat.sub Z (Nat.shiftLeft (Nat.sub (Nat.land (Nat.shiftRight Z t) 4095) c) t)
/-- `x ≥ c` for the edge `p` -/
def cutL (Z p c : Nat) : Nat := force (Nat.mul 24 p) fun t => Nat.add Z (Nat.shiftLeft (Nat.sub c (Nat.land (Nat.shiftRight Z t) 4095)) t)
def trOK {α : Type} (f : α → Nat → Bool) (t : Tr α) : Nat → Bool :=
  Tr.rec (motive := fun _ => Nat → Bool) f (fun p c _ _ ia ib Z => and2 (Nat.ble c 4095) (and2 (force (cutH Z p c) ia) (force (cutL Z p c) ib))) t
/-- the box without a condition for `K` edges -/
def full (K : Nat) : Nat := Nat.rec 0 (fun _ z => Nat.add (Nat.mul z 16777216) 12582912) K
/-- the price `s` of a star of degree `n + 4` -/
def starOK (P : Pm) (L : List Bb) (n s : Nat) (t : Tr Ls) : Bool := force (full (Nat.mul 16 (Nat.add n 4))) (trOK (lsOK P L n s) t)
/-- the price `s` of two adjacent stars of the degrees `n + 4`, `k + 4` -/
def pairOK (P : Pm) (L : List Bb) (n k s : Nat) (t : Tr Lp) : Bool := force (full (Nat.add (Nat.mul 4 (Nat.add n k)) 32)) (trOK (lpOK P L n k s) t)
/-- the price `s` of a star with its second ring, `w` the degrees of the neighbours minus 4 -/
def ringOK (P : Pm) (L : List Bb) (w : List Nat) (s : Nat) (t : Tr Lr) : Bool :=
  and2 (all (lng w) fun i => Nat.ble (nth w i) 6) (force (full (Nat.mul 16 (lng w))) (trOK (lrOK P L w s) t))

/-! A tree can be checked in parts: each part is a theorem of its own, so the kernel can forget its numbers. -/
theorem force_eq {α : Type} (n : Nat) (f : Nat → α) : force n f = f n := by cases n <;> rfl
theorem nd_ok {α : Type} {f : α → Nat → Bool} {p c Z : Nat} {a b : Tr α} (h : Nat.ble c 4095 = true) (ha : force (cutH Z p c) (trOK f a) = true) (hb : force (cutL Z p c) (trOK f b) = true) :
    force Z (trOK f (.nd p c a b)) = true := by
  rw [force_eq]
  show and2 (Nat.ble c 4095) (and2 (force (cutH Z p c) (trOK f a)) (force (cutL Z p c) (trOK f b))) = true
  rw [h, ha, hb]; rfl
theorem ring_of {P : Pm} {L : List Bb} {w : List Nat} {s : Nat} {t : Tr Lr} (h : all (lng w) (fun i => Nat.ble (nth w i) 6) = true) (k : force (full (Nat.mul 16 (lng w))) (trOK (lrOK P L w s) t) = true) :
    ringOK P L w s t = true := by
  show and2 _ _ = true
  rw [h, k]; rfl

/-! ### The tables -/
def bbOK (n e L : Nat) (l d : List Nat) (b : Bb) : Bool :=
  and2 (StarK.bOK n e L l b.k) (and2 (Nat.beq b.ra (lvs L (fun r => lv0 n e (rd r)) d)) (and2 (Nat.beq b.rb (lvs L (fun r => lv1 n e (rd r)) d)) (and2 (Nat.beq b.rc (lvs L (fun r => lv2 n e (rd r)) d))
  (and2 (Nat.beq b.h35 (Nat.mul 34359738368 b.k.one)) (Nat.beq b.fu (Nat.mul 34359869440 b.k.one))))))
def seg (n e L s : Nat) (Bs : List Bb) : Nat → List Nat → List Nat → Bool :=
  List.rec (motive := fun _ => Nat → List Nat → List Nat → Bool) (fun c _ _ => Nat.beq c 0) (fun B _ ih c l d =>
    Nat.rec (motive := fun _ => Bool) true (fun c _ => and2 (bbOK n e L (l.take s) (d.take s) B) (ih c (l.drop s) (d.drop s))) c) Bs
def segs (n e s : Nat) (Bs : List Bb) (l d : List Nat) (a c : Nat) : Bool :=
  force (cT n 0 n) fun L => force (Nat.mul s a) fun x => seg n e L s (Bs.drop a) c (l.drop x) (d.drop x)

end Tammes.BoxK
