module

public import Tammes.StarGateK

/-! # The words around a vertex of high degree, the kernel part (worker D), Init only

First step: one row `Rd` whose numbers depend on the letters only (letter = degree - 4; the letter 4 is a second vertex of degree 8). For a word the row gives a sum over the neighbouring letters
(`psi`), for a class a threshold `B`; `go` runs through all words that are below the threshold of a class and looks them up in a set of words. Second step: every word of the set (`En`) has its own
rows (`Ow`), which exclude all classes but those in whose list the word stands. -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all)
set_option linter.unusedVariables false

structure Rd where
  (m0 : Nat) (mu me W U : List Nat) (Z : List (List Nat)) (X : List Nat) (MC MO : List (List Nat)) (MF q : List Nat) (big : Nat) (psi : List (List Nat))
def n2 (l : List (List Nat)) (a b : Nat) : Nat := nth (nthL l a) b
def Rd.x (r : Rd) (a b : Nat) : Nat := nth r.X (Nat.add (Nat.mul 3 a) b)
def rdFace (L : List Bk) (r : Rd) (a b : Nat) : Bool :=
  force (nth r.mu a) fun x => force (nth r.mu b) fun y => force (nth r.W a) fun A => force (n2 r.Z a b) fun B => force (rv (nth r.W b)) fun C =>
  and2 (fq L (Nat.add r.m0 x) A (Nat.add x y) B (Nat.add y r.m0) C (n2 r.MC a b) 0)
    (force (rv B) fun B => force (nth r.U a) fun A => force (rv (nth r.U b)) fun C => force (n2 r.MO a b) fun M =>
      all 2 fun c => force (nth r.me c) fun z => fq L (Nat.add y x) B (Nat.add x z) A (Nat.add z y) C M (nth r.q c))
def rdFan (L : List Bk) (r : Rd) (i : Nat) : Bool :=
  force (nth r.mu i) fun x => force (nth r.U i) fun A => force (rv A) fun B => force (nth r.MF i) fun M =>
  all 2 fun a => all 2 fun b => force (nth r.me a) fun z => force (nth r.me b) fun z' => force (Nat.add (nth r.q a) (nth r.q b)) fun q =>
    fq L (Nat.add x z) A (Nat.add z z') (r.x a b) (Nat.add z' x) B M q
def rdExt (L : List Bk) (r : Rd) : Bool :=
  all 2 fun a => all 2 fun b => all 2 fun c => or2 (or2 (Nat.blt b a) (Nat.blt c b))
    (force (nth r.me a) fun x => force (nth r.me b) fun y => force (nth r.me c) fun z =>
      fq L (Nat.add x y) (r.x a b) (Nat.add y z) (r.x b c) (Nat.add z x) (r.x c a) 1099511627776 (Nat.add (nth r.q a) (Nat.add (nth r.q b) (nth r.q c))))
/-- the class of a letter -/
def lcl (a : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 1 0 (Nat.ble a 1)
/-- `f` for the letters 0 to 3, otherwise 0 -/
def lt4 (a : Nat) (f : Nat) : Nat := Bool.rec (motive := fun _ => Nat) 0 f (Nat.blt a 4)
/-- the table `psi` -/
def rdPsi (r : Rd) (a b : Nat) : Bool :=
  Nat.beq (Nat.add (n2 r.psi a b) (Nat.add (Nat.add (Nat.mul 411774832291321479168 (nth r.mu a)) (Nat.mul 1000000000000000 (Nat.add (Nat.add (n2 r.MC a b) (n2 r.MO a b)) (Nat.mul a (nth r.MF a)))))
      (lt4 a (Nat.mul 1000000000000000 (Nat.mul (Nat.add a 4) (nth r.q (lcl a)))))))
    (Nat.add r.big (Nat.add (lt4 a (Nat.mul 411774832291321479168 (nth r.me (lcl a)))) (Nat.mul 1099511627776000000000000000 (Nat.add 2 a))))
def rdOK (L : List Bk) (r : Rd) : Bool :=
  and2 (and2 (all 3 fun a => all 3 fun b => and2 (Nat.beq (r.x a b) (r.x b a)) (Nat.blt (r.x a b) 4294967296)) (rdExt L r))
    (and2 (all 5 fun a => all 5 fun b => and2 (rdFace L r a b) (rdPsi r a b)) (all 5 (rdFan L r)))
/-- the threshold of a class for a hub of degree `D` -/
def thOK (r : Rd) (D : Nat) (c : HCls) : Bool :=
  Nat.ble (Nat.add (Nat.mul 411774832291321479168 (Nat.add r.m0 (Nat.add (Nat.mul (Nat.add c.n0 c.n1) (nth r.me 0)) (Nat.mul (Nat.add c.n2 c.n3) (nth r.me 1))))) (Nat.mul D r.big))
    (Nat.add c.B (Nat.mul 1000000000000000 (Nat.add (Nat.mul (Nat.add (Nat.mul 4 c.n0) (Nat.mul 5 c.n1)) (nth r.q 0)) (Nat.mul (Nat.add (Nat.mul 6 c.n2) (Nat.mul 7 c.n3)) (nth r.q 1)))))

/-! ### The search -/
/-- the sum over the word `a, l`, closed with the letter `s` -/
def cyS (psi : List (List Nat)) (s : Nat) (l : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun a => n2 psi a s) (fun b _ ih a => Nat.add (n2 psi a b) (ih b)) l
/-- the lower bounds: the row for `k` more letters, the last letter `a` -/
def bnd (psi : List (List Nat)) (s : Nat) (R : List (List Nat)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun row R ih => and2 (all 5 fun a => all 4 fun b => Nat.ble (nth row a) (Nat.add (n2 psi a b) (List.rec (motive := fun _ => Nat) (n2 psi b s) (fun q _ _ => nth q b) R))) ih) R
/-- all words with the letters that are left (`n0` to `n3`), number `c`, next place value `p` -/
def go (psi : List (List Nat)) (t m s : Nat) (R : List (List Nat)) : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool)
    (fun a x c _ _ _ _ _ => or2 (Nat.blt t (Nat.add x (n2 psi a s))) (Nat.testBit m c))
    (fun row _ ih a x c p n0 n1 n2' n3 => or2 (Nat.blt t (Nat.add x (nth row a))) (force (Nat.mul 4 p) fun p' =>
      and2 (and2 (or2 (Nat.beq n0 0) (force (Nat.add x (n2 psi a 0)) fun y => force (Nat.sub n0 1) fun n => ih 0 y c p' n n1 n2' n3))
        (or2 (Nat.beq n1 0) (force (Nat.add x (n2 psi a 1)) fun y => force (Nat.sub n1 1) fun n => force (Nat.add c p) fun c => ih 1 y c p' n0 n n2' n3)))
      (and2 (or2 (Nat.beq n2' 0) (force (Nat.add x (n2 psi a 2)) fun y => force (Nat.sub n2' 1) fun n => force (Nat.add c (Nat.mul 2 p)) fun c => ih 2 y c p' n0 n1 n n3))
        (or2 (Nat.beq n3 0) (force (Nat.add x (n2 psi a 3)) fun y => force (Nat.sub n3 1) fun n => force (Nat.add c (Nat.mul 3 p)) fun c => ih 3 y c p' n0 n1 n2' n))))) R
/-- all words of a class, first letter 0 to 3 -/
def goC (psi : List (List Nat)) (m : Nat) (R0 R1 R2 R3 : List (List Nat)) (c : HCls) : Bool :=
  and2 (and2 (or2 (Nat.beq c.n0 0) (force (Nat.sub c.n0 1) fun n => go psi c.B m 0 R0 0 0 0 4 n c.n1 c.n2 c.n3))
    (or2 (Nat.beq c.n1 0) (force (Nat.sub c.n1 1) fun n => go psi c.B m 1 R1 1 0 1 4 c.n0 n c.n2 c.n3)))
  (and2 (or2 (Nat.beq c.n2 0) (force (Nat.sub c.n2 1) fun n => go psi c.B m 2 R2 2 0 2 4 c.n0 c.n1 n c.n3))
    (or2 (Nat.beq c.n3 0) (force (Nat.sub c.n3 1) fun n => go psi c.B m 3 R3 3 0 3 4 c.n0 c.n1 c.n2 n)))
/-- all words of a class that begin with the letter 4 -/
def goA (psi : List (List Nat)) (m : Nat) (R : List (List Nat)) (c : HCls) : Bool := go psi c.B m 4 R 4 0 0 1 c.n0 c.n1 c.n2 c.n3

/-! ### The words that are left -/
structure En where
  (w : List Nat) (R : List Ow)
def eqL (l : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun x => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) x) (fun a _ ih x => List.rec (motive := fun _ => Bool) false (fun b x _ => and2 (Nat.beq a b) (ih x)) x) l
def tl (l : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun _ l _ => l) l
def hd (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ _ => a) l
/-- one word: every class is excluded by the letters, by a row, or the word is in its list -/
def enOK (L : List Bk) (psi : List (List Nat)) (cls : List HCls) (e : En) : Bool :=
  force (lng e.w) fun d => and2 (allL (fun r => and2 (eqL e.w r.w) (outOK L r)) e.R)
  (force (cyS psi (hd e.w) (tl e.w) (hd e.w)) fun S => force (cnt (one4 0) e.w) fun c0 => force (cnt (one4 1) e.w) fun c1 => force (cnt (one4 2) e.w) fun c2 => force (cnt (one4 3) e.w) fun c3 =>
    allL (fun c => or2 (Nat.blt c.B S) (or2 (or2 (or2 (Nat.blt c.n0 c0) (Nat.blt c.n1 c1)) (or2 (Nat.blt c.n2 c2) (Nat.blt c.n3 c3)))
      (or2 (exL (fun r => outSum r d [Nat.sub c.n0 c0, Nat.sub c.n1 c1, Nat.sub c.n2 c2, Nat.sub c.n3 c3, 0]) e.R) (exL (eqL e.w) c.W)))) cls)
/-- the set of the words with their turns (letters 0 to 3) -/
def setC (D : Nat) (E : List (List En)) (k : Nat → Bool) : Bool :=
  covLL 0 (Nat.pow 4 (Nat.sub D 1)) D (List.rec (motive := fun _ => List (List Rw)) [] (fun l _ ih => List.cons (List.rec (motive := fun _ => List Rw) [] (fun e _ ih => List.cons (wrow e.w) ih) l) ih) E) 0 k
/-- the set of the words that begin with the letter 4, without this letter (`q` letters), and their reflections -/
def setA (q : Nat) (E : List (List En)) : Nat → (Nat → Bool) → Bool :=
  List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun m k => k m) (fun l _ ih m k =>
    (List.rec (motive := fun _ => Nat → (Nat → Bool) → Bool) (fun m k => k m) (fun e _ ih m k =>
      and2 (and2 (Nat.beq (hd e.w) 4) (and2 (Nat.beq (lng (tl e.w)) q) (small4 (tl e.w)))) (force (Nat.lor (Nat.lor m (Nat.shiftLeft 1 (cod (tl e.w)))) (Nat.shiftLeft 1 (codr (tl e.w) 0))) fun m => ih m k)) l : Nat → (Nat → Bool) → Bool) m fun m => ih m k) E

end Tammes.StarK
