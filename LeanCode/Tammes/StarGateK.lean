module

public import Tammes.StarOutK

/-! # Words that the rows with the vertices outside exclude, the kernel part (worker D), Init only

`Gt`: a class (numbers of the vertices of degree 4, 5, 6, 7) with its words `c.W`, with the words `L` that stay, and for every word of `c.W` a number: 0 = the word stays,
`64 i + j + 1` = row `j` of the list `i` of rows excludes it. -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all)
set_option linter.unusedVariables false

structure Gt where
  (c : HCls) (L : List (List Nat)) (p : List Nat)
/-- `f` for the element number `i` of a list -/
def atL {α : Type} (f : α → Bool) (l : List α) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false) (fun a _ ih i => Nat.rec (motive := fun _ => Bool) (f a) (fun k _ => ih k) i) l
/-- the numbers of the vertices outside: those of the class without the neighbours, and `g` vertices of degree 8 -/
def cntOK (c : HCls) (g : Nat) (w C : List Nat) : Bool :=
  and2 (and2 (Nat.beq (Nat.add (nth C 0) (cnt (one4 0) w)) c.n0) (Nat.beq (Nat.add (nth C 1) (cnt (one4 1) w)) c.n1))
    (and2 (and2 (Nat.beq (Nat.add (nth C 2) (cnt (one4 2) w)) c.n2) (Nat.beq (Nat.add (nth C 3) (cnt (one4 3) w)) c.n3)) (Nat.beq (nth C 4) g))
def rowOK (D g : Nat) (c : HCls) (x : List Nat) (r : Ow) : Bool := and2 (eqW D x r.w) (exL (cntOK c g r.w) r.C)
def ptOK (Os : List (List Ow)) (D g : Nat) (c : HCls) (L : List (List Nat)) (x : List Nat) (p : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) (exL (eqW D x) L) (fun q _ => atL (fun l => atL (rowOK D g c x) l (Nat.mod q 64)) Os (Nat.div q 64)) p
def gtL (f : List Nat → Nat → Bool) (W : List (List Nat)) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun x _ ih p => List.rec (motive := fun _ => Bool) false (fun a p _ => and2 (f x a) (ih p)) p) W
def gtOK (Os : List (List Ow)) (D g : Nat) (t : Gt) : Bool := gtL (ptOK Os D g t.c t.L) t.c.W t.p
end Tammes.StarK
