module

public import Tammes.StarRoundK

/-! # The words around a neighbour of a vertex of degree 3, the kernel part (worker D), Init only

The rows belong to the triangulation without the vertex `Z` of degree 3 (Tammes/StarDel.lean): `r` is a row `Ow` for the word without `Z` (first and last letter: the two common neighbours of `Z` and
the hub, their degrees are smaller by one there); `z` is the weight of `Z`, `Fh`, `Fa`, `Fb` its edges to the hub, to the last and to the first neighbour, `Ma`, `Mb`, `Mc` the bounds of its three
tiles (plus `2^40`). Data: inequalities of worker X4 (cert/work/x4/aux/cext.py). -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all)
set_option linter.unusedVariables false

structure O3 where
  (r : Ow) (z Fh Fa Fb Ma Mb Mc : Nat)
/-- the row with the numbers for the sum over all tiles -/
def O3.s (o : O3) : Ow := ⟨o.r.k, o.r.w, Nat.add o.r.m0 o.z, o.r.m, o.r.me, o.r.W, o.r.Z, o.r.U, o.r.X,
  [Nat.sub (Nat.add (sumL o.r.MC) (Nat.add o.Ma (Nat.add o.Mb o.Mc))) (Nat.add (nth o.r.MC (Nat.sub (lng o.r.w) 1)) 2199023255552)], o.r.MO, o.r.MF, o.r.q, []⟩
def o3OK (L : List Bk) (o : O3) : Bool :=
  and2 (and2 (Nat.beq o.r.k 2) (outOK L o.r)) (force (Nat.sub (lng o.r.w) 1) fun l => force (nth o.r.m l) fun x => force (nth o.r.m 0) fun y =>
    force (nth o.r.W l) fun A => force (nth o.r.Z l) fun B => force (rv (nth o.r.W 0)) fun C =>
  and2 (Nat.ble (Nat.add (nth o.r.MC l) 2199023255552) (Nat.add (sumL o.r.MC) (Nat.add o.Ma (Nat.add o.Mb o.Mc))))
  (and2 (fc L (Nat.add o.r.m0 x) A (Nat.add x o.z) (rv o.Fa) (Nat.add o.z o.r.m0) o.Fh o.Ma)
  (and2 (fc L (Nat.add x y) B (Nat.add y o.z) (rv o.Fb) (Nat.add o.z x) o.Fa o.Mb)
    (fc L (Nat.add y o.r.m0) C (Nat.add o.r.m0 o.z) (rv o.Fh) (Nat.add o.z y) o.Fb o.Mc))))

structure E3 where
  (w : List Nat) (R : List O3)
/-- one word: every class is excluded by the letters, by a row, or the word is in its list -/
def e3OK (L : List Bk) (cls : List HCls) (e : E3) : Bool :=
  force (lng e.w) fun d => and2 (allL (fun o => and2 (eqL e.w o.r.w) (o3OK L o)) e.R)
  (force (cnt (one4 0) e.w) fun c0 => force (cnt (one4 1) e.w) fun c1 => force (cnt (one4 2) e.w) fun c2 => force (cnt (one4 3) e.w) fun c3 =>
    allL (fun c => or2 (or2 (or2 (Nat.blt c.n0 c0) (Nat.blt c.n1 c1)) (or2 (Nat.blt c.n2 c2) (Nat.blt c.n3 c3)))
      (or2 (exL (fun o => outSum o.s d [Nat.sub c.n0 c0, Nat.sub c.n1 c1, Nat.sub c.n2 c2, Nat.sub c.n3 c3, 0]) e.R) (exL (eqL e.w) c.W))) cls)
/-- the words as a list for `setA` -/
def toEn (E : List (List E3)) : List (List En) := List.map (List.map fun e => ⟨4 :: e.w, []⟩) E
/-- all words with `D` letters whose first and last letters are in the list `p` are in the set `m` -/
def cov3 (D : Nat) (p : List (Nat × Nat)) (m : Nat) : Bool :=
  force (Nat.pow 4 (Nat.sub D 1)) fun q => all (Nat.pow 4 D) fun x => or2 (Nat.testBit m x) (force (Nat.mod x 4) fun a => force (Nat.div x q) fun b =>
    allL (fun p => or2 (Bool.not (Nat.beq p.1 a)) (Bool.not (Nat.beq p.2 b))) p)

end Tammes.StarK
