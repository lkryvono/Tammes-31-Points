import Tammes.CubStat

/-! # One evaluation for each step of a tree -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub

/-- the box `Lo, Hi` contains no configuration with the triangulation `M` -/
def Void (M : Map) (Lo Hi : ℕ) : Prop := Emp M.h M.nv M.fs Lo Hi

/-- a pass: tests of the tables, rows, new box -/
def kPass (t an pf Lo Hi : ℕ) (M : Map) (rs : List ℕ) (Lo' Hi' : ℕ) : Bool :=
  nd (ckC t an pf Lo Hi M.ls) (nd (pas t an pf Lo Hi M.h M.ks M.ch M.ls M.ms rs) (nd (Nat.beq (nLo M.h Lo (acc rs 0)) Lo') (Nat.beq (nHi M.h Hi (acc rs 0)) Hi')))
/-- an exclusion -/
def kExcl (t an pf Lo Hi : ℕ) (M : Map) (W : ℕ) : Bool := nd (ckC t an pf Lo Hi M.ls) (exc t an pf Lo Hi M.h M.ks M.ch M.ls M.ms W)
/-- a cut at the edge `e`, place `c`: the two new boxes -/
def kCut (Lo Hi : ℕ) (M : Map) (e c Lo' Hi' : ℕ) : Bool := nd (Nat.blt e M.h) (nd (Nat.blt c 281474976710656) (nd (Nat.beq (cutL Lo e c) Lo') (Nat.beq (cutH Hi e c) Hi')))
/-- two ends have changed places -/
def kCross (Lo Hi : ℕ) (M : Map) (e : ℕ) : Bool := nd (Nat.blt e M.h) (Nat.blt (fe Hi e) (fe Lo e))

variable {M : Map}
theorem stp_pass (m : M.Ok) (B : Tables) {an : ℕ} (a : Anc M an) (t pf Lo Hi : ℕ) (rs : List ℕ) (Lo' Hi' : ℕ) (k : kPass t an pf Lo Hi M rs Lo' Hi' = true) (n : Void M Lo' Hi') : Void M Lo Hi := by
  obtain ⟨c, k⟩ := nd_iff.mp k
  obtain ⟨p, k⟩ := nd_iff.mp k
  obtain ⟨l, h⟩ := nd_iff.mp k
  exact emp_pass m B a c rs p (Nat.eq_of_beq_eq_true l) (Nat.eq_of_beq_eq_true h) n
theorem stp_excl (m : M.Ok) (B : Tables) {an : ℕ} (a : Anc M an) (t pf Lo Hi W : ℕ) (k : kExcl t an pf Lo Hi M W = true) : Void M Lo Hi := by
  obtain ⟨c, k⟩ := nd_iff.mp k
  exact emp_excl m B a c W k
theorem stp_cut (Lo Hi e c Lo' Hi' : ℕ) (k : kCut Lo Hi M e c Lo' Hi' = true) (a : Void M Lo Hi') (b : Void M Lo' Hi) : Void M Lo Hi := by
  obtain ⟨he, k⟩ := nd_iff.mp k
  obtain ⟨hc, k⟩ := nd_iff.mp k
  obtain ⟨l, h⟩ := nd_iff.mp k
  exact emp_split e c he hc (Nat.eq_of_beq_eq_true l) (Nat.eq_of_beq_eq_true h) a b
theorem stp_cross (Lo Hi e : ℕ) (k : kCross Lo Hi M e = true) : Void M Lo Hi := by
  obtain ⟨he, k⟩ := nd_iff.mp k
  exact emp_cross e he k
end Tammes.Cub
