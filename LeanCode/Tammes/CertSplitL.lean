import Tammes.CertSplit

/-! # The case distinction for one edge, short form (worker F)

`splitB` (Tammes/CertSplit.lean) reads the whole list of triangles for every case distinction: all labels are less than `N`, and `u v` is a side. In a tree with
hundreds of thousands of case distinctions this costs more than everything else in them. Here both facts are proved once, the first for the triangulation and the
second for every edge that occurs, and `splitL` compares only the two new boxes with the old one. -/

namespace Tammes.CertK
open FaceK (force and2)

/-- the two parts of the box `X` at the edge `u v`, without the triangulation and without symmetries -/
noncomputable def splitL (N X u v s cut Xa Xo : Nat) : Bool :=
  and2 (and2 (Nat.blt cut 4096) (and2 (Nat.blt u N) (Nat.blt v N)))
    (force (fld X (ix u v)) fun f =>
     force (Bool.rec (motive := fun _ => Nat) (high f cut) (low f cut) (Nat.beq s 1)) fun r =>
     force (Bool.rec (motive := fun _ => Nat) (low f cut) (high f cut) (Nat.beq s 1)) fun e =>
     and2 (Nat.beq (put X (ix u v) r) Xa) (Nat.beq (put X (ix u v) e) Xo))

theorem splitB_of {N n F X u v s cut Xa Xo : ℕ} (lab : labOK N n F = true) (d : dartF u v n F = true) (h : splitL N X u v s cut Xa Xo = true) :
    splitB N n F [] X u v s cut Xa Xo = true := by
  unfold splitL at h
  obtain ⟨h0, h1⟩ := and2_iff.mp h
  obtain ⟨hc, h0⟩ := and2_iff.mp h0
  obtain ⟨hu, hv⟩ := and2_iff.mp h0
  unfold splitB
  exact and2_iff.mpr ⟨and2_iff.mpr ⟨lab, and2_iff.mpr ⟨hc, and2_iff.mpr ⟨hu, and2_iff.mpr ⟨hv, d⟩⟩⟩⟩, h1⟩
end Tammes.CertK
#print axioms Tammes.CertK.splitB_of
