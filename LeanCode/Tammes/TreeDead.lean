import Tammes.CertSplitL
import Tammes.MainTree

/-! # Trees of boxes in which every end is empty (worker F)

A tree with case distinctions only: every end is a box with one certificate. The statements that `dead_tree` (Tammes/TreeText.lean) puts together. -/

namespace Tammes.CertK
variable {N : ℕ} [NeZero N] {c0 : ℝ} {F : ℕ} {Aut : List (ℕ × ℕ × ℕ)}

/-- a case distinction for the edge `u v` alone -/
theorem dead_split (lab : labOK N (2 * N - 4) F = true) (auts : autsOK N (2 * N - 4) F Aut = true) (X u v s cut Xa Xo : ℕ) (d : dartF u v (2 * N - 4) F = true)
    (h : splitL N X u v s cut Xa Xo = true) (a : Dead c0 (triples N F) Xa) (o : Dead c0 (triples N F) Xo) : Dead c0 (triples N F) X :=
  Dead.of_split auts (Or.inr rfl) (splitB_of lab d h) a o

/-- a case distinction for an edge and its images under the symmetries that leave the box unchanged -/
theorem dead_orbit (auts : autsOK N (2 * N - 4) F Aut = true) (X u v s cut Xa Xo : ℕ)
    (h : splitB N (2 * N - 4) F (Aut.map Prod.fst) X u v s cut Xa Xo = true) (a : Dead c0 (triples N F) Xa) (o : Dead c0 (triples N F) Xo) : Dead c0 (triples N F) X :=
  Dead.of_split auts (Or.inl rfl) h a o

theorem dead_into (X : ℕ) (d : Dead c0 (triples N F) X) : Into c0 (triples N F) X [] := .empty d
end Tammes.CertK
#print axioms Tammes.CertK.dead_into
#print axioms Tammes.CertK.dead_orbit
