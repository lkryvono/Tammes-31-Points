import Tammes.SplitK
import Tammes.CertSplit

/-! # The test `splitBK` is the test `splitB` (worker B) -/

namespace Tammes.CertK
open Hull27 Gen
variable {N : ℕ} {c0 : ℝ}

theorem splitBK_eq : @splitBK = @splitB := rfl

section
variable [NeZero N] {F X u v s cut Xa Xo : ℕ} {Aut : List (ℕ × ℕ × ℕ)}
/-- `split_sound` for the test in the modules without Mathlib -/
theorem split_soundK (auts : autsOK N (2 * N - 4) F Aut = true) {A : List ℕ} (sub : A = Aut.map Prod.fst ∨ A = [])
    (h : splitBK N (2 * N - 4) F A X u v s cut Xa Xo = true) (Y : Fin N → V) (σ : Equiv.Perm (Fin N)) (hs : Rz c0 (triples N F) X Y σ) :
    (∃ σ', Rz c0 (triples N F) Xa Y σ') ∨ ∃ σ', Rz c0 (triples N F) Xo Y σ' :=
  split_sound auts sub (by rw [← splitBK_eq]; exact h) Y σ hs
end
end Tammes.CertK
