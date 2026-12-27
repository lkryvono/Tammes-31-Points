import Tammes.RefCase
import N31.RefData
import N31.Statement

/-! # 31 points: the reference configuration exists

Everything in `Tammes31` except the uniqueness. -/

namespace N31
open Tammes Tammes.RefK
open scoped RealInnerProductSpace

/-- `c`, `X` is the reference: near the table, inner product `c` exactly on the 60 contacts `refData.K`, less on all other pairs. -/
abbrev IsX (c : ℝ) (X : Fin 31 → V) : Prop := IsRef table refData.K [] 791118613298575 791118613298775 c X

theorem table_eq : ∀ (i : Fin 31) (m : Fin 3), table i m = at2 refData.T i m := by decide +kernel

theorem exists_X : ∃ (c : ℝ) (X : Fin 31 → V), IsX c X := refData.exists_ref refData_ok (N := 31) rfl table_eq

variable {c : ℝ} {X : Fin 31 → V}

theorem IsX.sepc (H : IsX c X) : Sep c X := IsRef.sepc H id (by decide)
theorem IsX.contacts (H : IsX c X) : {p : Fin 31 × Fin 31 | p.1 < p.2 ∧ ⟪X p.1, X p.2⟫ = c}.ncard = 60 :=
  IsRef.card H id (by decide) (by decide +kernel)

/-- the theorem follows from the uniqueness -/
theorem tammes31_of_unique (u : ∀ (c : ℝ) (X : Fin 31 → V), IsX c X → ∀ Y : Fin 31 → V, Sep c Y → Congruent Y X) : Tammes31 := by
  obtain ⟨c, X, H⟩ := exists_X
  exact ⟨c, X, by exact_mod_cast H.lo, by exact_mod_cast H.hi, H.sepc, H.tab, H.contacts, u c X H⟩

end N31
#print axioms N31.tammes31_of_unique
