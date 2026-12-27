import Tammes.MainCases
import Tammes.GeoMain
import N31.Ref
import N31.Base

/-! # 31 points: the main theorem from the open statements

`Rest31`: what has to be proved. The existence of the reference is in N31/Ref.lean. -/

namespace N31
open Tammes Hull27
open scoped RealInnerProductSpace

/-- The open statements. `left`: the triangulations that the search leaves besides `faces`; `del`: size of the neighbourhood, in inner products of `edges`. -/
structure Rest31 (left : List (List (Triple 31))) (del : ℝ) : Prop where
  /-- no 32 points -/
  none : SNone 32 c0
  /-- C: the search -/
  search : SSearch c0 (faces :: left)
  /-- F: certificates of the triangulations that are left -/
  out : ∀ l ∈ left, SOut c0 l
  /-- F: from the triangulation of the reference to its neighbourhood -/
  near : ∀ c : ℝ, c ≤ 791118613298775 / 10 ^ 15 → SNear c0 c edges faces prod del
  /-- D: local uniqueness -/
  unique : ∀ (c : ℝ) (X : Fin 31 → V), IsX c X → SUnique c X edges faces prod del

/-- **The main theorem from the open statements.** -/
theorem Rest31.tammes31 {left : List (List (Triple 31))} {del : ℝ} (H : Rest31 left del) : Tammes31 := by
  refine tammes31_of_unique fun c X h Y hY => ?_
  have hi : c ≤ 791118613298775 / 10 ^ 15 := by exact_mod_cast h.hi
  refine end_of_cases (G := fun Y => Congruent Y X) H.none (exists_hull.hull c0_nonneg c0_lt_one) H.search (fun M hM => ?_) (c_le_c0 hi) hY
  rcases List.mem_cons.mp hM with rfl | hM
  · exact (H.near c hi).nears.toEnd (fun p hp Y s n => by
        obtain rfl := List.mem_singleton.mp hp
        exact H.unique c X h Y s n) fun _ _ h => h.of_comp
  · exact (H.out M hM).toEnd (c_le_c0 hi)

end N31
#print axioms N31.Rest31.tammes31
