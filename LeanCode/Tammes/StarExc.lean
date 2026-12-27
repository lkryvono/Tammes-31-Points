import Tammes.OctEnd

/-! # The numbers of the vertices of each degree beside a vertex of degree 8 or 9 (worker D)

The word gates (Tammes/StarHubs.lean, StarTwo.lean) count the vertices of degree 4 to 7, the search from a vertex of degree 8 or 9 (Tammes/OctEnd.lean) counts the vertices beside it of
degree 4 to 8. -/

namespace Tammes
open Finset Hull27
variable {nv : ℕ} {T : Atlas nv}

theorem counts_nine {h : Fin nv} (h9 : 8 ≤ (T.nbr h).card) (reg : ∀ v, v ≠ h → (T.nbr v).card ≤ 7) {a b c d : ℕ} (n : Wide.Counts T [a, b, c, d]) :
    Bigg.Oct.Counts T h [a, b, c, d, 0] := fun k k4 k8 => by
  rcases Nat.lt_or_ge 7 k with k7 | k7
  · obtain rfl : k = 8 := by omega
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v _ e => ?_)
    have := reg v e.1
    omega
  · have e : (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = k) = univ.filter fun v => (T.nbr v).card = k :=
      filter_congr fun v _ => ⟨fun q => q.2, fun q => ⟨fun r => by rw [r] at q; omega, q⟩⟩
    rw [e, n k k4 k7]
    interval_cases k <;> rfl

theorem counts_two {h z : Fin nv} (h8 : 8 ≤ (T.nbr h).card) (z8 : (T.nbr z).card = 8) (zh : z ≠ h) (reg : ∀ v, v ≠ h → v ≠ z → (T.nbr v).card ≤ 7) {a b c d : ℕ}
    (n : Wide.Counts T [a, b, c, d]) : Bigg.Oct.Counts T h [a, b, c, d, 1] := fun k k4 k8 => by
  rcases Nat.lt_or_ge 7 k with k7 | k7
  · obtain rfl : k = 8 := by omega
    refine card_eq_one.mpr ⟨z, eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_univ _, zh, z8⟩, fun v e => ?_⟩⟩
    have e := (mem_filter.mp e).2
    by_contra q
    have := reg v e.1 q
    omega
  · have e : (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = k) = univ.filter fun v => (T.nbr v).card = k :=
      filter_congr fun v _ => ⟨fun q => q.2, fun q => ⟨fun r => by rw [r] at q; omega, q⟩⟩
    rw [e, n k k4 k7]
    interval_cases k <;> rfl

end Tammes
#print axioms Tammes.counts_two
