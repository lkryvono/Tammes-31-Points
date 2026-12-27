import Tammes.ColBulk
import Tammes.BigEightC

/-! # One vertex of degree 8, with the new test for the finished states

`found8N` is `found8C` (Tammes/BigEightC.lean) with the test `JC`; the proof is the same. -/

noncomputable section
namespace Tammes.Big.W
open Finset Hull27 Hull27.Atlas
open Tammes.Wide Tammes.CertK Tammes.ColB
open scoped Classical
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {h : Fin nv} {HB : ℕ → ℕ} {nH Q VN n0 n1 n2 n3 : ℕ} {V : ℕ → ℤ}

/-- **Triangulations with one vertex of degree 8**: the map or its mirror image is in the list; the search may use a test `K` for cuts; the finished states with the test of Tammes/ColBulkK.lean. -/
theorem found8N {newF : ℕ → ℕ → ℕ → Bool} {nf R0 V0 a b c d : ℕ} (n0' : 0 < nf) (wt : Tammes.ColB.Wts VN V0 a b c d) (tb : Tammes.ColB.Tab Q R0)
    (hF : ∀ C F w, newF C F w = true → colB (ct nv nf) nv nf R0 V0 a b c d C F w = true) {K : List ℕ → ℕ → Bool} {R : List (List ℕ)} (good : GoodB nv HB nH) (n31 : nv ≤ 31) (n4 : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts8 nv (JC newF (JB nv Q VN HB nH)) K [n0, n1, n2, n3 + 1] R)
    (nc : NoCut K T ∧ NoCut K (Wide.flip T)) (sph : T.Sphere) (conn : Linked (relation T) (support (relation T))) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (n : Counts T [n0, n1, n2, n3])
    (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ imgs r) : ∃ l ∈ Gen.mapsB nv HB 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  have r := sph.toRegular
  have X : Ctx T z0 (free0 nv) := ⟨sph, r.pure, cl, conn, fun v => by
    by_cases hv : v = h
    · subst hv; show 4 ≤ min _ 7 ∧ min _ 7 ≤ 7; omega
    · have := reg v hv; show 4 ≤ min _ 7 ∧ min _ 7 ≤ 7; omega, by simp [z0], rfl, n31⟩
  have lone : Lone T h := fun z hz => by
    by_cases hv : z = h
    · exact ⟨hv, hv ▸ h8⟩
    · have := reg z hv; omega
  by_contra k
  have no : ∀ k < nH, ∀ σ, ¬Shows T σ (mapOf nv (Gen.hullB nv HB k)) ∧ ¬Shows T.flip σ (mapOf nv (Gen.hullB nv HB k)) := fun j hj σ =>
    have m : mapOf nv (Gen.hullB nv HB j) ∈ Gen.mapsB nv HB 0 nH := Gen.mem_mapsB.mpr ⟨j, hj, by rw [Nat.zero_add]; rfl⟩
    ⟨fun h => k ⟨_, m, σ, Or.inl h⟩, fun h => k ⟨_, m, σ, Or.inr h⟩⟩
  have N := never_JC2 n31 n4 n0' r dt sy hV pr good wt tb hF no
  exact root8 X lone h8 (capped h8 reg n) cl8 N.1 N.2 nc.1 nc.2 g
end Tammes.Big.W
