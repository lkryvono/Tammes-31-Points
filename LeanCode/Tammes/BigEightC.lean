import Tammes.BigEight
import Tammes.BigCuts
import Tammes.BigCutAng8

/-! # Cuts in the search from a vertex of degree 8 (worker E)

`cutK8`: ANGLE for states in which the vertex with the label 1 has eight known faces (Tammes/BigCut8K.lean). `nocuts8`: this test never applies to a part of the triangulation of a hull with one
vertex of degree 8, or of its mirror image. `found8C`: the search from a vertex of degree 8 with a test for cuts. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo)
open Tammes.Big.W (NoCut)
open scoped Classical
theorem cutK8_ok {N : ℕ} {G G' : Gr} {d : List ℕ} {S : ℕ} (h : cutK8 N G G' d S = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H, angle8 Gg N S nf FL R EN WL UL ET s LN CC H = true := by
  unfold cutK8 at h
  obtain ⟨k, d, h⟩ := pop_ok h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨r, d, h⟩ := pop_ok h
  obtain ⟨e, d, h⟩ := pop_ok h
  obtain ⟨a, d, h⟩ := pop_ok h
  obtain ⟨b, d, h⟩ := pop_ok h
  obtain ⟨ET, d, h⟩ := pop_ok h
  obtain ⟨s, d, h⟩ := pop_ok h
  obtain ⟨LN, d, h⟩ := pop_ok h
  obtain ⟨CC, d, h⟩ := pop_ok h
  obtain ⟨H, d, h⟩ := pop_ok h
  cases k with
  | zero => exact absurd h (by simp)
  | succ k =>
    cases k with
    | zero => exact ⟨G, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩
    | succ k => exact ⟨G', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv}
theorem nocut8 (h0 : 0 ≤ c0) (h1 : c0 < 1) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (ht : T.Sphere) (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutK8 nv G G') T := by
  intro d w V φ Hs hK E Re
  have r8 : ∀ v, (T.nbr v).card ≤ 8 := fun v => by
    by_cases c : v = h
    · rw [c, h8]
    · have := reg v c; omega
  have rg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v u hu hv => by
    have e : u = h := by by_contra c; have := reg u c; omega
    exact reg v (e ▸ hv)
  obtain ⟨Gg, e, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, k⟩ := cutK8_ok hK
  rcases e with rfl | rfl
  · exact angle_ok8 O E Re ht r8 rg deg M s h0 h1 k
  · exact angle_ok8 O' E Re ht r8 rg deg M s h0 h1 k

/-- **The test ANGLE never applies to a part of the triangulation of a hull with one vertex of degree 8, and not to a part of its mirror image.** -/
theorem nocuts8 (h0 : 0 ≤ c0) (h1 : c0 < 1) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (I : Geo c0 T) (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) : NoCut (cutK8 nv G G') T ∧ NoCut (cutK8 nv G G') (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  exact ⟨nocut8 h0 h1 O O' H.sphere h8 reg H.degsum H.toMetric s, nocut8 (h := h) h0 h1 O O' (Wide.flip_sphere H.sphere r.pure) h8 (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s⟩
end Tammes.Big.C

namespace Tammes.Big.W
open Finset Hull27 Hull27.Atlas
open Tammes.Wide Tammes.CertK
open scoped Classical
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {h : Fin nv} {HB : ℕ → ℕ} {nH Q VN n0 n1 n2 n3 : ℕ} {V : ℕ → ℤ}

/-- **Triangulations with one vertex of degree 8**: the map or its mirror image is in the list; the search may use a test `K` for cuts. -/
theorem found8C {K : List ℕ → ℕ → Bool} {R : List (List ℕ)} (good : GoodB nv HB nH) (n31 : nv ≤ 31) (n4 : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts8 nv (JB nv Q VN HB nH) K [n0, n1, n2, n3 + 1] R)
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
  have N := never_JB2 n31 n4 r dt sy hV pr good no
  exact root8 X lone h8 (capped h8 reg n) cl8 N.1 N.2 nc.1 nc.2 g
end Tammes.Big.W
