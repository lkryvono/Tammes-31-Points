import Tammes.SlimPcutK
import Tammes.SlimPack
import Tammes.SlimAcuts
import Tammes.ShortCuts

/-! # The test of a cut with PACK without a list of faces is sound (worker A) -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo RowsOk Cost VOk ds bud_ok Hyp)
open StarK (Vl Pm bud)
open Tammes.Big.W (NoCut Cuts)

theorem cutPl_ok {U : Vl} {B : ℕ} {K : List ℕ → ℕ → Bool} {d : List ℕ} {S : ℕ} (h : cutPl U B K d S = true) : (∃ r RW m z, Sl.packS Sl.Pc U B S r RW m z = true) ∨ K d S = true := by
  unfold cutPl at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq] at h
  split_ifs at h
  · obtain ⟨r, e, h⟩ := pop_ok h
    obtain ⟨RW, e, h⟩ := pop_ok h
    obtain ⟨m, e, h⟩ := pop_ok h
    obtain ⟨z, e, h⟩ := pop_ok h
    rw [force_eq, Sl.packSF_eq] at h
    exact .inl ⟨_, _, _, _, h⟩
  · exact .inr h

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {B : ℕ} {K : List ℕ → ℕ → Bool} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ}

theorem nocutPl (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (hB : ∀ n0 n1, bud Q nv n0 n1 B = true) (hK : NoCut K T) (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutPl U B K) T := by
  classical
  intro d w V φ Hs hd E Re
  rcases cutPl_ok hd with ⟨r, RW, m, z, h⟩ | h
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨c, v⟩ := F0 T Y R g hy reg
    let n := fun k => (univ.filter fun v => (T.nbr v).card = k).card
    have cn : Wide.Counts T [n 4, n 5, n 6, n 7] := fun k k4 k7 => by interval_cases k <;> rfl
    exact Sl.Pk.packS_ok E Re ht.toRegular reg c clq v (bud_ok hy deg reg cn (hB _ _)) h
  · exact hK d w V φ Hs h E Re

/-- **If no cut of `K` applies, then no cut of `cutPl U B K` applies.** -/
theorem cutsPl (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (hB : ∀ n0 n1, bud Q nv n0 n1 B = true) (hK : Cuts K (Geo (nv := nv) c0)) : Cuts (cutPl U B K) (Geo (nv := nv) c0) := fun T I reg => by
  obtain ⟨k1, k2⟩ := hK T I reg
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocutPl h1 F0 hB k1 H.sphere I.clique reg H.degsum H.toMetric s, ?_⟩
  refine nocutPl h1 F0 hB k2 (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
