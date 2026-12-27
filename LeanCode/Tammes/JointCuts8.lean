import Tammes.BigEightC
import Tammes.JointCuts
import Tammes.JointRow8
import Tammes.JointOk8

/-! # Cuts with JOINT in the search from a vertex of degree 8 (worker C)

`cutJ8` (Tammes/BigJoint8K.lean) never applies to a part of the triangulation of a hull with one vertex of degree 8, or of its mirror image: `nocuts8J`, as `nocuts8` of Tammes/BigEightC.lean
and `nocutsJ` of Tammes/JointCuts.lean (worker E). -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo Hyp bud_ok8 RowsJ8)
open StarK (Vl Pm bud)
open Tammes.Big.W (NoCut)
open Jn (Jc joint8)
open scoped Classical

theorem cutJj8_ok {U : Vl} {Jj : Jc} {N : ℕ} {G G' : Gr} {k : ℕ} {d : List ℕ} {S : ℕ} (h : cutJj8 U Jj N G G' k d S = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H m YS r RR, joint8 U Jj Gg N S nf FL R EN WL UL ET s LN CC H m YS r RR = true := by
  unfold cutJj8 at h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨R, d, h⟩ := pop_ok h
  obtain ⟨EN, d, h⟩ := pop_ok h
  obtain ⟨WL, d, h⟩ := pop_ok h
  obtain ⟨UL, d, h⟩ := pop_ok h
  obtain ⟨ET, d, h⟩ := pop_ok h
  obtain ⟨s, d, h⟩ := pop_ok h
  obtain ⟨LN, d, h⟩ := pop_ok h
  obtain ⟨CC, d, h⟩ := pop_ok h
  obtain ⟨H, d, h⟩ := pop_ok h
  obtain ⟨m, d, h⟩ := pop_ok h
  obtain ⟨YS, d, h⟩ := pop_ok h
  obtain ⟨r, d, h⟩ := pop_ok h
  obtain ⟨RR, d, h⟩ := pop_ok h
  cases k with
  | zero => exact ⟨G, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  | succ k => exact ⟨G', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩

theorem cutJ8_ok {U : Vl} {Jj : Jc} {N : ℕ} {G G' : Gr} {d : List ℕ} {S : ℕ} (h : cutJ8 U Jj N G G' d S = true) :
    cutK8 N G G' d S = true ∨ ∃ k e, cutJj8 U Jj N G G' k e S = true := by
  unfold cutJ8 at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq] at h
  split_ifs at h
  · exact .inl h
  · exact .inr ⟨_, _, h⟩

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ} {h : Fin nv}

theorem nocut8J (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ8 c0 nv Q U) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (h8 : (T.nbr h).card = 8)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutJ8 U Jj nv G G') T := by
  intro d w V φ Hs hK E Re
  rcases cutJ8_ok hK with k | ⟨k, e, k'⟩
  · exact nocut8 h0 h1 O O' ht h8 reg deg M s d w V φ Hs k E Re
  · have r8 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v => by
      by_cases c : v = h
      · rw [c, h8]; norm_num
      · have := reg v c; omega
    have rg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v u hu hv => by
      have e : u = h := by by_contra c; have := reg u c; omega
      exact reg v (e ▸ hv)
    have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy r8
    have b := bud_ok8 hy C.e deg n2 hB
    obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t, RR, hj⟩ := cutJj8_ok k'
    rcases eg with rfl | rfl
    · exact Jn.joint_ok8 O E Re ht (fun v => (r8 v).2) rg deg hy h0 C.e hp clq v C.S C.q C.b b hj
    · exact Jn.joint_ok8 O' E Re ht (fun v => (r8 v).2) rg deg hy h0 C.e hp clq v C.S C.q C.b b hj

/-- **The tests ANGLE and JOINT never apply to a part of the triangulation of a hull with one vertex of degree 8, and not to a part of its mirror image.** -/
theorem nocuts8J (h0 : 0 ≤ c0) (h1 : c0 < 1) (F1 : RowsJ8 c0 nv Q U) (C : JOf Q Jj) (hB : bud Q nv 0 0 Jj.B = true) (n2 : 2 ≤ nv)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (I : Geo c0 T) (h8 : (T.nbr h).card = 8) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    NoCut (cutJ8 U Jj nv G G') T ∧ NoCut (cutJ8 U Jj nv G G') (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocut8J h0 h1 F1 C hB n2 O O' H.sphere I.clique h8 reg H.degsum H.toMetric s, ?_⟩
  refine nocut8J (h := h) h0 h1 F1 C hB n2 O O' (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) h8 (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
