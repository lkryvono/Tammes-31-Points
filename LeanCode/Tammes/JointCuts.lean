import Tammes.BigCuts
import Tammes.JointOk
import Tammes.JointCutK

/-! # The cuts of the search with JOINT are sound (worker E)

`cutJ` is the test of a cut with three kinds (Tammes/JointCutK.lean). `nocutJ`, `nocutsJ`: as `nocut`, `nocuts` of Tammes/BigCuts.lean, for `cutJ`; the full table of the stars is used in two forms,
`RowsOk` for PACK and `RowsJ` (statement (1), Tammes/JointRow.lean) for JOINT, with the same parameters `Q` and the same table `U`. `JOf`: the constants of JOINT belong to the table. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo RowsOk Cost VOk ds bud_ok Hyp)
open StarK (Vl Pm bud)
open Tammes.Big.W (NoCut)
open Jn (Jc joint)
open Tammes.Star (RowsJ)

/-- the constants of JOINT and the parameters of the table: `S, q, b` are `o` times those of JOINT, and there is no refund `e` -/
structure JOf (Q : Pm) (J : Jc) : Prop where
  S : Q.S = J.o * J.S
  q : Q.q = J.o * J.q
  b : Q.b = J.o * J.b
  e : Q.e = 0

theorem cutJj_ok {U : Vl} {Jj : Jc} {N : ℕ} {G G' : Gr} {k : ℕ} {d : List ℕ} {S : ℕ} (h : cutJj U Jj N G G' k d S = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H m YS r RR, joint U Jj Gg N S nf FL R EN WL UL ET s LN CC H m YS r RR = true := by
  unfold cutJj at h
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

theorem cutJ_ok {U : Vl} {Jj : Jc} {N : ℕ} {G G' : Gr} {d : List ℕ} {S : ℕ} (h : cutJ U Jj N G G' d S = true) :
    cutK U N Jj.B G G' d S = true ∨ ∃ k e, cutJj U Jj N G G' k e S = true := by
  unfold cutJ at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq] at h
  split_ifs at h
  · exact .inl h
  · exact .inr ⟨_, _, h⟩

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ}

/-- **The test of a cut never applies to a part of the triangulation of a hull.** -/
theorem nocutJ (h0 : 0 ≤ c0) (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (F1 : RowsJ c0 nv Q U) (C : JOf Q Jj) (hB : ∀ n0 n1, bud Q nv n0 n1 Jj.B = true)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutJ U Jj nv G G') T := by
  classical
  intro d w V φ Hs hK E Re
  rcases cutJ_ok hK with h | ⟨k, e, h⟩
  · exact nocut h0 h1 F0 hB O O' ht clq reg deg M s d w V φ Hs h E Re
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy reg
    let n := fun k => (univ.filter fun v => (T.nbr v).card = k).card
    have cn : Wide.Counts T [n 4, n 5, n 6, n 7] := fun k k4 k7 => by interval_cases k <;> rfl
    have b := bud_ok hy deg reg cn (hB _ _)
    obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t, RR, hj⟩ := cutJj_ok h
    rcases eg with rfl | rfl
    · exact Jn.joint_ok O E Re ht reg deg hy h0 C.e hp clq v C.S C.q C.b b hj
    · exact Jn.joint_ok O' E Re ht reg deg hy h0 C.e hp clq v C.S C.q C.b b hj

/-- **… and not to a part of its mirror image.** -/
theorem nocutsJ (h0 : 0 ≤ c0) (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (F1 : RowsJ c0 nv Q U) (C : JOf Q Jj) (hB : ∀ n0 n1, bud Q nv n0 n1 Jj.B = true)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (I : Geo c0 T) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    NoCut (cutJ U Jj nv G G') T ∧ NoCut (cutJ U Jj nv G G') (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocutJ h0 h1 F0 F1 C hB O O' H.sphere I.clique reg H.degsum H.toMetric s, ?_⟩
  refine nocutJ h0 h1 F0 F1 C hB O O' (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
