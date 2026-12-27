import Tammes.SlimAng
import Tammes.SlimCuts

/-! # The cuts of the search with the faster ANGLE and JOINT are sound (worker A)

`nocutSk`, `nocutsSk`: the statements of `nocutJ`, `nocutsJ` (Tammes/JointCuts.lean, worker E) for `cutSk`: PACK, two checks that are `Sl.angleS` and two that are `Sl.jointS` for the two grids. -/

noncomputable section
namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open Tammes.Star (Geo RowsOk Cost VOk ds bud_ok Hyp)
open StarK (Vl Pm bud)
open Tammes.Big.W (NoCut)
open Jn (Jc)
open Tammes.Star (RowsJ)

/-- the check `A` is `angleS` for the grid `G` with the rows `l`, with tables of `g` levels -/
structure ATab (A : AChk) (G : Gr) (m : ℕ) (l : List ℕ) : Prop where
  ex : ∃ (g : ℕ) (B : List (List ℕ)) (T0 : List Sl.T8), 3 ≤ g ∧ B.flatten = l ∧ (∀ L ∈ B, L.length ≤ g) ∧ T0.length = B.length ∧ A = Sl.angleS g (Sl.core (Sl.tabs m B) T0) Sl.Q G

theorem cutSa_ok {A A' : AChk} {U : Vl} {N B : ℕ} {d : List ℕ} {S : ℕ} (h : cutSa A A' U N B d S = true) :
    (∃ nf FL r RW m z, pack U B S nf FL r RW m z = true) ∨ ∃ Ag, (Ag = A ∨ Ag = A') ∧ ∃ nf FL R EN WL UL ET s LN CC H, Ag N S nf FL R EN WL UL ET s LN CC H = true := by
  unfold cutSa at h
  obtain ⟨k, d, h⟩ := pop_ok h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨r, d, h⟩ := pop_ok h
  obtain ⟨e, d, h⟩ := pop_ok h
  obtain ⟨a, d, h⟩ := pop_ok h
  obtain ⟨b, d, h⟩ := pop_ok h
  cases k with
  | zero => exact .inl ⟨_, _, _, _, _, _, h⟩
  | succ k =>
    obtain ⟨ET, d, h⟩ := pop_ok h
    obtain ⟨s, d, h⟩ := pop_ok h
    obtain ⟨LN, d, h⟩ := pop_ok h
    obtain ⟨CC, d, h⟩ := pop_ok h
    obtain ⟨H, d, h⟩ := pop_ok h
    cases k with
    | zero => exact .inr ⟨A, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩
    | succ k => exact .inr ⟨A', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩

theorem cutSk_ok {A A' : AChk} {P P' : JChk} {U : Vl} {N B : ℕ} {d : List ℕ} {S : ℕ} (h : cutSk A A' P P' U N B d S = true) :
    cutSa A A' U N B d S = true ∨ ∃ k e, cutSlj P P' N k e S = true := by
  unfold cutSk at h
  obtain ⟨k, e, h⟩ := pop_ok h
  rw [force_eq, ite_eq] at h
  split_ifs at h
  · exact .inl h
  · exact .inr ⟨_, _, h⟩

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {A A' : AChk} {P P' : JChk} {U : Vl} {Q : Pm} {Jj : Jc} {G G' : Gr} {m m' : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ}

/-- **The test of a cut never applies to a part of the triangulation of a hull.** -/
theorem nocutSk (h0 : 0 ≤ c0) (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (F1 : RowsJ c0 nv Q U) (C : JOf Q Jj) (JS : Jj.S ≤ 1048576) (Jq : Jj.q ≤ 1048576) (Jb : Jj.b ≤ 2 ^ 60) (hB : ∀ n0 n1, bud Q nv n0 n1 Jj.B = true)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (hA : ATab A G m l) (hA' : ATab A' G' m' l') (hP : JTab P U Jj G m l) (hP' : JTab P' U Jj G' m' l') (ht : T.Sphere) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y) : NoCut (cutSk A A' P P' U nv Jj.B) T := by
  classical
  intro d w V φ Hs hK E Re
  rcases cutSk_ok hK with h | ⟨k, e, h⟩
  · rcases cutSa_ok h with ⟨nf, FL, r, RW, m, z, h⟩ | ⟨Ag, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, hj⟩
    · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
        ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
      obtain ⟨c, v⟩ := F0 T Y R g hy reg
      let n := fun k => (univ.filter fun v => (T.nbr v).card = k).card
      have cn : Wide.Counts T [n 4, n 5, n 6, n 7] := fun k k4 k7 => by interval_cases k <;> rfl
      exact pack_ok E Re ht.toRegular reg c clq v (bud_ok hy deg reg cn (hB _ _)) h
    · rcases eg with rfl | rfl
      · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hA.ex
        exact Jn.angleS_ok g3 b1 b2 b3 O E Re ht reg deg M s h0 h1 hj
      · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hA'.ex
        exact Jn.angleS_ok g3 b1 b2 b3 O' E Re ht reg deg M s h0 h1 hj
  · have hy : Hyp T c0 Y R g Q.q Q.e (Star.mark T) :=
      ⟨ht.toRegular, M, s, h1, Int.natCast_nonneg _, Int.natCast_nonneg _, fun v => by unfold Star.mark; split_ifs <;> norm_num, fun v => by unfold Star.mark; split_ifs <;> norm_num⟩
    obtain ⟨hp, v⟩ := F1 T Y R g hy reg
    let n := fun k => (univ.filter fun v => (T.nbr v).card = k).card
    have cn : Wide.Counts T [n 4, n 5, n 6, n 7] := fun k k4 k7 => by interval_cases k <;> rfl
    have b := bud_ok hy deg reg cn (hB _ _)
    obtain ⟨Pp, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, m, YS, t, RR, hj⟩ := cutSlj_ok h
    rcases eg with rfl | rfl
    · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hP.ex
      exact Jn.jointS_ok g3 b1 b2 b3 JS Jq Jb O E Re ht reg deg hy h0 C.e hp clq v C.S C.q C.b b hj
    · obtain ⟨gl, B, T0, g3, b1, b2, b3, rfl⟩ := hP'.ex
      exact Jn.jointS_ok g3 b1 b2 b3 JS Jq Jb O' E Re ht reg deg hy h0 C.e hp clq v C.S C.q C.b b hj

/-- **… and not to a part of its mirror image.** -/
theorem nocutsSk (h0 : 0 ≤ c0) (h1 : c0 < 1) (F0 : RowsOk c0 nv Q U) (F1 : RowsJ c0 nv Q U) (C : JOf Q Jj) (JS : Jj.S ≤ 1048576) (Jq : Jj.q ≤ 1048576) (Jb : Jj.b ≤ 2 ^ 60) (hB : ∀ n0 n1, bud Q nv n0 n1 Jj.B = true)
    (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (hA : ATab A G m l) (hA' : ATab A' G' m' l') (hP : JTab P U Jj G m l) (hP' : JTab P' U Jj G' m' l') (I : Geo c0 T) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    NoCut (cutSk A A' P P' U nv Jj.B) T ∧ NoCut (cutSk A A' P P' U nv Jj.B) (Wide.flip T) := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  refine ⟨nocutSk h0 h1 F0 F1 C JS Jq Jb hB O O' hA hA' hP hP' H.sphere I.clique reg H.degsum H.toMetric s, ?_⟩
  refine nocutSk h0 h1 F0 F1 C JS Jq Jb hB O O' hA hA' hP hP' (Wide.flip_sphere H.sphere r.pure) (fun x u y a b c => ?_) (fun v => reg v) H.degsum (e ▸ H.toMetric.flip r) s
  rcases I.clique x u y a b c with t | t
  · exact .inr (Wide.tri_flip r t).rot.rot
  · exact .inl (Wide.tri_flip r t).rot.rot
end Tammes.Big.C
