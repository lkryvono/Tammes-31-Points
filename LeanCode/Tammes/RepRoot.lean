import Tammes.RepTab
import Tammes.RepTabK

/-! # The rule of the representative: the search of a class

`roots_okR`: the statement `Search` of Tammes/BigRoot.lean, unchanged, from roots that are closed with the rule (`ShutsR`). New conditions, all decided by the kernel: `tabR`
(the table of the rule against the plain table `X`) and `minR` (every word of the list is the first of its images). -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed Tammes.Big.W
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {N : List ℕ} {X Y Z : Wide.Cls} {C : Big.Cls} {d D b B : ℕ} {Tb : Tr} {P : Fin nv → ℕ} {v0 : Fin nv × Fin nv}

/-- the test of the table from its five parts -/
theorem tabR_of (h : tabRb Tb X d b = true) (h4 : tabRs Tb X d b 4 = true) (h5 : tabRs Tb X d b 5 = true) (h6 : tabRs Tb X d b 6 = true) (h7 : tabRs Tb X d b 7 = true) :
    tabR Tb X d b = true := by
  unfold tabRb at h
  obtain ⟨a1, h⟩ := and_iff.mp h
  obtain ⟨a2, h⟩ := and_iff.mp h
  obtain ⟨a4, h⟩ := and_iff.mp h
  obtain ⟨a5, a6⟩ := and_iff.mp h
  refine and_iff.mpr ⟨a1, and_iff.mpr ⟨a2, and_iff.mpr ⟨a4, and_iff.mpr ⟨a5, and_iff.mpr ⟨a6, ?_⟩⟩⟩⟩⟩
  exact and_iff.mpr ⟨h4, and_iff.mpr ⟨h5, and_iff.mpr ⟨h6, h7⟩⟩⟩

theorem Val.ori (H : Val T Tb d b P) (g : ℕ) : Val (Ori g T) Tb d b P where
  one := H.one
  small := H.small
  eq := fun h v u e => by
    obtain ⟨k, hk⟩ := ori_ori h g T
    rw [hk, kd_ori]; exact H.eq k v u (Ori.edge.mp e)

theorem minR_ok {R : List (List ℕ)} (h : minR R = true) {r x : List ℕ} (hr : r ∈ R) (hx : x ∈ imgs r) : nm4 r ≤ nm4 x := by
  have := List.all_eq_true.mp h r hr
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp this x hx)

/-- The word of the least oriented star is a word of the list. -/
theorem first_word {R : List (List ℕ)} {r : List ℕ} (I0 : Ctx T z0 (free0 nv)) (cap : Wide.Cap T) (M : MinFan T d b B P v0) (mr : minR R = true) (hr : r ∈ R)
    (h : T.word v0.1 v0.2 ∈ imgs r) : T.word v0.1 v0.2 = r := by
  obtain ⟨len, sub⟩ := mem_imgs h
  have dl := word_deg I0 cap v0.1 v0.2
  obtain ⟨g, u, e, hw⟩ : ∃ g u, T.edge v0.1 u ∧ (Ori g T).word v0.1 u = r := by
    rcases Has.imgs I0 h ⟨v0.2, M.ed, rfl⟩ with ⟨u, e, h⟩ | ⟨u, e, h⟩
    · exact ⟨0, u, e, h⟩
    · exact ⟨1, u, e, h⟩
  have lr : ∀ p ∈ r, 4 ≤ p ∧ p ≤ 7 := by
    rw [← hw]; unfold Ori; split_ifs
    · exact word_deg I0 cap v0.1 u
    · exact word_deg I0.flip (T := Wide.flip T) cap v0.1 u
  have le := M.le g v0.1 u M.el e
  have wl : wn T v0.1 v0.2 ≤ wn (Ori g T) v0.1 u := by
    by_contra lt
    exact absurd (key_lt (Or.inr ⟨(kd_ori g T d v0.1).symm, Or.inl (not_le.mp lt)⟩)) (not_lt.mpr le)
  have e1 : wn T v0.1 v0.2 = 4 ^ r.length + nm4 (T.word v0.1 v0.2) := by rw [wn, letters_word cap, num4_eq, len]
  have e2 : wn (Ori g T) v0.1 u = 4 ^ r.length + nm4 r := by
    have capg : Wide.Cap (Ori g T) := fun v => by rw [Ori.nbr]; exact cap v
    rw [wn, letters_word capg, num4_eq, hw]
  have := minR_ok mr hr h
  exact (nm4_inj _ r 0 0 len dl lr (show nm4 _ = nm4 _ by omega)).2

/-- **The search of a class with the rule of the representative** -/
theorem roots_okR {J K : List ℕ → ℕ → Bool} {R : List (List ℕ)} (r4 : 4 ≤ C.rd) (r7 : C.rd ≤ 7) (tab : tabChk4 C = true) (der : der4 C (cn N C.rd) X Y Z = true)
    (m : C.m = 8 * nv) (hd : C.rd = d) (hD : D = 192 + 8 * d) (tr : tabR Tb X d (cn N d) = true) (mr : minR R = true) (cl : ShutsR nv C J K (rep Tb D d) N R)
    (cm : cover4 C N R = true) (n0 : 0 < cn N C.rd) : Big.W.Search nv J K X Y Z N := by
  subst hd
  intro T s sy sz I hY sumY hZ sumZ no no2 nc nc2
  have cap := I.cap
  have I0 : Ctx T z0 (free0 nv) := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, by simp [z0], rfl, I.n28⟩
  have I1 : Ctx T sy ⟨8 * nv, Y.B, Y.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumY, rfl, I.n28⟩
  have I2 : Ctx T sz ⟨8 * nv, Z.B, Z.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumZ, rfl, I.n28⟩
  have r := I.sphere.toRegular
  obtain ⟨P, H, BP, le⟩ := table_ok r I.pure cap (fun v => (I0.reg v).1) n0 tr I.both I.sum
  have sumP : ∑ v, P v ≤ X.B := (sum_le_sum fun v _ => le v).trans I.sum
  have IP : Ctx T P ⟨8 * nv, X.B, X.t⟩ := ⟨I.sphere, I.pure, I.clique, I.conn, I.ctx.reg, sumP, rfl, I.n28⟩
  obtain ⟨v, dv, sumW⟩ := WideW.pick (T := T) P (I.cnt C.rd r4 r7) n0
  obtain ⟨g, v0, M⟩ := exists_minFan r ⟨v, dv, sumW.trans sumP⟩
  -- everything for the chosen orientation
  have key : ∀ T' : Atlas nv, Ctx T' z0 (free0 nv) → Wide.Cap T' → Both T' P X.sl → Both T' sy Y.sl → Both T' sz Z.sl → (∀ k, 4 ≤ k → k ≤ 7 → Wide.num T' k = cn N k) →
      Never J T' → NoCut K T' → Val T' Tb C.rd (cn N C.rd) P → MinFan T' C.rd (cn N C.rd) X.B P v0 → False := by
    intro T' I0 cap BP hY hZ cnt no nc H M
    have S := slk_of I0 cap m r4 r7 M.el.1 tab der BP sumP hY sumY hZ sumZ M.el.2
    obtain ⟨x, hx, h⟩ := cover4_ok cm I0 cap S M.ed cnt
    exact cl x hx T' _ v0 I0 cap S cnt no nc (rep_ok I0.ht.toRegular I0.pure cap H hD r4 M) M.ed (first_word I0 cap M mr hx h)
  have H := H.ori g
  unfold Ori at M H
  split_ifs at M H
  · exact key T I0 cap BP hY hZ I.cnt no nc H M
  · exact key (Wide.flip T) I0.flip cap (Big.Both.flip IP BP) (Big.Both.flip I1 hY) (Big.Both.flip I2 hZ) I.flip.cnt no2 nc2 H M

end Tammes.Big.Rep
