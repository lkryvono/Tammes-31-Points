import Tammes.LaneR10

/-! # A block, a chain of blocks -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

theorem gt_fg (X c : ℕ) (hl : l < L) : Fg (ln l (gt (ones L) X c)) := by
  show Fg (ln l (spf (ones L) (nat_lit 31) (Nat.add X (Nat.mul (Nat.sub LOW c) (ones L)))))
  rw [ln_sp hl (by decide), spf_fl]
  rcases em ((ln l (Nat.add X (Nat.mul (Nat.sub LOW c) (ones L)))).testBit (nat_lit 31) = true) with h | h
  · exact Or.inr (fl_F.mpr h)
  · exact Or.inl (fl_zero.mpr h)
theorem gt_high (X c : ℕ) : ln L (gt (ones L) X c) = 0 := ln_high (mulF_low _ L) le_rfl

theorem ble_ok {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem blt_ok {a b : ℕ} (h : Nat.blt a b = true) : a < b := by rw [Nat.blt_eq] at h; exact h

/-- **All levels after the first one.** -/
theorem levs_Rn {tr ev us v w : ℕ} {k : Rs → ℕ → ℕ → Bool} {root : St} (ha : Fr K.all) : ∀ (l : List Lv) (r : Rs) (L0 n0 sl : ℕ) (P : ℕ → ℕ → ℕ), Rn K root L0 v w sl P r →
    (∀ l, l < L0 → ∀ i, (ln l r.s.u).testBit i = true → i < n0) → 0 < L0 → levs K tr ev us v k l r L0 n0 sl = true →
    ∃ (r' : Rs) (L i : ℕ) (P' : ℕ → ℕ → ℕ), Rn K root L v w i P' r' ∧ 0 < L ∧ k r' (ones L) L = true
  | [], r, L0, n0, sl, P, h, hu, hL, hk => ⟨_, L0, sl, P, h.ends hu, hL, hk⟩
  | a :: l, r, L0, n0, sl, P, h, hu, hL, hk => by
    let O := ones a.L
    let I := ids O a.m
    let sm := gt O (Nat.land (spread 12 32 a.m a.hd) (Nat.mul 63 O)) (Nat.pred a.s0)
    let np := no O sm
    let G := net O (Nat.sub (Nat.add I O) (pre O a.m (Nat.land np O))) a.m
    let J := G (pre (ones L0) a.m (ones L0))
    let r0 : Rs := ⟨mapS n0 G r.s, Nat.land (G r.v) (no O (Nat.shiftRight sm 32)), Nat.land (G r.w) np, 0, 0, G r.k, r.a, r.b, r.pf, r.pl⟩
    let r1 := run O I a.L a.m ⟨a.n, K.all, K.nd⟩ ⟨spread 12 32 a.m a.hd, tr, ev, us⟩ a.s0 (Nat.sub a.s1 a.s0) r0
    have e : levs K tr ev us v k (a :: l) r L0 n0 sl = and (and (and (Nat.blt a.m 32) (Nat.ble a.n 32)) (and (Nat.beq J (Nat.add (Nat.land (Nat.shiftLeft J 32) (Nat.mul F O)) (Nat.land np O))) (Nat.beq (top a.L J) L0)))
      (and (and (and (Nat.beq a.s0 sl) (Nat.ble a.s0 a.s1)) (and (and (Nat.blt 0 a.L) (Nat.ble L0 (Nat.shiftLeft 1 a.m))) (Nat.beq (Nat.land J F) 1))) (and (fine a.L v r1) (and (low O a.n r1.s) (levs K tr ev us v k l r1 a.L a.n a.s1)))) := rfl
    rw [e] at hk
    obtain ⟨t1, t2⟩ := and_tt hk
    obtain ⟨t3, t4⟩ := and_tt t1
    obtain ⟨hm, hn⟩ := and_tt t3
    obtain ⟨hJ, ht⟩ := and_tt t4
    obtain ⟨t5, t6⟩ := and_tt t2
    obtain ⟨t7, t8⟩ := and_tt t5
    obtain ⟨hs0, hs1⟩ := and_tt t7
    obtain ⟨t9, h1⟩ := and_tt t8
    obtain ⟨hLa, hL0⟩ := and_tt t9
    obtain ⟨hf, t10⟩ := and_tt t6
    obtain ⟨hlow, hrest⟩ := and_tt t10
    have hm := blt_ok hm
    have hLa := blt_ok hLa
    have hL0 : L0 ≤ 2 ^ a.m := by have := ble_ok hL0; rwa [show Nat.shiftLeft 1 a.m = 2 ^ a.m from Nat.one_shiftLeft _] at this
    have h2m : 2 ^ a.m ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hG : Cs G := cs_net _ _ _
    have hsm : ∀ l, l < a.L → Fg (ln l sm) := fun l hl => gt_fg _ _ hl
    have hnp : ∀ l, l < a.L → ln l np = no 1 (ln l sm) := fun l hl => ln_no hl sm
    have hbt : ∀ l, l < a.L → (CAP.Lanes.bt 32 np l 0 = true ↔ ln l sm = 0) := fun l hl => by
      rw [← tb_ln (by decide), hnp l hl]
      rcases hsm l hl with h3 | h3 <;> rw [h3] <;> decide
    have hs00 : ln 0 sm = 0 := by
      rcases hsm 0 hLa with h3 | h3
      · exact h3
      · exfalso
        have h4 : ln 0 J = 1 := Nat.eq_of_beq_eq_true h1
        have h5 := congrArg (ln 0) (Nat.eq_of_beq_eq_true hJ)
        have h6 : ln 0 (Nat.land (Nat.shiftLeft J 32) (Nat.mul F O)) = 0 := by
          have := ln_prev (j := 0) J
          rw [if_neg (by decide)] at this
          rw [ln_land]; exact (congrArg (fun z => Nat.land z _) this).trans (z_land _)
        have h7 : ln 0 (Nat.land np O) = 0 := by rw [ln_land, hnp 0 hLa, h3]; exact z_land _
        rw [ln_add (fun k hk => by obtain rfl : k = 0 := by omega
                                   rw [h6, h7]; decide), h6, h7, h4] at h5
        exact absurd h5 (by decide)
    obtain ⟨par, p0, pL, pG, pS⟩ := parents hG hLa (show L0 + 1 < 2 ^ 32 by omega) (show 2 ^ a.m < 2 ^ 32 by omega) hJ h1 ht
    have g := h.move hu hLa hG hsm (gt_high _ _) p0 pL (fun l hl => ⟨(pG l hl).1, fun X => by rw [ln_slot, (pG l hl).2, ← ln_slot]⟩)
      (fun l hl => by
        rw [pS l hl]
        by_cases h3 : ln (l + 1) sm = 0
        · rw [if_pos ((hbt _ hl).mpr h3), if_pos h3]
        · rw [if_neg (fun h4 => h3 ((hbt _ hl).mp h4)), if_neg h3]) hs00 r.a r.b
    have hsl : a.s0 = sl := Nat.eq_of_beq_eq_true hs0
    rw [← hsl] at g
    have hs1 := ble_ok hs1
    have hfin : Fin' a.L v a.n r1 := fin_ok hf hlow
    obtain ⟨P1, g1⟩ := run_Rn (K := ⟨a.n, K.all, K.nd⟩) hLa ⟨ble_ok hn, rfl, ha⟩ g I a.m ⟨spread 12 32 a.m a.hd, tr, ev, us⟩ (Nat.sub a.s1 a.s0) hfin
    have g2 : Rn K root a.L v w a.s1 P1 r1 := by
      have : a.s0 + Nat.sub a.s1 a.s0 = a.s1 := Nat.add_sub_cancel' hs1
      rw [this] at g1; exact g1
    exact levs_Rn ha l r1 a.L a.n a.s1 P1 g2 hfin.u hLa hrest

/-- **The first level.** -/
theorem levs1_Rn {tr ev us v w : ℕ} {k : Rs → ℕ → ℕ → Bool} {root : St} (hr : Cl root) (ha : Fr K.all) {a : Lv} {l : List Lv} (h : levs1 K tr ev us v w root k a l = true) :
    ∃ (r' : Rs) (L i : ℕ) (P' : ℕ → ℕ → ℕ), Rn K root L v w i P' r' ∧ 0 < L ∧ k r' (ones L) L = true := by
  let O := ones a.L
  let r0 : Rs := ⟨mapS 32 (Nat.mul O) root, Nat.mul v (Nat.shiftLeft F (Nat.mul 32 (Nat.pred a.L))), Nat.mul w F, 0, 0, 0, 0, 0, 0, 0⟩
  let r1 := run O (ids O a.m) a.L a.m ⟨a.n, K.all, K.nd⟩ ⟨spread 12 32 a.m a.hd, tr, ev, us⟩ 0 a.s1 r0
  have e : levs1 K tr ev us v w root k a l = and (and (Nat.blt 0 a.L) (Nat.ble a.n 32)) (and (fine a.L v r1) (and (low O a.n r1.s) (levs K tr ev us v k l r1 a.L a.n a.s1))) := rfl
  rw [e] at h
  obtain ⟨t1, t2⟩ := and_tt h
  obtain ⟨hL, hn⟩ := and_tt t1
  obtain ⟨hf, t3⟩ := and_tt t2
  obtain ⟨hlow, hrest⟩ := and_tt t3
  have hL := blt_ok hL
  have hO : ∀ l, l < a.L → ∀ X, X < 2 ^ 32 → ln l (Nat.mul O X) = X := fun l hl X hX => by
    rw [show Nat.mul O X = Nat.mul X O from Nat.mul_comm _ _, ln_con hl hX]; exact Nat.mul_one X
  have hOh : ∀ l, a.L ≤ l → ∀ X, X < 2 ^ 32 → ln l (Nat.mul O X) = 0 := fun l hl X hX => by
    rw [show Nat.mul O X = Nat.mul X O from Nat.mul_comm _ _]; exact ln_high (con_lt hX _) hl
  have fr : ∀ X, Fr X → Free (Nat.mul O X) := fun X hX => free_ln fun k => by
    rcases Nat.lt_or_ge k a.L with hk | hk
    · rw [hO k hk X hX.1]; exact hX.2
    · rw [hOh k hk X hX.1]; exact Nat.zero_testBit _
  have fr' : ∀ (f : ℕ → ℕ), (∀ i, Fr (f i)) → ∀ i, Free (Bool.rec (motive := fun _ => ℕ) 0 (Nat.mul O (f i)) (Nat.blt i 32) : ℕ) := fun f hf i => by
    cases Nat.blt i 32
    · exact free_zero
    · exact fr _ (hf i)
  have hcx : Cx root := ⟨hr.g0, hr.row⟩
  have hu32 : ∀ i, root.u.testBit i = true → i < 32 := fun i hi => by
    by_contra hh
    rw [Nat.testBit_lt_two_pow (hr.u.1.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hh)))] at hi; exact absurd hi (by decide)
  have hn32 : ∀ d, root.n d < 2 ^ 32 := fun d => lt_of_le_of_lt (hr.n d) (by decide)
  have hs : ∀ l, l < a.L → (mapS 32 (Nat.mul O) root).ln l = root := fun l hl => by
    have h1 : (mapS 32 (Nat.mul O) root).ln l = mapS 32 (fun X => X) root := by
      have h2 : ∀ (f : ℕ → ℕ), (∀ i, f i < 2 ^ 32) → ∀ i, ln l (Bool.rec (motive := fun _ => ℕ) 0 (Nat.mul O (f i)) (Nat.blt i 32)) = Bool.rec (motive := fun _ => ℕ) 0 (f i) (Nat.blt i 32) := fun f hf i => by
        cases Nat.blt i 32
        · exact ln_zero
        · exact hO l hl _ (hf i)
      exact St.eq (h2 _ fun i => (hr.q i).1) (h2 _ fun i => (hr.t i).1) (fun b => h2 _ fun i => (hr.p b i).1) (fun i => hO l hl _ (hr.g i).1) (fun i => hO l hl _ (hr.l i).1) (fun i => hO l hl _ (hn32 i))
        (hO l hl _ hr.u.1) (fun i => hO l hl _ (hr.h i).1) (hO l hl _ hr.c.1)
    rw [h1]; exact mapS_same hcx hu32
  have hd0 : ∀ e, dcd 0 e = 0 := fun e => by
    unfold dcd; split_ifs
    · rw [Nat.zero_div, Nat.zero_mod]
    · rw [Nat.zero_div, Nat.zero_mod]; rfl
  have nd : ∀ (a b : ℕ → ℕ), ¬ Dif a b 0 := fun a b => by rintro ⟨i, h, _⟩; omega
  have hv : Nat.mul v (Nat.shiftLeft F (Nat.mul 32 (Nat.pred a.L))) = Nat.shiftLeft (v * F) (32 * (a.L - 1)) := by
    show v * (F <<< (32 * (a.L - 1))) = (v * F) <<< (32 * (a.L - 1))
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_assoc]
  have g0 : Rn K root a.L v w 0 (fun _ _ => 0) r0 := by
    refine ⟨⟨fun l hl => hs l hl, fun _ _ _ => rfl, fun _ _ e he => absurd he (by omega), fun l hl => ?_, fun h1 => ?_, fun h1 => ?_, fun l _ h1 => absurd h1 (nd _ _), fun _ _ e he => absurd he (by omega),
      fun _ _ e he => absurd he (by omega), fun _ e he => absurd he (by omega), fun _ _ e he => absurd he (by omega), fun _ e he => absurd he (by omega), fun l _ h1 => absurd ln_zero h1⟩,
      ⟨fr' _ hr.q, fr' _ hr.t, fun b => fr' _ (hr.p b), fun i => fr _ (hr.g i), fun i => fr _ (hr.l i), fun i => fr _ (hr.h i), fr _ hr.u, fr _ hr.c, fun d k => ?_⟩, fun d k => ?_, fun l hl => ?_, ⟨show 0 < 2 ^ (48 * 0) by decide, fun e => (hd0 e).symm⟩, ⟨show 0 < 2 ^ (48 * 0) by decide, fun e => (hd0 e).symm⟩⟩
    · rw [if_neg (nd _ _)]
      show ln l (Nat.mul v (Nat.shiftLeft F (Nat.mul 32 (Nat.pred a.L)))) = 0
      rw [hv, ln_slot, CAP.Lanes.slot_shl, if_neg (by omega)]
    · show ln (a.L - 1) (Nat.mul v (Nat.shiftLeft F (Nat.mul 32 (Nat.pred a.L)))) = F
      rw [hv, ln_slot, CAP.Lanes.slot_shl, if_pos le_rfl, Nat.sub_self, h1, Nat.one_mul]; decide
    · show ln 0 (Nat.mul w F) = F
      rw [h1]; decide
    · refine le_trans ?_ (show 32 ≤ 100 by decide)
      show ln k (Nat.mul O (root.n d)) ≤ 32
      rcases Nat.lt_or_ge k a.L with hk | hk
      · rw [hO k hk _ (hn32 d)]; exact hr.n d
      · rw [hOh k hk _ (hn32 d)]; decide
    · show ln k (Nat.mul O (root.n d)) ≤ 32
      rcases Nat.lt_or_ge k a.L with hk | hk
      · rw [hO k hk _ (hn32 d)]; exact hr.n d
      · rw [hOh k hk _ (hn32 d)]; decide
    · show Cx ((mapS 32 (Nat.mul O) root).ln l)
      rw [hs l hl]; exact hcx
  have hfin : Fin' a.L v a.n r1 := fin_ok hf hlow
  obtain ⟨P1, g1⟩ := run_Rn (K := ⟨a.n, K.all, K.nd⟩) hL ⟨ble_ok hn, rfl, ha⟩ g0 (ids O a.m) a.m ⟨spread 12 32 a.m a.hd, tr, ev, us⟩ a.s1 hfin
  rw [Nat.zero_add] at g1
  exact levs_Rn ha l r1 a.L a.n a.s1 P1 g1 hfin.u hL hrest

/-! ## One block -/

/-- What C proves about the ends (Tammes/LaneE1.lean). -/
def EndsOk (R : Rt) (G : St → Prop) : Prop := ∀ (B : Blk) (J : ℕ) (r : Rs) (L j : ℕ), atEnd R B J R.T r (ones L) L = true → Cm r.s → Cx (r.s.ln j) → j + (1 - B.v) < L → G (r.s.ln j) → ln j r.k = 0 → False

/-- the path with these words -/
def Zr (a : ℕ → ℕ) (D : ℕ) : Prop := ∀ e, D ≤ e → a e = 0
theorem no_act (K : Cas) (d : ℕ) : ¬ (rul K).act d 0 := by
  simp only [rul]
  split_ifs
  · rw [Nat.zero_testBit]; decide
  · exact not_not.mpr rfl

variable {Q : Rt} {W G : St → Prop}

/-- **One block.** -/
theorem block_ok (sem : Sem Q W G) (ends : EndsOk Q G) {B : Blk} (h : chk Q B = true) :
    ∃ D, Zr (dcd B.fst) D ∧ Zr (dcd B.lst) D ∧ Steps (rul Q.K) Q.root (Real W G) D (dcd B.fst) ∧ Steps (rul Q.K) Q.root (Real W G) D (dcd B.lst) ∧
      ((B.w = 1 ∨ Reach (rul Q.K) Q.root (Real W G) D (dcd B.fst)) → Reach (rul Q.K) Q.root (Real W G) D (dcd B.lst)) ∧
      (B.v = 1 → ¬ Reach (rul Q.K) Q.root (Real W G) D (dcd B.lst)) := by
  obtain ⟨r, L, i, P, g, hL, hk⟩ : ∃ (r' : Rs) (L i : ℕ) (P' : ℕ → ℕ → ℕ), Rn Q.K Q.root L B.v B.w i P' r' ∧ 0 < L ∧ atEnd Q B (len B.l) Q.T r' (ones L) L = true := by
    unfold chk frame at h
    generalize hJ : len B.l = J at h ⊢
    cases hl : B.l with
    | nil => rw [hl] at h; exact absurd h (by simp)
    | cons a l => rw [hl] at h; exact levs1_Rn sem.clean sem.all h
  have hpp : r.pf = B.fst ∧ r.pl = B.lst := by
    obtain ⟨_, h1⟩ := and_tt hk
    obtain ⟨h2, _⟩ := and_tt h1
    obtain ⟨h3, h4⟩ := and_tt h2
    exact ⟨Nat.eq_of_beq_eq_true h3, Nat.eq_of_beq_eq_true h4⟩
  have p0 : dcd B.fst = P 0 := funext fun e => by rw [g.pf.eq e, hpp.1]
  have p1 : dcd B.lst = P (L - 1) := funext fun e => by rw [g.pl.eq e, hpp.2]
  have hs : ∀ l, l < L → Steps (rul Q.K) Q.root (Real W G) (2 * i) (P l) := fun l hl => steps_of sem (g.inv.loc l hl)
  have own : ∀ l, l + (1 - B.v) < L → ¬ Follows (rul Q.K) Q.root (Real W G) (P l) (2 * i) := fun l hl hf => by
    by_cases h1 : ln l r.k = 0
    · have h2 := hf (2 * i) le_rfl
      simp only [Real, show 2 * i % 2 = 0 by omega, if_true] at h2
      rw [← g.inv.st l (by omega)] at h2
      exact ends B _ r L l hk g.cm (g.cx l (by omega)) hl h2 h1
    · exact g.inv.killed sem (by omega) h1 hf
  refine ⟨2 * i, by rw [p0]; exact g.inv.z 0, by rw [p1]; exact g.inv.z _, by rw [p0]; exact hs 0 hL, by rw [p1]; exact hs _ (by omega), fun h0 => ?_, fun hv hr => ?_⟩
  · rw [p1]; rw [p0] at h0
    exact g.inv.reach sem hL (fun l hl => own l (by omega)) h0
  · rw [p1] at hr
    exact own (L - 1) (by omega) (hr.last fun d hd => g.inv.hl hv d hd)

/-! ## The chain -/

theorem link_false (sem : Sem Q W G) (ends : EndsOk Q G) : ∀ (Bs : List Blk) (B : Blk), Link Q B Bs →
    (B.w = 1 ∨ ∃ D, Zr (dcd B.fst) D ∧ Reach (rul Q.K) Q.root (Real W G) D (dcd B.fst)) → False := by
  have key : ∀ (B : Blk), chk Q B = true → (B.w = 1 ∨ ∃ D, Zr (dcd B.fst) D ∧ Reach (rul Q.K) Q.root (Real W G) D (dcd B.fst)) →
      ∃ D, Zr (dcd B.lst) D ∧ Reach (rul Q.K) Q.root (Real W G) D (dcd B.lst) ∧ (B.v = 1 → False) := fun B h h0 => by
    obtain ⟨D, z0, z1, s0, _, h1, h2⟩ := block_ok sem ends h
    have h3 : Reach (rul Q.K) Q.root (Real W G) D (dcd B.lst) := by
      refine h1 (h0.imp id ?_)
      rintro ⟨D', z', h4⟩
      exact h4.len s0 (fun _ _ _ => rfl) (fun d hd _ => by rw [z0 d hd]; exact no_act _ _) (fun d hd _ => by rw [z' d hd]; exact no_act _ _)
    exact ⟨D, z1, h3, fun hv => h2 hv h3⟩
  intro Bs
  induction Bs with
  | nil =>
    rintro B ⟨h, hv⟩ h0
    obtain ⟨_, _, _, h1⟩ := key B h h0
    exact h1 hv
  | cons B' Bs ih =>
    rintro B ⟨h, _, he, h1⟩ h0
    obtain ⟨D, z, h2, _⟩ := key B h h0
    rw [he] at z h2
    exact ih B' h1 (Or.inr ⟨D, z, h2⟩)

/-- **A chain of accepted blocks closes the root.** -/
theorem lanes_false' (sem : Sem Q W G) (ends : EndsOk Q G) : ∀ {Bs : List Blk}, Chain Q Bs → False
  | [], h => h
  | B :: Bs, ⟨hw, h⟩ => link_false sem ends Bs B h (Or.inl hw)

end Tammes.Lane.B
