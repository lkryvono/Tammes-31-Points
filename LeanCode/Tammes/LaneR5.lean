import Tammes.LaneR4

/-! # The first half of a slot: events -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

theorem ite0_or (z : ℕ) (a b : Rs) : (z = 0 ∧ ite0 z a b = a) ∨ ite0 z a b = b := by
  unfold ite0
  cases h : Nat.beq z (nat_lit 0)
  · exact Or.inr rfl
  · exact Or.inl ⟨Nat.eq_of_beq_eq_true h, rfl⟩

def evE (O E : ℕ) : ℕ := Nat.land (Nat.land E (spf O (nat_lit 0) E)) (Nat.mul (nat_lit 0xfffffffe) O)
def evG (O E ev : ℕ) : ℕ := Nat.land ev (no O (spf O (nat_lit 0) E))
def ev4 (O : ℕ) (K : Cas) (r : Rs) (E : ℕ) : Rs := ite0 (spf O (nat_lit 0) E) r (evF O K r (evE O E) (spf O (nat_lit 0) E))
def ev5 (O : ℕ) (K : Cas) (r : Rs) (E ev : ℕ) : Rs := ite0 (evG O E ev) (ev4 O K r E) (evH O K.n (ev4 O K r E) E (evG O E ev))

theorem free_ln {X : ℕ} (h : ∀ k, (ln k X).testBit 0 = false) : Free X := fun k => by rw [← tb_ln (by decide)]; exact h k

theorem evE_ln (hl : l < L) (E : ℕ) : ln l (evE (ones L) E) = if (ln l E).testBit 0 = true then Nat.land (ln l E) 0xfffffffe else 0 := by
  rw [evE, ln_land, ln_land, ln_sp hl (by decide), spf_fl, land_fl (ln_lt _ _), show ln l (Nat.mul (nat_lit 0xfffffffe) (ones L)) = 0xfffffffe from ln_con hl (by decide)]
  split_ifs with h
  · rfl
  · exact Nat.zero_and _

theorem fe_bit (i : ℕ) : (0xfffffffe : ℕ).testBit i = (decide (1 ≤ i) && decide (i < 32)) := by
  by_cases h : i < 32
  · interval_cases i <;> decide
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0xfffffffe < 2 ^ 32) (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))]; simp [h]

theorem and_fe {w : ℕ} (hw : w < 2 ^ 32) : Nat.land w 0xfffffffe / 2 = w / 2 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_div_two, Nat.testBit_div_two]
  show (w &&& 0xfffffffe).testBit (i + 1) = _
  rw [Nat.testBit_and, fe_bit]
  by_cases h : i + 1 < 32
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))]; simp

theorem and_fe_x {w : ℕ} (hw : w < 2 ^ 32) : Nat.land w 0xfffffffe / 2 % 32 = w / 2 % 32 := by rw [and_fe hw]
theorem and_fe_d {w : ℕ} (hw : w < 2 ^ 32) : Nat.land w 0xfffffffe / 256 % 4 = w / 256 % 4 := by
  have h1 : ∀ a : ℕ, a / 256 = a / 2 / 128 := fun a => by omega
  rw [h1, h1 w, and_fe hw]
/-- a word is given by its first bit and the rest -/
theorem word_eq {a b : ℕ} (h0 : a.testBit 0 = b.testBit 0) (h1 : a / 2 = b / 2) : a = b := by
  have h2 : a % 2 = b % 2 := by
    have e : ∀ n : ℕ, n % 2 = (n.testBit 0).toNat := fun n => by
      rw [Nat.testBit_zero]; rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]
    rw [e, e, h0]
  omega

/-- The words of the events are in the lanes of `ev`. -/
structure EvOk (L E ev : ℕ) : Prop where
  fg : ∀ k, k < L → Fg (ln k ev)
  z : ∀ k, L ≤ k → ln k ev = 0
  sub : ∀ k, Nat.land (ln k E) (ln k ev) = ln k E

theorem evQ_ln {E ev : ℕ} (h : EvOk L E ev) (hl : l < L) : ln l (Nat.land E (evG (ones L) E ev)) = if (ln l E).testBit 0 = true then 0 else ln l E := by
  rw [evG, ln_land, ln_land, ln_no hl, ln_sp hl (by decide), spf_fl, fl_no]
  have h1 := h.sub l
  rcases h.fg l hl with h2 | h2
  · rw [h2] at h1 ⊢
    have h3 : ln l E = 0 := h1.symm.trans (Nat.and_zero _)
    rw [h3]; simp
  · rw [h2, land_F' (fl_lt _), land_fl (ln_lt _ _)]
    by_cases h3 : (ln l E).testBit 0 = true
    · rw [if_neg (not_not.mpr h3), if_pos h3]
    · rw [if_pos h3, if_neg h3]

theorem evQ_free {E ev : ℕ} (h : EvOk L E ev) : Free (Nat.land E (evG (ones L) E ev)) := free_ln fun k => by
  rcases Nat.lt_or_ge k L with hk | hk
  · rw [evQ_ln h hk]
    split_ifs with h1
    · exact Nat.zero_testBit _
    · simpa using h1
  · have : ln k (Nat.land E (evG (ones L) E ev)) = 0 := by
      rw [evG, ln_land, ln_land, h.z k hk]
      show ln k E &&& (0 &&& _) = 0; simp
    rw [this]; exact Nat.zero_testBit _

theorem ev4_SF {E : ℕ} (h : Cm r.s) (hn : ∀ d k, ln k (r.s.n d) ≤ 99) :
    SF K L (fun l => (ln l E).testBit 0 = true) (fun l => ln l (evE (ones L) E)) r (ev4 (ones L) K r E) := by
  have hf : ∀ l, l < L → ln l (spf (ones L) (nat_lit 0) E) = fl ((ln l E).testBit 0 = true) := fun l hl => by rw [ln_sp hl (by decide), spf_fl]
  have he : ∀ l, l < L → ¬ (ln l E).testBit 0 = true → ln l (evE (ones L) E) = 0 := fun l hl h => by rw [evE_ln hl, if_neg h]
  rcases ite0_or (spf (ones L) (nat_lit 0) E) r (evF (ones L) K r (evE (ones L) E) (spf (ones L) (nat_lit 0) E)) with ⟨h1, h2⟩ | h2
  · rw [ev4, h2]
    have hp : ∀ l, l < L → ¬ (ln l E).testBit 0 = true := fun l hl => fl_zero.mp (by rw [← hf l hl, h1]; exact ln_zero)
    exact SF.none h hp fun l hl => he l hl (hp l hl)
  · rw [ev4, h2]
    exact evF_SF h hn hf (Free.land_r (free_con (by decide) (by decide) L) _) he

theorem ev5_SH {E ev : ℕ} (hK : K.n ≤ 32) (hv : EvOk L E ev) (h : Cm r.s) (hn : ∀ d k, ln k (r.s.n d) ≤ 99) :
    SH K.n L (fun l => if (ln l E).testBit 0 = true then 0 else ln l E) (ev4 (ones L) K r E) (ev5 (ones L) K r E ev) := by
  have h4 := (ev4_SF (K := K) (L := L) (E := E) h hn).cm
  have hq : ∀ l, l < L → ln l (Nat.land E (evG (ones L) E ev)) = if (ln l E).testBit 0 = true then 0 else ln l E := fun l hl => evQ_ln hv hl
  rcases ite0_or (evG (ones L) E ev) (ev4 (ones L) K r E) (evH (ones L) K.n (ev4 (ones L) K r E) E (evG (ones L) E ev)) with ⟨h1, h2⟩ | h2
  · rw [ev5, h2]
    refine SH.none h4 fun l hl => ?_
    rw [← hq l hl, h1, show Nat.land E 0 = 0 from Nat.and_zero _]; exact ln_zero
  · rw [ev5, h2]
    have g := evH_SH (L := L) hK h4 (evQ_free hv)
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun l hl h1 => ?_, g.v, g.w, g.k, g.u, g.n, g.cm⟩
    · rw [← hq l hl]; exact g.st l hl
    · rw [← hq l hl]; exact g.e1 l hl
    · refine ⟨(g.e2 l hl h1).1, fun hl' => ?_⟩
      rw [← hq l hl, ← hq _ hl']; exact (g.e2 l hl h1).2 hl'

/-- **The first half of a slot.** `r`: before the slot, `r3`: with the forced degrees. -/
theorem ev_Stg {v d E ev : ℕ} {r3 : Rs} (hd : d % 2 = 0) (hK : K.n ≤ 32) {K0 : Cas} (hK0 : K = ⟨K.n, K0.all, K0.nd⟩) (hv : EvOk L E ev) (h3 : Cm r3.s) (hn : ∀ d k, ln k (r3.s.n d) ≤ 99)
    (hs : ∀ l, l < L → r3.s.ln l = beg K0 (r.s.ln l)) (rv : r3.v = r.v) (rw' : r3.w = r.w) (rk : r3.k = r.k) (hfg : ∀ l, l + 1 < L → Fg (ln l r.v))
    (hfin : Fin' L v K.n (ev5 (ones L) K r3 E ev)) :
    Stg K0 L v d (fun l => ln l E) r { ev5 (ones L) K r3 E ev with s := pass (ones L) K (ev5 (ones L) K r3 E ev).s (ev5 (ones L) K r3 E ev).s.n } ∧ Fin' L v K.n r3 := by
  have hop : ∀ (s : St) (m : ℕ → ℕ) (i : ℕ), op 1 K s m i = op 1 K0 s m i := fun s m i => by rw [hK0]; rfl
  have g := ev4_SF (K := K) (L := L) (E := E) h3 hn
  have g' := ev5_SH (E := E) (ev := ev) hK hv h3 hn
  have e1 := fun l hl => g'.e1 l hl (hfin.e1 l hl)
  have e2 := fun l hl ho => g'.e2 l hl (hfin.e2 l hl ho)
  have f1 := fun l hl => g.e1 l hl (e1 l hl).1
  have f2 := fun l hl ho => g.e2 l hl (e2 l hl ho).1
  have hbit : ∀ l, l < L → ∀ i, (op 1 K (r3.s.ln l) (r3.s.ln l).n i).testBit 0 = false := fun l hl i => by
    have : ln l (op (ones L) K r3.s r3.s.n i) = op 1 K (r3.s.ln l) (r3.s.ln l).n i := op_ln hl K i h3.n
    rw [← this]; exact (h3.op _ _ _ _).ln l
  have hx : ∀ l, l < L → (ln l E).testBit 0 = true → ln l (evE (ones L) E) / 2 % 32 ≠ 0 := fun l hl hp h0 => by
    have := (f1 l hl).2.1 hp
    rw [h0, hbit l hl] at this; exact absurd this (by decide)
  have hu : ∀ l, l < L → ∀ i, (ln l r3.s.u).testBit i = true → i < K.n := fun l hl i h => hfin.u l hl i (by rw [g'.u, g.u]; exact h)
  have ex : ∀ l, l < L → (ln l E).testBit 0 = true → ln l (evE (ones L) E) / 2 % 32 = ln l E / 2 % 32 ∧ ln l (evE (ones L) E) / 256 % 4 = ln l E / 256 % 4 := fun l hl hp => by
    rw [evE_ln hl, if_pos hp]; exact ⟨and_fe_x (ln_lt _ _), and_fe_d (ln_lt _ _)⟩
  -- equal events, equal words
  have hw : ∀ l, l + 1 < L → ln l r.v = 0 → (ln l (evE (ones L) E) ≠ ln (l + 1) (evE (ones L) E) ↔ ln l E ≠ ln (l + 1) E) := fun l hl hv0 => by
    have hl0 : l < L := by omega
    constructor
    · intro h h'; exact h (by rw [evE_ln hl0, evE_ln hl, h'])
    · intro h h'
      apply h
      have h4v : ln l (ev4 (ones L) K r3 E).v = 0 := by rw [g.vv l hl (Or.inl (by rw [rv]; exact hv0)), rv, hv0, h', if_neg (by simp [F_ne.symm])]
      have hq := (e2 l hl0 (Or.inl hl)).2 hl h4v
      by_cases p1 : (ln l E).testBit 0 = true <;> by_cases p2 : (ln (l + 1) E).testBit 0 = true
      · rw [evE_ln hl0, evE_ln hl, if_pos p1, if_pos p2] at h'
        refine word_eq (p1.trans p2.symm) ?_
        rw [← and_fe (ln_lt l E), h', and_fe (ln_lt _ _)]
      · have := hx l hl0 p1; rw [h', evE_ln hl, if_neg p2] at this; exact absurd rfl this
      · have := hx _ hl p2; rw [← h', evE_ln hl0, if_neg p1] at this; exact absurd rfl this
      · simp only [if_neg p1, if_neg p2] at hq; exact hq
  have a1 : ∀ w, (rul K0).act d w ↔ w.testBit 0 = true := fun w => by simp only [rul, hd, if_true]
  have a2 : ∀ w, (rul K0).foc d w = (w / 2 % 32, 0) := fun w => by simp only [rul, hd, if_true]
  have a3 : ∀ w, (rul K0).cho d w = w / 256 % 4 := fun w => by simp only [rul, hd, if_true]
  have a4 : ∀ s φ i, (rul K0).adm d s φ i ↔ i < 4 ∧ (op 1 K0 (beg K0 s) (beg K0 s).n i).testBit φ.1 = true := fun s φ i => by simp only [rul, hd, if_true]
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl h => ?_, fun l hl h => ?_, fun l hl h h' => ?_, fun l hl h h1 h' => ?_, fun l hl ho h => ?_, fun l hl h => ?_, fun l hl h => ?_⟩, ?_⟩
  · -- the state
    show (pass (ones L) K _ _).ln l = _
    rw [pass_ln hl K g'.cm.n]
    have h5 : (ev5 (ones L) K r3 E ev).s.ln l = if (ln l E).testBit 0 = true then degS 1 (beg K0 (r.s.ln l)) (2 ^ (ln l E / 2 % 32)) (onl (ln l E / 256 % 4)) else
        if ln l E = 0 then beg K0 (r.s.ln l) else splS 1 32 (beg K0 (r.s.ln l)) (ln l E) F := by
      rw [g'.st l hl]
      by_cases hp : (ln l E).testBit 0 = true
      · simp only [if_pos hp, if_true]
        rw [g.st l hl (hx l hl), if_pos hp, (ex l hl hp).1, (ex l hl hp).2, hs l hl]
      · simp only [if_neg hp]
        have h6 := g.st l hl (hx l hl)
        rw [if_neg hp, hs l hl] at h6
        rw [h6]
        split_ifs with h7
        · rfl
        · refine (splS_more hK ?_ _ _).symm
          rw [← hs l hl]; exact hu l hl
    show pass 1 K ((ev5 (ones L) K r3 E ev).s.ln l) ((ev5 (ones L) K r3 E ev).s.ln l).n = _
    rw [h5, Rules.upd, hK0]
    simp only [a1, a2, a3]
    simp only [rul, hd, if_true]
    split_ifs <;> rfl
  · -- the conditions
    simp only [Loc, hd, if_true]
    refine ⟨fun hp => ?_, fun hp h0 => ?_, ln_lt _ _⟩
    · have := (f1 l hl).2.1 hp
      rw [(ex l hl hp).1, (ex l hl hp).2, hop, hs l hl] at this; exact this
    · have hp' : ¬ (ln l E).testBit 0 = true := by rw [hp]; decide
      have h6 := g.st l hl (hx l hl)
      rw [if_neg hp', hs l hl] at h6
      have h7 := (e1 l hl).2
      simp only [if_neg hp'] at h7
      have h8 := h7 h0
      rw [h6] at h8
      rw [wayS_more hK (by rw [← hs l hl]; exact hu l hl)]; exact h8
  · show ln l (ev5 (ones L) K r3 E ev).v = _
    have h0 := hfg l hl
    rw [g'.v, g.vv l hl (by rw [rv]; exact h0), rv]
    rcases h0 with h0 | h0
    · simp only [hw l hl h0]
    · simp only [h0, true_or, if_true]
  · show ln l (ev5 (ones L) K r3 E ev).v = _
    rw [g'.v]; exact g.vl l hl (by rw [rv]; exact h)
  · show ln l (ev5 (ones L) K r3 E ev).w = _
    rw [g'.w]; exact g.wl l hl (by rw [rw']; exact h)
  · show ln (l + 1) (ev5 (ones L) K r3 E ev).w = _
    rw [g'.w]; exact g.wn l hl (by rw [rv]; exact h) ((hw l hl h).mpr h')
  · have hl0 : l < L := by omega
    obtain ⟨p1, p2, p3, p4, p5⟩ := (f2 l hl0 (Or.inl hl)).2.2 hl (by rw [rv]; exact h) ((hw l hl h).mpr h')
    rw [(ex l hl0 p1).1, (ex _ hl p2).1] at p3
    rw [(ex l hl0 p1).2, (ex _ hl p2).2] at p4
    refine ⟨(a1 _).mpr p1, (a1 _).mpr p2, ?_, ?_, ?_⟩
    · rw [a2, a2, p3]
    · rw [a3, a3]; exact p4
    · intro i h6 h7
      rw [a3] at h6 h7
      rw [a4, a2, not_and]; intro _
      have := p5 i (by rw [(ex l hl0 p1).2]; exact h6) (by rw [(ex _ hl p2).2]; exact h7)
      rw [(ex l hl0 p1).1, hop, hs l hl0] at this; exact this
  · intro hp i h6
    rw [a1] at hp
    rw [a3] at h6
    rw [a4, a2, not_and]; intro h7
    have := (f2 l hl ho).2.1 (by rw [rv]; exact h) hp i h7 (by rw [(ex l hl hp).2]; exact h6)
    rw [(ex l hl hp).1, hop, hs l hl] at this; exact this
  · intro hp i h6
    rw [a1] at hp
    rw [a3] at h6
    rw [a4, a2, not_and]; intro _
    have := (f1 l hl).2.2 (by rw [rw']; exact h) hp i (by rw [(ex l hl hp).2]; exact h6)
    rw [(ex l hl hp).1, hop, hs l hl] at this; exact this
  · refine Or.inl ?_
    have h1 : ln l (ev5 (ones L) K r3 E ev).k ≠ 0 := h
    rw [g'.k, g.k, rk] at h1; exact h1
  · exact ⟨fun l hl => (f1 l hl).1, fun l hl ho => (f2 l hl ho).1, hu⟩

end Tammes.Lane.B
