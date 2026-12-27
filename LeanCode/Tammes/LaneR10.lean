import Tammes.LaneR9

/-! # Levels -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

/-! ## The tests -/
theorem and_tt {a b : Bool} (h : and a b = true) : a = true ∧ b = true := Bool.and_eq_true a b ▸ h

theorem fine_ok {L v : ℕ} {r : Rs} (h : fine L v r = true) : (∀ l, l < L → ln l r.e1 = 0) ∧ ∀ l, l < L → (l + 1 < L ∨ v = 1) → ln l r.e2 = 0 := by
  have h1 := Nat.eq_of_beq_eq_true h
  obtain ⟨h2, h3⟩ := lor_zero.mp h1
  refine ⟨fun l _ => by rw [h2]; exact ln_zero, fun l hl ho => ?_⟩
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  show ((r.e2 >>> (32 * l)) &&& F).testBit i = false
  rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · have h4 : ((1 <<< (32 * (L - (1 - v))) - 1) &&& r.e2).testBit (32 * l + i) = false := by
      rw [show (1 <<< (32 * (L - (1 - v))) - 1) &&& r.e2 = 0 from h3]; exact Nat.zero_testBit _
    rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] at h4
    have h5 : 32 * l + i < 32 * (L - (1 - v)) := by omega
    rw [decide_eq_true h5, Bool.true_and] at h4
    rw [h4, Bool.false_and]
  · simp [hi]

theorem low_ok {n : ℕ} {s : St} (h : low (ones L) n s = true) (l : ℕ) (hl : l < L) (i : ℕ) (hi : (ln l s.u).testBit i = true) : i < n := by
  have h1 := congrArg (ln l) (Nat.eq_of_beq_eq_true h)
  have h0 : Nat.land F (Nat.shiftLeft F n) < 2 ^ 32 := land_lt_left F_lt
  rw [ln_land, ln_con hl h0] at h1
  have h2 := land_zero_iff.mp (h1.trans ln_zero) i hi
  by_contra h3
  have h4 : i < 32 := by
    by_contra hh
    rw [Nat.testBit_lt_two_pow ((ln_lt _ _).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hh)))] at hi; exact absurd hi (by decide)
  have h5 : ((F &&& F <<< n) * 1).testBit i = false := h2
  rw [Nat.mul_one, Nat.testBit_and, Nat.testBit_shiftLeft, F_bit, F_bit] at h5
  simp only [h4, decide_true, Bool.true_and, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h5
  omega

theorem fin_ok {v n : ℕ} {r : Rs} (h : fine L v r = true) (h' : low (ones L) n r.s = true) : Fin' L v n r := ⟨(fine_ok h).1, (fine_ok h).2, low_ok h'⟩

/-! ## The rows are copied -/
theorem mapS_same {n : ℕ} {s : St} (h : Cx s) (hu : ∀ i, s.u.testBit i = true → i < n) : mapS n (fun X => X) s = s := by
  have h1 : ∀ i, Nat.blt i n = false → s.u.testBit i = false := fun i hi => by
    by_contra h2; rw [Bool.not_eq_false] at h2
    have := hu i h2
    rw [show Nat.blt i n = decide (i < n) from by rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq], decide_eq_false_iff_not] at hi; exact hi this
  have h2 : ∀ (f : ℕ → ℕ) i, (Nat.blt i n = false → f i = 0) → (Bool.rec (motive := fun _ => ℕ) 0 (f i) (Nat.blt i n) : ℕ) = f i := fun f i hf => by
    cases hb : Nat.blt i n
    · exact (hf hb).symm
    · rfl
  exact St.eq (fun i => h2 s.q i fun hb => (h.row i (h1 i hb)).1) (fun i => h2 s.t i fun hb => (h.row i (h1 i hb)).2.1) (fun b i => h2 (s.p b) i fun hb => (h.row i (h1 i hb)).2.2 b)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) rfl

/-- the end of the levels: only the rows below `n` are kept -/
theorem Rn.ends {K0 : Cas} {root : St} {v w i n : ℕ} {P : ℕ → ℕ → ℕ} (h : Rn K0 root L v w i P r) (hu : ∀ l, l < L → ∀ i, (ln l r.s.u).testBit i = true → i < n) :
    Rn K0 root L v w i P { r with s := mapS n (fun X => X) r.s } := by
  have hs : ∀ l, l < L → (mapS n (fun X => X) r.s).ln l = r.s.ln l := fun l hl => by
    rw [mapS_ln (k := l) fun _ => rfl]; exact mapS_same (h.cx l hl) (hu l hl)
  exact ⟨⟨fun l hl => (hs l hl).trans (h.inv.st l hl), h.inv.z, h.inv.loc, h.inv.vv, h.inv.v1, h.inv.w1, h.inv.ww, h.inv.mid, h.inv.high, h.inv.hl, h.inv.low, h.inv.lo0, h.inv.kill⟩,
    h.cm.mapS Cs.id n, h.nb, fun l hl => by rw [hs l hl]; exact h.cx l hl, h.pf, h.pl⟩

/-- **Change of level.** `par l`: the parent of the lane `l`; `sm`: the lanes with the parent of the lane before. -/
theorem Rn.move {K0 : Cas} {root : St} {L0 v w i n : ℕ} {P : ℕ → ℕ → ℕ} (h : Rn K0 root L0 v w i P r) (hu : ∀ l, l < L0 → ∀ i, (ln l r.s.u).testBit i = true → i < n) (hL : 0 < L)
    {G : ℕ → ℕ} (hG : Cs G) {sm : ℕ} (hsm : ∀ l, l < L → Fg (ln l sm)) (hsL : ln L sm = 0) {par : ℕ → ℕ} (p0 : par 0 = 0) (pL : par (L - 1) + 1 = L0)
    (pG : ∀ l, l < L → par l < L0 ∧ ∀ X, ln l (G X) = ln (par l) X) (pS : ∀ l, l + 1 < L → par (l + 1) = par l + if ln (l + 1) sm = 0 then 1 else 0) (s0 : ln 0 sm = 0) (a b : ℕ) :
    Rn K0 root L v w i (fun l => P (par l)) ⟨mapS n G r.s, Nat.land (G r.v) (no (ones L) (Nat.shiftRight sm 32)), Nat.land (G r.w) (no (ones L) sm), 0, 0, G r.k, a, b, r.pf, r.pl⟩ := by
  have hs : ∀ l, l < L → (mapS n G r.s).ln l = r.s.ln (par l) := fun l hl => by
    rw [mapS_ln (pG l hl).2]; exact mapS_same (h.cx _ (pG l hl).1) (hu _ (pG l hl).1)
  have n0 : no 1 0 = F := by decide
  have nF : no 1 F = 0 := by decide
  -- neighbours have the same parent or neighbours as parents
  have two : ∀ l, l + 1 < L → (par (l + 1) = par l ∧ ln (l + 1) sm = F) ∨ (par (l + 1) = par l + 1 ∧ par l + 1 < L0 ∧ ln (l + 1) sm = 0) := fun l hl => by
    have h1 := pS l hl
    have h2 := (pG _ hl).1
    rcases hsm _ hl with h3 | h3
    · rw [if_pos h3] at h1; exact Or.inr ⟨h1, by omega, h3⟩
    · rw [if_neg (by rw [h3]; decide)] at h1; exact Or.inl ⟨h1, h3⟩
  have nd : ∀ (a : ℕ → ℕ) (e : ℕ), ¬ Dif a a e := fun a e => by rintro ⟨i, _, h⟩; exact h rfl
  have pL' : par (L - 1) = L0 - 1 := by omega
  refine ⟨⟨fun l hl => (hs l hl).trans (h.inv.st _ (pG l hl).1), fun l => h.inv.z _, fun l hl => h.inv.loc _ (pG l hl).1, fun l hl => ?_, fun hv => ?_, fun hw => ?_, fun l hl h1 => ?_,
    fun l hl e he h1 h2 => ?_, fun l hl e he h1 => ?_, fun hv => ?_, fun l hl e he h1 => ?_, fun hw => ?_, fun l hl h1 => ?_⟩, h.cm.mapS hG n, fun d k => ?_, fun l hl => ?_, ?_, ?_⟩
  · show ln l (Nat.land (G r.v) (no (ones L) (Nat.shiftRight sm 32))) = _
    rw [ln_land, ln_no (by omega), (pG l (by omega)).2, show ln l (Nat.shiftRight sm 32) = ln (l + 1) sm from ln_next sm]
    beta_reduce
    rcases two l hl with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · rw [h1, h2, nF, land_z, if_neg (nd _ _)]
    · rw [h1, h3, n0, land_F (ln_lt _ _), h.inv.vv _ h2]
  · show ln (L - 1) (Nat.land (G r.v) (no (ones L) (Nat.shiftRight sm 32))) = _
    rw [ln_land, ln_no (by omega), (pG _ (by omega)).2, show ln (L - 1) (Nat.shiftRight sm 32) = ln (L - 1 + 1) sm from ln_next sm, show L - 1 + 1 = L by omega, hsL, n0, pL', h.inv.v1 hv]; rfl
  · show ln 0 (Nat.land (G r.w) (no (ones L) sm)) = _
    rw [ln_land, ln_no hL, (pG 0 hL).2, p0, s0, n0, h.inv.w1 hw]; rfl
  · show ln (l + 1) (Nat.land (G r.w) (no (ones L) sm)) = _
    rcases two l hl with ⟨h3, h2⟩ | ⟨h3, h2, h4⟩
    · beta_reduce at h1; rw [h3] at h1; exact absurd h1 (nd _ _)
    · beta_reduce at h1; rw [h3] at h1
      rw [ln_land, ln_no hl, (pG _ hl).2, h4, n0, h3, h.inv.ww _ h2 h1]; rfl
  · beta_reduce at h1 h2 ⊢
    rcases two l hl with ⟨h3, _⟩ | ⟨h3, h4, _⟩
    · rw [h3] at h2; exact absurd rfl h2
    · rw [h3] at h1 h2 ⊢; exact h.inv.mid _ h4 e he h1 h2
  · beta_reduce at h1 ⊢
    rcases two l hl with ⟨h3, _⟩ | ⟨h3, h4, _⟩
    · rw [h3] at h1; exact absurd h1 (nd _ _)
    · rw [h3] at h1; exact h.inv.high _ h4 e he h1
  · beta_reduce; rw [pL']; exact h.inv.hl hv
  · beta_reduce at h1 ⊢
    rcases two l hl with ⟨h3, _⟩ | ⟨h3, h4, _⟩
    · rw [h3] at h1; exact absurd h1 (nd _ _)
    · rw [h3] at h1 ⊢; exact h.inv.low _ h4 e he h1
  · beta_reduce; rw [p0]; exact h.inv.lo0 hw
  · have h2 : ln l (G r.k) ≠ 0 := h1
    rw [(pG l hl).2] at h2; exact h.inv.kill _ (pG l hl).1 h2
  · show ln k (G (r.s.n d)) ≤ 32
    rcases hG k with ⟨j, hj⟩ | hj
    · rw [ln_slot, hj, ← ln_slot]; exact h.nb d j
    · rw [ln_slot, hj]; exact Nat.zero_le _
  · show Cx ((mapS n G r.s).ln l)
    rw [hs l hl]; exact h.cx _ (pG l hl).1
  · beta_reduce; rw [p0]; exact h.pf
  · beta_reduce; rw [pL']; exact h.pl

end Tammes.Lane.B
