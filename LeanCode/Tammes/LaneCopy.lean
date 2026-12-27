module
public import Tammes.LaneCount

/-! # Many lanes of 32 bits: labels below a label, sums over the lanes

The copies of lanes are in `Tammes/LaneMove.lean`. -/

@[expose] public section
set_option autoImplicit false
namespace Tammes.Lane.B
open Finset
open CAP (slot slot_lt slot_eq)
open CAP.Lanes (bt bt_slot slot_testBit)
variable {L l j : ℕ}

/-! ## The labels below a label -/

theorem slot_or31 {A : ℕ} (hA : slot 32 A l < 2 ^ 31) (hl : l < L) : slot 32 (Nat.lor A (Nat.mul 0x80000000 (ones L))) l = slot 32 A l + 2 ^ 31 := by
  have h := CAP.Lanes.slot_top (ω := 32) (L := L) (A := A) (by decide) hl
  have e : CAP.Lanes.half 32 = 2 ^ 31 := CAP.Lanes.half_eq 32
  have e' : Nat.mul 0x80000000 (ones L) = Nat.mul (CAP.Lanes.half 32) (CAP.ones 32 L) := by
    rw [ones_eq, e]; exact congrArg (fun c => Nat.mul c (CAP.ones 32 L)) (by decide)
  rw [e', h, e, Nat.mod_eq_of_lt hA]

/-- The labels below that of a set with one element, all labels for the empty set. -/
theorem bt_blw {C : ℕ} (hC : Free C) (hl : l < L) (hj : j < 32)
    (h1 : ∀ a b, a < 32 → b < 32 → bt 32 C l a = true → bt 32 C l b = true → a = b) :
    bt 32 (blw (ones L) C) l j = true ↔ j ≠ 0 ∧ ∀ i, i < 32 → bt 32 C l i = true → j < i := by
  have hh : ∀ k, slot 32 (Nat.shiftRight C 1) k = slot 32 C k / 2 := fun k => slot_half (hC (k + 1))
  have hh' : ∀ k, slot 32 (Nat.shiftRight C 1) k < 2 ^ 31 := fun k => by rw [hh]; have := slot_lt 32 C k; omega
  have hs : slot 32 (Nat.sub (Nat.lor (Nat.shiftRight C 1) (Nat.mul 0x80000000 (ones L))) (ones L)) l = slot 32 C l / 2 + 2 ^ 31 - 1 := by
    rw [slot_sub (O_lt L) hl fun i hi => ?_, slot_or31 (hh' l) hl, slot_O hl, hh]
    rw [slot_O hi, slot_or31 (hh' i) hi]; omega
  unfold blw
  generalize Nat.sub (Nat.lor (Nat.shiftRight C 1) (Nat.mul 0x80000000 (ones L))) (ones L) = A at hs ⊢
  have ht : ∀ k i, k < L → i < 32 → bt 32 (Nat.land A (Nat.mul LOW (ones L))) k i = (bt 32 A k i && decide (i < 31)) := fun k i hk hi => by
    rw [CAP.Lanes.bt_land, bt_con (by decide) hk hi, LOW_pow, Nat.testBit_two_pow_sub_one]
  generalize Nat.land A (Nat.mul LOW (ones L)) = B at ht ⊢
  have hb : bt 32 (Nat.shiftLeft B 1) l j = (decide (1 ≤ 32 * l + j) && B.testBit (32 * l + j - 1)) := by
    show (B <<< 1).testBit _ = _
    rw [Nat.testBit_shiftLeft]
  rw [hb]
  rcases Nat.eq_zero_or_pos j with rfl | h0
  · have : (decide (1 ≤ 32 * l + 0) && B.testBit (32 * l + 0 - 1)) = false := by
      cases l with
      | zero => rfl
      | succ k =>
        have := ht k 31 (by omega) (by decide)
        rw [show 32 * (k + 1) + 0 - 1 = 32 * k + 31 by omega, show B.testBit (32 * k + 31) = bt 32 B k 31 from rfl, this]; simp
    rw [this]; simp
  · rw [show 32 * l + j - 1 = 32 * l + (j - 1) by omega, show B.testBit (32 * l + (j - 1)) = bt 32 B l (j - 1) from rfl, ht l (j - 1) hl (by omega),
      ← bt_slot (by omega), hs, decide_eq_true (show 1 ≤ 32 * l + j by omega), decide_eq_true (show j - 1 < 31 by omega), Bool.true_and, Bool.and_true]
    by_cases hc : ∃ e, e < 32 ∧ bt 32 C l e = true
    · obtain ⟨e, he, hb'⟩ := hc
      have e0 : e ≠ 0 := by rintro rfl; rw [hC l] at hb'; exact absurd hb' (by decide)
      have hv : slot 32 C l = 2 ^ e := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_two_pow]
        by_cases hi : i < 32
        · rw [bt_slot hi]
          by_cases hie : e = i
          · subst hie; rw [hb']; simp
          · have : bt 32 C l i = false := by
              rw [Bool.eq_false_iff]; exact fun h => hie (h1 e i he hi hb' h)
            rw [this]; simp [hie]
        · rw [slot_testBit]; simp [hi]; omega
      have h2 : slot 32 C l / 2 = 2 ^ (e - 1) := by
        rw [hv]; obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
        rw [pow_succ, Nat.mul_div_cancel _ (by decide)]; rfl
      have h3 := Nat.two_pow_pos (e - 1)
      rw [h2, show 2 ^ (e - 1) + 2 ^ 31 - 1 = 2 ^ 31 + (2 ^ (e - 1) - 1) by omega, Nat.testBit_two_pow_add_gt (show j - 1 < 31 by omega), Nat.testBit_two_pow_sub_one,
        decide_eq_true_eq]
      constructor
      · intro h; exact ⟨by omega, fun i hi hbi => by rw [← h1 e i he hi hb' hbi]; omega⟩
      · rintro ⟨_, h⟩; have := h e he hb'; omega
    · have hv : slot 32 C l = 0 := CAP.Lanes.slot_eq_zero.mpr fun i hi => by
        rw [Bool.eq_false_iff]; exact fun h => hc ⟨i, hi, h⟩
      rw [hv, Nat.zero_div, Nat.zero_add, Nat.testBit_two_pow_sub_one, decide_eq_true (show j - 1 < 31 by omega)]
      exact ⟨fun _ => ⟨by omega, fun i hi h => absurd ⟨i, hi, h⟩ hc⟩, fun _ => rfl⟩

/-! ## Sums over the lanes -/

/-- The sum over the last `2 ^ k` lanes up to `l`. -/
def win (k M l : ℕ) : ℕ := ∑ t ∈ range (2 ^ k), if t ≤ l then slot 32 M (l - t) else 0

theorem win_succ (k M l : ℕ) : win (k + 1) M l = ∑ t ∈ range (2 ^ k), ((if t ≤ l then slot 32 M (l - t) else 0) + if 2 ^ k + t ≤ l then slot 32 M (l - (2 ^ k + t)) else 0) := by
  unfold win
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]

theorem shl_eq (k : ℕ) : Nat.shiftLeft 32 k = 32 * 2 ^ k := Nat.shiftLeft_eq 32 k

theorem slot_run : ∀ (k M l : ℕ), (∀ i, i ≤ l → win k M i < 2 ^ 32) →
    slot 32 (Nat.rec (motive := fun _ => ℕ → ℕ) (fun M => M) (fun k ih M => ih (Nat.add M (Nat.shiftLeft M (Nat.shiftLeft 32 k)))) k M) l = win k M l := by
  intro k
  induction k with
  | zero => intro M l _; show slot 32 M l = _; simp [win]
  | succ k ih =>
    intro M l h
    have hs : ∀ i, slot 32 (Nat.shiftLeft M (Nat.shiftLeft 32 k)) i = if 2 ^ k ≤ i then slot 32 M (i - 2 ^ k) else 0 := fun i => by
      rw [shl_eq, CAP.Lanes.slot_shl]
    have ha : ∀ i, i ≤ l → slot 32 (Nat.add M (Nat.shiftLeft M (Nat.shiftLeft 32 k))) i = slot 32 M i + if 2 ^ k ≤ i then slot 32 M (i - 2 ^ k) else 0 := fun i hi => by
      rw [CAP.Lanes.slot_add, hs]
      intro r hr
      rw [hs]
      refine lt_of_le_of_lt ?_ (h r (hr.trans hi))
      rw [win_succ]
      have := Finset.single_le_sum (f := fun t => (if t ≤ r then slot 32 M (r - t) else 0) + if 2 ^ k + t ≤ r then slot 32 M (r - (2 ^ k + t)) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.two_pow_pos k))
      simpa using this
    have hw : ∀ i, i ≤ l → win k (Nat.add M (Nat.shiftLeft M (Nat.shiftLeft 32 k))) i = win (k + 1) M i := fun i hi => by
      rw [win_succ]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases ht : t ≤ i
      · rw [if_pos ht, if_pos ht, ha _ (by omega)]
        by_cases h2 : 2 ^ k + t ≤ i
        · rw [if_pos h2, if_pos (by omega), show i - t - 2 ^ k = i - (2 ^ k + t) by omega]
        · rw [if_neg h2, if_neg (by omega)]
      · have := Nat.two_pow_pos k
        rw [if_neg ht, if_neg ht, if_neg (by omega)]
    show slot 32 (Nat.rec (motive := fun _ => ℕ → ℕ) (fun M => M) (fun k ih M => ih (Nat.add M (Nat.shiftLeft M (Nat.shiftLeft 32 k)))) k
      (Nat.add M (Nat.shiftLeft M (Nat.shiftLeft 32 k)))) l = _
    rw [ih _ l fun i hi => by rw [hw i hi]; exact h i hi, hw l le_rfl]

/-- The number of the lane, from 1 on, as long as it is at most `2 ^ m`. -/
theorem slot_num (m : ℕ) (hm : 2 ^ m < 2 ^ 32) (hl : l < L) : slot 32 (pre (ones L) m (ones L)) l = min (l + 1) (2 ^ m) := by
  have hw : ∀ i, i < L → win m (ones L) i = min (i + 1) (2 ^ m) := fun i hi => by
    have : ∀ t ∈ range (2 ^ m), (if t ≤ i then slot 32 (ones L) (i - t) else 0) = if t ≤ i then 1 else 0 := fun t _ => by
      split_ifs
      · exact slot_O (by omega)
      · rfl
    unfold win
    rw [Finset.sum_congr rfl this, ← Finset.card_filter, show (range (2 ^ m)).filter (fun t => t ≤ i) = range (min (i + 1) (2 ^ m)) by ext t; simp; omega, Finset.card_range]
  unfold pre
  rw [CAP.Lanes.slot_land, slot_con (by decide) hl, slot_run m _ l fun i hi => by rw [hw i (by omega)]; omega, hw l hl]
  show Nat.land _ (2 ^ 32 - 1) = _
  rw [land_pow, Nat.mod_eq_of_lt (by omega)]

theorem slot_above {M : ℕ} (hM : M < 2 ^ (32 * L)) (hl : L ≤ l) : slot 32 M l = 0 := by
  rw [slot_eq, Nat.div_eq_of_lt (hM.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 32 hl))), Nat.zero_mod]

theorem num_above (m : ℕ) (hl : L ≤ l) : slot 32 (pre (ones L) m (ones L)) l = 0 :=
  slot_above (land_lt_right (con_lt (by decide) L)) hl

end Tammes.Lane.B
