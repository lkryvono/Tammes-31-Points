module
public import Tammes.LaneBase
public import Tammes.LaneV6
public import Tammes.LaneV7
public import Mathlib.Algebra.BigOperators.Intervals

/-! # Many lanes of 32 bits: what the operations of `Tammes/LaneBase.lean` do in a lane

`bt 32 X l j` is the bit `j` of the lane `l` of `X`, `slot 32 X l` this lane as a number. The library `CAP.Lanes` has the general facts about fields. -/

@[expose] public section
set_option autoImplicit false
namespace Tammes.Lane.B
open CAP (slot slot_lt slot_eq)
open CAP.Lanes (bt bt_slot slot_testBit)

/-! ## Constants -/

theorem F_eq : F = CAP.Lanes.full 32 := by decide
theorem F_pow : F = 2 ^ 32 - 1 := by decide
theorem LOW_pow : LOW = 2 ^ 31 - 1 := by decide

theorem ones_eq (L : ℕ) : ones L = CAP.ones 32 L := congrArg (Nat.div _) (by decide : F = CAP.mask 32)

variable {L l j : ℕ}

theorem slot_O (hl : l < L) : slot 32 (ones L) l = 1 := by rw [ones_eq]; exact CAP.Lanes.slot_ones (by decide) hl

theorem slot_con {c : ℕ} (hc : c < 2 ^ 32) (hl : l < L) : slot 32 (Nat.mul c (ones L)) l = c := by
  rw [ones_eq]; exact CAP.Lanes.slot_const (by decide) hc hl

theorem bt_con {c : ℕ} (hc : c < 2 ^ 32) (hl : l < L) (hj : j < 32) : bt 32 (Nat.mul c (ones L)) l j = c.testBit j := by
  rw [ones_eq]; exact CAP.Lanes.bt_con hl hc hj

theorem O_lt (L : ℕ) : ones L < 2 ^ (32 * L) := by rw [ones_eq]; exact CAP.Lanes.ones_lt 32 L (by decide)

theorem con_lt {c : ℕ} (hc : c < 2 ^ 32) (L : ℕ) : Nat.mul c (ones L) < 2 ^ (32 * L) := by
  rw [ones_eq]; exact CAP.Lanes.con_lt (by decide) hc

/-! ## Logical operations -/

theorem bt_sp {X i : ℕ} (hl : l < L) (hi : i < 32) (hj : j < 32) :
    bt 32 (Nat.mul F (Nat.land (Nat.shiftRight X i) (ones L))) l j = bt 32 X l i := by
  rw [ones_eq, F_eq]; exact CAP.Lanes.bt_sp hl hi hj

theorem slot_sp {X i : ℕ} (hl : l < L) (hi : i < 32) :
    slot 32 (Nat.mul F (Nat.land (Nat.shiftRight X i) (ones L))) l = if bt 32 X l i then F else 0 := by
  rw [ones_eq, F_eq]; exact CAP.Lanes.slot_sp hl hi

theorem bt_no {X : ℕ} (hl : l < L) (hj : j < 32) : bt 32 (Nat.xor (Nat.mul F (ones L)) X) l j = !bt 32 X l j := by
  rw [ones_eq, F_eq]; exact CAP.Lanes.bt_no hl hj

theorem F_test (hj : j < 32) : F.testBit j = true := by rw [F_eq]; exact CAP.Lanes.full_test hj

/-- A bit of every lane as a number. -/
theorem slot_one {X i : ℕ} (hl : l < L) (hi : i < 32) : slot 32 (Nat.land (Nat.shiftRight X i) (ones L)) l = if bt 32 X l i then 1 else 0 := by
  rw [ones_eq]; exact CAP.Lanes.slot_one hi hl

theorem packSum_mono (w : ℕ) : ∀ (m : ℕ) {f g : ℕ → ℕ}, (∀ i, i < m → f i ≤ g i) → CAP.packSum w m f ≤ CAP.packSum w m g := by
  intro m f g h
  have e : CAP.packSum w m g = CAP.packSum w m f + CAP.packSum w m fun i => g i - f i := by
    rw [← CAP.packSum_add]
    exact CAP.packSum_congr w m fun i hi => (Nat.add_sub_cancel' (h i hi)).symm
  omega

/-- Subtraction in the first `L` fields; above them the first number is arbitrary. -/
theorem slot_sub {w L X Y j : ℕ} (hY : Y < 2 ^ (w * L)) (hj : j < L) (h : ∀ i, i < L → slot w Y i ≤ slot w X i) :
    slot w (Nat.sub X Y) j = slot w X j - slot w Y j := by
  have hm : 0 < 2 ^ (w * L) := Nat.two_pow_pos _
  have h1 : ∀ i, i < L → slot w (X % 2 ^ (w * L)) i = slot w X i := fun i hi => CAP.slot_mod w X L i hi
  have h2 := CAP.Lanes.slot_sub (X := X % 2 ^ (w * L)) (Nat.mod_lt _ hm) hY hj fun i hi => by rw [h1 i hi]; exact h i hi
  have hle : Y ≤ X % 2 ^ (w * L) := by
    rw [← CAP.packSum_slot w L Y hY, CAP.Lanes.mod_pack w X L]
    exact packSum_mono w L fun i hi => h i hi
  rw [h1 j hj] at h2
  rw [← h2, ← CAP.slot_mod w (Nat.sub X Y) L j hj]
  congr 1
  show (X - Y) % _ = X % _ - Y
  have h3 := Nat.div_add_mod X (2 ^ (w * L))
  have h4 : X - Y = (X % 2 ^ (w * L) - Y) + 2 ^ (w * L) * (X / 2 ^ (w * L)) := by omega
  rw [h4, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt _ hm))]

/-! ## Sets of labels: the bit 0 of every lane is free -/

/-- The bit 0 of every lane is free. -/
def Free (X : ℕ) : Prop := ∀ k, bt 32 X k 0 = false

/-- A set moved down by one place. -/
theorem slot_half {X : ℕ} (hX : bt 32 X (l + 1) 0 = false) : slot 32 (Nat.shiftRight X 1) l = slot 32 X l / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two, slot_testBit, slot_testBit]
  show (decide (i < 32) && (X >>> 1).testBit (32 * l + i)) = _
  rw [Nat.testBit_shiftRight, show 1 + (32 * l + i) = 32 * l + (i + 1) by ring]
  by_cases h : i + 1 < 32
  · simp [h, show i < 32 by omega]
  · by_cases h' : i < 32
    · have e : i = 31 := by omega
      subst e
      have : X.testBit (32 * l + (31 + 1)) = false := by
        have := hX; unfold bt at this; rwa [show 32 * (l + 1) + 0 = 32 * l + (31 + 1) by ring] at this
      simp [this]
    · simp [h, h']

theorem even_of_free {X : ℕ} (hX : bt 32 X l 0 = false) : slot 32 X l % 2 = 0 := by
  have h := bt_slot (ω := 32) (X := X) (l := l) (j := 0) (by decide)
  rw [hX, Nat.testBit_zero] at h
  simpa using h

theorem test31 {z : ℕ} (hz : z < 2 ^ 32) : z.testBit 31 = decide (2 ^ 31 ≤ z) := by
  have := CAP.Lanes.test_top (ω := 32) (by decide) hz
  rwa [CAP.Lanes.half_eq] at this

/-- The highest bit of a lane after adding `c`. -/
theorem bt_carry {A c : ℕ} (hc : c < 2 ^ 32) (h : ∀ k, k ≤ l → slot 32 A k + c < 2 ^ 32) (hl : l < L) (hj : j < 32) :
    bt 32 (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add A (Nat.mul c (ones L))) 31) (ones L))) l j = decide (2 ^ 31 ≤ slot 32 A l + c) := by
  have e : ∀ k, k ≤ l → slot 32 (Nat.mul c (ones L)) k = c := fun k hk => slot_con hc (hk.trans_lt hl)
  rw [bt_sp hl (by decide) hj, ← bt_slot (by decide), CAP.Lanes.slot_add (fun k hk => by rw [e k hk]; exact h k hk), e l le_rfl, test31 (h l le_rfl)]

/-- Lanes with a set that is not empty. -/
theorem bt_nz {X : ℕ} (hX : Free X) (hl : l < L) (hj : j < 32) :
    bt 32 (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW (ones L))) 31) (ones L))) l j = decide (slot 32 X l ≠ 0) := by
  have h1 : ∀ k, slot 32 (Nat.shiftRight X 1) k = slot 32 X k / 2 := fun k => slot_half (hX (k + 1))
  have h2 : ∀ k, slot 32 X k < 2 ^ 32 := slot_lt 32 X
  have h3 := even_of_free (hX l)
  rw [bt_carry (by decide) (fun k _ => by rw [h1, LOW_pow]; have := h2 k; omega) hl hj, h1, LOW_pow]
  exact decide_eq_decide.mpr (by have := h2 l; omega)

theorem nz_iff {X : ℕ} (hX : Free X) (hl : l < L) (hj : j < 32) :
    bt 32 (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW (ones L))) 31) (ones L))) l j = true ↔
      ∃ i, i < 32 ∧ bt 32 X l i = true := by
  rw [bt_nz hX hl hj, decide_eq_true_eq, Ne, CAP.Lanes.slot_eq_zero]
  push Not
  exact exists_congr fun i => and_congr_right fun _ => by simp

/-- Lanes with a value above `c`. -/
theorem bt_gt {X c : ℕ} (hc : c ≤ LOW) (hX : ∀ k, k ≤ l → slot 32 X k ≤ LOW) (hl : l < L) (hj : j < 32) :
    bt 32 (gt (ones L) X c) l j = decide (c < slot 32 X l) := by
  unfold gt
  have e := LOW_pow
  have hs : Nat.sub LOW c = LOW - c := rfl
  rw [bt_carry (by rw [hs]; omega) (fun k hk => by have := hX k hk; rw [hs]; omega) hl hj, hs]
  exact decide_eq_decide.mpr (by have := hX l le_rfl; omega)

theorem and_pred : ∀ h : ℕ, 0 < h → (h &&& (h - 1) ≠ 0 ↔ ∃ a b, a < b ∧ h.testBit a = true ∧ h.testBit b = true) := by
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
    intro h0
    rcases Nat.even_or_odd' h with ⟨q, rfl | rfl⟩
    · have hq : 0 < q := by omega
      have e : (2 * q) &&& (2 * q - 1) = 2 * (q &&& (q - 1)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [Nat.testBit_and, Nat.testBit_zero]
        | succ i => rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide),
            show (2 * q - 1) / 2 = q - 1 by omega, Nat.testBit_and]
      rw [e]
      have := ih q (by omega) hq
      constructor
      · intro h1
        obtain ⟨a, b, h2, h3, h4⟩ := this.mp (by omega)
        exact ⟨a + 1, b + 1, by omega, by rwa [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)], by rwa [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)]⟩
      · rintro ⟨a, b, h2, h3, h4⟩
        cases a with
        | zero => rw [Nat.testBit_zero] at h3; simp at h3
        | succ a =>
          cases b with
          | zero => omega
          | succ b =>
            rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide)] at h3 h4
            have := this.mpr ⟨a, b, by omega, h3, h4⟩
            omega
    · have e : (2 * q + 1) &&& (2 * q + 1 - 1) = 2 * q := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero => simp [Nat.testBit_and, Nat.testBit_zero]
        | succ i => rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega, show (2 * q + 1 - 1) / 2 = q by omega,
            Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), Bool.and_self]
      rw [e]
      constructor
      · intro h1
        obtain ⟨b, hb⟩ := Nat.exists_testBit_of_ne_zero (show q ≠ 0 by omega)
        exact ⟨0, b + 1, by omega, by simp [Nat.testBit_zero], by rw [Nat.testBit_succ, show (2 * q + 1) / 2 = q by omega]; exact hb⟩
      · rintro ⟨a, b, h2, h3, h4⟩ h1
        have hq : q = 0 := by omega
        subst hq
        cases b with
        | zero => omega
        | succ b => simp [Nat.testBit_succ] at h4

theorem two_eq (O X : ℕ) : two O X = Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.land (Nat.shiftRight X 1)
    (Nat.sub (Nat.add (Nat.shiftRight X 1) (Nat.mul (2 ^ 31) O)) O)) (Nat.mul LOW O)) 31) O) := by
  have h : (nat_lit 0x80000000) = 2 ^ 31 := by decide
  unfold two
  rw [h]

/-- Lanes with at least two elements. -/
theorem two_iff {X : ℕ} (hX : Free X) (hl : l < L) (hj : j < 32) :
    bt 32 (two (ones L) X) l j = true ↔ ∃ a b, a < b ∧ b < 32 ∧ bt 32 X l a = true ∧ bt 32 X l b = true := by
  have h1 : ∀ k, slot 32 (Nat.shiftRight X 1) k = slot 32 X k / 2 := fun k => slot_half (hX (k + 1))
  have h2 : ∀ k, slot 32 X k / 2 < 2 ^ 31 := fun k => by have := slot_lt 32 X k; omega
  have h3 : ∀ k, k < L → slot 32 (Nat.add (Nat.shiftRight X 1) (Nat.mul (2 ^ 31) (ones L))) k = slot 32 X k / 2 + 2 ^ 31 := fun k hk => by
    rw [CAP.Lanes.slot_add, h1, slot_con (by decide) hk]
    intro i hi
    rw [h1, slot_con (by decide) (hi.trans_lt hk)]
    have := h2 i; omega
  have h4 : ∀ k, k < L → slot 32 (Nat.land (Nat.shiftRight X 1) (Nat.sub (Nat.add (Nat.shiftRight X 1) (Nat.mul (2 ^ 31) (ones L))) (ones L))) k =
      (slot 32 X k / 2) &&& (slot 32 X k / 2 + 2 ^ 31 - 1) := fun k hk => by
    rw [CAP.Lanes.slot_land, h1, slot_sub (O_lt L) hk, h3 k hk, slot_O hk]
    · generalize slot 32 X k / 2 + 2 ^ 31 - 1 = w; rfl
    · intro i hi; rw [slot_O hi, h3 i hi]; omega
  have h5 : ∀ a b : ℕ, a &&& b ≤ a := fun a b => Nat.and_le_left
  rw [two_eq, bt_carry (c := LOW) (by decide) (fun k hk => by rw [h4 k (hk.trans_lt hl), LOW_pow]; have := h5 (slot 32 X k / 2) (slot 32 X k / 2 + 2 ^ 31 - 1); have := h2 k; omega) hl hj,
    h4 l hl, LOW_pow, decide_eq_true_eq]
  have bits : ∀ i, (slot 32 X l / 2).testBit i = true → i + 1 < 32 ∧ bt 32 X l (i + 1) = true := fun i hi => by
    rw [Nat.testBit_div_two, slot_testBit, Bool.and_eq_true, decide_eq_true_eq] at hi
    exact hi
  have stib : ∀ i, i < 32 → bt 32 X l i = true → ∃ k, i = k + 1 ∧ (slot 32 X l / 2).testBit k = true := fun i hi h => by
    cases i with
    | zero => rw [hX l] at h; exact absurd h (by decide)
    | succ k => exact ⟨k, rfl, by rw [Nat.testBit_div_two, bt_slot hi]; exact h⟩
  rcases Nat.eq_zero_or_pos (slot 32 X l / 2) with h0 | h0
  · rw [h0, Nat.zero_and]
    constructor
    · intro h; omega
    · rintro ⟨a, b, h6, h7, h8, _⟩
      obtain ⟨k, _, h9⟩ := stib a (by omega) h8
      rw [h0, Nat.zero_testBit] at h9; exact absurd h9 (by decide)
  · have e : slot 32 X l / 2 &&& (slot 32 X l / 2 + 2 ^ 31 - 1) = slot 32 X l / 2 &&& (slot 32 X l / 2 - 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and, Nat.testBit_and]
      by_cases hi : i < 31
      · rw [show slot 32 X l / 2 + 2 ^ 31 - 1 = 2 ^ 31 + (slot 32 X l / 2 - 1) by omega, Nat.testBit_two_pow_add_gt hi]
      · rw [Nat.testBit_lt_two_pow ((h2 l).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hi))), Bool.false_and, Bool.false_and]
    rw [e]
    constructor
    · intro h
      obtain ⟨a, b, h6, h7, h8⟩ := (and_pred _ h0).mp (by omega)
      obtain ⟨_, h9⟩ := bits a h7
      obtain ⟨h10, h11⟩ := bits b h8
      exact ⟨a + 1, b + 1, by omega, h10, h9, h11⟩
    · rintro ⟨a, b, h6, h7, h8, h9⟩
      obtain ⟨a', rfl, h10⟩ := stib a (by omega) h8
      obtain ⟨b', rfl, h11⟩ := stib b h7 h9
      have := (and_pred _ h0).mpr ⟨a', b', by omega, h10, h11⟩
      omega

end Tammes.Lane.B
