import Tammes.LaneK
import Tammes.WideBytes

/-! # Bits of the functions that make the record of a lane (worker D)

`spread_bit`: fields of `a` bits become fields of `b` bits. `byt_*`: sums, differences and multiples byte by byte, if no byte carries. -/

set_option autoImplicit false
/-! `Tammes.Lane.Rec`: lemmas for the records only. -/
namespace Tammes.Lane.Rec
open Tammes.Wide

theorem orN_bit (f : ℕ → ℕ) (n j : ℕ) : (orN f n).testBit j = true ↔ ∃ i < n, (f i).testBit j = true := by
  induction n with
  | zero => simp [orN]
  | succ n ih =>
    show (orN f n ||| f n).testBit j = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, h, k⟩ | h)
      exacts [⟨i, by omega, k⟩, ⟨n, by omega, h⟩]
    · rintro ⟨i, h, k⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      exacts [Or.inl ⟨i, h, k⟩, Or.inr k]

theorem low_bit (n j : ℕ) : (2 ^ n - 1).testBit j = decide (j < n) := Nat.testBit_two_pow_sub_one n j

/-- the mask: in every one of the first `2 ^ (m - k)` blocks of `b 2^k` bits the lowest `a 2^k` bits -/
theorem msk_bit {a b : ℕ} (a0 : 0 < a) (ab : a ≤ b) (m k j : ℕ) :
    (msk a b m k).testBit j = true ↔ j % (b * 2 ^ k) < a * 2 ^ k ∧ j < b * 2 ^ k * 2 ^ (m - k) := by
  unfold msk
  have p : 0 < 2 ^ k := pow_pos (by norm_num) k
  have A0 : 0 < a * 2 ^ k := Nat.mul_pos a0 p
  have AB : a * 2 ^ k ≤ b * 2 ^ k := Nat.mul_le_mul_right _ ab
  have e1 : Nat.shiftLeft a k = a * 2 ^ k := Nat.shiftLeft_eq a k
  have e2 : Nat.shiftLeft b k = b * 2 ^ k := Nat.shiftLeft_eq b k
  rw [e1, e2]
  generalize a * 2 ^ k = A at *
  generalize b * 2 ^ k = B at *
  show (Nat.rec (Nat.sub (Nat.shiftLeft 1 A) 1) (fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft B i))) (m - k) : ℕ).testBit j = true ↔ _
  generalize m - k = n
  induction n generalizing j with
  | zero =>
    show (1 <<< A - 1).testBit j = true ↔ _
    rw [Nat.one_shiftLeft, low_bit, decide_eq_true_iff, pow_zero, mul_one]
    constructor
    · intro h; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro ⟨h, l⟩; rwa [Nat.mod_eq_of_lt l] at h
  | succ n ih =>
    set Y : ℕ := Nat.rec (Nat.sub (Nat.shiftLeft 1 A) 1) (fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft B i))) n
    show (Y ||| Y <<< (B <<< n)).testBit j = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, ih, ih, Nat.shiftLeft_eq]
    have q : 0 < 2 ^ n := pow_pos (by norm_num) n
    have e : B * 2 ^ (n + 1) = B * 2 ^ n + B * 2 ^ n := by rw [pow_succ]; ring
    rw [e]
    by_cases h : j < B * 2 ^ n
    · constructor
      · rintro (h | ⟨h, -⟩)
        exacts [⟨h.1, by omega⟩, absurd h (by omega)]
      · exact fun k => Or.inl ⟨k.1, h⟩
    · have : (j - B * 2 ^ n) % B = j % B := by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp h)
        rw [Nat.add_sub_cancel_left, Nat.mul_add_mod]
      rw [this]
      constructor
      · rintro (⟨-, h'⟩ | ⟨-, h1, h2⟩)
        exacts [absurd h' h, ⟨h1, by omega⟩]
      · exact fun k => Or.inr ⟨by omega, k.1, by omega⟩

/-- fields of `a` bits become fields of `b` bits -/
theorem spread_bit {a b : ℕ} (a0 : 0 < a) (ab : 2 * a ≤ b) {m X : ℕ} (hX : X < 2 ^ (a * 2 ^ m)) (j : ℕ) :
    (spread a b m X).testBit j = true ↔ j % b < a ∧ j < b * 2 ^ m ∧ X.testBit (a * (j / b) + j % b) = true := by
  have go : ∀ k ≤ m, ∀ Y, (∀ j, Y.testBit j = true ↔ j % (b * 2 ^ k) < a * 2 ^ k ∧ j < b * 2 ^ m ∧ X.testBit (a * 2 ^ k * (j / (b * 2 ^ k)) + j % (b * 2 ^ k)) = true) →
      ∀ j, (Nat.rec (motive := fun _ => ℕ → ℕ) (fun X => X) (fun k ih X => ih (Nat.land (Nat.lor X (Nat.shiftLeft X (Nat.shiftLeft (Nat.sub b a) k))) (msk a b m k))) k Y : ℕ).testBit j = true ↔
        j % b < a ∧ j < b * 2 ^ m ∧ X.testBit (a * (j / b) + j % b) = true := by
    intro k
    induction k with
    | zero => intro _ Y h j; simpa using h j
    | succ k ih =>
      intro hk Y h
      refine ih (by omega) _ fun j => ?_
      show ((Y ||| Y <<< ((b - a) <<< k)) &&& msk a b m k).testBit j = true ↔ _
      have p : 0 < 2 ^ k := pow_pos (by norm_num) k
      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.and_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_iff, msk_bit a0 (by omega), h, h, Nat.shiftLeft_eq,
        Nat.sub_mul, mul_assoc b, ← pow_add, show k + (m - k) = m by omega]
      have e1 : b * 2 ^ (k + 1) = 2 * (b * 2 ^ k) := by rw [pow_succ]; ring
      have e2 : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ]; ring
      rw [e1, e2]
      have A0 : 0 < a * 2 ^ k := Nat.mul_pos a0 p
      have AB : 2 * (a * 2 ^ k) ≤ b * 2 ^ k := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ ab
      generalize b * 2 ^ m = M
      generalize a * 2 ^ k = A at *
      generalize b * 2 ^ k = B at *
      have B0 : 0 < B := by omega
      obtain ⟨p, e, r, rfl, he, hr⟩ : ∃ p e r, j = 2 * B * p + (B * e + r) ∧ e < 2 ∧ r < B := by
        refine ⟨j / B / 2, j / B % 2, j % B, ?_, Nat.mod_lt _ (by norm_num), Nat.mod_lt _ B0⟩
        have h1 := Nat.div_add_mod j B
        have h2 := Nat.div_add_mod (j / B) 2
        calc j = B * (j / B) + j % B := h1.symm
          _ = B * (2 * (j / B / 2) + j / B % 2) + j % B := by rw [h2]
          _ = _ := by ring
      have m1 : (2 * B * p + (B * e + r)) % B = r := by
        rw [show 2 * B * p + (B * e + r) = B * (2 * p + e) + r by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      have d1 : (2 * B * p + (B * e + r)) / B = 2 * p + e := by
        rw [show 2 * B * p + (B * e + r) = B * (2 * p + e) + r by ring, Nat.mul_add_div B0, Nat.div_eq_of_lt hr, add_zero]
      have lt2 : B * e + r < 2 * B := by interval_cases e <;> omega
      have m2 : (2 * B * p + (B * e + r)) % (2 * B) = B * e + r := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt lt2]
      have d2 : (2 * B * p + (B * e + r)) / (2 * B) = p := by rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt lt2, add_zero]
      rw [m1, d1, m2, d2]
      interval_cases e
      · -- the lower half stays
        simp only [mul_zero, zero_add, add_zero]
        rw [show A * (2 * p) + r = 2 * A * p + r by ring]
        constructor
        · rintro ⟨⟨-, h1, h2⟩ | ⟨h0, h1, -⟩, h4, h5⟩
          · exact ⟨h4, h1, h2⟩
          · exfalso
            rcases Nat.eq_zero_or_pos p with rfl | hp
            · simp only [mul_zero, zero_add] at h0; omega
            · obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
              rw [show 2 * B * (q + 1) + r - (B - A) = 2 * B * q + (B + A + r) by rw [show 2 * B * (q + 1) = 2 * B * q + 2 * B by ring]; omega, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)] at h1
              omega
        · rintro ⟨h1, h2, h3⟩
          exact ⟨Or.inl ⟨by omega, h2, h3⟩, h1, h2⟩
      · simp only [mul_one]
        have s1 : 2 * B * p + (B + r) - (B - A) = 2 * B * p + (A + r) := by omega
        constructor
        · rintro ⟨⟨h0, -⟩ | ⟨-, h1, h2, h3⟩, h4, h5⟩
          · omega
          · refine ⟨h4, h5, ?_⟩
            rw [s1, Nat.mul_add_mod, Nat.mod_eq_of_lt (show A + r < 2 * B by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show A + r < 2 * B by omega), add_zero] at h3
            rwa [show A * (2 * p + 1) + r = 2 * A * p + (A + r) by ring]
        · rintro ⟨h1, h2, h3⟩
          refine ⟨Or.inr ⟨by omega, ?_⟩, h1, h2⟩
          rw [s1, Nat.mul_add_mod, Nat.mod_eq_of_lt (show A + r < 2 * B by omega), Nat.mul_add_div (by omega), Nat.div_eq_of_lt (show A + r < 2 * B by omega), add_zero]
          exact ⟨by omega, by omega, by rwa [show A * (2 * p + 1) + r = 2 * A * p + (A + r) by ring] at h3⟩
  refine go m le_rfl X (fun j => ?_) j
  have p : 0 < 2 ^ m := pow_pos (by norm_num) m
  constructor
  · intro h
    have lt : j < a * 2 ^ m := by
      by_contra k
      rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp k)))] at h
      exact Bool.false_ne_true h
    have lt' : j < b * 2 ^ m := lt.trans_le (Nat.mul_le_mul_right _ (by omega))
    rw [Nat.mod_eq_of_lt lt', Nat.div_eq_of_lt lt', mul_zero, zero_add]
    exact ⟨lt, lt', h⟩
  · rintro ⟨-, h2, h3⟩
    rwa [Nat.mod_eq_of_lt h2, Nat.div_eq_of_lt h2, mul_zero, zero_add] at h3

/-! ## Bytes -/

theorem byt_bit (w p c : ℕ) : (byt w p).testBit c = (decide (c < 8) && w.testBit (8 * p + c)) := by
  unfold byt
  rw [← pow8, show 256 = 2 ^ 8 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm c]

theorem byt_ext {w v p : ℕ} (h : ∀ c < 8, w.testBit (8 * p + c) = v.testBit (8 * p + c)) : byt w p = byt v p := by
  apply Nat.eq_of_testBit_eq
  intro c
  rw [byt_bit, byt_bit]
  by_cases l : c < 8
  · rw [h c l]
  · simp [l]

theorem byt_or (w v p : ℕ) : byt (w ||| v) p = byt w p ||| byt v p := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [Nat.testBit_or, byt_bit, byt_bit, byt_bit, Nat.testBit_or]; cases decide (c < 8) <;> simp
theorem byt_and (w v p : ℕ) : byt (w &&& v) p = byt w p &&& byt v p := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [Nat.testBit_and, byt_bit, byt_bit, byt_bit, Nat.testBit_and]; cases decide (c < 8) <;> simp

theorem div_step (w p : ℕ) : w / 256 ^ (p + 1) = w / 256 ^ p / 256 := by rw [pow_succ, Nat.div_div_eq_div_mul]

/-- a sum without carry -/
theorem byt_sum {w v : ℕ} (h : ∀ p, byt w p + byt v p < 256) (p : ℕ) : byt (w + v) p = byt w p + byt v p := by
  have d : ∀ p, (w + v) / 256 ^ p = w / 256 ^ p + v / 256 ^ p := by
    intro p
    induction p with
    | zero => simp
    | succ p ih => have := h p; unfold byt at this; rw [div_step, div_step, div_step, ih]; omega
  have := h p; unfold byt at this ⊢; rw [d]; omega
/-- a difference without carry -/
theorem byt_dif {w v : ℕ} (h : ∀ p, byt v p ≤ byt w p) (p : ℕ) : byt (w - v) p = byt w p - byt v p := by
  have d : ∀ p, v / 256 ^ p ≤ w / 256 ^ p ∧ (w - v) / 256 ^ p = w / 256 ^ p - v / 256 ^ p := by
    have le : v ≤ w := by
      by_contra k
      have k := not_le.mp k
      have all : ∀ n p, v / 256 ^ p < 256 ^ n → w / 256 ^ p < 256 ^ n → v / 256 ^ p ≤ w / 256 ^ p := by
        intro n
        induction n with
        | zero => intro p h1 _; simp at h1; rw [Nat.div_eq_of_lt h1]; exact Nat.zero_le _
        | succ n ih =>
          intro p h1 h2
          have := ih (p + 1) (by rw [div_step]; exact Nat.div_lt_of_lt_mul (by rw [pow_succ] at h1; linarith)) (by rw [div_step]; exact Nat.div_lt_of_lt_mul (by rw [pow_succ] at h2; linarith))
          rw [div_step, div_step] at this
          have hp := h p; unfold byt at hp; omega
      have := all v 0 (by simpa using Nat.lt_pow_self (by norm_num)) (by simpa using k.trans (Nat.lt_pow_self (by norm_num)))
      simp at this; omega
    intro p
    induction p with
    | zero => simpa using le
    | succ p ih => have := h p; unfold byt at this; rw [div_step, div_step, div_step, ih.2]; have := ih.1; omega
  have := h p; have k := d p; unfold byt at this ⊢; rw [k.2]; have := k.1; omega
/-- a multiple without carry -/
theorem byt_mul {w a : ℕ} (h : ∀ p, a * byt w p < 256) (p : ℕ) : byt (a * w) p = a * byt w p := by
  have e : ∀ x, a * x = 256 * (a * (x / 256)) + a * (x % 256) := fun x => by
    conv_lhs => rw [← Nat.div_add_mod x 256]
    ring
  have d : ∀ p, a * w / 256 ^ p = a * (w / 256 ^ p) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have := h p; unfold byt at this; rw [div_step, div_step, ih, e]; omega
  have := h p; unfold byt at this ⊢; rw [d, e]; omega

/-! ## Digits to any base -/
theorem dig_div {B w v : ℕ} (h : ∀ p, w / B ^ p % B + v / B ^ p % B < B) (p : ℕ) : (w + v) / B ^ p = w / B ^ p + v / B ^ p := by
  induction p with
  | zero => simp
  | succ p ih => rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih, Nat.add_div_eq_of_add_mod_lt (h p)]
theorem dig_sum {B w v : ℕ} (h : ∀ p, w / B ^ p % B + v / B ^ p % B < B) (p : ℕ) : (w + v) / B ^ p % B = w / B ^ p % B + v / B ^ p % B := by
  rw [dig_div h, Nat.add_mod_of_add_mod_lt (h p)]
theorem dig_mul {B w a : ℕ} (B0 : 0 < B) (h : ∀ p, a * (w / B ^ p % B) < B) (p : ℕ) : a * w / B ^ p % B = a * (w / B ^ p % B) := by
  have e : ∀ x, a * x = B * (a * (x / B)) + a * (x % B) := fun x => by
    conv_lhs => rw [← Nat.div_add_mod x B]
    ring
  have d : ∀ p, a * w / B ^ p = a * (w / B ^ p) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih => rw [pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ih, e, Nat.mul_add_div B0, Nat.div_eq_of_lt (h p), add_zero]
  rw [d, e, Nat.mul_add_mod, Nat.mod_eq_of_lt (h p)]

end Tammes.Lane.Rec
