import Tammes.CertRowLane
import Tammes.CubK
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # The operations of `CubK` on numbers with fields of 96 bits

`L n f` is the number with the fields `f 0, ..., f (n-1)`. Every operation of the kernel part is described field by field. -/

namespace Tammes.Cub
open CertK.Row Finset

abbrev L (n : ℕ) (f : ℕ → ℕ) : ℕ := lan 96 n f

theorem nadd (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nmul (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nland (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem npow (a b : ℕ) : Nat.pow a b = a ^ b := rfl
theorem ndiv (a b : ℕ) : Nat.div a b = a / b := rfl
theorem nmod (a b : ℕ) : Nat.mod a b = a % b := rfl

theorem lan_split {b : ℕ} : ∀ (n m : ℕ) (f : ℕ → ℕ), lan b (n + m) f = lan b n f + 2 ^ (b * n) * lan b m fun i => f (i + n)
  | 0, m, f => by simp [lan]
  | n + 1, m, f => by
    rw [show n + 1 + m = (n + m) + 1 by omega]
    show f 0 + 2 ^ b * lan b (n + m) _ = (f 0 + 2 ^ b * lan b n _) + _
    rw [lan_split n m, show b * (n + 1) = b + b * n by ring, pow_add, mul_add, ← add_assoc, mul_assoc]
    simp only [add_assoc]
theorem lan_lt {b : ℕ} : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ b) → lan b n f < 2 ^ (b * n)
  | 0, _, _ => by simp [lan]
  | n + 1, f, h => by
    have h0 := h 0 (by omega)
    have := lan_lt (n := n) (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    show f 0 + 2 ^ b * lan b n _ < _
    rw [show b * (n + 1) = b + b * n by ring, pow_add]
    calc f 0 + 2 ^ b * lan b n _ < 2 ^ b + 2 ^ b * lan b n (fun i => f (i + 1)) := by omega
      _ = 2 ^ b * (lan b n (fun i => f (i + 1)) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
theorem lan_zero {b : ℕ} : ∀ (n : ℕ), lan b n (fun _ => 0) = 0
  | 0 => rfl
  | n + 1 => by show 0 + 2 ^ b * lan b n (fun _ => 0) = 0; rw [lan_zero n]; simp

section
variable {n m : ℕ} {f g : ℕ → ℕ}

theorem lo_eq (h : ∀ i < n, f i < 2 ^ 96) (hm : n ≤ m) : lo n (L m f) = L n f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold lo
  rw [nland, nsub, npow, nmul, Nat.and_two_pow_sub_one_eq_mod, L, lan_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lan_lt h)]
theorem dr_eq (h : ∀ i < n, f i < 2 ^ 96) (hm : n ≤ m) : dr n (L m f) = L (m - n) fun i => f (i + n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  unfold dr
  rw [nshr, nmul, Nat.shiftRight_eq_div_pow, L, lan_split, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (lan_lt h), zero_add, Nat.add_sub_cancel_left]
/-- fields above the number are zero -/
theorem ext_eq (hm : n ≤ m) : L n f = L m fun i => if i < n then f i else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [L, L, lan_split n k, lan_congr (n := k) (g := fun _ => 0) (fun i _ => by simp), lan_zero, mul_zero, add_zero]
  exact lan_congr fun i hi => by simp [hi]
theorem dr_eq' (h : ∀ i < n, f i < 2 ^ 96) (hm : n ≤ m) : dr n (L m f) = L m fun i => if i + n < m then f (i + n) else 0 := by
  rw [dr_eq h hm, ext_eq (Nat.sub_le m n)]
  exact lan_congr fun i hi => by simp only [show i < m - n ↔ i + n < m by omega]
theorem up_eq : up n (L m f) = L (n + m) fun i => if i < n then 0 else f (i - n) := by
  unfold up
  rw [nshl, nmul, Nat.shiftLeft_eq, L, L, lan_split n m, lan_congr (n := n) (g := fun _ => 0) (fun i hi => by simp [hi]), lan_zero, zero_add, mul_comm]
  congr 1; exact lan_congr fun i _ => by simp
theorem add_eq : Nat.add (L n f) (L n g) = L n fun i => f i + g i := lan_add n f g
theorem mul_eq (c : ℕ) : Nat.mul c (L n f) = L n fun i => c * f i := lan_mul c n f
theorem sub_eq (h : ∀ i < n, g i ≤ f i) : Nat.sub (L n f) (L n g) = L n fun i => f i - g i := lan_sub h
theorem and_eq (hf : ∀ i < n, f i < 2 ^ 96) (hg : ∀ i < n, g i < 2 ^ 96) : Nat.land (L n f) (L n g) = L n fun i => f i &&& g i := by
  rw [nland, L, L, lan_and _ hg]
  refine lan_congr fun i hi => ?_
  have e : ∀ x y : ℕ, y < 2 ^ 96 → x &&& y = (x % 2 ^ 96) &&& y := fun x y hy => by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
    by_cases hj : j < 96
    · simp [hj]
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) (not_lt.mp hj)))]; simp
  rw [e _ _ (hg i hi), lan_get hf hi]
theorem ones_mul {b : ℕ} : ∀ n : ℕ, lan b n (fun _ => 1) * (2 ^ b - 1) = 2 ^ (b * n) - 1
  | 0 => by simp [lan]
  | n + 1 => by
    show (1 + 2 ^ b * lan b n fun _ => 1) * _ = _
    have h := ones_mul (b := b) n
    obtain ⟨p, hp⟩ : ∃ p, 2 ^ b = p + 1 := ⟨2 ^ b - 1, by have := Nat.two_pow_pos b; omega⟩
    obtain ⟨q, hq⟩ : ∃ q, 2 ^ (b * n) = q + 1 := ⟨2 ^ (b * n) - 1, by have := Nat.two_pow_pos (b * n); omega⟩
    rw [show b * (n + 1) = b + b * n by ring, pow_add, add_mul, mul_assoc, h, hq, hp]
    simp only [Nat.add_sub_cancel]
    rw [show (p + 1) * (q + 1) = 1 * p + (p + 1) * q + 1 by ring, Nat.add_sub_cancel]
theorem on_eq (n : ℕ) : on n = L n fun _ => 1 := by
  unfold on
  rw [ndiv, nsub, npow, nmul, show (79228162514264337593543950335 : ℕ) = 2 ^ 96 - 1 by norm_num, ← ones_mul]
  exact Nat.mul_div_cancel _ (by norm_num)
theorem hi_eq (n : ℕ) : hi n = L n fun _ => 2 ^ 95 := by
  unfold hi; rw [on_eq, mul_eq]; exact lan_congr fun i _ => by norm_num

/-- the larger bit pattern selects `f - g` where `g ≤ f` -/
theorem rl_eq (hf : ∀ i < n, f i < 2 ^ 95) (hg : ∀ i < n, g i < 2 ^ 95) : rl n (L n f) (L n g) = L n fun i => f i - g i := by
  have two : (2:ℕ) ^ 96 = 2 * 2 ^ 95 := by norm_num
  have pos : 0 < (2:ℕ) ^ 95 := by positivity
  unfold rl keep' keep
  rw [hi_eq, add_eq, sub_eq fun i hi => by have := hg i hi; omega]
  have c : Nat.land (L n fun i => f i + 2 ^ 95 - g i) (L n fun _ => 2 ^ 95) = L n fun i => 2 ^ 95 * if g i ≤ f i then 1 else 0 := by
    rw [and_eq (fun i hi => by have := hf i hi; omega) fun i _ => by omega]
    refine lan_congr fun i hi => ?_
    have h1 := hf i hi
    have h2 := hg i hi
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : g i ≤ f i
    · have : (f i + 2 ^ 95 - g i) / 2 ^ 95 = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      rw [this, if_pos h]; simp
    · rw [Nat.div_eq_of_lt (by omega), if_neg h]; simp
  rw [c]
  have s : Nat.shiftRight (L n fun i => 2 ^ 95 * if g i ≤ f i then 1 else 0) 95 = L n fun i => if g i ≤ f i then 1 else 0 := by
    rw [L, L, ← lan_mul, nshr, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ pos]
  rw [s, sub_eq fun i _ => Nat.le_mul_of_pos_left _ pos, and_eq (fun i hi => by have := hf i hi; omega) fun i _ => by split <;> omega]
  refine lan_congr fun i hi => ?_
  have h1 := hf i hi
  have h2 := hg i hi
  by_cases h : g i ≤ f i
  · rw [if_pos h, mul_one, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  · rw [if_neg h, mul_zero, Nat.zero_sub, Nat.and_zero]; omega
theorem mn_eq (hf : ∀ i < n, f i < 2 ^ 95) (hg : ∀ i < n, g i < 2 ^ 95) : mn n (L n f) (L n g) = L n fun i => min (f i) (g i) := by
  unfold mn; rw [rl_eq hf hg, sub_eq fun i _ => Nat.sub_le _ _]; exact lan_congr fun i _ => by omega
theorem mx_eq (hf : ∀ i < n, f i < 2 ^ 95) (hg : ∀ i < n, g i < 2 ^ 95) : mx n (L n f) (L n g) = L n fun i => max (f i) (g i) := by
  unfold mx; rw [rl_eq hf hg, add_eq]; exact lan_congr fun i _ => by omega
theorem hm_eq (hf : ∀ i < 2 * n, f i < 2 ^ 95) : hm n (L (2 * n) f) = L n fun i => min (f i) (f (i + n)) := by
  unfold hm
  have h96 : ∀ i < n, f i < 2 ^ 96 := fun i hi => lt_trans (hf i (by omega)) (by norm_num)
  rw [lo_eq h96 (by omega), dr_eq h96 (by omega), show 2 * n - n = n by omega, mn_eq (fun i hi => hf i (by omega)) fun i hi => hf (i + n) (by omega)]
theorem fo_eq (hf : ∀ i < n, f i < 2 ^ 96) (hm : n ≤ m) (h2 : m ≤ 2 * n) : fo n (L m f) = L n fun i => f i + if i + n < m then f (i + n) else 0 := by
  unfold fo
  rw [lo_eq hf hm, dr_eq hf hm, ext_eq (show m - n ≤ n by omega), add_eq]
  exact lan_congr fun i _ => by simp only [show i < m - n ↔ i + n < m by omega]
end
end Tammes.Cub
