import Tammes.TayRd

/-! # The numbers of the tail are upper bounds (worker B)
`Ub n x`: the integer `n` is an upper bound of `x ≥ 0` in units `2^-64`. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

/-- `1/√(1 - q)` by its Taylor polynomial of degree 4 and a geometric remainder -/
theorem isq_ub {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    (√(1 - q))⁻¹ ≤ 1 + q / 2 + 3 / 8 * q ^ 2 + q ^ 3 * (80 + 70 * q + 63 * q ^ 2 * (1 - q)⁻¹) / 256 := by
  have p : 0 < 1 - q := by linarith
  have i0 := inv_pos.mpr p
  have e : (1 - q) * (1 - q)⁻¹ = 1 := mul_inv_cancel₀ p.ne'
  generalize (1 - q)⁻¹ = r at *
  have U0 : 0 < 1 + q / 2 + 3 / 8 * q ^ 2 + q ^ 3 * (80 + 70 * q + 63 * q ^ 2 * r) / 256 := by positivity
  rw [inv_le_comm₀ (Real.sqrt_pos.mpr p) U0]
  refine Real.le_sqrt_of_sq_le ?_
  have k : (1 + q / 2 + 3 / 8 * q ^ 2 + q ^ 3 * (80 + 70 * q + 63 * q ^ 2 * r) / 256) ^ 2 * (1 - q)
      = 1 + (21 / 512 * q ^ 6 + 27 / 512 * q ^ 7 + 945 / 16384 * q ^ 8 + 245 / 4096 * q ^ 9) + (63 / 256) ^ 2 * q ^ 10 * r := by
    linear_combination (63 / 128 * (1 + q / 2 + 3 / 8 * q ^ 2 + 5 / 16 * q ^ 3 + 35 / 128 * q ^ 4) * q ^ 5 + (63 / 256) ^ 2 * q ^ 10 * r) * e
  have k1 : 1 ≤ (1 - q) * (1 + q / 2 + 3 / 8 * q ^ 2 + q ^ 3 * (80 + 70 * q + 63 * q ^ 2 * r) / 256) ^ 2 := by
    rw [mul_comm, k]; have : 0 ≤ (21 / 512 * q ^ 6 + 27 / 512 * q ^ 7 + 945 / 16384 * q ^ 8 + 245 / 4096 * q ^ 9) + (63 / 256) ^ 2 * q ^ 10 * r := by positivity
    linarith
  rw [inv_pow]; exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr k1

/-- `n` is an upper bound of `x` in units `2^-64` -/
def Ub (n : ℕ) (x : ℝ) : Prop := 0 ≤ x ∧ x * 2 ^ 64 ≤ n
theorem Ub.add {m n : ℕ} {x y : ℝ} (h : Ub m x) (k : Ub n y) : Ub (Nat.add m n) (x + y) := ⟨add_nonneg h.1 k.1, by rw [show Nat.add m n = m + n from rfl]; push_cast; linarith [h.2, k.2]⟩
theorem Ub.nat {m : ℕ} {x : ℝ} (c : ℕ) (h : Ub m x) : Ub (Nat.mul c m) (c * x) := ⟨mul_nonneg (Nat.cast_nonneg _) h.1, by
  rw [show Nat.mul c m = c * m from rfl]; push_cast; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg _)⟩
theorem Ub.le {m : ℕ} {x y : ℝ} (h : Ub m x) (y0 : 0 ≤ y) (k : y ≤ x) : Ub m y := ⟨y0, (mul_le_mul_of_nonneg_right k (by positivity)).trans h.2⟩
theorem Ub.one : Ub one 1 := ⟨zero_le_one, by rw [show TayK.one = 2 ^ 64 from rfl]; push_cast; linarith⟩
/-- rounding up of a shifted number -/
theorem us_real (x n : ℕ) : (x : ℝ) / 2 ^ n ≤ (us x n : ℕ) := by
  have e : us x n = x / 2 ^ n + 1 := by unfold us; rw [shr_eq]
  have := Nat.lt_div_mul_add (a := x) (Nat.two_pow_pos n)
  rw [div_le_iff₀ (by positivity), e]; exact_mod_cast (by rw [add_mul, one_mul]; exact this.le : x ≤ (x / 2 ^ n + 1) * 2 ^ n)
theorem Ub.us {x n : ℕ} {y : ℝ} (y0 : 0 ≤ y) (h : y * 2 ^ (64 + n) ≤ x) : Ub (us x n) y := ⟨y0, le_trans (by rw [le_div_iff₀ (by positivity), mul_assoc, ← pow_add]; exact h) (us_real x n)⟩
theorem Ub.mu {m n : ℕ} {x y : ℝ} (h : Ub m x) (k : Ub n y) : Ub (mu m n) (x * y) := Ub.us (n := 64) (mul_nonneg h.1 k.1) (by
  rw [show Nat.mul m n = m * n from rfl]; push_cast
  calc x * y * 2 ^ (64 + 64) = (x * 2 ^ 64) * (y * 2 ^ 64) := by ring
    _ ≤ _ := mul_le_mul h.2 k.2 (mul_nonneg k.1 (by positivity)) (Nat.cast_nonneg _))
/-- a product with a radius in units `2^-56` -/
theorem Ub.rad {m X : ℕ} {x y : ℝ} (h : Ub m x) (y0 : 0 ≤ y) (hy : y * 2 ^ 56 ≤ X) : Ub (TayK.us (Nat.mul m X) 56) (x * y) := Ub.us (mul_nonneg h.1 y0) (by
  rw [show Nat.mul m X = m * X from rfl]; push_cast
  calc x * y * 2 ^ (64 + 56) = (x * 2 ^ 64) * (y * 2 ^ 56) := by ring
    _ ≤ _ := mul_le_mul h.2 hy (mul_nonneg y0 (by positivity)) (Nat.cast_nonneg _))
/-- `1 / (1 - p)` -/
theorem Ub.inv {m : ℕ} {p : ℝ} (h : Ub m p) (hm : m < TayK.one) : Ub (Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one m)) 1) (1 - p)⁻¹ := by
  have o1 : TayK.one = 2 ^ 64 := rfl
  have e : Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one m)) 1 = 2 ^ 128 / (2 ^ 64 - m) + 1 := by rw [o1]; rfl
  rw [o1] at hm
  have hm' : (m:ℝ) < 2 ^ 64 := by exact_mod_cast hm
  have p1 : p * 2 ^ 64 < 2 ^ 64 := lt_of_le_of_lt h.2 hm'
  have p2 : 0 < 1 - p := by nlinarith
  refine ⟨(inv_pos.mpr p2).le, ?_⟩
  rw [e]
  have d : 0 < 2 ^ 64 - m := by omega
  have := (Nat.lt_div_mul_add (a := 2 ^ 128) d).le
  have r : (2:ℝ) ^ 128 ≤ ((2 ^ 128 / (2 ^ 64 - m) : ℕ) + 1) * (2 ^ 64 - m) := by
    have : ((2 ^ 128 : ℕ) : ℝ) ≤ ((2 ^ 128 / (2 ^ 64 - m) * (2 ^ 64 - m) + (2 ^ 64 - m) : ℕ) : ℝ) := by exact_mod_cast this
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hm.le] at this; push_cast at this ⊢; linarith
  push_cast at r ⊢
  generalize ((2 ^ 128 / (2 ^ 64 - m) : ℕ) : ℝ) = q at *
  rw [inv_mul_le_iff₀ p2]
  have d' : (0:ℝ) < 2 ^ 64 - m := by linarith
  have k : (2:ℝ) ^ 64 - m ≤ (1 - p) * 2 ^ 64 := by linarith [h.2]
  have q0 : 0 < q + 1 := by by_contra c; push Not at c; nlinarith
  have : (2:ℝ) ^ 128 ≤ (q + 1) * ((1 - p) * 2 ^ 64) := r.trans (mul_le_mul_of_nonneg_left k q0.le)
  have e2 : (2:ℝ) ^ 128 = 2 ^ 64 * 2 ^ 64 := by norm_num
  rw [e2] at this
  nlinarith

end Tammes.TayK
