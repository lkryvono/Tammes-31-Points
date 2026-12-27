import Tammes.TayPass

/-! # Rounding and packing (worker B)
`fin_dg`: 64 fields of 256 bits become 64 fields of 96 bits. -/

noncomputable section
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

theorem P_cat (w n m : ℕ) (f g : ℕ → ℕ) : P w n f + 2 ^ (w * n) * P w m g = P w (n + m) fun i => if i < n then f i else g (i - n) := by
  unfold P; rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by beta_reduce; rw [if_pos (Finset.mem_range.mp hi)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    beta_reduce; rw [if_neg (by omega), Nat.add_sub_cancel_left, mul_add, pow_add]; ring

theorem rd_eq {z : ℕ → ℕ} (h : ∀ i < 64, z i < 2 ^ 256) : rd (P 256 64 z) = P 256 64 fun i => z i / 2 ^ 176 := by
  have e : rd (P 256 64 z) = Nat.land (P 256 64 z / 2 ^ 176) (rep 256 64 (msk 80)) := by unfold rd; rw [shr_eq]
  rw [e, land_rep (by norm_num) (by rw [msk_eq]; norm_num)]
  refine P_congr fun i hi => ?_
  rw [land_msk, dg_shr (by norm_num), dg_P h i hi]
  exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact h i hi))

/-- halving the distance, starting from fields of 96 bits -/
theorem cmp_step (n : ℕ) {f : ℕ → ℕ} (h : ∀ i < 2 * n, f i < 2 ^ 96) (j : ℕ) (hj : 0 < j) (k : ℕ) (hk : k * 2 * j = n * 2) :
    cmp j k (P (256 * j) (2 * k) fun i => P 96 j fun r => f (j * i + r)) = P (256 * (2 * j)) k fun i => P 96 (2 * j) fun r => f (2 * j * i + r) := by
  rw [cmp_P hj fun i hi => P_lt fun r hr => h _ (by
    have : j * i + r < j * (i + 1) := by rw [mul_add, mul_one]; omega
    have : j * (i + 1) ≤ j * (2 * k) := Nat.mul_le_mul_left _ hi
    have : j * (2 * k) = 2 * n := by rw [mul_comm 2 n, ← hk]; ring
    omega), show 256 * (2 * j) = 512 * j by ring]
  refine P_congr fun i _ => ?_
  rw [P_cat, ← two_mul]
  refine P_congr fun r _ => ?_
  split
  · congr 1; ring
  · congr 1; rw [mul_add, mul_one]; have : j * (2 * i) = 2 * j * i := by ring
    omega

theorem fin_eq {z : ℕ → ℕ} (h : ∀ i < 64, z i < 2 ^ 256) : fin (P 256 64 z) = P 96 64 fun i => z i / 2 ^ 176 % 2 ^ 50 := by
  have e : Nat.land (rd (P 256 64 z)) (rep 256 64 (msk 50)) = P (256 * 1) (2 * 32) fun i => P 96 1 fun r => (fun i => z i / 2 ^ 176 % 2 ^ 50) (1 * i + r) := by
    rw [rd_eq h, land_rep (by norm_num) (by rw [msk_eq]; norm_num)]
    refine P_congr fun i hi => ?_
    rw [land_msk, dg_P (fun i hi => lt_of_le_of_lt (Nat.div_le_self _ _) (h i hi)) i hi, P_succ, P_zero]; simp
  have l : ∀ i < 2 * 32, (fun i => z i / 2 ^ 176 % 2 ^ 50) i < 2 ^ 96 := fun i _ => (Nat.mod_lt _ (by norm_num)).trans (by norm_num)
  unfold fin
  rw [e, cmp_step 32 l 1 (by norm_num) 32 (by norm_num)]
  rw [show 2 * 1 = 2 from rfl, show P (256 * 2) 32 = P (256 * 2) (2 * 16) from rfl, cmp_step 32 l 2 (by norm_num) 16 (by norm_num)]
  rw [show 2 * 2 = 4 from rfl, show P (256 * 4) 16 = P (256 * 4) (2 * 8) from rfl, cmp_step 32 l 4 (by norm_num) 8 (by norm_num)]
  rw [show 2 * 4 = 8 from rfl, show P (256 * 8) 8 = P (256 * 8) (2 * 4) from rfl, cmp_step 32 l 8 (by norm_num) 4 (by norm_num)]
  rw [show 2 * 8 = 16 from rfl, show P (256 * 16) 4 = P (256 * 16) (2 * 2) from rfl, cmp_step 32 l 16 (by norm_num) 2 (by norm_num)]
  rw [show 2 * 16 = 32 from rfl, show P (256 * 32) 2 = P (256 * 32) (2 * 1) from rfl, cmp_step 32 l 32 (by norm_num) 1 (by norm_num)]
  rw [P_succ, P_zero]; simp

/-- **the rounded field**, `v` = the exact value in units `2^-176` of the table unit -/
theorem fin_dg {z : ℕ → ℕ} (h : ∀ i < 64, z i < 2 ^ 256) (ok : fok (P 256 64 z) = true) {i : ℕ} (hi : i < 64) {v : ℤ} (hv : (z i : ℤ) = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 + v) :
    dg 96 (fin (P 256 64 z)) i < 2 ^ 50 ∧ |(((dg 96 (fin (P 256 64 z)) i : ℤ) - 2 ^ 49 : ℤ) : ℝ) - (v : ℝ) / 2 ^ 176| ≤ 1 / 2 := by
  have l : ∀ i < 64, z i / 2 ^ 176 < 2 ^ 256 := fun i hi => lt_of_le_of_lt (Nat.div_le_self _ _) (h i hi)
  have t : P 256 64 (fun i => Nat.land (z i / 2 ^ 176) (msk 80 - msk 50)) = P 256 64 fun _ => 2 ^ 79 := by
    have k : Nat.land (rd (P 256 64 z)) (rep 256 64 (msk 80 - msk 50)) = rep 256 64 (2 ^ 79) := Nat.eq_of_beq_eq_true ok
    rw [rd_eq h, land_rep (by norm_num) (by rw [msk_eq, msk_eq]; norm_num), rep_eq (by norm_num)] at k
    rw [← k]; exact P_congr fun i hi => by rw [dg_P l i hi]
  have g : Nat.land (z i / 2 ^ 176) (msk 80 - msk 50) = 2 ^ 79 := by
    have k := congrArg (fun x => dg 256 x i) t
    have lb : ∀ i < 64, Nat.land (z i / 2 ^ 176) (msk 80 - msk 50) < 2 ^ 256 := fun i _ => by
      have a : Nat.land (z i / 2 ^ 176) (msk 80 - msk 50) ≤ msk 80 - msk 50 := Nat.and_le_right
      exact lt_of_le_of_lt a (by rw [msk_eq, msk_eq]; norm_num)
    have rb : ∀ i < 64, (fun _ : ℕ => 2 ^ 79) i < 2 ^ 256 := fun i _ => by norm_num
    have e1 := dg_P lb i hi; have e2 := dg_P rb i hi
    exact e1.symm.trans (k.trans e2)
  rw [fin_eq h, dg_P (fun i _ => (Nat.mod_lt _ (by norm_num)).trans (by norm_num)) i hi]
  refine ⟨Nat.mod_lt _ (by norm_num), ?_⟩
  have zi := h i hi
  generalize z i = y at *
  have b : y / 2 ^ 176 < 2 ^ 80 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact zi)
  -- the high part of the field is `2^79`
  have s : y / 2 ^ 176 = 2 ^ 79 + y / 2 ^ 176 % 2 ^ 50 := by
    generalize y / 2 ^ 176 = q at *
    have m : msk 80 - msk 50 = (2 ^ 30 - 1) * 2 ^ 50 := by rw [msk_eq, msk_eq]; norm_num
    have k := land_low (x := q) (c := 30) (s := 50) (w := 80) (by norm_num)
    rw [Nat.mod_eq_of_lt b, ← m, g] at k
    have : q / 2 ^ 50 % 2 ^ 30 = 2 ^ 29 := Nat.eq_of_mul_eq_mul_right (show 0 < 2 ^ 50 by norm_num) (by rw [← k]; norm_num)
    omega
  have d1 := Nat.div_add_mod y (2 ^ 176); have d2 := Nat.mod_lt y (show 0 < 2 ^ 176 by norm_num)
  generalize y / 2 ^ 176 % 2 ^ 50 = t at *
  rw [s] at d1
  generalize y % 2 ^ 176 = r at *
  have hv' : ((2:ℝ) ^ 176 * (2 ^ 79 + t) + r) = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 + v := by
    have : ((2:ℤ) ^ 176 * (2 ^ 79 + t) + r) = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 + v := by rw [← hv, ← d1]; push_cast; ring
    exact_mod_cast this
  have e : ((((t : ℕ) : ℤ) - 2 ^ 49 : ℤ) : ℝ) - (v : ℝ) / 2 ^ 176 = (2 ^ 175 - r) / 2 ^ 176 := by
    have : (v : ℝ) = 2 ^ 176 * (2 ^ 79 + t) + r - (2 ^ 255 + 2 ^ 225 + 2 ^ 175) := by linarith
    rw [this]; push_cast; field_simp; ring
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have r1 : (r:ℝ) < 2 ^ 176 := by exact_mod_cast d2
  rw [e, abs_le]; constructor
  · rw [le_div_iff₀ (by positivity)]; linarith [show (2:ℝ) ^ 176 = 2 * 2 ^ 175 by norm_num]
  · rw [div_le_iff₀ (by positivity)]; linarith [show (2:ℝ) ^ 176 = 2 * 2 ^ 175 by norm_num]

end Tammes.TayK
