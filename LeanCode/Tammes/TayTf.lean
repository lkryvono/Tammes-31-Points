import Tammes.TayTl

/-! # The numbers `aux`, `face` and the seven factors of the tail (worker B) -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

/-- casts of sums, products and powers, powers of 2 stay as they are -/
macro "cst" : tactic => `(tactic| simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one])

theorem isq_lb {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) : 1 + q / 2 + 3 / 8 * q ^ 2 ≤ (√(1 - q))⁻¹ := by
  have p : 0 < 1 - q := by linarith
  have U0 : 0 < 1 + q / 2 + 3 / 8 * q ^ 2 := by positivity
  rw [le_inv_comm₀ U0 (Real.sqrt_pos.mpr p), Real.sqrt_le_left (inv_pos.mpr U0).le, inv_pow, le_inv_comm₀ p (by positivity)]
  have k : (1 - q) * (1 + q / 2 + 3 / 8 * q ^ 2) ^ 2 = 1 - (5 / 8 * q ^ 3 + 15 / 64 * q ^ 4 + 9 / 64 * q ^ 5) := by ring
  rw [← one_div, le_div_iff₀ (by positivity)]; try rw [mul_comm]
  rw [k]
  have : 0 ≤ 5 / 8 * q ^ 3 + 15 / 64 * q ^ 4 + 9 / 64 * q ^ 5 := by positivity
  linarith

theorem dg_ax0 {x y : ℕ} (h : x < 2 ^ 128) : fld 128 (ax x y) 0 = x := by
  have e : ax x y = x + 2 ^ 128 * y := by unfold ax; rw [sl_eq, mul_comm]; rfl
  rw [fld_eq, dg_zero, e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
theorem dg_axs {x y : ℕ} (h : x < 2 ^ 128) (i : ℕ) : fld 128 (ax x y) (i + 1) = fld 128 y i := by
  have e : ax x y = x + 2 ^ 128 * y := by unfold ax; rw [sl_eq, mul_comm]; rfl
  rw [fld_eq, fld_eq, dg_succ, e, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt h, zero_add]
theorem div_real (n : ℕ) {d : ℕ} (h : 0 < d) : (n : ℝ) / d ≤ ((n / d + 1 : ℕ) : ℝ) := by
  have := Nat.lt_div_mul_add (a := n) h
  rw [div_le_iff₀ (by exact_mod_cast h)]; exact_mod_cast (by rw [add_mul, one_mul]; exact this.le : n ≤ (n / d + 1) * d)
theorem ds_real (x y : ℕ) : ((TayK.ds x y : ℕ) : ℝ) = |(x : ℝ) - y| := by
  have e : TayK.ds x y = (x - y) + (y - x) := rfl
  rw [e]
  rcases le_total x y with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by have : (x:ℝ) ≤ y := by exact_mod_cast h
                                                                             linarith)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by have : (y:ℝ) ≤ x := by exact_mod_cast h
                                                                             linarith)]

/-- the numbers of an own edge -/
structure Aux (x a b c : ℕ) : Prop where
  f0 : Ub (fld 128 x 0) (1 - (a / 2 ^ 42 : ℝ) ^ 2)⁻¹
  f1 : Ub (fld 128 x 1) (Z0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) / 3)
  f2 : Ub (fld 128 x 2) |Da (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)|
  f3 : Ub (fld 128 x 3) |Tay.mu (a / 2 ^ 42)|
  f4 : Ub (fld 128 x 4) (Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42))⁻¹
  f5 : (fld 128 x 5 : ℤ) = 2 ^ 85 + (c * a - 2 ^ 42 * b)
  f6 : (fld 128 x 6 : ℤ) = 2 ^ 85 + (a * b - 2 ^ 42 * c)

theorem lt42 {a : ℕ} (h : (1:ℝ) / 4 ≤ 1 - (a / 2 ^ 42 : ℝ) ^ 2) : a < 2 ^ 42 := by
  have k := sq_le1 h
  rw [abs_of_nonneg (by positivity), div_le_one (by positivity)] at k
  have k' : a ≤ 2 ^ 42 := by exact_mod_cast k
  rcases k'.lt_or_eq with h1 | h1
  · exact h1
  · rw [h1] at h; norm_num at h

theorem al_int {a b c : ℕ} (ha : a < 2 ^ 42) (hb : b < 2 ^ 42) (hc : c < 2 ^ 42) : (al a b c : ℤ) = 2 ^ 85 + (b * c - 2 ^ 42 * a) ∧ al a b c < 2 ^ 128 := by
  have e : al a b c = 2 ^ 85 + b * c - 2 ^ 42 * a := rfl
  have l : 2 ^ 42 * a ≤ 2 ^ 85 := by have : 2 ^ 42 * a ≤ 2 ^ 42 * 2 ^ 42 := Nat.mul_le_mul_left _ ha.le
                                     exact this.trans (by norm_num)
  have m : b * c ≤ 2 ^ 42 * 2 ^ 42 := Nat.mul_le_mul hb.le hc.le
  constructor
  · rw [e, Nat.cast_sub (l.trans (Nat.le_add_right _ _))]; push_cast; ring
  · rw [e]; refine lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt (Nat.add_le_add_left m _) (by norm_num))

theorem aux_spec {a b c s : ℕ} (h : CenD a b c) (hs : sqOk (Nat.div (Nat.pow 2 318) (gram a b c)) s = true) : Aux (aux a b c s (gram a b c)) a b c := by
  have la := lt42 h.ra; have lb := lt42 h.rb; have lc := lt42 h.rc
  have R := cR_real h; have D := h.rD
  obtain ⟨s1, s2⟩ := sq_real h hs
  have pr := h.pos.a; have pd := h.pos.d
  have R82 : 2 ^ 82 ≤ cR a := by
    have : (2:ℝ) ^ 82 ≤ cR a := by rw [R]; nlinarith [h.ra, show (2:ℝ) ^ 84 = 4 * 2 ^ 82 by norm_num]
    exact_mod_cast this
  have D121 : 2 ^ 121 ≤ gram a b c := by
    have : (2:ℝ) ^ 121 ≤ gram a b c := by rw [D]; nlinarith [h.rd, show (2:ℝ) ^ 126 = 32 * 2 ^ 121 by norm_num]
    exact_mod_cast this
  have s99 : s < 2 ^ 99 := by
    obtain ⟨h1, -⟩ := nd_iff.mp hs
    have h1 : s * s ≤ 2 ^ 318 / gram a b c := Nat.le_of_ble_eq_true h1
    have h2 : 2 ^ 318 / gram a b c ≤ 2 ^ 318 / 2 ^ 121 := Nat.div_le_div_left D121 (by norm_num)
    by_contra k; push Not at k
    have := Nat.mul_le_mul k k
    have : 2 ^ 99 * 2 ^ 99 ≤ 2 ^ 318 / 2 ^ 121 := this.trans (h1.trans h2)
    norm_num at this
  have eR : aR a = 2 ^ 148 / cR a + 1 := rfl
  have eD : aD (gram a b c) = 2 ^ 190 / gram a b c + 1 := rfl
  have lR : aR a ≤ 2 ^ 67 := by rw [eR]; exact (Nat.add_le_add_right (Nat.div_le_div_left R82 (by norm_num)) 1).trans (by norm_num)
  have lD : aD (gram a b c) ≤ 2 ^ 70 := by rw [eD]; exact (Nat.add_le_add_right (Nat.div_le_div_left D121 (by norm_num)) 1).trans (by norm_num)
  have uR : Ub (aR a) (1 - (a / 2 ^ 42 : ℝ) ^ 2)⁻¹ := ⟨(inv_pos.mpr pr).le, by
    rw [eR]; refine le_trans (le_of_eq ?_) (div_real (2 ^ 148) (lt_of_lt_of_le (by norm_num) R82))
    rw [R, show ((2 ^ 148 : ℕ) : ℝ) = 2 ^ 64 * 2 ^ 84 by norm_num]; field_simp⟩
  have uD : Ub (aD (gram a b c)) (Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42))⁻¹ := ⟨(inv_pos.mpr pd).le, by
    rw [eD]; refine le_trans (le_of_eq ?_) (div_real (2 ^ 190) (lt_of_lt_of_le (by norm_num) D121))
    rw [D, show ((2 ^ 190 : ℕ) : ℝ) = 2 ^ 64 * 2 ^ 126 by norm_num]; field_simp⟩
  have n1 : Nat.add (Nat.div (Nat.mul (Nat.add s 1) (Nat.pow 2 52)) (Nat.mul 3 (cR a))) 1 = (s + 1) * 2 ^ 52 / (3 * cR a) + 1 := rfl
  have n2 : Nat.add (Nat.shiftRight (Nat.mul (TayK.ds (Nat.mul b c) (Nat.mul u a)) (aD (gram a b c))) 83) 1 = us (TayK.ds (b * c) (2 ^ 42 * a) * aD (gram a b c)) 83 := rfl
  have n3 : Nat.add (Nat.shiftRight (Nat.mul a (aR a)) 41) 1 = us (a * aR a) 41 := rfl
  have b0 : aR a < 2 ^ 128 := lt_of_le_of_lt lR (by norm_num)
  have b1 : (s + 1) * 2 ^ 52 / (3 * cR a) + 1 < 2 ^ 128 := by
    have : (s + 1) * 2 ^ 52 / (3 * cR a) ≤ 2 ^ 99 * 2 ^ 52 / 2 ^ 82 := (Nat.div_le_div_right (Nat.mul_le_mul_right _ s99)).trans (Nat.div_le_div_left (by omega) (by norm_num))
    exact lt_of_le_of_lt (Nat.add_le_add_right this 1) (by norm_num)
  have us_lt : ∀ {x n m : ℕ}, x ≤ m → m / 2 ^ n + 1 < 2 ^ 128 → us x n < 2 ^ 128 := fun {x n m} h k => by
    have e : us x n = x / 2 ^ n + 1 := by unfold us; rw [shr_eq]
    rw [e]; exact lt_of_le_of_lt (Nat.add_le_add_right (Nat.div_le_div_right h) 1) k
  have b2 : us (TayK.ds (b * c) (2 ^ 42 * a) * aD (gram a b c)) 83 < 2 ^ 128 := by
    have e : TayK.ds (b * c) (2 ^ 42 * a) = (b * c - 2 ^ 42 * a) + (2 ^ 42 * a - b * c) := rfl
    have m1 : b * c ≤ 2 ^ 42 * 2 ^ 42 := Nat.mul_le_mul lb.le lc.le
    have m2 : 2 ^ 42 * a ≤ 2 ^ 42 * 2 ^ 42 := Nat.mul_le_mul_left _ la.le
    have : TayK.ds (b * c) (2 ^ 42 * a) ≤ 2 ^ 85 := by rw [e]; omega
    exact us_lt (Nat.mul_le_mul this lD) (by norm_num)
  have b3 : us (a * aR a) 41 < 2 ^ 128 := us_lt (Nat.mul_le_mul la.le lR) (by norm_num)
  have b4 : aD (gram a b c) < 2 ^ 128 := lt_of_le_of_lt lD (by norm_num)
  obtain ⟨a5, b5⟩ := al_int lb lc la; obtain ⟨a6, b6⟩ := al_int lc la lb
  have hb : ax (al b c a) (al c a b) = al b c a + 2 ^ 128 * al c a b := by unfold ax; rw [sl_eq, mul_comm]; rfl
  have e6 : fld 128 (al c a b) 0 = al c a b := by rw [fld_eq, dg_zero, Nat.mod_eq_of_lt b6]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold aux; rw [dg_ax0 b0]; exact uR
  · unfold aux; rw [n1, dg_axs b0 0, dg_ax0 b1]
    refine ⟨div_nonneg (mul_nonneg (inv_pos.mpr pr).le (Loc.S_pos pd).le) (by norm_num), ?_⟩
    refine le_trans ?_ (div_real ((s + 1) * 2 ^ 52) (by omega))
    unfold Z0; cst; rw [R, le_div_iff₀ (by positivity)]
    have : (1 - (a / 2 ^ 42 : ℝ) ^ 2)⁻¹ * (1 - (a / 2 ^ 42 : ℝ) ^ 2) = 1 := inv_mul_cancel₀ pr.ne'
    calc _ = ((1 - (a / 2 ^ 42 : ℝ) ^ 2)⁻¹ * (1 - (a / 2 ^ 42 : ℝ) ^ 2)) * (2 ^ 96 * Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)) * 2 ^ 52 := by ring
      _ ≤ _ := by rw [this, one_mul]; exact mul_le_mul_of_nonneg_right s2 (by positivity)
  · unfold aux; rw [n1, n2, dg_axs b0 1, dg_axs b1 0, dg_ax0 b2]
    refine Ub.us (abs_nonneg _) ?_
    rw [Nat.cast_mul, ds_real]
    have e1 : |((b * c : ℕ) : ℝ) - ((2 ^ 42 * a : ℕ) : ℝ)| = 2 ^ 84 * |(b / 2 ^ 42 : ℝ) * (c / 2 ^ 42) - a / 2 ^ 42| := by
      have e : ((b * c : ℕ) : ℝ) - ((2 ^ 42 * a : ℕ) : ℝ) = 2 ^ 84 * ((b / 2 ^ 42 : ℝ) * (c / 2 ^ 42) - a / 2 ^ 42) := by cst; field_simp
      rw [e, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 ^ 84 by positivity)]
    rw [e1]; unfold Da
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr pd), abs_two]
    calc _ = 2 ^ 84 * |(b / 2 ^ 42 : ℝ) * (c / 2 ^ 42) - a / 2 ^ 42| * ((Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42))⁻¹ * 2 ^ 64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left uD.2 (mul_nonneg (pow_nonneg zero_le_two _) (abs_nonneg _))
  · unfold aux; rw [n1, n2, n3, dg_axs b0 2, dg_axs b1 1, dg_axs b2 0, dg_ax0 b3]
    refine Ub.us (abs_nonneg _) ?_
    rw [Nat.cast_mul]; unfold Tay.mu
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two (div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _))) (inv_pos.mpr pr).le)]
    calc _ = (a : ℝ) * ((1 - (a / 2 ^ 42 : ℝ) ^ 2)⁻¹ * 2 ^ 64) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left uR.2 (Nat.cast_nonneg _)
  · unfold aux; rw [n1, n2, n3, dg_axs b0 3, dg_axs b1 2, dg_axs b2 1, dg_axs b3 0, dg_ax0 b4]; exact uD
  · unfold aux; rw [n1, n2, n3, dg_axs b0 4, dg_axs b1 3, dg_axs b2 2, dg_axs b3 1, dg_axs b4 0, dg_ax0 b5]; exact a5
  · unfold aux; rw [n1, n2, n3, dg_axs b0 5, dg_axs b1 4, dg_axs b2 3, dg_axs b3 2, dg_axs b4 1, dg_axs b5 0, e6]; exact a6

/-! ## The parts `q1, q2, q3` and the factors of the tail -/
section face
variable {a b c X Y Z x y z : ℕ} (hx : Aux x a b c) (hy : Aux y b c a) (hz : Aux z c a b)
include hx hy hz
theorem f1_ub : Ub (f1 x y z X Y Z) (q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56)) := by
  have e : ∀ w : ℕ, (0:ℝ) ≤ w / 2 ^ 56 := fun w => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  unfold f1 q1
  refine Ub.us (by have := mul_nonneg hx.f2.1 (e X); have := mul_nonneg hy.f2.1 (e Y); have := mul_nonneg hz.f2.1 (e Z); linarith) ?_
  have k : ∀ {n w : ℕ} {v : ℝ}, Ub n v → v * (w / 2 ^ 56) * 2 ^ (64 + 56) ≤ n * w := fun {n w v} h => by
    calc v * (w / 2 ^ 56) * 2 ^ (64 + 56) = (v * 2 ^ 64) * w := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h.2 (Nat.cast_nonneg _)
  have h1 := k (w := X) hx.f2; have h2 := k (w := Y) hy.f2; have h3 := k (w := Z) hz.f2
  rw [show Nat.add (Nat.mul (fld 128 x 2) X) (Nat.add (Nat.mul (fld 128 y 2) Y) (Nat.mul (fld 128 z 2) Z)) = fld 128 x 2 * X + (fld 128 y 2 * Y + fld 128 z 2 * Z) from rfl]
  cst; rw [add_mul, add_mul]; linarith
omit hy hz
theorem f2_ub : Ub (f2 a b c x X Y Z) (q2 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56)) := by
  have e : ∀ w n : ℕ, (0:ℝ) ≤ w / 2 ^ n := fun w n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  unfold f2 q2
  rw [abs_of_nonneg (e a 42), abs_of_nonneg (e b 42), abs_of_nonneg (e c 42)]
  have ea := e a 42; have eb := e b 42; have ec := e c 42; have eX := e X 56; have eY := e Y 56; have eZ := e Z 56
  have p : (0:ℝ) ≤ 2 * (a / 2 ^ 42) * (Y / 2 ^ 56 * (Z / 2 ^ 56)) + 2 * (b / 2 ^ 42) * (Z / 2 ^ 56 * (X / 2 ^ 56)) + 2 * (c / 2 ^ 42) * (X / 2 ^ 56 * (Y / 2 ^ 56)) + (X / 2 ^ 56) ^ 2 + (Y / 2 ^ 56) ^ 2 + (Z / 2 ^ 56) ^ 2 := by
    have := mul_nonneg ea (mul_nonneg eY eZ); have := mul_nonneg eb (mul_nonneg eZ eX); have := mul_nonneg ec (mul_nonneg eX eY)
    have := sq_nonneg (X / 2 ^ 56 : ℝ); have := sq_nonneg (Y / 2 ^ 56 : ℝ); have := sq_nonneg (Z / 2 ^ 56 : ℝ); linarith
  refine Ub.us (mul_nonneg p hx.f4.1) ?_
  rw [show Nat.mul (fld 128 x 4) (Nat.add (Nat.mul 2 (Nat.add (Nat.mul a (Nat.mul Y Z)) (Nat.add (Nat.mul b (Nat.mul Z X)) (Nat.mul c (Nat.mul X Y))))) (sl (Nat.add (Nat.mul X X) (Nat.add (Nat.mul Y Y) (Nat.mul Z Z))) 42))
    = fld 128 x 4 * (2 * (a * (Y * Z) + (b * (Z * X) + c * (X * Y))) + (X * X + (Y * Y + Z * Z)) * 2 ^ 42) by rw [← sl_eq]; rfl]
  cst
  have q : (0:ℝ) ≤ 2 * (a * (Y * Z) + (b * (Z * X) + c * (X * Y))) + (X * X + (Y * Y + Z * Z)) * 2 ^ 42 := by exact_mod_cast Nat.zero_le _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx.f4.2 q)
  ring
theorem f3_ub : Ub (f3 x X Y Z) (q3 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56)) := by
  have e : ∀ w n : ℕ, (0:ℝ) ≤ w / 2 ^ n := fun w n => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  unfold f3 q3
  refine Ub.us (mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg (e X 56) (e Y 56)) (e Z 56))) hx.f4.1) ?_
  rw [show Nat.mul (fld 128 x 4) (Nat.mul 2 (Nat.mul X (Nat.mul Y Z))) = fld 128 x 4 * (2 * (X * (Y * Z))) from rfl]
  cst
  have q : (0:ℝ) ≤ 2 * (X * (Y * Z)) := by exact_mod_cast Nat.zero_le _
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hx.f4.2 q)
  ring
end face

end Tammes.TayK
