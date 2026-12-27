import Tammes.TayTf
import Tammes.TayFace

/-! # The seven factors of the tail (worker B): `tail_ub` -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

theorem Ub.us' {n : ℕ} {v : ℝ} (h : Ub n v) (k : ℕ) : Ub (TayK.us n k) (v / 2 ^ k) := Ub.us (div_nonneg h.1 (pow_nonneg zero_le_two _)) (by
  rw [pow_add]; calc v / 2 ^ k * (2 ^ 64 * 2 ^ k) = v * 2 ^ 64 := by field_simp
    _ ≤ _ := h.2)
theorem us_le {x n m : ℕ} (h : x ≤ m) : us x n ≤ m / 2 ^ n + 1 := by
  have e : us x n = x / 2 ^ n + 1 := by unfold us; rw [shr_eq]
  rw [e]; exact Nat.add_le_add_right (Nat.div_le_div_right h) 1
theorem mu_le {x y m n : ℕ} (h : x ≤ m) (k : y ≤ n) : mu x y ≤ m * n / 2 ^ 64 + 1 := us_le (n := 64) (Nat.mul_le_mul h k)

theorem fh_ub {n : ℕ} {q : ℝ} (h : Ub n q) (l : n ≤ 3 * 2 ^ 62) : Ub (fh n) (q ^ 3 * (80 + 70 * q + 63 * q ^ 2 * (1 - q)⁻¹)) ∧ fh n ≤ 2 ^ 79 := by
  have l' : n < TayK.one := lt_of_le_of_lt l (by rw [show TayK.one = 2 ^ 64 from rfl]; norm_num)
  constructor
  · have := (h.mu (h.mu h)).mu ((Ub.one.nat 80).add ((h.nat 70).add (((h.mu h).mu (h.inv l')).nat 63)))
    have e : q ^ 3 * (80 + 70 * q + 63 * q ^ 2 * (1 - q)⁻¹) = q * (q * q) * (((80 : ℕ) : ℝ) * 1 + (((70 : ℕ) : ℝ) * q + ((63 : ℕ) : ℝ) * (q * q * (1 - q)⁻¹))) := by push_cast; ring
    rw [e]; exact this
  · have n64 : n ≤ 2 ^ 64 := l.trans (by norm_num)
    have a1 : mu n n ≤ 2 ^ 65 := (mu_le n64 n64).trans (by norm_num)
    have a2 : mu n (mu n n) ≤ 2 ^ 66 := (mu_le n64 a1).trans (by norm_num)
    have a3 : Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one n)) 1 ≤ 2 ^ 67 := by
      have e : Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one n)) 1 = 2 ^ 128 / (2 ^ 64 - n) + 1 := by rw [show TayK.one = 2 ^ 64 from rfl]; rfl
      rw [e]; exact (Nat.add_le_add_right (Nat.div_le_div_left (by omega : 2 ^ 62 ≤ 2 ^ 64 - n) (by norm_num)) 1).trans (by norm_num)
    have a4 : mu (mu n n) (Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one n)) 1) ≤ 2 ^ 69 := (mu_le a1 a3).trans (by norm_num)
    have a5 : Nat.add (Nat.mul 80 TayK.one) (Nat.add (Nat.mul 70 n) (Nat.mul 63 (mu (mu n n) (Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one n)) 1)))) ≤ 2 ^ 76 := by
      generalize mu (mu n n) (Nat.add (Nat.div (Nat.mul TayK.one TayK.one) (Nat.sub TayK.one n)) 1) = w at *
      have e : Nat.add (Nat.mul 80 TayK.one) (Nat.add (Nat.mul 70 n) (Nat.mul 63 w)) = 80 * 2 ^ 64 + (70 * n + 63 * w) := rfl
      rw [e]; omega
    exact (mu_le a2 a5).trans (by norm_num)

/-- **the numbers of a face** -/
theorem fac_spec {n1 n2 n3 : ℕ} {q1 q2 q3 : ℝ} (h1 : Ub n1 q1) (h2 : Ub n2 q2) (h3 : Ub n3 q3) (hs : n1 + (n2 + n3) ≤ 3 * 2 ^ 62) :
    q1 + q2 + q3 ≤ 3 / 4 ∧ Ub (fld 128 (fac n1 n2 n3) 0) (q1 / 2) ∧ Ub (fld 128 (fac n1 n2 n3) 1) ((√(1 - q1 - q2 - q3))⁻¹ - 1 - q1 / 2)
      ∧ Ub (fld 128 (fac n1 n2 n3) 2) ((√(1 - q1 - q2 - q3))⁻¹ - 1 - q1 / 2 - q2 / 2 - 3 / 8 * q1 ^ 2) := by
  have Q := h1.add (h2.add h3)
  have hs' : Nat.add n1 (Nat.add n2 n3) ≤ 3 * 2 ^ 62 := hs
  obtain ⟨F, Fl⟩ := fh_ub Q hs'
  have q34 : q1 + (q2 + q3) ≤ 3 / 4 := by
    have := Q.2.trans (Nat.cast_le.mpr hs'); push_cast at this; linarith
  have q0 := Q.1
  have lo := isq_lb q0 (by linarith); have hi := isq_ub q0 (by linarith)
  rw [show 1 - (q1 + (q2 + q3)) = 1 - q1 - q2 - q3 by ring] at lo hi F
  have p1 := h1.1; have p2 := h2.1; have p3 := h3.1
  have l1 : n1 ≤ 2 ^ 64 := by omega
  have l23 : Nat.add n2 n3 ≤ 2 ^ 64 := by show n2 + n3 ≤ _; omega
  have lq : Nat.add n1 (Nat.add n2 n3) ≤ 2 ^ 64 := hs'.trans (by norm_num)
  have m1 : mu (Nat.add n1 (Nat.add n2 n3)) (Nat.add n1 (Nat.add n2 n3)) ≤ 2 ^ 65 := (mu_le lq lq).trans (by norm_num)
  have m2 : mu (Nat.add n2 n3) (Nat.add n1 (Nat.add n1 (Nat.add n2 n3))) ≤ 2 ^ 66 :=
    (mu_le l23 (by show n1 + Nat.add n1 (Nat.add n2 n3) ≤ 2 ^ 65; omega)).trans (by norm_num)
  have b0 : us n1 1 < 2 ^ 128 := lt_of_le_of_lt (us_le l1) (by norm_num)
  have b1 : us (Nat.add (Nat.mul 128 (Nat.add n2 n3)) (Nat.add (Nat.mul 96 (mu (Nat.add n1 (Nat.add n2 n3)) (Nat.add n1 (Nat.add n2 n3)))) (fh (Nat.add n1 (Nat.add n2 n3))))) 8 < 2 ^ 128 := by
    refine lt_of_le_of_lt (us_le (m := 2 ^ 80) ?_) (by norm_num)
    show 128 * (Nat.add n2 n3) + (96 * _ + _) ≤ _
    omega
  have b2 : us (Nat.add (Nat.mul 128 n3) (Nat.add (Nat.mul 96 (mu (Nat.add n2 n3) (Nat.add n1 (Nat.add n1 (Nat.add n2 n3))))) (fh (Nat.add n1 (Nat.add n2 n3))))) 8 < 2 ^ 128 := by
    refine lt_of_le_of_lt (us_le (m := 2 ^ 80) ?_) (by norm_num)
    show 128 * n3 + (96 * _ + _) ≤ _
    omega
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · unfold fac; rw [dg_ax0 b0]; simpa using h1.us' 1
  · unfold fac; rw [dg_axs b0 0, dg_ax0 b1]
    refine (((h2.add h3).nat 128).add (((Q.mu Q).nat 96).add F)).us' 8 |>.le ?_ ?_
    · nlinarith [sq_nonneg (q1 + (q2 + q3))]
    · push_cast; linarith
  · unfold fac; rw [dg_axs b0 1, dg_axs b1 0, show ∀ x, x < 2 ^ 128 → fld 128 x 0 = x from fun x hx => by rw [fld_eq, dg_zero, Nat.mod_eq_of_lt hx]]
    · refine ((h3.nat 128).add ((((h2.add h3).mu (h1.add (h1.add (h2.add h3)))).nat 96).add F)).us' 8 |>.le ?_ ?_
      · nlinarith [mul_nonneg p1 p2, mul_nonneg p1 p3, sq_nonneg (q2 + q3)]
      · push_cast; linarith
    · exact b2

section side
variable {a b c X Y Z x f : ℕ} (hA : Aux x a b c)
  (hf : Ub (fld 128 f 0) (q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2)
    ∧ Ub (fld 128 f 1) (G (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) - 1 - q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2)
    ∧ Ub (fld 128 f 2) (G (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) - 1 - q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2
      - q2 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2 - 3 / 8 * q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) ^ 2))
  (hP : gP x X ≤ 2 ^ 63)
include hA
theorem gP_ub : Ub (gP x X) (|Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56) + Vv (a / 2 ^ 42) (X / 2 ^ 56)) ∧ Ub (gU x X) (|Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56)) ∧ Ub (gV x X) (Vv (a / 2 ^ 42) (X / 2 ^ 56)) := by
  have e : (0:ℝ) ≤ X / 2 ^ 56 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have u : Ub (gU x X) (|Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56)) := hA.f3.rad e (le_of_eq (by field_simp))
  have v : Ub (gV x X) (Vv (a / 2 ^ 42) (X / 2 ^ 56)) := by
    unfold gV Vv
    refine Ub.us (mul_nonneg hA.f0.1 (sq_nonneg _)) ?_
    rw [show Nat.mul (fld 128 x 0) (Nat.mul X X) = fld 128 x 0 * (X * X) from rfl]; cst
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hA.f0.2 (mul_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg X)))
    ring
  exact ⟨u.add v, u, v⟩
include hf hP
theorem e_ub : Ub (e2 x f X) (T2 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 3)
    ∧ Ub (e1 x f X) (T1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 3)
    ∧ Ub (e0 x f X) (T0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 3) := by
  obtain ⟨P, U, V⟩ := gP_ub (X := X) hA
  obtain ⟨g0, g1, g2⟩ := hf
  have R : Ub (gr x X) _ := P.inv (lt_of_le_of_lt hP (by rw [show TayK.one = 2 ^ 64 from rfl]; norm_num))
  have p1 : |Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56) + Vv (a / 2 ^ 42) (X / 2 ^ 56) ≤ 1 / 2 := by
    have := P.2.trans (Nat.cast_le.mpr hP); push_cast at this; linarith
  have hr : (1 - (|Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56) + Vv (a / 2 ^ 42) (X / 2 ^ 56))) * (1 - (|Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56) + Vv (a / 2 ^ 42) (X / 2 ^ 56)))⁻¹ = 1 := mul_inv_cancel₀ (by linarith)
  have gG := g0.add g1
  have z := hA.f1
  have r2 := z.mu (((P.mu R).mu (Ub.one.add gG)).add gG)
  have r1 := z.mu (((V.add (P.mu (P.mu R))).mu (Ub.one.add gG)).add ((U.mu gG).add g1))
  have r0 := z.mu ((((P.mu (P.mu (P.mu R))).add (((U.mu V).nat 2).add (V.mu V))).mu (Ub.one.add gG)).add (((V.add (U.mu U)).mu gG).add ((U.mu g1).add g2)))
  unfold T2 T1 T0
  generalize (1 - (|Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56) + Vv (a / 2 ^ 42) (X / 2 ^ 56)))⁻¹ = r at *
  generalize |Tay.mu (a / 2 ^ 42)| * (X / 2 ^ 56) = u at *
  generalize Vv (a / 2 ^ 42) (X / 2 ^ 56) = v at *
  generalize G (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) = g at *
  generalize q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) = t1 at *
  generalize q2 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) = t2 at *
  generalize Z0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = w at *
  refine ⟨?_, ?_, ?_⟩
  · refine cast (congrArg (Ub (e2 x f X)) ?_) r2
    linear_combination (-(w / 3 * g)) * hr
  · refine cast (congrArg (Ub (e1 x f X)) ?_) r1
    linear_combination (-(w / 3 * g * (1 + u + v))) * hr
  · refine cast (congrArg (Ub (e0 x f X)) ?_) r0
    push_cast
    linear_combination (-(w / 3 * g * (1 + (u + v) + (u + v) ^ 2))) * hr

/-- the seven numbers -/
def GN (x f X Y Z : ℕ) : Fin 7 → ℕ := ![e0 x f X, TayK.g1 x f X X, TayK.g1 x f X Y, TayK.g1 x f X Z, TayK.g2 x f X X, TayK.g2 x f X Y, TayK.g2 x f X Z]
/-- **they are upper bounds of the factors of the tail** (divided by 3, units 2^-64) -/
theorem tail_ub (r : Fin 7) : Ub (GN x f X Y Z r) (tf (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) r / 3) := by
  obtain ⟨h2, h1, h0⟩ := e_ub hA hf hP
  have e : ∀ W : ℕ, (0:ℝ) ≤ W / 2 ^ 56 := fun W => div_nonneg (Nat.cast_nonneg _) (pow_nonneg zero_le_two _)
  have k1 := fun W : ℕ => h1.rad (X := W) (e W) (le_of_eq (by field_simp))
  have k2 : ∀ W : ℕ, Ub (TayK.g2 x f X W) (T2 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 3 * ((X / 2 ^ 56) * (W / 2 ^ 56))) := fun W => by
    refine Ub.us (mul_nonneg h2.1 (mul_nonneg (e X) (e W))) ?_
    rw [show Nat.mul (e2 x f X) (Nat.mul X W) = e2 x f X * (X * W) from rfl]; cst
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2.2 (mul_nonneg (Nat.cast_nonneg X) (Nat.cast_nonneg W)))
    ring
  have sw : ∀ {n : ℕ} {x y : ℝ}, Ub n x → x = y → Ub n y := fun h e => e ▸ h
  fin_cases r
  · exact h0
  · exact sw (k1 X) (by simp only [tf, Matrix.cons_val, Fin.mk_one, Fin.isValue]; ring)
  · exact sw (k1 Y) (by simp only [tf, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; ring)
  · exact sw (k1 Z) (by simp only [tf, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; ring)
  · exact sw (k2 X) (by simp only [tf, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; ring)
  · exact sw (k2 Y) (by simp only [tf, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; ring)
  · exact sw (k2 Z) (by simp only [tf, Matrix.cons_val, Fin.reduceFinMk, Fin.isValue]; ring)
end side

end Tammes.TayK
