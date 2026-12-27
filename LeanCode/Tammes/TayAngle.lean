import Tammes.LocAngle

/-! # The angles of a spherical triangle: cubic Taylor polynomial with an explicit tail (worker B)

Form of worker X2 (`cert/work/x2/poly/INTEGER.md`). A face has the corners `i, j, k` and the products `a, b, c` on the opposite sides. `Om` = the three angles with weights `wa, wb, wc`.
Its derivative with respect to `a` is `K / (R √D)`, `R = 1 - a²`, `D` the Gram determinant. Here: the Taylor polynomial of degree 3 at ANY triple `(a, b, c)` with `D > 0` (not only at the products of points)
and a bound of the difference on a box of radii. The factor `1 / (R √D)` is bounded by its majorant. -/

noncomputable section
namespace Tammes.Tay
open Real Tammes.Loc

/-! ## The function `1 / √(1 - q)` -/

/-- `G` stands for the value at `Q`, `g` for the value at `q` -/
theorem isq_mono {q Q g G : ℝ} (hg : 0 < g) (hG : 0 < G) (eg : g ^ 2 * (1 - q) = 1) (eG : G ^ 2 * (1 - Q) = 1) (h : q ≤ Q) : g ≤ G := by
  by_contra! c
  have h1 : 0 < 1 - Q := by by_contra! n; nlinarith [mul_nonneg (sq_nonneg G) (sub_nonneg.mpr (show 1 - Q ≤ 0 from n) |>.trans (by linarith : 0 - (1 - Q) ≤ -(1 - Q)))]
  nlinarith [mul_pos hG hG, mul_self_lt_mul_self hG.le c, mul_nonneg (mul_self_nonneg g) (sub_nonneg.mpr h)]

section isq
variable {q Q g G : ℝ}

theorem isq1 (hg : 0 < g) (eg : g ^ 2 * (1 - q) = 1) : g - 1 = q * (g ^ 2 / (g + 1)) := by
  have : g + 1 ≠ 0 := by positivity
  field_simp; nlinarith
theorem isq2 (hg : 0 < g) (eg : g ^ 2 * (1 - q) = 1) : g - 1 - q / 2 = q * (g - 1) * ((2 * g + 1) / (2 * (g + 1))) := by
  have h : g + 1 ≠ 0 := by positivity
  have := isq1 hg eg
  have e : q = (g - 1) * (g + 1) / g ^ 2 := by rw [eq_div_iff (by positivity)]; nlinarith
  rw [e]; field_simp; ring
theorem isq3 (hg : 0 < g) (eg : g ^ 2 * (1 - q) = 1) : g - 1 - q / 2 - 3 / 8 * q ^ 2 = q ^ 2 * (g - 1) * ((8 * g ^ 2 + 9 * g + 3) / (8 * (g + 1) ^ 2)) := by
  have h : g + 1 ≠ 0 := by positivity
  have e : q = (g - 1) * (g + 1) / g ^ 2 := by rw [eq_div_iff (by positivity)]; nlinarith
  rw [e]; field_simp; ring

/-- the three remainders of `1 / √(1 - q)` are bounded by their values at `|q| ≤ Q` -/
theorem isq_tail (hg : 0 < g) (hG : 0 < G) (eg : g ^ 2 * (1 - q) = 1) (eG : G ^ 2 * (1 - Q) = 1) (h : |q| ≤ Q) :
    g ≤ G ∧ |g - 1| ≤ G - 1 ∧ |g - 1 - q / 2| ≤ G - 1 - Q / 2 ∧ |g - 1 - q / 2 - 3 / 8 * q ^ 2| ≤ G - 1 - Q / 2 - 3 / 8 * Q ^ 2 := by
  have Q0 : 0 ≤ Q := (abs_nonneg q).trans h
  have m := isq_mono hg hG eg eG ((le_abs_self q).trans h)
  have a1 : |g - 1| ≤ G - 1 := by
    rw [isq1 hg eg, isq1 hG eG, abs_mul, abs_of_nonneg (by positivity : 0 ≤ g ^ 2 / (g + 1))]
    refine mul_le_mul h ?_ (by positivity) Q0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr m) (mul_pos hg hG).le, mul_nonneg (sub_nonneg.mpr m) (add_pos hg hG).le]
  have G1 : 0 ≤ G - 1 := (abs_nonneg _).trans a1
  refine ⟨m, a1, ?_, ?_⟩
  · rw [isq2 hg eg, isq2 hG eG, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 * g + 1) / (2 * (g + 1)))]
    refine mul_le_mul (mul_le_mul h a1 (abs_nonneg _) Q0) ?_ (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  · rw [isq3 hg eg, isq3 hG eG, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (8 * g ^ 2 + 9 * g + 3) / (8 * (g + 1) ^ 2)), abs_pow]
    refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h 2) a1 (abs_nonneg _) (by positivity)) ?_ (by positivity) (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr m) (mul_pos hg hG).le, sub_nonneg.mpr m]

end isq

/-! ## The product of the two factors -/

/-- remainder of `1 / (1 - p)`, `p = u + v` -/
theorem geo_tail {u v U V : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) (h : U + V < 1) :
    |(1 - (u + v))⁻¹ - 1 - u - (v + u ^ 2)| ≤ (1 - (U + V))⁻¹ - 1 - U - (V + U ^ 2) := by
  have U0 := (abs_nonneg u).trans hu
  have V0 := (abs_nonneg v).trans hv
  have hp : |u + v| ≤ U + V := (abs_add_le _ _).trans (add_le_add hu hv)
  have p1 : 0 < 1 - (u + v) := by linarith [le_abs_self (u + v)]
  have P1 : 0 < 1 - (U + V) := by linarith
  have e : ∀ u v : ℝ, 0 < 1 - (u + v) → (1 - (u + v))⁻¹ - 1 - u - (v + u ^ 2) = (u + v) ^ 3 * (1 - (u + v))⁻¹ + (2 * (u * v) + v ^ 2) := fun u v h => by
    have := h.ne'
    field_simp; ring
  rw [e u v p1, e U V P1]
  refine (abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [abs_mul, abs_pow, abs_of_pos (inv_pos.mpr p1)]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hp 3) (inv_anti₀ P1 (by linarith [le_abs_self (u + v)])) (inv_pos.mpr p1).le (by positivity)
  · rw [abs_mul, abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (mul_le_mul hu hv (abs_nonneg _) U0) zero_le_two
  · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2

/-- **The majorant.** `f = 1 / (1 - u - v)`, `g = 1 / √(1 + d1 + d2 + d3)`: the product minus its parts of degree up to 2, 1, 0. -/
theorem prod_tail {u v d1 d2 d3 g U V Q1 Q2 Q3 G : ℝ} (hu : |u| ≤ U) (hv : |v| ≤ V) (h1 : |d1| ≤ Q1) (h2 : |d2| ≤ Q2) (h3 : |d3| ≤ Q3) (hUV : U + V < 1)
    (hg : 0 < g) (hG : 0 < G) (eg : g ^ 2 * (1 + d1 + d2 + d3) = 1) (eG : G ^ 2 * (1 - Q1 - Q2 - Q3) = 1) :
    |(1 - (u + v))⁻¹ * g - 1 - (u - d1 / 2) - (v + u ^ 2 - d2 / 2 + 3 / 8 * d1 ^ 2 - u * d1 / 2)|
        ≤ (1 - (U + V))⁻¹ * G - 1 - (U + Q1 / 2) - (V + U ^ 2 + Q2 / 2 + 3 / 8 * Q1 ^ 2 + U * Q1 / 2) ∧
    |(1 - (u + v))⁻¹ * g - 1 - (u - d1 / 2)| ≤ (1 - (U + V))⁻¹ * G - 1 - (U + Q1 / 2) ∧
    |(1 - (u + v))⁻¹ * g - 1| ≤ (1 - (U + V))⁻¹ * G - 1 := by
  have U0 := (abs_nonneg u).trans hu
  have V0 := (abs_nonneg v).trans hv
  have A0 := (abs_nonneg _).trans h1
  have B0 := (abs_nonneg _).trans h2
  have C0 := (abs_nonneg _).trans h3
  have hq : |-(d1 + d2 + d3)| ≤ Q1 + Q2 + Q3 := by rw [abs_neg]; exact (abs_add_three _ _ _).trans (add_le_add (add_le_add h1 h2) h3)
  obtain ⟨gG, g1, g2, g3⟩ := isq_tail hg hG (q := -(d1 + d2 + d3)) (Q := Q1 + Q2 + Q3) (by linear_combination eg) (by linear_combination eG) hq
  have f3 := geo_tail hu hv hUV
  have ag : |g| ≤ G := by rwa [abs_of_pos hg]
  have mul : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have add : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x + y| ≤ X + Y := fun hx hy => (abs_add_le _ _).trans (add_le_add hx hy)
  have uu : |u ^ 2| ≤ U ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have half : ∀ {x X : ℝ}, |x| ≤ X → |x / 2| ≤ X / 2 := fun {x X} h => by rw [abs_div, abs_two]; linarith
  have k38 : ∀ {x X : ℝ}, |x| ≤ X → |3 / 8 * x| ≤ 3 / 8 * X := fun {x X} h => by rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3 / 8)]; linarith
  have nd1 : |-d1| ≤ Q1 := by rwa [abs_neg]
  have nd2 : |-d2| ≤ Q2 := by rwa [abs_neg]
  have nd3 : |-d3| ≤ Q3 := by rwa [abs_neg]
  -- the two remainders of `g` with the parts of degree 1 and 2 taken off
  have r2 : |g - 1 + d1 / 2| ≤ G - 1 - Q1 / 2 := by
    have := add g2 (half (add nd2 nd3))
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring
  have r3 : |g - 1 + d1 / 2 - (-d2 / 2 + 3 / 8 * d1 ^ 2)| ≤ G - 1 - Q1 / 2 - (Q2 / 2 + 3 / 8 * Q1 ^ 2) := by
    have := add g3 (add (half nd3) (k38 (add (mul (add (add h1 h1) (add h2 h3)) (add h2 h3)) (le_refl |(0:ℝ)|))))
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_))
    · ring
    · rw [abs_zero]; ring
  have f2 : |(1 - (u + v))⁻¹ - 1 - u| ≤ (1 - (U + V))⁻¹ - 1 - U := by
    have := add f3 (add hv uu)
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring
  have f1 : |(1 - (u + v))⁻¹ - 1| ≤ (1 - (U + V))⁻¹ - 1 := by
    have := add f2 hu
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring
  refine ⟨?_, ?_, ?_⟩
  · have := add (add (mul f3 ag) (mul (add hv uu) g1)) (add (mul hu r2) r3)
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring
  · have := add (mul f2 ag) (add (mul hu g1) r2)
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring
  · have := add (mul f1 ag) g1
    refine (le_of_eq (congrArg _ ?_)).trans (this.trans (le_of_eq ?_)) <;> ring

/-! ## The jet of the derivative and the cubic polynomial -/

def K (wa wb wc a b c : ℝ) : ℝ := (a ^ 2 - 1) * wa + (c - a * b) * wb + (b - a * c) * wc
def Kx (wa wb wc a b c : ℝ) : ℝ := 2 * a * wa - b * wb - c * wc
def Ky (wb wc a : ℝ) : ℝ := wc - a * wb
def Kz (wb wc a : ℝ) : ℝ := wb - a * wc
/-- coefficients of the linear part of `D (t + h) / D t` -/
def Da (a b c : ℝ) : ℝ := 2 * (b * c - a) * (D a b c)⁻¹
/-- the common factor `1 / (R √D)` -/
def Z0 (a b c : ℝ) : ℝ := (1 - a ^ 2)⁻¹ * S a b c
def mu (a : ℝ) : ℝ := 2 * a * (1 - a ^ 2)⁻¹

/-- the coefficients of the quadratic jet of the derivative with respect to the own product `a` -/
def j0 (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * K wa wb wc a b c
def jx (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (Kx wa wb wc a b c + K wa wb wc a b c * (mu a - Da a b c / 2))
def jy (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (Ky wb wc a - K wa wb wc a b c * Da b c a / 2)
def jz (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (Kz wb wc a - K wa wb wc a b c * Da c a b / 2)
def jxx (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (wa + Kx wa wb wc a b c * (mu a - Da a b c / 2)
  + K wa wb wc a b c * ((1 - a ^ 2)⁻¹ + mu a ^ 2 + (D a b c)⁻¹ / 2 + 3 / 8 * Da a b c ^ 2 - mu a * Da a b c / 2))
def jxy (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (-wb - Kx wa wb wc a b c * Da b c a / 2 + Ky wb wc a * (mu a - Da a b c / 2)
  + K wa wb wc a b c * (-c * (D a b c)⁻¹ + 3 / 4 * (Da a b c * Da b c a) - mu a * Da b c a / 2))
def jxz (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (-wc - Kx wa wb wc a b c * Da c a b / 2 + Kz wb wc a * (mu a - Da a b c / 2)
  + K wa wb wc a b c * (-b * (D a b c)⁻¹ + 3 / 4 * (Da a b c * Da c a b) - mu a * Da c a b / 2))
def jyy (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (-(Ky wb wc a * Da b c a) / 2 + K wa wb wc a b c * ((D a b c)⁻¹ / 2 + 3 / 8 * Da b c a ^ 2))
def jzz (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (-(Kz wb wc a * Da c a b) / 2 + K wa wb wc a b c * ((D a b c)⁻¹ / 2 + 3 / 8 * Da c a b ^ 2))
def jyz (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * (-(Ky wb wc a * Da c a b + Kz wb wc a * Da b c a) / 2
  + K wa wb wc a b c * (-a * (D a b c)⁻¹ + 3 / 4 * (Da b c a * Da c a b)))

/-- the Gram determinant is positive and all products are inside `(-1, 1)` -/
structure Pos (a b c : ℝ) : Prop where
  d : 0 < D a b c
  a : 0 < 1 - a ^ 2
  b : 0 < 1 - b ^ 2
  c : 0 < 1 - c ^ 2
theorem Pos.rot {a b c : ℝ} (h : Pos a b c) : Pos b c a := ⟨by have := h.d; unfold D at *; linarith, h.b, h.c, h.a⟩
theorem D_rot' (a b c : ℝ) : D b c a = D a b c := by unfold D; ring
theorem S_rot (a b c : ℝ) : S b c a = S a b c := by unfold S; rw [D_rot']

section closed
variable {a b c : ℝ} (wa wb wc : ℝ)
theorem closed_y (h : Pos a b c) : jy wa wb wc a b c = jz wb wc wa b c a := by
  have d := h.d.ne'; have a0 := h.a.ne'; have b0 := h.b.ne'
  unfold jy jz Z0 Da K Ky Kz; simp only [S_rot a b c, D_rot' a b c, (D_rot' b c a).trans (D_rot' a b c)]
  generalize S a b c = s
  generalize e : D a b c = q at *; field_simp; rw [← e]; unfold D; ring
theorem closed_yz (h : Pos a b c) : jyz wa wb wc a b c = jyz wb wc wa b c a := by
  have d := h.d.ne'; have a0 := h.a.ne'; have b0 := h.b.ne'
  unfold jyz Z0 Da K Ky Kz; simp only [S_rot a b c, D_rot' a b c, (D_rot' b c a).trans (D_rot' a b c)]
  generalize S a b c = s
  generalize e : D a b c = q at *; field_simp; rw [← e]; unfold D; ring
theorem closed_xy (h : Pos a b c) : jxy wa wb wc a b c = 2 * jzz wb wc wa b c a := by
  have d := h.d.ne'; have a0 := h.a.ne'; have b0 := h.b.ne'
  unfold jxy jzz Z0 mu Da K Kx Ky Kz; simp only [S_rot a b c, D_rot' a b c, (D_rot' b c a).trans (D_rot' a b c)]
  generalize S a b c = s
  generalize e : D a b c = q at *; field_simp; rw [← e]; unfold D; ring
theorem closed_yy (h : Pos a b c) : jxz wb wc wa b c a = 2 * jyy wa wb wc a b c := by
  have d := h.d.ne'; have a0 := h.a.ne'; have b0 := h.b.ne'
  unfold jxz jyy Z0 mu Da K Kx Ky Kz; simp only [S_rot a b c, D_rot' a b c, (D_rot' b c a).trans (D_rot' a b c)]
  generalize S a b c = s
  generalize e : D a b c = q at *; field_simp; rw [← e]; unfold D; ring
end closed

/-- the quadratic jet of the derivative -/
def jq (wa wb wc a b c x y z : ℝ) : ℝ := j0 wa wb wc a b c + (jx wa wb wc a b c * x + jy wa wb wc a b c * y + jz wa wb wc a b c * z)
  + (jxx wa wb wc a b c * x ^ 2 + jxy wa wb wc a b c * (x * y) + jxz wa wb wc a b c * (x * z) + jyy wa wb wc a b c * y ^ 2 + jyz wa wb wc a b c * (y * z)
    + jzz wa wb wc a b c * z ^ 2)
/-- **the cubic polynomial** (without the constant): six coefficients for each side and one for `x y z` -/
def Pc (wa wb wc a b c x y z : ℝ) : ℝ :=
  (j0 wa wb wc a b c * x + j0 wb wc wa b c a * y + j0 wc wa wb c a b * z)
  + (jx wa wb wc a b c / 2 * x ^ 2 + jx wb wc wa b c a / 2 * y ^ 2 + jx wc wa wb c a b / 2 * z ^ 2)
  + (jy wa wb wc a b c * (x * y) + jy wb wc wa b c a * (y * z) + jy wc wa wb c a b * (z * x))
  + (jxx wa wb wc a b c / 3 * x ^ 3 + jxx wb wc wa b c a / 3 * y ^ 3 + jxx wc wa wb c a b / 3 * z ^ 3)
  + (jyy wa wb wc a b c * (x * y ^ 2) + jyy wb wc wa b c a * (y * z ^ 2) + jyy wc wa wb c a b * (z * x ^ 2))
  + (jzz wa wb wc a b c * (x * z ^ 2) + jzz wb wc wa b c a * (y * x ^ 2) + jzz wc wa wb c a b * (z * y ^ 2))
  + jyz wa wb wc a b c * (x * y * z)

variable {a b c : ℝ} {x y z : ℝ → ℝ} {x' y' z' s : ℝ}

theorem hasDerivAt_Pc (wa wb wc : ℝ) (h : Pos a b c) (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) :
    HasDerivAt (fun t => Pc wa wb wc a b c (x t) (y t) (z t))
      (jq wa wb wc a b c (x s) (y s) (z s) * x' + jq wb wc wa b c a (y s) (z s) (x s) * y' + jq wc wa wb c a b (z s) (x s) (y s) * z') s := by
  have h2 := h.rot; have h3 := h2.rot
  have d1 := ((hx.const_mul (j0 wa wb wc a b c)).fun_add (hy.const_mul (j0 wb wc wa b c a))).fun_add (hz.const_mul (j0 wc wa wb c a b))
  have d2 := (((hx.fun_pow 2).const_mul (jx wa wb wc a b c / 2)).fun_add ((hy.fun_pow 2).const_mul (jx wb wc wa b c a / 2))).fun_add ((hz.fun_pow 2).const_mul (jx wc wa wb c a b / 2))
  have d3 := (((hx.fun_mul hy).const_mul (jy wa wb wc a b c)).fun_add ((hy.fun_mul hz).const_mul (jy wb wc wa b c a))).fun_add ((hz.fun_mul hx).const_mul (jy wc wa wb c a b))
  have d4 := (((hx.fun_pow 3).const_mul (jxx wa wb wc a b c / 3)).fun_add ((hy.fun_pow 3).const_mul (jxx wb wc wa b c a / 3))).fun_add ((hz.fun_pow 3).const_mul (jxx wc wa wb c a b / 3))
  have d5 := (((hx.fun_mul (hy.fun_pow 2)).const_mul (jyy wa wb wc a b c)).fun_add ((hy.fun_mul (hz.fun_pow 2)).const_mul (jyy wb wc wa b c a))).fun_add
    ((hz.fun_mul (hx.fun_pow 2)).const_mul (jyy wc wa wb c a b))
  have d6 := (((hx.fun_mul (hz.fun_pow 2)).const_mul (jzz wa wb wc a b c)).fun_add ((hy.fun_mul (hx.fun_pow 2)).const_mul (jzz wb wc wa b c a))).fun_add
    ((hz.fun_mul (hy.fun_pow 2)).const_mul (jzz wc wa wb c a b))
  have d := (((((d1.fun_add d2).fun_add d3).fun_add d4).fun_add d5).fun_add d6).fun_add (((hx.fun_mul hy).fun_mul hz).const_mul (jyz wa wb wc a b c))
  unfold Pc
  refine d.congr_deriv ?_
  unfold jq
  rw [← closed_y wa wb wc h, ← closed_y wb wc wa h2, ← closed_y wc wa wb h3, closed_xy wa wb wc h, closed_xy wb wc wa h2, closed_xy wc wa wb h3,
    closed_yy wa wb wc h, closed_yy wb wc wa h2, closed_yy wc wa wb h3, closed_yz wa wb wc h, closed_yz wb wc wa h2]
  push_cast; ring

/-! ## The tail -/

def q1 (a b c X Y Z : ℝ) : ℝ := |Da a b c| * X + |Da b c a| * Y + |Da c a b| * Z
def q2 (a b c X Y Z : ℝ) : ℝ := (2 * |a| * (Y * Z) + 2 * |b| * (Z * X) + 2 * |c| * (X * Y) + X ^ 2 + Y ^ 2 + Z ^ 2) * (D a b c)⁻¹
def q3 (a b c X Y Z : ℝ) : ℝ := 2 * (X * Y * Z) * (D a b c)⁻¹
def G (a b c X Y Z : ℝ) : ℝ := (√(1 - q1 a b c X Y Z - q2 a b c X Y Z - q3 a b c X Y Z))⁻¹
def Vv (a X : ℝ) : ℝ := (1 - a ^ 2)⁻¹ * X ^ 2
/-- the majorant of `1 / (R √D)` without its parts of degree 0; up to 1; up to 2 -/
def T2 (a b c X Y Z : ℝ) : ℝ := Z0 a b c * ((1 - (|mu a| * X + Vv a X))⁻¹ * G a b c X Y Z - 1)
def T1 (a b c X Y Z : ℝ) : ℝ := Z0 a b c * ((1 - (|mu a| * X + Vv a X))⁻¹ * G a b c X Y Z - 1 - (|mu a| * X + q1 a b c X Y Z / 2))
def T0 (a b c X Y Z : ℝ) : ℝ := Z0 a b c * ((1 - (|mu a| * X + Vv a X))⁻¹ * G a b c X Y Z - 1 - (|mu a| * X + q1 a b c X Y Z / 2)
  - (Vv a X + (|mu a| * X) ^ 2 + q2 a b c X Y Z / 2 + 3 / 8 * q1 a b c X Y Z ^ 2 + |mu a| * X * q1 a b c X Y Z / 2))
/-- **the tail of the derivative** with respect to `a`: seven absolute linear forms in the weights -/
def Tl (wa wb wc a b c X Y Z : ℝ) : ℝ := T0 a b c X Y Z * |K wa wb wc a b c|
  + (T1 a b c X Y Z * X * |Kx wa wb wc a b c| + T1 a b c X Y Z * Y * |Ky wb wc a| + T1 a b c X Y Z * Z * |Kz wb wc a|)
  + (T2 a b c X Y Z * X ^ 2 * |wa| + T2 a b c X Y Z * (X * Y) * |wb| + T2 a b c X Y Z * (X * Z) * |wc|)

/-- the box of radii `X, Y, Z` around the triple `a, b, c` is inside the domain -/
structure Box (a b c X Y Z : ℝ) : Prop where
  p : Pos a b c
  hx : |a| + X < 1
  hy : |b| + Y < 1
  hz : |c| + Z < 1
  q : q1 a b c X Y Z + q2 a b c X Y Z + q3 a b c X Y Z < 1

theorem q1_rot (a b c X Y Z : ℝ) : q1 b c a Y Z X = q1 a b c X Y Z := by unfold q1; ring
theorem q2_rot (a b c X Y Z : ℝ) : q2 b c a Y Z X = q2 a b c X Y Z := by unfold q2; rw [D_rot']; ring
theorem q3_rot (a b c X Y Z : ℝ) : q3 b c a Y Z X = q3 a b c X Y Z := by unfold q3; rw [D_rot']; ring
theorem Box.rot {a b c X Y Z : ℝ} (h : Box a b c X Y Z) : Box b c a Y Z X := ⟨h.p.rot, h.hy, h.hz, h.hx, by rw [q1_rot, q2_rot, q3_rot]; exact h.q⟩

/-- the derivative of the weighted angles with respect to `a` -/
def Gr (wa wb wc a b c : ℝ) : ℝ := Z0 a b c * K wa wb wc a b c

theorem jet_tail (wa wb wc : ℝ) {a b c x y z X Y Z : ℝ} (h : Box a b c X Y Z) (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) :
    Pos (a + x) (b + y) (c + z) ∧ |Gr wa wb wc (a + x) (b + y) (c + z) - jq wa wb wc a b c x y z| ≤ Tl wa wb wc a b c X Y Z := by
  have X0 := (abs_nonneg x).trans hx; have Y0 := (abs_nonneg y).trans hy; have Z0' := (abs_nonneg z).trans hz
  have d0 := h.p.d; have di := inv_pos.mpr d0; have r0 := h.p.a; have ri := inv_pos.mpr r0
  have z0 : 0 < Z0 a b c := mul_pos ri (S_pos d0)
  have mul : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x * y| ≤ X * Y := fun {x y X Y} hx hy => by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have add : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → |x + y| ≤ X + Y := fun hx hy => (abs_add_le _ _).trans (add_le_add hx hy)
  have sq : ∀ {x X : ℝ}, |x| ≤ X → |-(x ^ 2)| ≤ X ^ 2 := fun {x X} h => by rw [abs_neg, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have dbl : ∀ a : ℝ, |2 * a| ≤ 2 * |a| := fun a => by rw [abs_mul, abs_two]
  have out : ∀ {a x X : ℝ}, |x| ≤ X → |a| + X < 1 → 0 < 1 - (a + x) ^ 2 := fun {a x X} hx h => by
    have := abs_lt.mp ((abs_add_le a x).trans_lt ((add_le_add_right hx _).trans_lt h)); nlinarith
  have h1 : |Da a b c * x + Da b c a * y + Da c a b * z| ≤ q1 a b c X Y Z := add (add (mul le_rfl hx) (mul le_rfl hy)) (mul le_rfl hz)
  have h2 : |(2 * a * (y * z) + 2 * b * (z * x) + 2 * c * (x * y) + -(x ^ 2) + -(y ^ 2) + -(z ^ 2)) * (D a b c)⁻¹| ≤ q2 a b c X Y Z :=
    mul (add (add (add (add (add (mul (dbl a) (mul hy hz)) (mul (dbl b) (mul hz hx))) (mul (dbl c) (mul hx hy))) (sq hx)) (sq hy)) (sq hz)) (abs_of_pos di).le
  have h3 : |2 * (x * y * z) * (D a b c)⁻¹| ≤ q3 a b c X Y Z := mul (mul (abs_two (α := ℝ)).le (mul (mul hx hy) hz)) (abs_of_pos di).le
  have hu : |mu a * x| ≤ |mu a| * X := mul le_rfl hx
  have hv : |(1 - a ^ 2)⁻¹ * x ^ 2| ≤ Vv a X := mul (abs_of_pos ri).le (by have := sq hx; rwa [abs_neg] at this)
  have hUV : |mu a| * X + Vv a X < 1 := by
    have e : |mu a| * X + Vv a X = (2 * |a| * X + X ^ 2) * (1 - a ^ 2)⁻¹ := by
      unfold mu Vv; rw [abs_mul, abs_mul, abs_two, abs_of_pos ri]; ring
    rw [e, ← div_eq_mul_inv, div_lt_one r0]
    nlinarith [h.hx, abs_nonneg a, sq_abs a]
  have eD : D (a + x) (b + y) (c + z) = D a b c * (1 + (Da a b c * x + Da b c a * y + Da c a b * z)
      + (2 * a * (y * z) + 2 * b * (z * x) + 2 * c * (x * y) + -(x ^ 2) + -(y ^ 2) + -(z ^ 2)) * (D a b c)⁻¹ + 2 * (x * y * z) * (D a b c)⁻¹) := by
    unfold Da; rw [(D_rot' b c a).trans (D_rot' a b c), D_rot' a b c]
    have := d0.ne'
    field_simp; unfold D; ring
  set d1 := Da a b c * x + Da b c a * y + Da c a b * z
  set d2 := (2 * a * (y * z) + 2 * b * (z * x) + 2 * c * (x * y) + -(x ^ 2) + -(y ^ 2) + -(z ^ 2)) * (D a b c)⁻¹
  set d3 := 2 * (x * y * z) * (D a b c)⁻¹
  have p1 : 0 < 1 + d1 + d2 + d3 := by linarith [h.q, (abs_le.mp h1).1, (abs_le.mp h2).1, (abs_le.mp h3).1]
  have P1 : 0 < 1 - q1 a b c X Y Z - q2 a b c X Y Z - q3 a b c X Y Z := by linarith [h.q]
  have isq : ∀ {q : ℝ}, 0 < q → ((√q)⁻¹) ^ 2 * q = 1 := fun {q} h => by rw [inv_pow, sq_sqrt h.le, inv_mul_cancel₀ h.ne']
  obtain ⟨t0, t1, t2⟩ := prod_tail hu hv h1 h2 h3 hUV (inv_pos.mpr (sqrt_pos.mpr p1)) (inv_pos.mpr (sqrt_pos.mpr P1)) (isq p1) (isq P1)
  refine ⟨⟨by rw [eD]; exact mul_pos d0 p1, out hx h.hx, out hy h.hy, out hz h.hz⟩, ?_⟩
  have e0 : Z0 (a + x) (b + y) (c + z) = Z0 a b c * ((1 - (mu a * x + (1 - a ^ 2)⁻¹ * x ^ 2))⁻¹ * (√(1 + d1 + d2 + d3))⁻¹) := by
    have e : 1 - (a + x) ^ 2 = (1 - a ^ 2) * (1 - (mu a * x + (1 - a ^ 2)⁻¹ * x ^ 2)) := by
      unfold mu; have := r0.ne'; field_simp; ring
    unfold Z0 S; rw [e, eD, sqrt_mul d0.le, mul_inv, mul_inv]; ring
  have eK : K wa wb wc (a + x) (b + y) (c + z) = K wa wb wc a b c + (Kx wa wb wc a b c * x + Ky wb wc a * y + Kz wb wc a * z) + (wa * x ^ 2 - wb * (x * y) - wc * (x * z)) := by
    unfold K Kx Ky Kz; ring
  unfold Gr
  rw [e0, eK]
  set f := (1 - (mu a * x + (1 - a ^ 2)⁻¹ * x ^ 2))⁻¹ * (√(1 + d1 + d2 + d3))⁻¹
  have hxx : |x ^ 2| ≤ X ^ 2 := by have := sq hx; rwa [abs_neg] at this
  have k := add (add (mul t0 (le_refl |K wa wb wc a b c|))
    (mul t1 (add (add (mul (le_refl |Kx wa wb wc a b c|) hx) (mul (le_refl |Ky wb wc a|) hy)) (mul (le_refl |Kz wb wc a|) hz))))
    (mul t2 (add (add (mul (le_refl |wa|) hxx) (mul (abs_neg wb).le (mul hx hy))) (mul (abs_neg wc).le (mul hx hz))))
  have e1 := mul (abs_of_pos z0).le k
  refine (le_of_eq (congrArg _ ?_)).trans (e1.trans (le_of_eq ?_))
  · unfold jq j0 jx jy jz jxx jxy jxz jyy jyz jzz; simp only [d1, d2]; ring
  · unfold Tl T0 T1 T2 G; ring

/-- the three angles of the face with weights -/
def Om (wa wb wc a b c : ℝ) : ℝ := wa * angle a c b + wb * angle b a c + wc * angle c b a

theorem hasDerivAt_Om (wa wb wc : ℝ) {x y z : ℝ → ℝ} {x' y' z' s : ℝ} (hx : HasDerivAt x x' s) (hy : HasDerivAt y y' s) (hz : HasDerivAt z z' s) (h : Pos (x s) (y s) (z s)) :
    HasDerivAt (fun t => Om wa wb wc (x t) (y t) (z t))
      (Gr wa wb wc (x s) (y s) (z s) * x' + Gr wb wc wa (y s) (z s) (x s) * y' + Gr wc wa wb (z s) (x s) (y s) * z') s := by
  have g : Good (x s) (z s) (y s) := ⟨by rw [D_swap]; exact h.d, h.a, h.c, h.b⟩
  have e : ∀ wa wb wc a b c : ℝ, 0 < 1 - a ^ 2 → F wa wb wc a c b = Gr wa wb wc a b c := fun wa wb wc a b c r => by
    unfold F Loc.P Loc.Q Gr Z0 K; rw [S_swap]
    have := r.ne'
    field_simp; ring
  refine (face_deriv wa wb wc hx hy hz g).congr_deriv ?_
  rw [e _ _ _ _ _ _ h.a, e _ _ _ _ _ _ h.b, e _ _ _ _ _ _ h.c]

/-- **Taylor's formula with the tail**, for two triples in the same box of radii -/
theorem taylor (wa wb wc : ℝ) {a b c x y z u v w X Y Z : ℝ} (h : Box a b c X Y Z) (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) (hu : |u| ≤ X) (hv : |v| ≤ Y) (hw : |w| ≤ Z) :
    |Om wa wb wc (a + x) (b + y) (c + z) - Om wa wb wc (a + u) (b + v) (c + w) - (Pc wa wb wc a b c x y z - Pc wa wb wc a b c u v w)|
      ≤ |x - u| * Tl wa wb wc a b c X Y Z + |y - v| * Tl wb wc wa b c a Y Z X + |z - w| * Tl wc wa wb c a b Z X Y := by
  have ln : ∀ x u : ℝ, ∀ t : ℝ, HasDerivAt (fun t => u + t * (x - u)) (x - u) t := fun x u t => by simpa using ((hasDerivAt_id' t).mul_const (x - u)).const_add u
  have ls : ∀ p x u : ℝ, ∀ t : ℝ, HasDerivAt (fun t => p + (u + t * (x - u))) (x - u) t := fun p x u t => (ln x u t).const_add p
  have bd : ∀ {x u X t : ℝ}, |x| ≤ X → |u| ≤ X → t ∈ Set.Icc (0:ℝ) 1 → |u + t * (x - u)| ≤ X := fun {x u X t} hx hu ht => by
    rw [abs_le] at *; constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2, hu.1, hu.2, mul_nonneg ht.1 (sub_nonneg.mpr hx.1), mul_nonneg ht.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.1), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2)]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => Om wa wb wc (a + (u + t * (x - u))) (b + (v + t * (y - v))) (c + (w + t * (z - w)))
      - Pc wa wb wc a b c (u + t * (x - u)) (v + t * (y - v)) (w + t * (z - w)))
    (C := |x - u| * Tl wa wb wc a b c X Y Z + |y - v| * Tl wb wc wa b c a Y Z X + |z - w| * Tl wc wa wb c a b Z X Y)
    (fun t ht => ((hasDerivAt_Om wa wb wc (ls a x u t) (ls b y v t) (ls c z w t) (jet_tail wa wb wc h (bd hx hu ht) (bd hy hv ht) (bd hz hw ht)).1).fun_sub
      (hasDerivAt_Pc wa wb wc h.p (ln x u t) (ln y v t) (ln z w t))).hasDerivWithinAt) fun t ht => ?_
  · refine (le_of_eq ?_).trans key
    rw [Real.norm_eq_abs]; congr 1; simp only [one_mul, zero_mul, add_zero, add_sub_cancel]; ring
  · have ht := Set.Ico_subset_Icc_self ht
    have k1 := (jet_tail wa wb wc h (bd hx hu ht) (bd hy hv ht) (bd hz hw ht)).2
    have k2 := (jet_tail wb wc wa h.rot (bd hy hv ht) (bd hz hw ht) (bd hx hu ht)).2
    have k3 := (jet_tail wc wa wb h.rot.rot (bd hz hw ht) (bd hx hu ht) (bd hy hv ht)).2
    have m : ∀ {p q T d : ℝ}, |p - q| ≤ T → |(p - q) * d| ≤ |d| * T := fun {p q T d} h => by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    rw [Real.norm_eq_abs]
    refine (le_of_eq (congrArg _ ?_)).trans (((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (m (d := x - u) k1) (m (d := y - v) k2))) (m (d := z - w) k3))))
    ring

end Tammes.Tay
