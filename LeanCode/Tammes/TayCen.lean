import Tammes.TayPack
import Tammes.TayPoly

/-! # The numerators of the coefficients of a centre (worker B)
Residues of the kernel numbers = polynomials `num`; `num_J`: they are the jets times a common factor; `num_bd`: sizes. -/

noncomputable section
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

/-! ## Residues -/
theorem cland {n N : ℕ} (hN : N = 2 ^ n) (x : ℕ) : ((Nat.land x (msk n) : ℕ) : ZMod N) = x := by rw [land_msk, ← hN, ZMod.natCast_mod]
theorem cmsk {n N : ℕ} (hN : N = 2 ^ n) : ((msk n : ℕ) : ZMod N) = -1 := by
  have h : msk n + 1 = N := by rw [hN, msk_eq]; have := Nat.two_pow_pos n; omega
  have := congrArg (Nat.cast (R := ZMod N)) h
  rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at this
  exact eq_neg_of_add_eq_zero_left this
section
variable {N : ℕ} (hN : N = 2 ^ 3072)
include hN
theorem ml_c (x y : ℕ) : ((ml x y : ℕ) : ZMod N) = x * y := (cland hN _).trans (Nat.cast_mul _ _)
theorem ng_c (x : ℕ) : ((ng x : ℕ) : ZMod N) = -x := by
  refine (cland hN _).trans ((Nat.cast_mul x m3).trans ?_); rw [show m3 = msk 3072 from rfl, cmsk hN]; ring
theorem alp_c (a b c : ℕ) : ((alp a b c : ℕ) : ZMod N) = b * c - 2 ^ 42 * a := by
  refine (cland hN _).trans ?_
  have : Nat.add (Nat.mul b c) (Nat.mul (Nat.mul u a) m3) = b * c + 2 ^ 42 * a * msk 3072 := rfl
  rw [this, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, cmsk hN]; push_cast; ring
end

/-! ## The numerators as polynomials, over every ring; `x y z` = weights of the corners -/
section poly
variable {A : Type*} [CommRing A] (u x y z a b c R D : A)
def nK : A := -(R * x + (a * b - u * c) * y + (c * a - u * b) * z)
def nX : A := 2 * a * x - (b * y + c * z)
def nY : A := u * z - a * y
def nZ : A := u * y - a * z
def nN : A := 2 * a * D - (b * c - u * a) * R
def num : Fin 10 → A := ![2 * nK u x y z a b c R * (R ^ 2 * D ^ 2),
  2 * u * (R * D) * (nX x y z a b c * (R * D) + nK u x y z a b c R * nN u a b c R D),
  2 * u * (R ^ 2 * D) * (nY u y z a * D - nK u x y z a b c R * (c * a - u * b)),
  2 * u * (R ^ 2 * D) * (nZ u y z a * D - nK u x y z a b c R * (a * b - u * c)),
  u ^ 2 * (2 * (R ^ 2 * D ^ 2) * x + 2 * (R * D) * (nX x y z a b c * nN u a b c R D) + nK u x y z a b c R * (2 * R * D ^ 2 + 8 * a ^ 2 * D ^ 2 + u * (R ^ 2 * D) + 3 * R ^ 2 * (b * c - u * a) ^ 2 - 4 * a * (R * D) * (b * c - u * a))),
  2 * u ^ 2 * (-(R ^ 2 * D ^ 2 * y) - R ^ 2 * D * (nX x y z a b c * (c * a - u * b)) + R * D * (nY u y z a * nN u a b c R D)
    + nK u x y z a b c R * (-(c * (R ^ 2 * D)) + 3 * R ^ 2 * ((b * c - u * a) * (c * a - u * b)) - 2 * a * (R * D) * (c * a - u * b))),
  2 * u ^ 2 * (-(R ^ 2 * D ^ 2 * z) - R ^ 2 * D * (nX x y z a b c * (a * b - u * c)) + R * D * (nZ u y z a * nN u a b c R D)
    + nK u x y z a b c R * (-(b * (R ^ 2 * D)) + 3 * R ^ 2 * ((b * c - u * a) * (a * b - u * c)) - 2 * a * (R * D) * (a * b - u * c))),
  u ^ 2 * (-(2 * (R ^ 2 * D) * (nY u y z a * (c * a - u * b))) + nK u x y z a b c R * (u * (R ^ 2 * D) + 3 * R ^ 2 * (c * a - u * b) ^ 2)),
  2 * u ^ 2 * (-(R ^ 2 * D * (nY u y z a * (a * b - u * c) + nZ u y z a * (c * a - u * b))) + nK u x y z a b c R * (-(a * (R ^ 2 * D)) + 3 * R ^ 2 * ((c * a - u * b) * (a * b - u * c)))),
  u ^ 2 * (-(2 * (R ^ 2 * D) * (nZ u y z a * (a * b - u * c))) + nK u x y z a b c R * (u * (R ^ 2 * D) + 3 * R ^ 2 * (a * b - u * c) ^ 2))]

theorem num_lin (m : Fin 10) : num u x y z a b c R D m = x * num u 1 0 0 a b c R D m + y * num u 0 1 0 a b c R D m + z * num u 0 0 1 a b c R D m := by
  fin_cases m <;> simp only [num, nK, nX, nY, nZ, nN, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem num_map {B : Type*} [CommRing B] (φ : A →+* B) (m : Fin 10) : φ (num u x y z a b c R D m) = num (φ u) (φ x) (φ y) (φ z) (φ a) (φ b) (φ c) (φ R) (φ D) m := by
  have h2 : φ 2 = 2 := map_ofNat φ 2
  have h3 : φ 3 = 3 := map_ofNat φ 3
  have h4 : φ 4 = 4 := map_ofNat φ 4
  have h8 : φ 8 = 8 := map_ofNat φ 8
  fin_cases m <;> simp only [num, nK, nX, nY, nZ, nN, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue, map_mul, map_add, map_sub, map_neg, map_pow, h2, h3, h4, h8]
end poly

/-- the ten numbers of the kernel -/
def pn (a b c D : ℕ) : Fin 10 → ℕ := ![p0 a b c D, p1 a b c D, p2 a b c D, p3 a b c D, p4 a b c D, p5 a b c D, p6 a b c D, p7 a b c D, p8 a b c D, p9 a b c D]

section
variable {N : ℕ} (hN : N = 2 ^ 3072) (a b c D : ℕ)
theorem c_mul (x y : ℕ) : ((Nat.mul x y : ℕ) : ZMod N) = x * y := Nat.cast_mul x y
theorem c_add (x y : ℕ) : ((Nat.add x y : ℕ) : ZMod N) = x + y := Nat.cast_add x y
theorem u_c : ((u : ℕ) : ZMod N) = 2 ^ 42 := by rw [show u = 2 ^ 42 from rfl, Nat.cast_pow, Nat.cast_ofNat]
theorem uu_c : ((uu : ℕ) : ZMod N) = (2 ^ 42) ^ 2 := by rw [show uu = (2 ^ 42) ^ 2 from rfl, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
include hN
theorem Kp_c : ((cKp a b c : ℕ) : ZMod N) = nK (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) := by
  refine (ng_c hN _).trans ?_
  rw [show m3 = msk 3072 from rfl, cland hN]
  simp only [c_mul, c_add, alp_c hN, nK]; ring
theorem Kx_c : ((cKx a b c : ℕ) : ZMod N) = nX 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c := by
  unfold cKx nX; simp only [c_mul, c_add, ng_c hN, Nat.cast_ofNat]; ring
theorem Ky_c : ((cKy a : ℕ) : ZMod N) = nY (2 ^ 42) ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a := by
  unfold cKy nY; simp only [c_mul, c_add, ng_c hN, u_c]; ring
theorem Kz_c : ((cKz a : ℕ) : ZMod N) = nZ (2 ^ 42) ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a := by
  unfold cKz nZ; simp only [c_mul, c_add, ng_c hN, u_c]; ring
theorem N_c : ((cN a b c D : ℕ) : ZMod N) = nN (2 ^ 42) (a : ZMod N) b c ((cR a : ℕ) : ZMod N) D := by
  refine (cland hN _).trans ?_
  simp only [c_mul, c_add, ng_c hN, ml_c hN, alp_c hN, Nat.cast_ofNat, nN]; ring
omit hN in
theorem vec10 {α : Type*} {P : Fin 10 → α → Prop} {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : α} (h0 : P 0 x0) (h1 : P 1 x1) (h2 : P 2 x2) (h3 : P 3 x3) (h4 : P 4 x4) (h5 : P 5 x5) (h6 : P 6 x6) (h7 : P 7 x7)
    (h8 : P 8 x8) (h9 : P 9 x9) (m : Fin 10) : P m (![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] m) := by
  fin_cases m
  exacts [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]
omit hN in
theorem RD_c : ((cRD a D : ℕ) : ZMod N) = (cR a : ℕ) * D := Nat.cast_mul _ _
omit hN in
theorem R2_c : ((cR2 a : ℕ) : ZMod N) = (cR a : ℕ) ^ 2 := by rw [pow_two]; exact Nat.cast_mul _ _
omit hN in
theorem D2_c : ((cD2 D : ℕ) : ZMod N) = (D : ZMod N) ^ 2 := by rw [pow_two]; exact Nat.cast_mul _ _
omit hN in
theorem Q_c : ((cQ a D : ℕ) : ZMod N) = (cR a : ℕ) ^ 2 * (D : ZMod N) ^ 2 := by rw [← R2_c, ← D2_c]; exact Nat.cast_mul _ _
omit hN in
theorem R2D_c : ((cR2D a D : ℕ) : ZMod N) = (cR a : ℕ) ^ 2 * (D : ZMod N) := by rw [pow_two, mul_assoc, ← RD_c]; exact Nat.cast_mul _ _
theorem p0_c : ((p0 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 0 := by
  unfold p0
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p1_c : ((p1 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 1 := by
  unfold p1
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p2_c : ((p2 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 2 := by
  unfold p2
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p3_c : ((p3 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 3 := by
  unfold p3
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p4_c : ((p4 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 4 := by
  unfold p4
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p5_c : ((p5 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 5 := by
  unfold p5
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p6_c : ((p6 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 6 := by
  unfold p6
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p7_c : ((p7 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 7 := by
  unfold p7
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p8_c : ((p8 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 8 := by
  unfold p8
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
theorem p9_c : ((p9 a b c D : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D 9 := by
  unfold p9
  simp only [ml_c hN, c_mul, c_add, ng_c hN, alp_c hN, Kp_c hN, Kx_c hN, Ky_c hN, Kz_c hN, N_c hN, RD_c, R2_c, D2_c, Q_c, R2D_c, Nat.cast_ofNat, u_c, uu_c]
  simp only [num, Matrix.cons_val] <;> ring
/-- **the kernel numbers are the numerators**, the corners with the weights `1, 2^1024, 2^2048` -/
theorem pn_c (m : Fin 10) : ((pn a b c D m : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D m :=
  vec10 (P := fun m x => ((x : ℕ) : ZMod N) = num (2 ^ 42) 1 ((w1 : ℕ) : ZMod N) ((w2 : ℕ) : ZMod N) a b c ((cR a : ℕ) : ZMod N) D m)
    (p0_c hN a b c D) (p1_c hN a b c D) (p2_c hN a b c D) (p3_c hN a b c D) (p4_c hN a b c D) (p5_c hN a b c D) (p6_c hN a b c D) (p7_c hN a b c D) (p8_c hN a b c D) (p9_c hN a b c D) m
end

/-! ## Sizes -/
theorem bd_add {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) : |x + y| ≤ A + B := (abs_add_le _ _).trans (add_le_add h k)
theorem bd_sub {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) : |x - y| ≤ A + B := (abs_sub _ _).trans (add_le_add h k)
theorem bd_neg {x A : ℝ} (h : |x| ≤ A) : |-x| ≤ A := by rwa [abs_neg]
theorem bd_mul {x y A B : ℝ} (h : |x| ≤ A) (k : |y| ≤ B) : |x * y| ≤ A * B := by rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
theorem bd_pow {x A : ℝ} (n : ℕ) (h : |x| ≤ A) : |x ^ n| ≤ A ^ n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
theorem bd_ofNat (n : ℕ) [n.AtLeastTwo] : |(OfNat.ofNat n : ℝ)| ≤ OfNat.ofNat n := by rw [abs_of_nonneg (Nat.ofNat_nonneg n)]
theorem bd_one : |(1:ℝ)| ≤ 1 := by simp
/-- a bound for the absolute value of a polynomial from bounds of its variables -/
macro "bnd" : tactic => `(tactic| repeat' (with_reducible first | assumption | exact bd_one | exact bd_ofNat _ | apply bd_add | apply bd_sub | apply bd_neg | apply bd_mul | apply bd_pow))

theorem bd_fin {x A B : ℝ} (h : |x| ≤ A) (k : A ≤ B) : |x| ≤ B := h.trans k
theorem num_bd {x y z a b c R D : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hR : |R| ≤ 1) (hD : |D| ≤ 1) (m : Fin 10) :
    |num 1 x y z a b c R D m| ≤ 2 ^ 8 := by
  fin_cases m <;> simp only [num, nK, nX, nY, nZ, nN, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> exact bd_fin (by bnd) (by norm_num)

theorem num_scale (x y z a b c R D : ℝ) (m : Fin 10) :
    num (2 ^ 42) x y z (2 ^ 42 * a) (2 ^ 42 * b) (2 ^ 42 * c) (2 ^ 84 * R) (2 ^ 126 * D) m = 2 ^ 504 * num 1 x y z a b c R D m := by
  have e : ∀ v : ℝ, num v x y z (v * a) (v * b) (v * c) (v ^ 2 * R) (v ^ 3 * D) m = v ^ 12 * num 1 x y z a b c R D m := fun v => by
    fin_cases m <;> simp only [num, nK, nX, nY, nZ, nN, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
  have := e (2 ^ 42)
  rwa [← pow_mul, ← pow_mul, ← pow_mul] at this

/-- the ten jets -/
def J (x y z a b c : ℝ) : Fin 10 → ℝ := ![j0 x y z a b c, jx x y z a b c, jy x y z a b c, jz x y z a b c, jxx x y z a b c, jxy x y z a b c, jxz x y z a b c, jyy x y z a b c, jyz x y z a b c, jzz x y z a b c]

theorem num_J (x y z : ℝ) {a b c : ℝ} (h : Pos a b c) (m : Fin 10) :
    num 1 x y z a b c (1 - a ^ 2) (Loc.D a b c) m * Loc.S a b c = 2 * (1 - a ^ 2) ^ 3 * Loc.D a b c ^ 2 * J x y z a b c m := by
  have hr := h.a.ne'; have hd := h.d.ne'
  have e1 : Loc.D b c a = Loc.D a b c := D_rot' a b c
  have e2 : Loc.D c a b = Loc.D a b c := by rw [← D_rot' c a b]
  have hK : K x y z a b c = -((1 - a ^ 2) * x) + (c - a * b) * y + (b - a * c) * z := by unfold K; ring
  fin_cases m <;> simp only [num, nK, nX, nY, nZ, nN, J, j0, jx, jy, jz, jxx, jxy, jxz, jyy, jyz, jzz, hK, Kx, Ky, Kz, Da, Tay.mu, Z0, e1, e2, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    (clear hK e1 e2; generalize Loc.S a b c = S; generalize Loc.D a b c = d at *; generalize 1 - a ^ 2 = r at *; field_simp; ring)

end Tammes.TayK
