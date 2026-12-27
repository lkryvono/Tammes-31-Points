import Tammes.TayTg
import Tammes.TayRd
import Tammes.TayPass
import Tammes.TayCenN
import Tammes.TayFace

/-! # The columns of a table: tail fields and assembly (worker B) -/

noncomputable section
set_option exponentiation.threshold 40000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

theorem P_sub {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, g i ≤ f i) : P w n f - P w n g = P w n fun i => f i - g i := by
  have : P w n (fun i => f i - g i) + P w n g = P w n f := by rw [P_add]; exact P_congr fun i hi => Nat.sub_add_cancel (h i hi)
  omega

attribute [local irreducible] TayK.ds cR TayK.g1 TayK.g2 e0 fld
/-- the distances to the anchor at the four own controls, times 3 -/
def Dv (u v : ℕ) : ℕ → ℕ
  | 0 => 3 * u
  | 1 => 2 * u + v
  | 2 => u + 2 * v
  | _ => 3 * v
def Dw (l h s : ℕ) : ℕ := Dv (TayK.ds l o) (TayK.ds h o) s

theorem dv_p (u v B : ℕ) (hB : B = 2 ^ 256) : P 256 4 (fun s => Dv u v s * 2 ^ 22) = Dv u v 0 * 2 ^ 22 + Dv u v 1 * 2 ^ 22 * B + Dv u v 2 * 2 ^ 22 * B ^ 2 + Dv u v 3 * 2 ^ 22 * B ^ 3 := by
  unfold P; simp only [pow_mul 2 256, ← hB]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one, pow_one]
theorem dv0 (u v : ℕ) : Dv u v 0 = 3 * u := rfl
theorem dv1 (u v : ℕ) : Dv u v 1 = 2 * u + v := rfl
theorem dv2 (u v : ℕ) : Dv u v 2 = u + 2 * v := rfl
theorem dv3 (u v : ℕ) : Dv u v 3 = 3 * v := rfl
theorem dv_eq (u v : ℕ) : sl (Nat.add (Nat.mul 3 u) (Nat.add (sl (Nat.add (Nat.mul 2 u) v) 256) (Nat.add (sl (Nat.add u (Nat.mul 2 v)) 512) (sl (Nat.mul 3 v) 768)))) 22 = P 256 4 fun s => Dv u v s * 2 ^ 22 := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ 256 := ⟨_, rfl⟩
  have q : ∀ k r : ℕ, k = 256 * r → 2 ^ k = B ^ r := fun k r h => by rw [h, hB, ← pow_mul]
  rw [dv_p u v B hB, dv0, dv1, dv2, dv3, sl_eq, sl_eq, sl_eq, sl_eq, q 256 1 rfl, q 512 2 rfl, q 768 3 rfl]
  rw [Nat.add_eq, Nat.add_eq, Nat.add_eq, Nat.add_eq, Nat.add_eq, Nat.mul_eq, Nat.mul_eq, Nat.mul_eq, Nat.mul_eq]
  ring
theorem dd_eq (l h : ℕ) : dd l h = P 256 4 fun s => Dw l h s * 2 ^ 22 := dv_eq (TayK.ds l o) (TayK.ds h o)

theorem PP (f g : ℕ → ℕ) : P 1024 7 f * P 256 4 g = P 256 28 fun i => f (i / 4) * g (i % 4) := by
  have e : ∀ r, 2 ^ (1024 * r) = ((2 ^ 256) ^ 4) ^ r := fun r => by rw [← pow_mul, ← pow_mul]; congr 1; ring
  unfold P; simp only [e, pow_mul 2 256]
  generalize 2 ^ 256 = B
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMod, Nat.reduceDiv]
  ring

/-- the field `i` of a tail number -/
def tf28 (pp nn : ℕ → ℕ) (l h i : ℕ) : ℕ := pp (i / 4) * (Dw l h (i % 4) * 2 ^ 22) + (2 ^ 255 + 2 ^ 225 + 2 ^ 175) - nn (i / 4) * (Dw l h (i % 4) * 2 ^ 22)

theorem tl_eq {pp nn : ℕ → ℕ} {p n l h : ℕ} (hp : p = P 1024 7 pp) (hn : n = P 1024 7 nn) (bp : ∀ r < 7, pp r ≤ 2 ^ 161) (bn : ∀ r < 7, nn r ≤ 2 ^ 161) (bl : TayK.ds l o ≤ 2 ^ 53) (bh : TayK.ds h o ≤ 2 ^ 53) :
    tl p n l h = P 256 28 (tf28 pp nn l h) ∧ ∀ i < 28, tf28 pp nn l h i < 2 ^ 256 ∧ (tf28 pp nn l h i : ℤ) = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 + ((pp (i / 4) : ℤ) - nn (i / 4)) * Dw l h (i % 4) * 2 ^ 22 := by
  have bw : ∀ s, Dw l h s ≤ 2 ^ 55 := fun s => by unfold Dw; generalize TayK.ds l o = u at *; generalize TayK.ds h o = v at *; unfold Dv; split <;> omega
  have sm : ∀ {x s : ℕ}, x ≤ 2 ^ 161 → x * (Dw l h s * 2 ^ 22) ≤ 2 ^ 238 := fun {x s} hx => (Nat.mul_le_mul hx (Nat.mul_le_mul_right _ (bw s))).trans (by norm_num)
  have dv : ∀ {i}, i < 28 → i / 4 < 7 := fun h => by omega
  have le : ∀ i < 28, nn (i / 4) * (Dw l h (i % 4) * 2 ^ 22) ≤ pp (i / 4) * (Dw l h (i % 4) * 2 ^ 22) + (2 ^ 255 + 2 ^ 225 + 2 ^ 175) := fun i hi =>
    (sm (bn _ (dv hi))).trans ((by norm_num : 2 ^ 238 ≤ 2 ^ 255 + 2 ^ 225 + 2 ^ 175).trans (Nat.le_add_left _ _))
  constructor
  · have e : tl p n l h = p * dd l h + rep 256 28 (2 ^ 255 + 2 ^ 225 + 2 ^ 175) - n * dd l h := rfl
    rw [e, hp, hn, dd_eq, PP, PP, rep_eq (by norm_num), P_add, P_sub le]; rfl
  · intro i hi
    constructor
    · refine lt_of_le_of_lt ((Nat.sub_le _ _).trans (Nat.add_le_add_right (sm (bp _ (dv hi))) _)) (by norm_num)
    · unfold tf28; rw [Nat.cast_sub (le i hi)]; push_cast; ring

section
variable (a b c x f X Y Z : ℕ)
/-- positive and negative parts of the seven tail numbers of the corner `i` -/
def pp : ℕ → ℕ → ℕ
  | 0, 0 => e0 x f X * cR a
  | 0, 1 => 2 ^ 42 * TayK.g1 x f X X * (2 * a)
  | 0, 4 => 2 ^ 84 * TayK.g2 x f X X
  | 1, 0 => e0 x f X * fld 128 x 6
  | 1, 3 => 2 ^ 84 * TayK.g1 x f X Z
  | 1, 5 => 2 ^ 84 * TayK.g2 x f X Y
  | 2, 0 => e0 x f X * fld 128 x 5
  | 2, 2 => 2 ^ 84 * TayK.g1 x f X Y
  | 2, 6 => 2 ^ 84 * TayK.g2 x f X Z
  | _, _ => 0
def nn : ℕ → ℕ → ℕ
  | 1, 0 => 2 ^ 85 * e0 x f X
  | 1, 1 => 2 ^ 42 * TayK.g1 x f X X * b
  | 1, 2 => TayK.g1 x f X Y * (2 ^ 42 * a)
  | 2, 0 => 2 ^ 85 * e0 x f X
  | 2, 1 => 2 ^ 42 * TayK.g1 x f X X * c
  | 2, 3 => TayK.g1 x f X Z * (2 ^ 42 * a)
  | _, _ => 0
variable (l h : ℕ)
def kk (i : ℕ) : ℕ := Nat.rec (motive := fun _ => ℕ) (k0 a x f X l h) (fun i' _ => Nat.rec (motive := fun _ => ℕ) (k1 a b x f X Y Z l h) (fun _ _ => k2 a c x f X Y Z l h) i') i
theorem kk0 : kk a b c x f X Y Z l h 0 = k0 a x f X l h := rfl
theorem kk1 : kk a b c x f X Y Z l h 1 = k1 a b x f X Y Z l h := rfl
theorem kk2 : kk a b c x f X Y Z l h 2 = k2 a c x f X Y Z l h := rfl

theorem P7 (f : ℕ → ℕ) (B : ℕ) (hB : B = 2 ^ 1024) : P 1024 7 f = f 0 + f 1 * B + f 2 * B ^ 2 + f 3 * B ^ 3 + f 4 * B ^ 4 + f 5 * B ^ 5 + f 6 * B ^ 6 := by
  unfold P; simp only [pow_mul 2 1024, ← hB, Finset.sum_range_succ, Finset.sum_range_zero]; ring

theorem kk_eq {i : ℕ} (hi : i < 3) : kk a b c x f X Y Z l h i = tl (P 1024 7 (pp a x f X Y Z i)) (P 1024 7 (nn a b c x f X Y Z i)) l h := by
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ 1024 := ⟨_, rfl⟩
  have s : ∀ x k r : ℕ, x * 2 ^ (1024 * r + k) = x * 2 ^ k * B ^ r := fun x k r => by rw [hB, ← pow_mul, pow_add]; ring
  have q : ∀ k r e : ℕ, e = 1024 * r + k → ∀ x : ℕ, x * 2 ^ e = x * 2 ^ k * B ^ r := fun k r e h x => by rw [h]; exact s x k r
  have t1 := q 0 1 1024 (by norm_num)
  have t2 := q 0 2 2048 (by norm_num)
  have t3 := q 0 3 3072 (by norm_num)
  have u2 := q 84 2 2132 (by norm_num)
  have u3 := q 84 3 3156 (by norm_num)
  have u4 := q 84 4 4180 (by norm_num)
  have u5 := q 84 5 5204 (by norm_num)
  have u6 := q 84 6 6228 (by norm_num)
  have eq : ∀ {p q p' q' : ℕ}, p = p' → q = q' → tl p q l h = tl p' q' l h := fun h k => by rw [h, k]
  have uv : TayK.u = 2 ^ 42 := by unfold TayK.u; norm_num
  interval_cases i
  · rw [kk0]; unfold k0 gu; exact eq (by rw [P7 _ B hB]; simp only [pp, sl_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, uv, t1, t2, t3, u2, u3, u4, u5, u6]; ring) (by rw [P7 _ B hB]; simp only [nn, sl_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, uv, t1, t2, t3, u2, u3, u4, u5, u6]; ring)
  · rw [kk1]; unfold k1 gu n0; exact eq (by rw [P7 _ B hB]; simp only [pp, sl_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, uv, t1, t2, t3, u2, u3, u4, u5, u6]; ring) (by rw [P7 _ B hB]; simp only [nn, sl_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, uv, t1, t2, t3, u2, u3, u4, u5, u6]; ring)
  · rw [kk2]; unfold k2 gu n0; exact eq (by rw [P7 _ B hB]; simp only [pp, sl_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, uv, t1, t2, t3, u2, u3, u4, u5, u6]; ring) (by rw [P7 _ B hB]; simp only [nn, sl_eq, Nat.add_eq, Nat.mul_eq, Nat.pow_eq, uv, t1, t2, t3, u2, u3, u4, u5, u6]; ring)

/-- the sign of a tail form in the table -/
def sg (r : Fin 7) : ℝ := if r = 0 then -1 else 1
theorem sg0 : sg 0 = -1 := if_pos rfl
theorem sg1 {r : Fin 7} (h : r ≠ 0) : sg r = 1 := if_neg h
variable {a b c x f X Y Z}
theorem pn_real (H : CenD a b c) (hA : Aux x a b c) {i : ℕ} (hi : i < 3) (r : Fin 7) :
    (pp a x f X Y Z i r : ℝ) - nn a b c x f X Y Z i r = sg r * 2 ^ 84 * GN x f X Y Z r * tv (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) r (un i 0) (un i 1) (un i 2) := by
  have R := cR_real H
  have f5 : (fld 128 x 5 : ℝ) = 2 ^ 85 + (c * a - 2 ^ 42 * b) := by exact_mod_cast hA.f5
  have f6 : (fld 128 x 6 : ℝ) = 2 ^ 85 + (a * b - 2 ^ 42 * c) := by exact_mod_cast hA.f6
  interval_cases i
  · rw [show (un 0 0 : ℝ) = 1 from if_pos rfl, show (un 0 1 : ℝ) = 0 from if_neg (by norm_num), show (un 0 2 : ℝ) = 0 from if_neg (by norm_num)]
    fin_cases r
    · show ((e0 x f X * cR a : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 0 * 2 ^ 84 * ((e0 x f X : ℕ) : ℝ) * Tay.K 1 0 0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      rw [sg0]; push_cast; rw [R]
      unfold Tay.K; ring
    · show ((2 ^ 42 * TayK.g1 x f X X * (2 * a) : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 1 * 2 ^ 84 * ((TayK.g1 x f X X : ℕ) : ℝ) * Tay.Kx 1 0 0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Kx; ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 2 * 2 ^ 84 * ((TayK.g1 x f X Y : ℕ) : ℝ) * Tay.Ky 0 0 (a / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Ky; ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 3 * 2 ^ 84 * ((TayK.g1 x f X Z : ℕ) : ℝ) * Tay.Kz 0 0 (a / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Kz; ring
    · show ((2 ^ 84 * TayK.g2 x f X X : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 4 * 2 ^ 84 * ((TayK.g2 x f X X : ℕ) : ℝ) * (1:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 5 * 2 ^ 84 * ((TayK.g2 x f X Y : ℕ) : ℝ) * (0:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 6 * 2 ^ 84 * ((TayK.g2 x f X Z : ℕ) : ℝ) * (0:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
  · rw [show (un 1 0 : ℝ) = 0 from if_neg (by norm_num), show (un 1 1 : ℝ) = 1 from if_pos rfl, show (un 1 2 : ℝ) = 0 from if_neg (by norm_num)]
    fin_cases r
    · show ((e0 x f X * fld 128 x 6 : ℕ) : ℝ) - ((2 ^ 85 * e0 x f X : ℕ) : ℝ) = sg 0 * 2 ^ 84 * ((e0 x f X : ℕ) : ℝ) * Tay.K 0 1 0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      rw [sg0]; push_cast; rw [f6]
      unfold Tay.K; ring
    · show ((0 : ℕ) : ℝ) - ((2 ^ 42 * TayK.g1 x f X X * b : ℕ) : ℝ) = sg 1 * 2 ^ 84 * ((TayK.g1 x f X X : ℕ) : ℝ) * Tay.Kx 0 1 0 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Kx; ring
    · show ((0 : ℕ) : ℝ) - ((TayK.g1 x f X Y * (2 ^ 42 * a) : ℕ) : ℝ) = sg 2 * 2 ^ 84 * ((TayK.g1 x f X Y : ℕ) : ℝ) * Tay.Ky 1 0 (a / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Ky; ring
    · show ((2 ^ 84 * TayK.g1 x f X Z : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 3 * 2 ^ 84 * ((TayK.g1 x f X Z : ℕ) : ℝ) * Tay.Kz 1 0 (a / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Kz; ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 4 * 2 ^ 84 * ((TayK.g2 x f X X : ℕ) : ℝ) * (0:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
    · show ((2 ^ 84 * TayK.g2 x f X Y : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 5 * 2 ^ 84 * ((TayK.g2 x f X Y : ℕ) : ℝ) * (1:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 6 * 2 ^ 84 * ((TayK.g2 x f X Z : ℕ) : ℝ) * (0:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
  · rw [show (un 2 0 : ℝ) = 0 from if_neg (by norm_num), show (un 2 1 : ℝ) = 0 from if_neg (by norm_num), show (un 2 2 : ℝ) = 1 from if_pos rfl]
    fin_cases r
    · show ((e0 x f X * fld 128 x 5 : ℕ) : ℝ) - ((2 ^ 85 * e0 x f X : ℕ) : ℝ) = sg 0 * 2 ^ 84 * ((e0 x f X : ℕ) : ℝ) * Tay.K 0 0 1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      rw [sg0]; push_cast; rw [f5]
      unfold Tay.K; ring
    · show ((0 : ℕ) : ℝ) - ((2 ^ 42 * TayK.g1 x f X X * c : ℕ) : ℝ) = sg 1 * 2 ^ 84 * ((TayK.g1 x f X X : ℕ) : ℝ) * Tay.Kx 0 0 1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Kx; ring
    · show ((2 ^ 84 * TayK.g1 x f X Y : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 2 * 2 ^ 84 * ((TayK.g1 x f X Y : ℕ) : ℝ) * Tay.Ky 0 1 (a / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Ky; ring
    · show ((0 : ℕ) : ℝ) - ((TayK.g1 x f X Z * (2 ^ 42 * a) : ℕ) : ℝ) = sg 3 * 2 ^ 84 * ((TayK.g1 x f X Z : ℕ) : ℝ) * Tay.Kz 0 1 (a / 2 ^ 42)
      rw [sg1 (by decide)]; push_cast
      unfold Tay.Kz; ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 4 * 2 ^ 84 * ((TayK.g2 x f X X : ℕ) : ℝ) * (0:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
    · show ((0 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 5 * 2 ^ 84 * ((TayK.g2 x f X Y : ℕ) : ℝ) * (0:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring
    · show ((2 ^ 84 * TayK.g2 x f X Z : ℕ) : ℝ) - ((0 : ℕ) : ℝ) = sg 6 * 2 ^ 84 * ((TayK.g2 x f X Z : ℕ) : ℝ) * (1:ℝ)
      rw [sg1 (by decide)]; push_cast
      ring

theorem pn_bd (H : CenD a b c) (hA : Aux x a b c) (ht : tailOk x f X Y Z = true) {i : ℕ} (hi : i < 3) : (∀ r < 7, pp a x f X Y Z i r ≤ 2 ^ 161) ∧ ∀ r < 7, nn a b c x f X Y Z i r ≤ 2 ^ 161 := by
  have la := (lt42 H.ra).le; have lb := (lt42 H.rb).le; have lc := (lt42 H.rc).le
  have s : e0 x f X + (TayK.g1 x f X X + (TayK.g1 x f X Y + (TayK.g1 x f X Z + (TayK.g2 x f X X + (TayK.g2 x f X Y + TayK.g2 x f X Z))))) ≤ 2 ^ 72 := Nat.le_of_ble_eq_true (nd_iff.mp ht).2
  have R : cR a ≤ 2 ^ 84 := by have : cR a = 2 ^ 84 - a * a := by unfold cR; rfl
                               rw [this]; exact Nat.sub_le _ _
  have ab : ∀ {u v w : ℕ}, u ≤ 2 ^ 42 → v ≤ 2 ^ 42 → (fld 128 x w : ℤ) = 2 ^ 85 + (u * v - 2 ^ 42 * c) ∨ (fld 128 x w : ℤ) = 2 ^ 85 + (u * v - 2 ^ 42 * b) → fld 128 x w ≤ 2 ^ 86 := fun {u v w} hu hv h => by
    have := Nat.mul_le_mul hu hv
    zify at this ⊢
    rcases h with h | h <;> rw [h] <;> push_cast at * <;> omega
  have f5 := ab lc la (.inr hA.f5); have f6 := ab la lb (.inl hA.f6)
  have m : ∀ {u v V : ℕ}, u ≤ 2 ^ 72 → v ≤ V → V ≤ 2 ^ 89 → u * v ≤ 2 ^ 161 := fun h1 h2 h3 => (Nat.mul_le_mul h1 (h2.trans h3)).trans (by norm_num)
  have m3 : ∀ {u v : ℕ}, u ≤ 2 ^ 72 → v ≤ 2 ^ 43 → 2 ^ 42 * u * v ≤ 2 ^ 161 := fun h1 h2 => by rw [mul_comm (2 ^ 42), mul_assoc]; exact m h1 (Nat.mul_le_mul_left _ h2) (by norm_num)
  have m4 : ∀ {u k : ℕ}, u ≤ 2 ^ 72 → k ≤ 2 ^ 89 → k * u ≤ 2 ^ 161 := fun h1 h2 => by rw [mul_comm]; exact m h1 h2 (le_refl _)
  have n85 : 2 ^ 85 ≤ 2 ^ 89 := by norm_num
  have n84 : 2 ^ 84 ≤ 2 ^ 89 := by norm_num
  have n86 : 2 ^ 86 ≤ 2 ^ 89 := by norm_num
  have a2 : 2 * a ≤ 2 ^ 43 := by omega
  have b2 : b ≤ 2 ^ 43 := by omega
  have c2 : c ≤ 2 ^ 43 := by omega
  have au : 2 ^ 42 * a ≤ 2 ^ 84 := (Nat.mul_le_mul_left _ la).trans (by norm_num)
  have g0 : e0 x f X ≤ 2 ^ 72 := by omega
  have g1x : TayK.g1 x f X X ≤ 2 ^ 72 := by omega
  have g1y : TayK.g1 x f X Y ≤ 2 ^ 72 := by omega
  have g1z : TayK.g1 x f X Z ≤ 2 ^ 72 := by omega
  have g2x : TayK.g2 x f X X ≤ 2 ^ 72 := by omega
  have g2y : TayK.g2 x f X Y ≤ 2 ^ 72 := by omega
  have g2z : TayK.g2 x f X Z ≤ 2 ^ 72 := by omega
  have z : 0 ≤ 2 ^ 161 := Nat.zero_le _
  constructor <;> intro r hr <;> interval_cases i <;> interval_cases r
  exacts [m g0 R n84, m3 g1x a2, z, z, m4 g2x n84, z, z, m g0 f6 n86, z, z, m4 g1z n84, z, m4 g2y n84, z, m g0 f5 n86, z, m4 g1y n84, z, z, z, m4 g2z n84,
    z, z, z, z, z, z, z, m4 g0 n85, m3 g1x b2, m g1y au n84, z, z, z, z, m4 g0 n85, m3 g1x c2, z, m g1z au n84, z, z, z]
end

/-- **a column**: controls and tail put together, change to fields of 96 bits -/
theorem as_dg {C D : ℕ → ℕ} {vC vD : ℕ → ℤ} {k t : ℕ} (hk : k = P 256 36 C) (ht : t = P 256 28 D) (hC : ∀ i < 36, C i < 2 ^ 256 ∧ (C i : ℤ) = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 + vC i)
    (hD : ∀ i < 28, D i < 2 ^ 256 ∧ (D i : ℤ) = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 + vD i) (ok : fok (Nat.add k (sl t 9216)) = true) :
    fin (Nat.add k (sl t 9216)) < 2 ^ (96 * 64) ∧ (∀ j < 64, dg 96 (fin (Nat.add k (sl t 9216))) j < 2 ^ 50) ∧ (∀ i < 36, |(((dg 96 (fin (Nat.add k (sl t 9216))) i : ℤ) - 2 ^ 49 : ℤ) : ℝ) - (vC i : ℝ) / 2 ^ 176| ≤ 1 / 2)
      ∧ ∀ i < 28, |(((dg 96 (fin (Nat.add k (sl t 9216))) (36 + i) : ℤ) - 2 ^ 49 : ℤ) : ℝ) - (vD i : ℝ) / 2 ^ 176| ≤ 1 / 2 := by
  have e : Nat.add k (sl t 9216) = P 256 64 fun i => if i < 36 then C i else D (i - 36) := by
    rw [← P_cat 256 36 28 C D, ← hk, ← ht, sl_eq, mul_comm t]
    rfl
  rw [e] at ok ⊢
  have lt : ∀ i < 64, (if i < 36 then C i else D (i - 36)) < 2 ^ 256 := fun i hi => by
    split
    · exact (hC i (by assumption)).1
    · exact (hD (i - 36) (by omega)).1
  refine ⟨?_, fun j hj => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [fin_eq lt]; exact P_lt fun i _ => (Nat.mod_lt _ (Nat.two_pow_pos _)).trans (by norm_num)
  · by_cases h : j < 36
    · exact (fin_dg lt ok hj (v := vC j) (by rw [if_pos h]; exact (hC j h).2)).1
    · exact (fin_dg lt ok hj (v := vD (j - 36)) (by rw [if_neg h]; exact (hD (j - 36) (by omega)).2)).1
  · exact (fin_dg lt ok (by omega) (v := vC i) (by rw [if_pos hi]; exact (hC i hi).2)).2
  · exact (fin_dg lt ok (by omega) (v := vD i) (by rw [if_neg (by omega), Nat.add_sub_cancel_left]; exact (hD i hi).2)).2

end Tammes.TayK
