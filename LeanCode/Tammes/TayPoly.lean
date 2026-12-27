import Tammes.TayAngle

/-! # The tables of a face for one pass (worker B): cubic polynomial in Bernstein form, own side by own side

`Tammes/TayAngle.lean` gives `Om X - Om A = Pc (X - t) - Pc (A - t)` up to the tail. Here the polynomial is expanded around `A`, every monomial is distributed over the sides (preferred sides first), and the part of
a side is written in Bernstein form of degree 3 in its own product and 2 in the two others. Everything for the side `a`; the other two sides by rotation. -/

noncomputable section
namespace Tammes.Tay
open Real Tammes.Loc

/-! ## Expansion around the anchor, `d, e, f = A - t` -/
section shift
variable (wa wb wc a b c d e f : ℝ)
def e100 : ℝ := jq wa wb wc a b c d e f
def e200 : ℝ := (jx wa wb wc a b c + 2 * jxx wa wb wc a b c * d + jxy wa wb wc a b c * e + jxz wa wb wc a b c * f) / 2
def e110 : ℝ := jy wa wb wc a b c + jxy wa wb wc a b c * d + 2 * jyy wa wb wc a b c * e + jyz wa wb wc a b c * f
def e101 : ℝ := jz wa wb wc a b c + jxz wa wb wc a b c * d + jyz wa wb wc a b c * e + 2 * jzz wa wb wc a b c * f
end shift

/-- the part of the monomial with exponents `i, j, k` that goes to the first side; `p, q, r`: preferred sides -/
def fr (p q r : Bool) (i j k : ℕ) : ℝ :=
  let P : ℕ := if p then i else 0
  let Q : ℕ := if q then j else 0
  let R : ℕ := if r then k else 0
  if P + Q + R = 0 then (i : ℝ) / ((i + j + k : ℕ) : ℝ) else (P : ℝ) / ((P + Q + R : ℕ) : ℝ)

/-- the part of the polynomial that belongs to the side `a` -/
def GG (p q r : Bool) (wa wb wc a b c d e f x y z : ℝ) : ℝ :=
  fr p q r 1 0 0 * e100 wa wb wc a b c d e f * x + fr p q r 2 0 0 * e200 wa wb wc a b c d e f * x ^ 2
  + fr p q r 1 1 0 * e110 wa wb wc a b c d e f * (x * y) + fr p q r 1 0 1 * e101 wa wb wc a b c d e f * (x * z)
  + fr p q r 3 0 0 * (jxx wa wb wc a b c / 3) * x ^ 3 + fr p q r 2 1 0 * (jxy wa wb wc a b c / 2) * (x ^ 2 * y) + fr p q r 2 0 1 * (jxz wa wb wc a b c / 2) * (x ^ 2 * z)
  + fr p q r 1 2 0 * jyy wa wb wc a b c * (x * y ^ 2) + fr p q r 1 0 2 * jzz wa wb wc a b c * (x * z ^ 2) + fr p q r 1 1 1 * jyz wa wb wc a b c * (x * y * z)

/-- **the three parts make up the polynomial** -/
theorem GG_sum (p q r : Bool) (wa wb wc : ℝ) {a b c : ℝ} (h : Pos a b c) (d e f x y z : ℝ) :
    Pc wa wb wc a b c (d + x) (e + y) (f + z) - Pc wa wb wc a b c d e f
      = GG p q r wa wb wc a b c d e f x y z + GG q r p wb wc wa b c a e f d y z x + GG r p q wc wa wb c a b f d e z x y := by
  have h2 := h.rot; have h3 := h2.rot
  unfold GG e100 e200 e110 e101 Pc jq
  rw [← closed_y wa wb wc h, ← closed_y wb wc wa h2, ← closed_y wc wa wb h3, closed_xy wa wb wc h, closed_xy wb wc wa h2, closed_xy wc wa wb h3,
    closed_yy wa wb wc h, closed_yy wb wc wa h2, closed_yy wc wa wb h3, ← closed_yz wb wc wa h2, ← closed_yz wa wb wc h]
  cases p <;> cases q <;> cases r <;> simp only [fr] <;> norm_num <;> ring

/-! ## Bernstein form -/

/-- Bernstein polynomials of degree 3 and 2 -/
def be (l : ℝ) : Fin 4 → ℝ := ![(1 - l) ^ 3, 3 * l * (1 - l) ^ 2, 3 * l ^ 2 * (1 - l), l ^ 3]
def bq (l : ℝ) : Fin 3 → ℝ := ![(1 - l) ^ 2, 2 * l * (1 - l), l ^ 2]
theorem be_nonneg {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (s : Fin 4) : 0 ≤ be l s := by
  have := sub_nonneg.mpr h1
  fin_cases s <;> simp [be] <;> positivity
theorem bq_nonneg {l : ℝ} (h0 : 0 ≤ l) (h1 : l ≤ 1) (s : Fin 3) : 0 ≤ bq l s := by
  have := sub_nonneg.mpr h1
  fin_cases s <;> simp [bq] <;> positivity
theorem be_sum (l : ℝ) : ∑ s, be l s = 1 := by simp [Fin.sum_univ_four, be]; ring
theorem bq_sum (l : ℝ) : ∑ s, bq l s = 1 := by simp [Fin.sum_univ_three, bq]; ring
/-- the parameter itself in degree 3 (for the target of a row) -/
theorem be_lin (l : ℝ) : ∑ s : Fin 4, be l s * ((s : ℕ) : ℝ) = 3 * l := by simp [Fin.sum_univ_four, be]; ring

/-- controls of `x, x², x³` in degree 3, and of `1, y, y²` in degree 2; `l, u` the ends -/
def B31 (l u : ℝ) : Fin 4 → ℝ := ![l, (2 * l + u) / 3, (l + 2 * u) / 3, u]
def B32 (l u : ℝ) : Fin 4 → ℝ := ![l ^ 2, (l ^ 2 + 2 * (l * u)) / 3, (2 * (l * u) + u ^ 2) / 3, u ^ 2]
def B33 (l u : ℝ) : Fin 4 → ℝ := ![l ^ 3, l ^ 2 * u, l * u ^ 2, u ^ 3]
def B21 (l u : ℝ) : Fin 3 → ℝ := ![l, (l + u) / 2, u]
def B22 (l u : ℝ) : Fin 3 → ℝ := ![l ^ 2, l * u, u ^ 2]

/-- **the controls** of the part of the side `a`; `l u, l' u', l'' u''` = ends of the box minus the anchor -/
def Vc (p q r : Bool) (wa wb wc a b c d e f l u l' u' l'' u'' : ℝ) (s : Fin 4) (h k : Fin 3) : ℝ :=
  fr p q r 1 0 0 * e100 wa wb wc a b c d e f * B31 l u s + fr p q r 2 0 0 * e200 wa wb wc a b c d e f * B32 l u s
  + fr p q r 1 1 0 * e110 wa wb wc a b c d e f * (B31 l u s * B21 l' u' h) + fr p q r 1 0 1 * e101 wa wb wc a b c d e f * (B31 l u s * B21 l'' u'' k)
  + fr p q r 3 0 0 * (jxx wa wb wc a b c / 3) * B33 l u s + fr p q r 2 1 0 * (jxy wa wb wc a b c / 2) * (B32 l u s * B21 l' u' h)
  + fr p q r 2 0 1 * (jxz wa wb wc a b c / 2) * (B32 l u s * B21 l'' u'' k)
  + fr p q r 1 2 0 * jyy wa wb wc a b c * (B31 l u s * B22 l' u' h) + fr p q r 1 0 2 * jzz wa wb wc a b c * (B31 l u s * B22 l'' u'' k)
  + fr p q r 1 1 1 * jyz wa wb wc a b c * (B31 l u s * B21 l' u' h * B21 l'' u'' k)

theorem GG_bern (p q r : Bool) (wa wb wc a b c d e f l u l' u' l'' u'' L M N : ℝ) :
    GG p q r wa wb wc a b c d e f (l + L * (u - l)) (l' + M * (u' - l')) (l'' + N * (u'' - l''))
      = ∑ s, be L s * ∑ h, bq M h * ∑ k, bq N k * Vc p q r wa wb wc a b c d e f l u l' u' l'' u'' s h k := by
  unfold GG Vc
  generalize fr p q r 1 0 0 * e100 wa wb wc a b c d e f = c1
  generalize fr p q r 2 0 0 * e200 wa wb wc a b c d e f = c2
  generalize fr p q r 1 1 0 * e110 wa wb wc a b c d e f = c3
  generalize fr p q r 1 0 1 * e101 wa wb wc a b c d e f = c4
  generalize fr p q r 3 0 0 * (jxx wa wb wc a b c / 3) = c5
  generalize fr p q r 2 1 0 * (jxy wa wb wc a b c / 2) = c6
  generalize fr p q r 2 0 1 * (jxz wa wb wc a b c / 2) = c7
  generalize fr p q r 1 2 0 * jyy wa wb wc a b c = c8
  generalize fr p q r 1 0 2 * jzz wa wb wc a b c = c9
  generalize fr p q r 1 1 1 * jyz wa wb wc a b c = c10
  simp only [Fin.sum_univ_four, Fin.sum_univ_three, be, bq, B31, B32, B33, B21, B22, Matrix.cons_val]
  ring

/-- lower bound of the part of a side by its controls -/
theorem GG_low (p q r : Bool) (wa wb wc a b c d e f l u l' u' l'' u'' : ℝ) {L M N : ℝ} (hL : L ∈ Set.Icc (0:ℝ) 1) (hM : M ∈ Set.Icc (0:ℝ) 1) (hN : N ∈ Set.Icc (0:ℝ) 1)
    (m : Fin 4 → ℝ) (hm : ∀ s h k, m s ≤ Vc p q r wa wb wc a b c d e f l u l' u' l'' u'' s h k) :
    ∑ s, be L s * m s ≤ GG p q r wa wb wc a b c d e f (l + L * (u - l)) (l' + M * (u' - l')) (l'' + N * (u'' - l'')) := by
  rw [GG_bern]
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (be_nonneg hL.1 hL.2 s)
  have k1 : ∀ h, m s ≤ ∑ k, bq N k * Vc p q r wa wb wc a b c d e f l u l' u' l'' u'' s h k := fun h => by
    calc m s = ∑ k, bq N k * m s := by rw [← Finset.sum_mul, bq_sum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hm s h k) (bq_nonneg hN.1 hN.2 k)
  calc m s = ∑ h, bq M h * m s := by rw [← Finset.sum_mul, bq_sum, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun h _ => mul_le_mul_of_nonneg_left (k1 h) (bq_nonneg hM.1 hM.2 h)

/-- distance of a point of the box to the anchor, at the controls of the own side -/
def ds (l u : ℝ) (s : Fin 4) : ℝ := ((3 - ((s : ℕ) : ℝ)) * |l| + ((s : ℕ) : ℝ) * |u|) / 3
theorem ds_low {l u L : ℝ} (hL : L ∈ Set.Icc (0:ℝ) 1) : |l + L * (u - l)| ≤ ∑ s, be L s * ds l u s := by
  have e : ∑ s, be L s * ds l u s = (1 - L) * |l| + L * |u| := by simp [Fin.sum_univ_four, be, ds]; ring
  rw [e, show l + L * (u - l) = (1 - L) * l + L * u by ring]
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hL.2), abs_of_nonneg hL.1]

end Tammes.Tay
