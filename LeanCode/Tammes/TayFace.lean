import Tammes.TayPoly

/-! # What the integer tables of a face give for a row (worker B)

`face_low`: the lower bound of the weighted angle difference `Om X - Om A` of a face by the tables `V` (controls) and `E` (tail) of its three sides, for all weights at once. `rho = 5`: one rounding for the
chosen control and one for each of the seven tail forms, each of size 5/8, so 5 `nm` for a side. -/

noncomputable section
namespace Tammes.Tay
open Real Tammes.Loc

/-- a triple of integers = the three columns of a table (corners `i, j, k` of the own frame) -/
abbrev Tr := ℤ × ℤ × ℤ
def dot (wa wb wc : ℝ) (T : Tr) : ℝ := wa * T.1 + wb * T.2.1 + wc * T.2.2
/-- `T` is within `5/8` of the linear form `f` in every column -/
def Near (f : ℝ → ℝ → ℝ → ℝ) (T : Tr) : Prop := |f 1 0 0 - T.1| ≤ 5 / 8 ∧ |f 0 1 0 - T.2.1| ≤ 5 / 8 ∧ |f 0 0 1 - T.2.2| ≤ 5 / 8
def Lin (f : ℝ → ℝ → ℝ → ℝ) : Prop := ∀ x y z, f x y z = x * f 1 0 0 + y * f 0 1 0 + z * f 0 0 1
def nm (wa wb wc : ℝ) : ℝ := |wa| + |wb| + |wc|
theorem nm_rot (wa wb wc : ℝ) : nm wb wc wa = nm wa wb wc := by unfold nm; ring

theorem Near.bound {f : ℝ → ℝ → ℝ → ℝ} {T : Tr} (h : Near f T) (l : Lin f) (wa wb wc : ℝ) : |f wa wb wc - dot wa wb wc T| ≤ 5 / 8 * nm wa wb wc := by
  have e : f wa wb wc - dot wa wb wc T = wa * (f 1 0 0 - T.1) + wb * (f 0 1 0 - T.2.1) + wc * (f 0 0 1 - T.2.2) := by rw [l]; unfold dot; ring
  have m : ∀ {w d : ℝ}, |d| ≤ 5 / 8 → |w * d| ≤ 5 / 8 * |w| := fun {w d} h => by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  rw [e]; refine (abs_add_three _ _ _).trans ((add_le_add (add_le_add (m h.1) (m h.2.1)) (m h.2.2)).trans (le_of_eq ?_)); unfold nm; ring

/-- the seven linear forms of the tail -/
def tv (a b c : ℝ) : Fin 7 → ℝ → ℝ → ℝ → ℝ := ![fun wa wb wc => K wa wb wc a b c, fun wa wb wc => Kx wa wb wc a b c, fun _ wb wc => Ky wb wc a, fun _ wb wc => Kz wb wc a,
  fun wa _ _ => wa, fun _ wb _ => wb, fun _ _ wc => wc]
/-- their factors -/
def tf (a b c X Y Z : ℝ) : Fin 7 → ℝ := ![T0 a b c X Y Z, T1 a b c X Y Z * X, T1 a b c X Y Z * Y, T1 a b c X Y Z * Z, T2 a b c X Y Z * X ^ 2, T2 a b c X Y Z * (X * Y), T2 a b c X Y Z * (X * Z)]
theorem Tl_eq (wa wb wc a b c X Y Z : ℝ) : Tl wa wb wc a b c X Y Z = ∑ r, tf a b c X Y Z r * |tv a b c r wa wb wc| := by
  simp only [Fin.sum_univ_seven, tf, tv, Matrix.cons_val, Tl]; ring
theorem tv_lin (a b c : ℝ) (r : Fin 7) : Lin (tv a b c r) := by
  intro x y z; fin_cases r <;> simp only [tv, Matrix.cons_val, K, Kx, Ky, Kz, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem jet_lin (a b c : ℝ) : Lin (fun x y z => j0 x y z a b c) ∧ Lin (fun x y z => jx x y z a b c) ∧ Lin (fun x y z => jy x y z a b c) ∧ Lin (fun x y z => jz x y z a b c)
    ∧ Lin (fun x y z => jxx x y z a b c) ∧ Lin (fun x y z => jxy x y z a b c) ∧ Lin (fun x y z => jxz x y z a b c) ∧ Lin (fun x y z => jyy x y z a b c)
    ∧ Lin (fun x y z => jyz x y z a b c) ∧ Lin (fun x y z => jzz x y z a b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro x y z <;> simp only [j0, jx, jy, jz, jxx, jxy, jxz, jyy, jyz, jzz, K, Kx, Ky, Kz] <;> ring

theorem Vc_lin (p q r : Bool) (a b c d e f l u l' u' l'' u'' : ℝ) (s : Fin 4) (h k : Fin 3) :
    Lin fun x y z => Vc p q r x y z a b c d e f l u l' u' l'' u'' s h k := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := jet_lin a b c
  intro x y z
  unfold Lin at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  beta_reduce at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Vc, e100, e200, e110, e101, jq]
  rw [h0 x y z, h1 x y z, h2 x y z, h3 x y z, h4 x y z, h5 x y z, h6 x y z, h7 x y z, h8 x y z, h9 x y z]; ring

/-- the tables of one side: `S` scale, `t = (a, b, c)`, `A = t + (d, e, f)`, box `A + [l, u] ..`, radii `X, Y, Z` of box and anchor around `t`; the sign of a tail form is free -/
structure Side (S : ℝ) (p q r : Bool) (a b c d e f l u l' u' l'' u'' X Y Z : ℝ) (V : Fin 4 → Fin 3 → Fin 3 → Tr) (E : Fin 4 → Fin 7 → Tr) : Prop where
  v : ∀ s h k, Near (fun wa wb wc => S * Vc p q r wa wb wc a b c d e f l u l' u' l'' u'' s h k) (V s h k)
  e : ∀ s, ∀ m, ∃ g : ℝ, S * (ds l u s * tf a b c X Y Z m) ≤ |g| ∧ Near (fun wa wb wc => g * tv a b c m wa wb wc) (E s m)

/-- the tail of a side at the own control `s` -/
def Tail (wa wb wc : ℝ) (E : Fin 4 → Fin 7 → Tr) (s : Fin 4) : ℝ := ∑ m, |dot wa wb wc (E s m)|

theorem tail_low {S : ℝ} (hS : 0 ≤ S) {p q r : Bool} {a b c d e f l u l' u' l'' u'' X Y Z : ℝ} {V : Fin 4 → Fin 3 → Fin 3 → Tr} {E : Fin 4 → Fin 7 → Tr}
    (h : Side S p q r a b c d e f l u l' u' l'' u'' X Y Z V E) (wa wb wc : ℝ) {L : ℝ} (hL : L ∈ Set.Icc (0:ℝ) 1) (T0 : 0 ≤ Tl wa wb wc a b c X Y Z) :
    S * (|l + L * (u - l)| * Tl wa wb wc a b c X Y Z) ≤ ∑ s, be L s * (Tail wa wb wc E s + 35 / 8 * nm wa wb wc) := by
  have en : ∀ s, S * (ds l u s * Tl wa wb wc a b c X Y Z) ≤ Tail wa wb wc E s + 35 / 8 * nm wa wb wc := fun s => by
    rw [Tl_eq, Finset.mul_sum, Finset.mul_sum, Tail]
    refine (Finset.sum_le_sum fun m _ => (?_ : _ ≤ |dot wa wb wc (E s m)| + 5 / 8 * nm wa wb wc)).trans (le_of_eq ?_)
    · obtain ⟨g, hg, n⟩ := h.e s m
      have nb := n.bound (fun x y z => by linear_combination g * tv_lin a b c m x y z) wa wb wc
      calc S * (ds l u s * (tf a b c X Y Z m * |tv a b c m wa wb wc|)) = S * (ds l u s * tf a b c X Y Z m) * |tv a b c m wa wb wc| := by ring
        _ ≤ |g| * |tv a b c m wa wb wc| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
        _ = |g * tv a b c m wa wb wc| := (abs_mul _ _).symm
        _ ≤ _ := by linarith [abs_sub_abs_le_abs_sub (g * tv a b c m wa wb wc) (dot wa wb wc (E s m))]
    · rw [Finset.sum_add_distrib]; simp; ring
  calc _ = S * |l + L * (u - l)| * Tl wa wb wc a b c X Y Z := by ring
    _ ≤ S * (∑ s, be L s * ds l u s) * Tl wa wb wc a b c X Y Z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ds_low hL) hS) T0
    _ = ∑ s, be L s * (S * (ds l u s * Tl wa wb wc a b c X Y Z)) := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (en s) (be_nonneg hL.1 hL.2 s)

/-- the contribution of a side to a row, at the own control `s`: `m` = lower bound of the nine controls -/
def Bs (wa wb wc : ℝ) (m : Fin 4 → ℝ) (E : Fin 4 → Fin 7 → Tr) (s : Fin 4) : ℝ := m s - Tail wa wb wc E s - 5 * nm wa wb wc

theorem side_low {S : ℝ} (hS : 0 < S) {p q r : Bool} {a b c d e f l u l' u' l'' u'' X Y Z : ℝ} {V : Fin 4 → Fin 3 → Fin 3 → Tr} {E : Fin 4 → Fin 7 → Tr}
    (h : Side S p q r a b c d e f l u l' u' l'' u'' X Y Z V E) (wa wb wc : ℝ) {L M N : ℝ} (hL : L ∈ Set.Icc (0:ℝ) 1) (hM : M ∈ Set.Icc (0:ℝ) 1) (hN : N ∈ Set.Icc (0:ℝ) 1)
    (T0 : 0 ≤ Tl wa wb wc a b c X Y Z) (m : Fin 4 → ℝ) (hm : ∀ s h k, m s ≤ dot wa wb wc (V s h k)) :
    ∑ s, be L s * Bs wa wb wc m E s ≤
      S * (GG p q r wa wb wc a b c d e f (l + L * (u - l)) (l' + M * (u' - l')) (l'' + N * (u'' - l'')) - |l + L * (u - l)| * Tl wa wb wc a b c X Y Z) := by
  have t := tail_low hS.le h wa wb wc hL T0
  have g : ∑ s, be L s * (m s - 5 / 8 * nm wa wb wc) ≤ S * GG p q r wa wb wc a b c d e f (l + L * (u - l)) (l' + M * (u' - l')) (l'' + N * (u'' - l'')) := by
    have := GG_low p q r wa wb wc a b c d e f l u l' u' l'' u'' hL hM hN (fun s => (m s - 5 / 8 * nm wa wb wc) / S) fun s h' k => by
      rw [div_le_iff₀ hS]
      have b := (h.v s h' k).bound (fun x y z => by linear_combination S * Vc_lin p q r a b c d e f l u l' u' l'' u'' s h' k x y z) wa wb wc
      have := hm s h' k; have := (abs_le.mp b).1; linarith
    calc _ = S * ∑ s, be L s * ((m s - 5 / 8 * nm wa wb wc) / S) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hS.le
  have e : ∑ s, be L s * Bs wa wb wc m E s = ∑ s, be L s * (m s - 5 / 8 * nm wa wb wc) - ∑ s, be L s * (Tail wa wb wc E s + 35 / 8 * nm wa wb wc) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun s _ => by unfold Bs; ring
  rw [e, mul_sub]; linarith

/-- **Lower bound of a face for all weights.** `t = (a, b, c)` centre, `A = t + (d, e, f)` anchor, `X` in the box `[A + l, A + u]` with the parameters `L, M, N` of the three products. -/
theorem face_low {S : ℝ} (hS : 0 < S) {p q r : Bool} {a b c d e f l u l' u' l'' u'' X Y Z : ℝ} (bx : Box a b c X Y Z)
    {Va Vb Vc : Fin 4 → Fin 3 → Fin 3 → Tr} {Ea Eb Ec : Fin 4 → Fin 7 → Tr}
    (ha : Side S p q r a b c d e f l u l' u' l'' u'' X Y Z Va Ea) (hb : Side S q r p b c a e f d l' u' l'' u'' l u Y Z X Vb Eb) (hc : Side S r p q c a b f d e l'' u'' l u l' u' Z X Y Vc Ec)
    (d1 : |d| ≤ X) (d2 : |d + l| ≤ X) (d3 : |d + u| ≤ X) (e1 : |e| ≤ Y) (e2 : |e + l'| ≤ Y) (e3 : |e + u'| ≤ Y) (f1 : |f| ≤ Z) (f2 : |f + l''| ≤ Z) (f3 : |f + u''| ≤ Z)
    (wa wb wc : ℝ) {L M N : ℝ} (hL : L ∈ Set.Icc (0:ℝ) 1) (hM : M ∈ Set.Icc (0:ℝ) 1) (hN : N ∈ Set.Icc (0:ℝ) 1)
    (ma mb mc : Fin 4 → ℝ) (na : ∀ s h k, ma s ≤ dot wa wb wc (Va s h k)) (nb : ∀ s h k, mb s ≤ dot wb wc wa (Vb s h k)) (nc : ∀ s h k, mc s ≤ dot wc wa wb (Vc s h k)) :
    ∑ s, be L s * Bs wa wb wc ma Ea s + ∑ s, be M s * Bs wb wc wa mb Eb s + ∑ s, be N s * Bs wc wa wb mc Ec s
      ≤ S * (Om wa wb wc (a + (d + (l + L * (u - l)))) (b + (e + (l' + M * (u' - l')))) (c + (f + (l'' + N * (u'' - l'')))) - Om wa wb wc (a + d) (b + e) (c + f)) := by
  have cv : ∀ {d l u X L : ℝ}, L ∈ Set.Icc (0:ℝ) 1 → |d + l| ≤ X → |d + u| ≤ X → |d + (l + L * (u - l))| ≤ X := fun {d l u X L} hL h2 h3 => by
    rw [abs_le] at *
    constructor <;> nlinarith [hL.1, hL.2, h2.1, h2.2, h3.1, h3.2, mul_nonneg hL.1 (by linarith [h3.1] : 0 ≤ d + u + X), mul_nonneg hL.1 (by linarith [h3.2] : 0 ≤ X - (d + u)),
      mul_nonneg (sub_nonneg.mpr hL.2) (by linarith [h2.1] : 0 ≤ d + l + X), mul_nonneg (sub_nonneg.mpr hL.2) (by linarith [h2.2] : 0 ≤ X - (d + l))]
  have x1 := cv hL d2 d3; have y1 := cv hM e2 e3; have z1 := cv hN f2 f3
  have tl : ∀ {wa wb wc a b c X Y Z x y z : ℝ}, Box a b c X Y Z → |x| ≤ X → |y| ≤ Y → |z| ≤ Z → 0 ≤ Tl wa wb wc a b c X Y Z :=
    fun b hx hy hz => (abs_nonneg _).trans (jet_tail _ _ _ b hx hy hz).2
  have ty := taylor wa wb wc bx x1 y1 z1 d1 e1 f1
  have sm := GG_sum p q r wa wb wc bx.p d e f (l + L * (u - l)) (l' + M * (u' - l')) (l'' + N * (u'' - l''))
  have s1 := side_low hS ha wa wb wc hL hM hN (tl bx d1 e1 f1) ma na
  have s2 := side_low hS hb wb wc wa hM hN hL (tl bx.rot e1 f1 d1) mb nb
  have s3 := side_low hS hc wc wa wb hN hL hM (tl bx.rot.rot f1 d1 e1) mc nc
  rw [sm] at ty
  simp only [add_sub_cancel_left] at ty
  have := mul_le_mul_of_nonneg_left (abs_le.mp ty).1 hS.le
  linarith

end Tammes.Tay
