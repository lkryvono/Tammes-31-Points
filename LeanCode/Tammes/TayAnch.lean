import Tammes.TayFace

/-! # The exact anchor (worker B)
The tables are computed for an anchor `A'` with products in units `2^-56`; the angle sums are exact for the anchor `A` itself. `om_move`: the difference of the angles is paid out of the rounding charge.
`face_anchor`: the line of a face with the charge `24 w` for each side. -/

noncomputable section
namespace Tammes.Tay
open Real Tammes.Loc

theorem gr_bd (wa wb wc : ℝ) {a b c x y z X Y Z : ℝ} (h : Box a b c X Y Z) (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) (hq : q1 a b c X Y Z + q2 a b c X Y Z + q3 a b c X Y Z ≤ 3 / 4)
    (hP : |mu a| * X + Vv a X ≤ 1 / 2) (hr : 1 / 4 ≤ 1 - a ^ 2) (hd : 1 / 32 ≤ D a b c) : |Gr wa wb wc (a + x) (b + y) (c + z)| ≤ 96 * nm wa wb wc := by
  have p := (jet_tail wa wb wc h hx hy hz).1
  have X0 := (abs_nonneg x).trans hx; have Y0 := (abs_nonneg y).trans hy; have Z0' := (abs_nonneg z).trans hz
  have d0 : 0 < D a b c := by linarith
  have r0 : 0 < 1 - a ^ 2 := by linarith
  have pr : ∀ {u v U V : ℝ}, |u| ≤ U → |v| ≤ V → |u * v| ≤ U * V := fun h k => by rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
  -- the determinant
  have dl : 1 / 128 ≤ D (a + x) (b + y) (c + z) := by
    have e : D (a + x) (b + y) (c + z) = D a b c + (2 * (b * c - a) * x + 2 * (c * a - b) * y + 2 * (a * b - c) * z)
        + (2 * a * (y * z) + 2 * b * (z * x) + 2 * c * (x * y) - x * x - y * y - z * z) + 2 * (x * y * z) := by unfold D; ring
    have da : ∀ a b c d : ℝ, 0 < d → |2 * (b * c - a)| = d * |2 * (b * c - a) * d⁻¹| := fun a b c d hd => by
      rw [abs_mul _ d⁻¹, abs_of_pos (inv_pos.mpr hd)]; field_simp
    have k1 : D a b c * q1 a b c X Y Z = |2 * (b * c - a)| * X + |2 * (c * a - b)| * Y + |2 * (a * b - c)| * Z := by
      unfold q1 Da; rw [D_rot' a b c, show D c a b = D a b c by rw [← D_rot' c a b], da a b c _ d0, da b c a _ d0, da c a b _ d0]; ring
    have k2 : D a b c * q2 a b c X Y Z = 2 * |a| * (Y * Z) + 2 * |b| * (Z * X) + 2 * |c| * (X * Y) + X ^ 2 + Y ^ 2 + Z ^ 2 := by unfold q2; field_simp
    have k3 : D a b c * q3 a b c X Y Z = 2 * (X * Y * Z) := by unfold q3; field_simp
    have t1 := (abs_le.mp (pr (le_refl |2 * (b * c - a)|) hx)).1; have t2 := (abs_le.mp (pr (le_refl |2 * (c * a - b)|) hy)).1; have t3 := (abs_le.mp (pr (le_refl |2 * (a * b - c)|) hz)).1
    have t4 := (abs_le.mp (pr (le_refl |a|) (pr hy hz))).1; have t5 := (abs_le.mp (pr (le_refl |b|) (pr hz hx))).1; have t6 := (abs_le.mp (pr (le_refl |c|) (pr hx hy))).1
    have t7 := (abs_le.mp (pr hx hx)).2; have t8 := (abs_le.mp (pr hy hy)).2; have t9 := (abs_le.mp (pr hz hz)).2; have t10 := (abs_le.mp (pr (pr hx hy) hz)).1
    have m := mul_le_mul_of_nonneg_left hq d0.le
    rw [mul_add, mul_add, k1, k2, k3] at m
    rw [e]; linarith
  -- the radical of the own product
  have rl : 1 / 8 ≤ 1 - (a + x) ^ 2 := by
    have k1 : (1 - a ^ 2) * (|mu a| * X) = 2 * |a| * X := by unfold mu; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr r0), abs_two]; field_simp
    have k2 : (1 - a ^ 2) * Vv a X = X ^ 2 := by unfold Vv; field_simp
    have t1 := (abs_le.mp (pr (le_refl |a|) hx)).2; have t2 := (abs_le.mp (pr hx hx)).2
    have m := mul_le_mul_of_nonneg_left hP r0.le
    rw [mul_add, k1, k2] at m
    nlinarith
  have S0 := S_pos p.d
  have S2 : S (a + x) (b + y) (c + z) ^ 2 * D (a + x) (b + y) (c + z) = 1 := by unfold S; rw [inv_pow, Real.sq_sqrt p.d.le]; exact inv_mul_cancel₀ p.d.ne'
  have S12 : S (a + x) (b + y) (c + z) ≤ 12 := by
    by_contra k; push Not at k
    nlinarith [mul_le_mul_of_nonneg_left dl (sq_nonneg (S (a + x) (b + y) (c + z)))]
  have Zb : Z0 (a + x) (b + y) (c + z) ≤ 96 := by
    unfold Z0
    have : (1 - (a + x) ^ 2)⁻¹ ≤ 8 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc _ ≤ (8:ℝ) * 12 := mul_le_mul this S12 S0.le (by norm_num)
      _ = 96 := by norm_num
  have Zp : 0 < Z0 (a + x) (b + y) (c + z) := mul_pos (inv_pos.mpr p.a) S0
  generalize a + x = a' at *; generalize b + y = b' at *; generalize c + z = c' at *
  have cf : ∀ {a b c : ℝ}, 0 < D a b c → 0 < 1 - a ^ 2 → 0 < 1 - b ^ 2 → |c - a * b| ≤ 1 := fun {a b c} h1 h2 h3 => by
    have e : D a b c = (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 := by unfold D; ring
    rw [e] at h1
    rw [← sq_le_one_iff_abs_le_one]
    nlinarith [mul_nonneg (sq_nonneg a) h3.le, sq_nonneg b]
  have c1 := cf p.d p.a p.b
  have c2 : |b' - a' * c'| ≤ 1 := cf (a := a') (b := c') (c := b') (by rw [D_swap]; exact p.d) p.a p.c
  have c0 : |a' ^ 2 - 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [p.a, sq_nonneg a']
  have Kb : |K wa wb wc a' b' c'| ≤ nm wa wb wc := by
    unfold K nm
    refine (abs_add_three _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_) <;> (rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (by assumption))
  unfold Gr; rw [abs_mul, abs_of_pos Zp]
  exact mul_le_mul Zb Kb (abs_nonneg _) (by norm_num)

theorem nm_nonneg (wa wb wc : ℝ) : 0 ≤ nm wa wb wc := by unfold nm; positivity

/-- **the angles at two anchors in the same box** -/
theorem om_move (wa wb wc : ℝ) {a b c x y z u v w X Y Z : ℝ} (h : Box a b c X Y Z) (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) (hu : |u| ≤ X) (hv : |v| ≤ Y) (hw : |w| ≤ Z)
    (hq : q1 a b c X Y Z + q2 a b c X Y Z + q3 a b c X Y Z ≤ 3 / 4) (pa : |mu a| * X + Vv a X ≤ 1 / 2) (pb : |mu b| * Y + Vv b Y ≤ 1 / 2) (pc : |mu c| * Z + Vv c Z ≤ 1 / 2)
    (ra : 1 / 4 ≤ 1 - a ^ 2) (rb : 1 / 4 ≤ 1 - b ^ 2) (rc : 1 / 4 ≤ 1 - c ^ 2) (hd : 1 / 32 ≤ D a b c) :
    |Om wa wb wc (a + x) (b + y) (c + z) - Om wa wb wc (a + u) (b + v) (c + w)| ≤ (|x - u| + |y - v| + |z - w|) * (96 * nm wa wb wc) := by
  have ln : ∀ x u : ℝ, ∀ t : ℝ, HasDerivAt (fun t => u + t * (x - u)) (x - u) t := fun x u t => by simpa using ((hasDerivAt_id' t).mul_const (x - u)).const_add u
  have ls : ∀ p x u : ℝ, ∀ t : ℝ, HasDerivAt (fun t => p + (u + t * (x - u))) (x - u) t := fun p x u t => (ln x u t).const_add p
  have bd : ∀ {x u X t : ℝ}, |x| ≤ X → |u| ≤ X → t ∈ Set.Icc (0:ℝ) 1 → |u + t * (x - u)| ≤ X := fun {x u X t} hx hu ht => by
    rw [abs_le] at *; constructor <;> nlinarith [ht.1, ht.2, hx.1, hx.2, hu.1, hu.2, mul_nonneg ht.1 (sub_nonneg.mpr hx.1), mul_nonneg ht.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.1), mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2)]
  have key := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun t => Om wa wb wc (a + (u + t * (x - u))) (b + (v + t * (y - v))) (c + (w + t * (z - w))))
    (C := (|x - u| + |y - v| + |z - w|) * (96 * nm wa wb wc))
    (fun t ht => (hasDerivAt_Om wa wb wc (ls a x u t) (ls b y v t) (ls c z w t) (jet_tail wa wb wc h (bd hx hu ht) (bd hy hv ht) (bd hz hw ht)).1).hasDerivWithinAt) fun t ht => ?_
  · refine (le_of_eq ?_).trans key
    rw [Real.norm_eq_abs]; congr 1; simp only [one_mul, zero_mul, add_zero, add_sub_cancel]
  · have ht := Set.Ico_subset_Icc_self ht
    have k1 := gr_bd wa wb wc h (bd hx hu ht) (bd hy hv ht) (bd hz hw ht) hq pa ra hd
    have k2 := gr_bd wb wc wa h.rot (bd hy hv ht) (bd hz hw ht) (bd hx hu ht) (by rw [q1_rot, q2_rot, q3_rot]; exact hq) pb rb (by rw [D_rot']; exact hd)
    have k3 := gr_bd wc wa wb h.rot.rot (bd hz hw ht) (bd hx hu ht) (bd hy hv ht) (by rw [q1_rot, q2_rot, q3_rot, q1_rot, q2_rot, q3_rot]; exact hq) pc rc (by rw [D_rot', D_rot']; exact hd)
    rw [nm_rot] at k2; rw [nm_rot, nm_rot] at k3
    have m : ∀ {g d : ℝ}, |g| ≤ 96 * nm wa wb wc → |g * d| ≤ |d| * (96 * nm wa wb wc) := fun {g d} h => by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
    rw [Real.norm_eq_abs, add_mul, add_mul]
    exact (abs_add_three _ _ _).trans (add_le_add (add_le_add (m k1) (m k2)) (m k3))

/-- **The line of a face**, scale `2^50`: tables for the anchor `t + (d, e, f)`, exact anchor `t + (d', e', f')` within `2^-56` of it; `w` bounds the weights. -/
theorem face_anchor {p q r : Bool} {a b c d e f d' e' f' l u l' u' l'' u'' X Y Z : ℝ} (bx : Box a b c X Y Z)
    {Va Vb Vc : Fin 4 → Fin 3 → Fin 3 → Tr} {Ea Eb Ec : Fin 4 → Fin 7 → Tr}
    (ha : Side (2 ^ 50) p q r a b c d e f l u l' u' l'' u'' X Y Z Va Ea) (hb : Side (2 ^ 50) q r p b c a e f d l' u' l'' u'' l u Y Z X Vb Eb) (hc : Side (2 ^ 50) r p q c a b f d e l'' u'' l u l' u' Z X Y Vc Ec)
    (d1 : |d| ≤ X) (d2 : |d + l| ≤ X) (d3 : |d + u| ≤ X) (e1 : |e| ≤ Y) (e2 : |e + l'| ≤ Y) (e3 : |e + u'| ≤ Y) (f1 : |f| ≤ Z) (f2 : |f + l''| ≤ Z) (f3 : |f + u''| ≤ Z)
    (d4 : |d'| ≤ X) (e4 : |e'| ≤ Y) (f4 : |f'| ≤ Z) (dd : |d - d'| ≤ 1 / 2 ^ 56) (de : |e - e'| ≤ 1 / 2 ^ 56) (df : |f - f'| ≤ 1 / 2 ^ 56)
    (hq : q1 a b c X Y Z + q2 a b c X Y Z + q3 a b c X Y Z ≤ 3 / 4) (pa : |mu a| * X + Vv a X ≤ 1 / 2) (pb : |mu b| * Y + Vv b Y ≤ 1 / 2) (pc : |mu c| * Z + Vv c Z ≤ 1 / 2)
    (ra : 1 / 4 ≤ 1 - a ^ 2) (rb : 1 / 4 ≤ 1 - b ^ 2) (rc : 1 / 4 ≤ 1 - c ^ 2) (hd : 1 / 32 ≤ D a b c)
    {wa wb wc w : ℝ} (ka : |wa| ≤ w) (kb : |wb| ≤ w) (kc : |wc| ≤ w) {L M N : ℝ} (hL : L ∈ Set.Icc (0:ℝ) 1) (hM : M ∈ Set.Icc (0:ℝ) 1) (hN : N ∈ Set.Icc (0:ℝ) 1)
    (ma mb mc : Fin 4 → ℝ) (na : ∀ s h k, ma s ≤ dot wa wb wc (Va s h k)) (nb : ∀ s h k, mb s ≤ dot wb wc wa (Vb s h k)) (nc : ∀ s h k, mc s ≤ dot wc wa wb (Vc s h k)) :
    ∑ s, be L s * (ma s - Tail wa wb wc Ea s - 24 * w) + ∑ s, be M s * (mb s - Tail wb wc wa Eb s - 24 * w) + ∑ s, be N s * (mc s - Tail wc wa wb Ec s - 24 * w)
      ≤ 2 ^ 50 * (Om wa wb wc (a + (d + (l + L * (u - l)))) (b + (e + (l' + M * (u' - l')))) (c + (f + (l'' + N * (u'' - l'')))) - Om wa wb wc (a + d') (b + e') (c + f')) := by
  have k := face_low (by positivity) bx ha hb hc d1 d2 d3 e1 e2 e3 f1 f2 f3 wa wb wc hL hM hN ma mb mc na nb nc
  have mv := (abs_le.mp (om_move wa wb wc bx d1 e1 f1 d4 e4 f4 hq pa pb pc ra rb rc hd)).1
  have n0 := nm_nonneg wa wb wc
  have nw : nm wa wb wc ≤ 3 * w := by unfold nm; linarith
  have tr : (|d - d'| + |e - e'| + |f - f'|) * (96 * nm wa wb wc) ≤ 288 / 2 ^ 56 * nm wa wb wc := by
    calc _ ≤ (1 / 2 ^ 56 + 1 / 2 ^ 56 + 1 / 2 ^ 56) * (96 * nm wa wb wc) := mul_le_mul_of_nonneg_right (add_le_add (add_le_add dd de) df) (by linarith)
      _ = _ := by ring
  have sp : ∀ (L : ℝ) (g : Fin 4 → ℝ) (r : ℝ), ∑ s, be L s * (g s - r) = ∑ s, be L s * g s - r := fun L g r => by
    simp only [mul_sub, Finset.sum_sub_distrib]; rw [← Finset.sum_mul, be_sum, one_mul]
  simp only [Bs] at k
  rw [sp, sp, sp] at k ⊢
  rw [nm_rot wa wb wc, show nm wc wa wb = nm wa wb wc by rw [← nm_rot wc wa wb]] at k
  linarith

end Tammes.Tay
