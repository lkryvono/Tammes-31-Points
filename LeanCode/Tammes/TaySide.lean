import Tammes.TayCtl

/-! # The table of a side is correct (worker B)
`side_ok`: the three rounded columns of an own edge satisfy `Side` of `Tammes/TayFace.lean`. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

theorem near3 {f : ℝ → ℝ → ℝ → ℝ} {T : ℕ → ℤ} (h : ∀ i < 3, |f (un i 0) (un i 1) (un i 2) - T i| ≤ 5 / 8) : Near f (T 0, T 1, T 2) := by
  have u : ∀ i j : ℕ, (i = j → (un i j : ℝ) = 1) ∧ (i ≠ j → (un i j : ℝ) = 0) := fun i j => ⟨fun h => if_pos h, fun h => if_neg h⟩
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  rw [(u 0 0).1 rfl, (u 0 1).2 (by norm_num), (u 0 2).2 (by norm_num)] at h0
  rw [(u 1 0).2 (by norm_num), (u 1 1).1 rfl, (u 1 2).2 (by norm_num)] at h1
  rw [(u 2 0).2 (by norm_num), (u 2 1).2 (by norm_num), (u 2 2).1 rfl] at h2
  exact ⟨h0, h1, h2⟩

theorem ds_o {l : ℕ} {x : ℤ} (hl : (l : ℤ) = x + 2 ^ 53) (bx : |x| ≤ 2 ^ 53) : ((TayK.ds l o : ℕ) : ℝ) = |(x : ℝ)| ∧ TayK.ds l o ≤ 2 ^ 53 := by
  have e : ((TayK.ds l o : ℕ) : ℝ) = |(x : ℝ)| := by
    have ho : ((o : ℕ) : ℝ) = 2 ^ 53 := by rw [show o = 2 ^ 53 from rfl, Nat.cast_pow, Nat.cast_ofNat]
    have hl' : (l : ℝ) = x + 2 ^ 53 := by exact_mod_cast hl
    rw [ds_real, ho, hl', add_sub_cancel_right]
  refine ⟨e, ?_⟩
  have : ((TayK.ds l o : ℕ) : ℝ) ≤ 2 ^ 53 := by rw [e]; exact_mod_cast bx
  exact_mod_cast this

theorem Dv_real {u v : ℕ} {x y : ℝ} (hu : (u : ℝ) = |x|) (hv : (v : ℝ) = |y|) (s : Fin 4) : (Dv u v s : ℝ) = 3 * 2 ^ 56 * Tay.ds (x / 2 ^ 56) (y / 2 ^ 56) s := by
  have k : ∀ z : ℝ, |z / 2 ^ 56| = |z| / 2 ^ 56 := fun z => by rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 56)]
  unfold Tay.ds; rw [k, k, ← hu, ← hv]
  fin_cases s
  · show ((3 * u : ℕ) : ℝ) = _; push_cast; ring
  · show ((2 * u + v : ℕ) : ℝ) = _; push_cast; ring
  · show ((u + 2 * v : ℕ) : ℝ) = _; push_cast; ring
  · show ((3 * v : ℕ) : ℝ) = _; push_cast; ring

/-- the entry `j` of a column, without the bias -/
def Tg (z : ℕ) (j : ℕ) : ℤ := (dg 96 (fin z) j : ℤ) - 2 ^ 49

theorem side_ok {C a b c x f X Y Z F d e g : ℕ} {p q r : Bool} (H : CenD a b c) (hA : Aux x a b c)
    (hf : Ub (fld 128 f 0) (q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2)
      ∧ Ub (fld 128 f 1) (G (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) - 1 - q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2)
      ∧ Ub (fld 128 f 2) (G (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) - 1 - q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2
        - q2 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) / 2 - 3 / 8 * q1 (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56) ^ 2))
    (ht : tailOk x f X Y Z = true)
    (hC : C < 2 ^ (256 * 30)) (n : ∀ (m : Fin 10) {i : ℕ}, i < 3 → |(dg 256 C (i + 3 * m) : ℝ) - 2 ^ 79 - 2 ^ 58 * (J (un i 0) (un i 1) (un i 2) (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) m / 72)| ≤ 1 / 2 + 1 / 2 ^ 20
      ∧ |(dg 256 C (i + 3 * m) : ℝ) - 2 ^ 79| ≤ 2 ^ 79)
    {de ee ge : ℤ} (hd : ∀ N : ℕ, N = 2 ^ 768 → ((d : ℕ) : ZMod N) = de) (he : ∀ N : ℕ, N = 2 ^ 768 → ((e : ℕ) : ZMod N) = ee) (hg : ∀ N : ℕ, N = 2 ^ 768 → ((g : ℕ) : ZMod N) = ge)
    (bd : |de| ≤ 2 ^ 53) (be : |ee| ≤ 2 ^ 53) (bg : |ge| ≤ 2 ^ 53) (hF : ∀ m : Fin 10, (fld 8 F m : ℝ) = ka m * FR p q r m) (hF' : ∀ m : Fin 10, fld 8 F m ≤ 24)
    {l h l' h' l'' h'' : ℕ} {u v u' v' u'' v'' : ℤ} (e1 : (l : ℤ) = u + 2 ^ 53) (e2 : (h : ℤ) = v + 2 ^ 53) (e3 : (l' : ℤ) = u' + 2 ^ 53) (e4 : (h' : ℤ) = v' + 2 ^ 53) (e5 : (l'' : ℤ) = u'' + 2 ^ 53) (e6 : (h'' : ℤ) = v'' + 2 ^ 53)
    (b1 : |u| ≤ 2 ^ 53) (b2 : |v| ≤ 2 ^ 53) (b3 : |u'| ≤ 2 ^ 53) (b4 : |v'| ≤ 2 ^ 53) (b5 : |u''| ≤ 2 ^ 53) (b6 : |v''| ≤ 2 ^ 53)
    {z : ℕ → ℕ} (hz : ∀ i < 3, z i = Nat.add (ctl F (shf C d e g) i l h l' h' l'' h'') (sl (kk a b c x f X Y Z l h i) 9216)) (ok : ∀ i < 3, fok (z i) = true) :
    (∀ i < 3, fin (z i) < 2 ^ (96 * 64) ∧ ∀ j < 64, dg 96 (fin (z i)) j < 2 ^ 50) ∧
    Side (2 ^ 50) p q r (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (de / 2 ^ 56) (ee / 2 ^ 56) (ge / 2 ^ 56) (u / 2 ^ 56) (v / 2 ^ 56) (u' / 2 ^ 56) (v' / 2 ^ 56) (u'' / 2 ^ 56) (v'' / 2 ^ 56) (X / 2 ^ 56) (Y / 2 ^ 56) (Z / 2 ^ 56)
      (fun s h k => (Tg (z 0) (s + 4 * h + 12 * k), Tg (z 1) (s + 4 * h + 12 * k), Tg (z 2) (s + 4 * h + 12 * k))) (fun s m => (Tg (z 0) (36 + (s + 4 * m)), Tg (z 1) (36 + (s + 4 * m)), Tg (z 2) (36 + (s + 4 * m)))) := by
  obtain ⟨u1, u2⟩ := ds_o e1 b1; obtain ⟨v1, v2⟩ := ds_o e2 b2
  have hP : gP x X ≤ 2 ^ 63 := (Nat.le_of_ble_eq_true (nd_iff.mp ht).1).trans (by norm_num)
  have key : ∀ i < 3, (fin (z i) < 2 ^ (96 * 64) ∧ ∀ j < 64, dg 96 (fin (z i)) j < 2 ^ 50)
      ∧ (∀ (s : Fin 4) (h k : Fin 3), |2 ^ 50 * Vc p q r (un i 0) (un i 1) (un i 2) (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) (de / 2 ^ 56) (ee / 2 ^ 56) (ge / 2 ^ 56) (u / 2 ^ 56) (v / 2 ^ 56) (u' / 2 ^ 56) (v' / 2 ^ 56)
          (u'' / 2 ^ 56) (v'' / 2 ^ 56) s h k - Tg (z i) (s + 4 * h + 12 * k)| ≤ 5 / 8)
      ∧ ∀ (s : Fin 4) (m : Fin 7), |sg m * Dw l h s * GN x f X Y Z m / 2 ^ 70 * tv (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) m (un i 0) (un i 1) (un i 2) - Tg (z i) (36 + (s + 4 * m))| ≤ 5 / 8 := fun i hi => by
    obtain ⟨g1, g2⟩ := ctl_near hC n hd he hg bd be bg hF hF' hi
    have ce := ctl_eq e1 e2 e3 e4 e5 e6 b1 b2 b3 b4 b5 b6 g1
    have pb := fun s h k => abs_le.mp (phi_bd g1 b1 b2 b3 b4 b5 b6 s h k)
    obtain ⟨p1, p2⟩ := pn_bd H hA ht hi
    obtain ⟨t1, t2⟩ := tl_eq (l := l) (h := h) rfl rfl p1 p2 u2 v2
    have as := as_dg (vC := fun j => phi (gc F (shf C d e g) i) (X1 u v (j % 4)) (X2 u v (j % 4)) (X3 u v (j % 4)) (Y1 u' v' (j / 4 % 3)) (Y2 u' v' (j / 4 % 3)) (Y1 u'' v'' (j / 12)) (Y2 u'' v'' (j / 12)))
      ce ((kk_eq a b c x f X Y Z l h hi).trans t1) (fun j _ => by
        have := pb (j % 4) (j / 4 % 3) (j / 12)
        have b : (2:ℤ) ^ 253 ≤ 2 ^ 254 := by norm_num
        have b' : (2:ℤ) ^ 255 + 2 ^ 225 + 2 ^ 175 + 2 ^ 254 < 2 ^ 256 := by norm_num
        have b'' : (0:ℤ) ≤ 2 ^ 255 + 2 ^ 225 + 2 ^ 175 - 2 ^ 254 := by norm_num
        constructor
        · zify; rw [Int.toNat_of_nonneg (by linarith)]; linarith
        · rw [Int.toNat_of_nonneg (by linarith)]) t2 (by rw [← hz i hi]; exact ok i hi)
    rw [← hz i hi] at as
    obtain ⟨s0, s1, s2, s3⟩ := as
    refine ⟨⟨s0, s1⟩, fun s h k => ?_, fun s m => ?_⟩
    · have a1 := g2 b1 b2 b3 b4 b5 b6 s h k
      have a2 := s2 (s + 4 * h + 12 * k) (by omega)
      beta_reduce at a2
      rw [show ((s:ℕ) + 4 * h + 12 * k) % 4 = s by omega, show ((s:ℕ) + 4 * h + 12 * k) / 4 % 3 = h by omega, show ((s:ℕ) + 4 * h + 12 * k) / 12 = k by omega] at a2
      rw [abs_le] at a1 a2 ⊢
      unfold Tg
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]
    · have a2 := s3 (s + 4 * m) (by omega)
      rw [show ((s:ℕ) + 4 * m) % 4 = s by omega, show ((s:ℕ) + 4 * m) / 4 = m by omega] at a2
      have pr := pn_real H hA (f := f) (X := X) (Y := Y) (Z := Z) hi m
      have ev : (((((pp a x f X Y Z i m : ℕ) : ℤ) - (nn a b c x f X Y Z i m : ℕ)) * (Dw l h s : ℕ) * 2 ^ 22 : ℤ) : ℝ) / 2 ^ 176
          = sg m * Dw l h s * GN x f X Y Z m / 2 ^ 70 * tv (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) m (un i 0) (un i 1) (un i 2) := by
        rw [Int.cast_mul, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast, pr, Int.cast_pow, Int.cast_ofNat]; ring
      rw [ev] at a2
      unfold Tg
      rw [abs_sub_comm]; linarith
  refine ⟨fun i hi => (key i hi).1, ⟨fun s h k => near3 (T := fun i => Tg (z i) (s + 4 * h + 12 * k)) fun i hi => (key i hi).2.1 s h k, fun s m => ⟨sg m * Dw l h s * GN x f X Y Z m / 2 ^ 70, ?_, near3 (T := fun i => Tg (z i) (36 + (s + 4 * m))) fun i hi => (key i hi).2.2 s m⟩⟩⟩
  have t := tail_ub hA hf hP m
  have as : |sg m| = 1 := by unfold sg; split <;> simp
  have dw := Dv_real u1 v1 s
  have D0 : 0 ≤ Tay.ds (u / 2 ^ 56 : ℝ) (v / 2 ^ 56) s := by
    have : (0:ℝ) ≤ Dv (TayK.ds l o) (TayK.ds h o) s := Nat.cast_nonneg _
    rw [dw] at this; linarith
  have G0 : (0:ℝ) ≤ GN x f X Y Z m := Nat.cast_nonneg _
  have dw' : ((Dw l h s : ℕ) : ℝ) = 3 * 2 ^ 56 * Tay.ds (u / 2 ^ 56) (v / 2 ^ 56) s := dw
  rw [abs_div, abs_mul, abs_mul, as, one_mul, Nat.abs_cast, Nat.abs_cast, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 70), dw', le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left t.2 D0
  nlinarith

end Tammes.TayK
