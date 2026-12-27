import Tammes.TayCen

/-! # Fields of the coefficient numbers (worker B) -/

noncomputable section
set_option exponentiation.threshold 10000
namespace Tammes.TayK
open Tammes.Tay

/-! ## Fields of the coefficient number -/
theorem ap_eq (x y : ℕ) : ap x y = x + 2 ^ 768 * y := by unfold ap; rw [sl_eq, mul_comm]; rfl
theorem dg_ap_lo (x y : ℕ) {i : ℕ} (hi : i < 3) : dg 256 (ap x y) i = dg 256 x i := by
  unfold dg; rw [ap_eq, show 2 ^ 768 * y = 2 ^ (256 * i) * (2 ^ (768 - 256 * i) * y) by rw [← mul_assoc, ← pow_add]; congr 2; omega,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), show 2 ^ (768 - 256 * i) * y = 2 ^ 256 * (2 ^ (512 - 256 * i) * y) by rw [← mul_assoc, ← pow_add]; congr 2; omega, Nat.add_mul_mod_self_left]
theorem dg_ap_hi {x : ℕ} (hx : x < 2 ^ 768) (y i : ℕ) : dg 256 (ap x y) (i + 3) = dg 256 y i := by
  unfold dg; rw [ap_eq, show 256 * (i + 3) = 768 + 256 * i by ring, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hx, zero_add]
theorem ap10 {i : ℕ} (hi : i < 3) {x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : ℕ} (h0 : x0 < 2 ^ 768) (h1 : x1 < 2 ^ 768) (h2 : x2 < 2 ^ 768) (h3 : x3 < 2 ^ 768) (h4 : x4 < 2 ^ 768) (h5 : x5 < 2 ^ 768)
    (h6 : x6 < 2 ^ 768) (h7 : x7 < 2 ^ 768) (h8 : x8 < 2 ^ 768) (m : Fin 10) :
    dg 256 (ap x0 (ap x1 (ap x2 (ap x3 (ap x4 (ap x5 (ap x6 (ap x7 (ap x8 x9))))))))) (i + 3 * m) = dg 256 (![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] m) i := by
  have st : ∀ {x : ℕ}, x < 2 ^ 768 → ∀ y k, dg 256 (ap x y) (i + 3 * (k + 1)) = dg 256 y (i + 3 * k) := fun hx y k => by rw [show i + 3 * (k + 1) = i + 3 * k + 3 by ring, dg_ap_hi hx]
  have z : ∀ x y, dg 256 (ap x y) (i + 3 * 0) = dg 256 x i := fun x y => dg_ap_lo x y hi
  fin_cases m
  · exact z _ _
  · exact (st h0 _ 0).trans (z _ _)
  · exact (st h0 _ 1).trans ((st h1 _ 0).trans (z _ _))
  · exact (st h0 _ 2).trans ((st h1 _ 1).trans ((st h2 _ 0).trans (z _ _)))
  · exact (st h0 _ 3).trans ((st h1 _ 2).trans ((st h2 _ 1).trans ((st h3 _ 0).trans (z _ _))))
  · exact (st h0 _ 4).trans ((st h1 _ 3).trans ((st h2 _ 2).trans ((st h3 _ 1).trans ((st h4 _ 0).trans (z _ _)))))
  · exact (st h0 _ 5).trans ((st h1 _ 4).trans ((st h2 _ 3).trans ((st h3 _ 2).trans ((st h4 _ 1).trans ((st h5 _ 0).trans (z _ _))))))
  · exact (st h0 _ 6).trans ((st h1 _ 5).trans ((st h2 _ 4).trans ((st h3 _ 3).trans ((st h4 _ 2).trans ((st h5 _ 1).trans ((st h6 _ 0).trans (z _ _)))))))
  · exact (st h0 _ 7).trans ((st h1 _ 6).trans ((st h2 _ 5).trans ((st h3 _ 4).trans ((st h4 _ 3).trans ((st h5 _ 2).trans ((st h6 _ 1).trans ((st h7 _ 0).trans (z _ _))))))))
  · exact (st h0 _ 8).trans ((st h1 _ 7).trans ((st h2 _ 6).trans ((st h3 _ 5).trans ((st h4 _ 4).trans ((st h5 _ 3).trans ((st h6 _ 2).trans ((st h7 _ 1).trans (st h8 _ 0))))))))
theorem map10 {α β : Type*} (g : α → β) (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 : α) (m : Fin 10) :
    ![g x0, g x1, g x2, g x3, g x4, g x5, g x6, g x7, g x8, g x9] m = g (![x0, x1, x2, x3, x4, x5, x6, x7, x8, x9] m) := by fin_cases m <;> rfl

theorem rnd_spec {f p M : ℕ} (hM : M = 2 ^ 3072) (N : ℕ → ℤ) (hp : ((p : ℕ) : ZMod M) = ((∑ i ∈ Finset.range 3, N i * 2 ^ (1024 * i) : ℤ) : ZMod M)) (hb : ∀ i < 3, |(f : ℤ) * N i| < 2 ^ 639) :
    rnd f p = P 1024 3 fun i => ((f * N i + 2 ^ 639 + 2 ^ 559) / 2 ^ 560).toNat := by
  have z0 : ∀ i < 3, 0 ≤ (f * N i + 2 ^ 639 + 2 ^ 559 : ℤ) := fun i hi => by have := (abs_lt.mp (hb i hi)).1; linarith [show (0:ℤ) < 2 ^ 559 by positivity]
  have z1 : ∀ i < 3, (f * N i + 2 ^ 639 + 2 ^ 559 : ℤ) < 2 ^ 1024 := fun i hi => by
    have := (abs_lt.mp (hb i hi)).2; have : (2:ℤ) ^ 639 + 2 ^ 639 + 2 ^ 559 < 2 ^ 1024 := by norm_num
    linarith
  have e : Nat.land (Nat.add (Nat.mul f p) (rep 1024 3 (Nat.add (Nat.pow 2 639) (Nat.pow 2 559)))) m3 = P 1024 3 fun i => (f * N i + 2 ^ 639 + 2 ^ 559 : ℤ).toNat := by
    rw [show m3 = msk (1024 * 3) from rfl, land_msk]
    refine residue (N := M) hM _ z0 z1 ?_
    have c : Nat.add (Nat.mul f p) (rep 1024 3 (Nat.add (Nat.pow 2 639) (Nat.pow 2 559))) = f * p + rep 1024 3 (2 ^ 639 + 2 ^ 559) := rfl
    rw [c, rep_eq (by norm_num), Nat.cast_add, Nat.cast_mul, hp]
    unfold P; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
  unfold rnd
  rw [e, shr_eq, land_rep (by norm_num) (by rw [msk_eq]; have : 2 ^ 464 ≤ 2 ^ 1024 := Nat.pow_le_pow_right (by norm_num) (by norm_num); have := Nat.two_pow_pos 464; omega)]
  refine P_congr fun i hi => ?_
  rw [land_msk, dg_shr (by norm_num), dg_P (fun i hi => ?_) i hi]
  · have hz := z0 i hi; have h1 := z1 i hi
    generalize (f * N i + 2 ^ 639 + 2 ^ 559 : ℤ) = z at hz h1 ⊢
    lift z to ℕ using hz
    rw [show ((z : ℤ) / 2 ^ 560) = ((z / 2 ^ 560 : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast, Int.toNat_natCast]
    refine Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul ?_)
    rw [← pow_add]; exact_mod_cast h1
  · have := z0 i hi; have := z1 i hi; zify; rwa [Int.toNat_of_nonneg (z0 i hi)]

theorem rpk_spec {y : ℕ → ℕ} (h : ∀ i < 3, y i < 2 ^ 256) : rpk (P 1024 3 y) = P 256 3 y := by
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  have c : rpk (P 1024 3 y) = Nat.land (P 1024 3 y + (Nat.shiftRight (P 1024 3 y) 768 + Nat.shiftRight (P 1024 3 y) 1536)) (msk 768) := rfl
  rw [c, land_msk, shr_eq, shr_eq]
  have e : ∀ w, P w 3 y = y 0 + 2 ^ w * y 1 + 2 ^ (2 * w) * y 2 := fun w => by unfold P; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; simp; ring
  rw [e, e]
  generalize y 0 = a at *; generalize y 1 = b at *; generalize y 2 = d at *
  have e1 : (a + 2 ^ 1024 * b + 2 ^ (2 * 1024) * d) / 2 ^ 768 = 2 ^ 256 * b + 2 ^ 1280 * d := by
    rw [show a + 2 ^ 1024 * b + 2 ^ (2 * 1024) * d = a + 2 ^ 768 * (2 ^ 256 * b + 2 ^ 1280 * d) by ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
      Nat.div_eq_of_lt (h0.trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))), zero_add]
  have e2 : (a + 2 ^ 1024 * b + 2 ^ (2 * 1024) * d) / 2 ^ 1536 = 2 ^ 512 * d := by
    rw [show a + 2 ^ 1024 * b + 2 ^ (2 * 1024) * d = (a + 2 ^ 1024 * b) + 2 ^ 1536 * (2 ^ 512 * d) by ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt, zero_add]
    calc a + 2 ^ 1024 * b < 2 ^ 1024 + 2 ^ 1024 * b := by have := Nat.pow_lt_pow_right (a := 2) (by norm_num) (show 256 < 1024 by norm_num); omega
      _ = 2 ^ 1024 * (b + 1) := by ring
      _ ≤ 2 ^ 1024 * 2 ^ 256 := Nat.mul_le_mul_left _ h1
      _ ≤ 2 ^ 1536 := by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
  rw [e1, e2, show a + 2 ^ 1024 * b + 2 ^ (2 * 1024) * d + (2 ^ 256 * b + 2 ^ 1280 * d + 2 ^ 512 * d) = (a + 2 ^ 256 * b + 2 ^ (2 * 256) * d) + 2 ^ 768 * (2 ^ 256 * b + 2 ^ 1280 * d + 2 ^ 512 * d) by ring,
    Nat.add_mul_mod_self_left]
  refine Nat.mod_eq_of_lt ?_
  have := P_lt (w := 256) (n := 3) h; rwa [e] at this

/-- unit weights -/
def un {A : Type*} [CommRing A] (i j : ℕ) : A := if i = j then 1 else 0
theorem un_abs (i j : ℕ) : |(un i j : ℝ)| ≤ 1 := by unfold un; split <;> simp

end Tammes.TayK
