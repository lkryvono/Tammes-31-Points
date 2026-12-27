import Tammes.TayFld

/-! # The coefficients of a centre computed by the kernel are the jets (worker B)
`cen_near`: every field of `TayK.cen` is within `1/2 + 2^-20` of `2^58 · jet / 72`. -/

noncomputable section
set_option exponentiation.threshold 10000
namespace Tammes.TayK
open Tammes.Tay

/-! ## The numbers of a centre -/
/-- what the test of a centre gives -/
structure CenD (a b c : ℕ) : Prop where
  ra : (1:ℝ) / 4 ≤ 1 - (a / 2 ^ 42 : ℝ) ^ 2
  rb : (1:ℝ) / 4 ≤ 1 - (b / 2 ^ 42 : ℝ) ^ 2
  rc : (1:ℝ) / 4 ≤ 1 - (c / 2 ^ 42 : ℝ) ^ 2
  rd : (1:ℝ) / 32 ≤ Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
  rD : (gram a b c : ℝ) = 2 ^ 126 * Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)

theorem cenD_of {a b c : ℕ} (h : cenOk a b c (gram a b c) = true) : CenD a b c := by
  unfold cenOk at h
  obtain ⟨h1, h2, h3, h4⟩ : a * a ≤ 3 * 2 ^ 82 ∧ b * b ≤ 3 * 2 ^ 82 ∧ c * c ≤ 3 * 2 ^ 82 ∧ 2 ^ 121 ≤ gram a b c := by
    obtain ⟨h1, h⟩ := nd_iff.mp h; obtain ⟨h2, h⟩ := nd_iff.mp h; obtain ⟨h3, h4⟩ := nd_iff.mp h
    exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3, Nat.le_of_ble_eq_true h4⟩
  have g : gram a b c = 2 ^ 126 + 2 * (a * (b * c)) - 2 ^ 42 * (a * a + (b * b + c * c)) := rfl
  have q : ∀ {a : ℕ}, a * a ≤ 3 * 2 ^ 82 → (1:ℝ) / 4 ≤ 1 - (a / 2 ^ 42 : ℝ) ^ 2 := fun {a} h => by
    have : (a:ℝ) * a ≤ 3 * 2 ^ 82 := by exact_mod_cast h
    rw [div_pow]; have : (a:ℝ) ^ 2 / (2 ^ 42) ^ 2 ≤ 3 / 4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hD : (gram a b c : ℝ) = 2 ^ 126 * Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) := by
    have k := Nat.two_pow_pos 121
    rw [g] at h4 ⊢; rw [Nat.cast_sub (by omega)]; unfold Loc.D; push_cast; field_simp; ring
  refine ⟨q h1, q h2, q h3, ?_, hD⟩
  have : (2:ℝ) ^ 121 ≤ gram a b c := by exact_mod_cast h4
  rw [hD] at this; nlinarith [show (2:ℝ) ^ 126 = 32 * 2 ^ 121 by norm_num]

theorem CenD.pos {a b c : ℕ} (h : CenD a b c) : Pos (a / 2 ^ 42 : ℝ) (b / 2 ^ 42) (c / 2 ^ 42) := ⟨by linarith [h.rd], by linarith [h.ra], by linarith [h.rb], by linarith [h.rc]⟩
theorem gram_rot (a b c : ℕ) : gram b c a = gram a b c := by
  have g : ∀ a b c, gram a b c = 2 ^ 126 + 2 * (a * (b * c)) - 2 ^ 42 * (a * a + (b * b + c * c)) := fun _ _ _ => rfl
  rw [g, g]; congr 1 <;> ring
theorem CenD.rot {a b c : ℕ} (h : CenD a b c) : CenD b c a := ⟨h.rb, h.rc, h.ra, by rw [D_rot']; exact h.rd, by rw [gram_rot, D_rot']; exact h.rD⟩
theorem sq_le1 {x : ℝ} (h : (1:ℝ) / 4 ≤ 1 - x ^ 2) : |x| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
theorem D_le1 {a b c : ℝ} (h : Pos a b c) : Loc.D a b c ≤ 1 := by
  have := h.a; have := h.b
  have e : Loc.D a b c = (1 - a ^ 2) * (1 - b ^ 2) - (c - a * b) ^ 2 := by unfold Loc.D; ring
  rw [e]; nlinarith [sq_nonneg (c - a * b), mul_nonneg (sq_nonneg a) h.b.le, sq_nonneg b]
theorem cR_real {a b c : ℕ} (h : CenD a b c) : (cR a : ℝ) = 2 ^ 84 * (1 - (a / 2 ^ 42 : ℝ) ^ 2) := by
  have : cR a = 2 ^ 84 - a * a := rfl
  have l : a * a ≤ 2 ^ 84 := by
    have := h.ra; rw [div_pow] at this
    have k : (a:ℝ) ^ 2 / (2 ^ 42) ^ 2 ≤ 1 := by linarith
    rw [div_le_iff₀ (by positivity)] at k
    have : (a:ℝ) * a ≤ 2 ^ 84 := by nlinarith
    exact_mod_cast this
  rw [this, Nat.cast_sub l]; push_cast; field_simp; norm_num

theorem sq_real {a b c s : ℕ} (h : CenD a b c) (hs : sqOk (Nat.div (Nat.pow 2 318) (gram a b c)) s = true) :
    (s : ℝ) ≤ 2 ^ 96 * Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) ∧ 2 ^ 96 * Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) ≤ s + 1 := by
  have d0 := h.pos.d
  have S0 := Loc.S_pos d0
  have S2 : Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) ^ 2 * Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = 1 := by
    unfold Loc.S; rw [inv_pow, Real.sq_sqrt d0.le]; exact inv_mul_cancel₀ d0.ne'
  obtain ⟨h1, h2⟩ := nd_iff.mp hs
  have h1 : s * s ≤ 2 ^ 318 / gram a b c := Nat.le_of_ble_eq_true h1
  have h2 : 2 ^ 318 / gram a b c < (s + 1) * (s + 1) := Nat.le_of_ble_eq_true h2
  have gp : 0 < gram a b c := by have := h.rD; have : (0:ℝ) < gram a b c := by rw [this]; positivity
                                 exact_mod_cast this
  rw [Nat.le_div_iff_mul_le gp] at h1; rw [Nat.div_lt_iff_lt_mul gp] at h2
  have h1 : (s:ℝ) * s * gram a b c ≤ 2 ^ 318 := by exact_mod_cast h1
  have h2 : (2:ℝ) ^ 318 < (s + 1) * (s + 1) * gram a b c := by exact_mod_cast h2
  rw [h.rD] at h1 h2
  generalize Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = S at *
  generalize Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = d at *
  have e : (2:ℝ) ^ 318 = (2 ^ 96 * S) ^ 2 * (2 ^ 126 * d) := by linear_combination (-(2:ℝ) ^ 318) * S2
  have p : 0 < (2:ℝ) ^ 126 * d := by positivity
  rw [e] at h1 h2
  constructor
  · have := le_of_mul_le_mul_right h1 p
    nlinarith [show (0:ℝ) ≤ s from Nat.cast_nonneg s]
  · have := lt_of_mul_lt_mul_right h2 p.le
    nlinarith [show (0:ℝ) ≤ s from Nat.cast_nonneg s]

/-- the common factor -/
theorem cf_real {a b c s : ℕ} (h : CenD a b c) (hs : sqOk (Nat.div (Nat.pow 2 318) (gram a b c)) s = true) :
    ∃ g : ℝ, g * (144 * (1 - (a / 2 ^ 42 : ℝ) ^ 2) ^ 3 * Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) ^ 2) = 2 ^ 114 * Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)
      ∧ |(cf a s (gram a b c) : ℝ) - g| ≤ 2 ^ 28 ∧ (cf a s (gram a b c) : ℝ) ≤ 2 ^ 126 := by
  obtain ⟨s1, s2⟩ := sq_real h hs
  have d0 := h.pos.d
  have S0 := Loc.S_pos d0
  have S2 : Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) ^ 2 * Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = 1 := by
    unfold Loc.S; rw [inv_pow, Real.sq_sqrt d0.le]; exact inv_mul_cancel₀ d0.ne'
  have ra := h.ra; have rd := h.rd
  have R := cR_real h
  have f0 : cf a s (gram a b c) = s * 2 ^ 522 / (144 * (cR a * ((cR a * cR a) * (gram a b c * gram a b c)))) := by unfold cf; rw [sl_eq]; rfl
  set den : ℕ := 144 * (cR a * ((cR a * cR a) * (gram a b c * gram a b c))) with hden
  have dr : (den : ℝ) = 2 ^ 504 * (144 * (1 - (a / 2 ^ 42 : ℝ) ^ 2) ^ 3 * Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) ^ 2) := by
    rw [hden]; push_cast; rw [R, h.rD]; ring
  generalize Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = S at *
  generalize Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = d at *
  generalize (1 - (a / 2 ^ 42 : ℝ) ^ 2) = r at *
  have r3 : (1:ℝ) / 64 ≤ r ^ 3 := by calc (1:ℝ) / 64 = (1 / 4) ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ra 3
  have d2 : (1:ℝ) / 1024 ≤ d ^ 2 := by calc (1:ℝ) / 1024 = (1 / 32) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) rd 2
  have Q : (9:ℝ) / 4096 ≤ 144 * r ^ 3 * d ^ 2 := by
    calc (9:ℝ) / 4096 = 144 * (1 / 64) * (1 / 1024) := by norm_num
      _ ≤ _ := by gcongr
  generalize 144 * r ^ 3 * d ^ 2 = Q0 at *
  have Q1 : 0 < Q0 := by linarith
  have S6 : S ≤ 6 := by nlinarith
  have dp : 0 < (den : ℝ) := by rw [dr]; positivity
  have dn : 0 < den := by exact_mod_cast dp
  have f1 : (cf a s (gram a b c) : ℝ) * den ≤ s * 2 ^ 522 := by rw [f0]; exact_mod_cast Nat.div_mul_le_self _ _
  have f2 : (s : ℝ) * 2 ^ 522 < (cf a s (gram a b c) + 1) * den := by
    rw [f0]
    have k : s * 2 ^ 522 < (s * 2 ^ 522 / den + 1) * den := (Nat.lt_mul_div_succ (s * 2 ^ 522) dn).trans_eq (mul_comm _ _)
    exact_mod_cast k
  generalize (cf a s (gram a b c) : ℝ) = f at *
  have fu : f * Q0 ≤ 2 ^ 114 * S := by
    rw [dr] at f1
    have : f * Q0 * 2 ^ 504 ≤ 2 ^ 114 * S * 2 ^ 504 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  have fl : 2 ^ 114 * S - 2 ^ 18 ≤ (f + 1) * Q0 := by
    rw [dr] at f2
    have : (2 ^ 114 * S - 2 ^ 18) * 2 ^ 504 ≤ (f + 1) * Q0 * 2 ^ 504 := by nlinarith
    exact le_of_mul_le_mul_right this (by positivity)
  refine ⟨2 ^ 114 * S / Q0, by field_simp, ?_, ?_⟩
  · have e : f - 2 ^ 114 * S / Q0 = (f * Q0 - 2 ^ 114 * S) / Q0 := by field_simp
    rw [e, abs_le]; constructor
    · rw [le_div_iff₀ Q1]; nlinarith
    · rw [div_le_iff₀ Q1]; nlinarith
  · have : f * Q0 ≤ 2 ^ 126 * Q0 := by nlinarith
    exact le_of_mul_le_mul_right this Q1

theorem rnd_real {z : ℤ} : |((z / 2 ^ 560 : ℤ) : ℝ) - ((z : ℝ) - 2 ^ 559) / 2 ^ 560| ≤ 1 / 2 := by
  have h1 := Int.emod_add_mul_ediv z (2 ^ 560)
  have h2 := Int.emod_nonneg z (show (2:ℤ) ^ 560 ≠ 0 by positivity); have h3 := Int.emod_lt_of_pos z (show (0:ℤ) < 2 ^ 560 by positivity)
  generalize z % 2 ^ 560 = r at *; generalize z / 2 ^ 560 = q at *
  have h1 : (z:ℝ) = r + 2 ^ 560 * q := by rw [← h1]; push_cast; ring
  have h2 : (0:ℝ) ≤ r := by exact_mod_cast h2
  have h3 : (r:ℝ) < 2 ^ 560 := by exact_mod_cast h3
  have e : (q:ℝ) - ((z:ℝ) - 2 ^ 559) / 2 ^ 560 = (2 ^ 559 - r) / 2 ^ 560 := by rw [h1]; field_simp; ring
  rw [e, abs_le]; constructor
  · rw [le_div_iff₀ (by positivity)]; linarith [show (2:ℝ) ^ 560 = 2 * 2 ^ 559 by norm_num]
  · rw [div_le_iff₀ (by positivity)]; linarith [show (2:ℝ) ^ 560 = 2 * 2 ^ 559 by norm_num]

/-- the integer numerator of the corner `i` -/
def zN (a b c i : ℕ) (m : Fin 10) : ℤ := num (2 ^ 42) (un i 0) (un i 1) (un i 2) (a : ℤ) (b : ℤ) (c : ℤ) (cR a : ℤ) (gram a b c : ℤ) m

theorem zN_real {a b c : ℕ} (h : CenD a b c) (i : ℕ) (m : Fin 10) : (zN a b c i m : ℝ) = 2 ^ 504 * num 1 (un i 0) (un i 1) (un i 2) (a / 2 ^ 42 : ℝ) (b / 2 ^ 42) (c / 2 ^ 42) (1 - (a / 2 ^ 42 : ℝ) ^ 2) (Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)) m := by
  have uc : ∀ i j : ℕ, (Int.castRingHom ℝ) (un i j) = un i j := fun i j => by unfold un; split <;> simp
  have ic : ∀ z : ℤ, ((z : ℤ) : ℝ) = Int.castRingHom ℝ z := fun _ => rfl
  have e : ∀ x : ℝ, 2 ^ 42 * (x / 2 ^ 42) = x := fun x => by field_simp
  rw [← num_scale, ← cR_real h, ← h.rD, e, e, e, zN, ic, num_map, uc, uc, uc]
  simp only [map_pow, map_ofNat, eq_intCast, Int.cast_natCast]

theorem zN_bd {a b c : ℕ} (h : CenD a b c) (i : ℕ) (m : Fin 10) : |(zN a b c i m : ℝ)| ≤ 2 ^ 512 := by
  rw [zN_real h, abs_mul, abs_of_nonneg (by positivity)]
  have d1 := D_le1 h.pos; have d0 := h.pos.d
  have := num_bd (un_abs i 0) (un_abs i 1) (un_abs i 2) (sq_le1 h.ra) (sq_le1 h.rb) (sq_le1 h.rc) (R := 1 - (a / 2 ^ 42 : ℝ) ^ 2) (D := Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42))
    (by have := h.ra; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (a / 2 ^ 42 : ℝ)]) (by rw [abs_le]; constructor <;> linarith) m
  calc _ ≤ (2:ℝ) ^ 504 * 2 ^ 8 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by norm_num

theorem zN_c {a b c M : ℕ} (hM : M = 2 ^ 3072) (m : Fin 10) :
    ((pn a b c (gram a b c) m : ℕ) : ZMod M) = ((∑ i ∈ Finset.range 3, zN a b c i m * 2 ^ (1024 * i) : ℤ) : ZMod M) := by
  rw [pn_c hM, num_lin]
  have uc : ∀ i j : ℕ, (Int.castRingHom (ZMod M)) (un i j) = un i j := fun i j => by unfold un; split <;> simp
  have ev : ∀ i j : ℕ, i ≠ j → (un i j : ZMod M) = 0 := fun i j h => if_neg h
  have ev1 : ∀ i : ℕ, (un i i : ZMod M) = 1 := fun i => if_pos rfl
  have wc1 : ((w1 : ℕ) : ZMod M) = 2 ^ 1024 := by rw [show w1 = 2 ^ 1024 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have wc2 : ((w2 : ℕ) : ZMod M) = 2 ^ 2048 := by rw [show w2 = 2 ^ 2048 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have ic : ∀ z : ℤ, ((z : ℤ) : ZMod M) = Int.castRingHom (ZMod M) z := fun _ => rfl
  have nc : ∀ i, ((zN a b c i m : ℤ) : ZMod M) = num (2 ^ 42) (un i 0) (un i 1) (un i 2) (a : ZMod M) (b : ZMod M) (c : ZMod M) ((cR a : ℕ) : ZMod M) ((gram a b c : ℕ) : ZMod M) m := fun i => by
    rw [zN, ic, num_map, uc, uc, uc]; simp only [map_pow, map_ofNat, eq_intCast, Int.cast_natCast]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, Int.cast_add, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul, Int.cast_mul,
    nc, nc, nc, ev1 0, ev1 1, ev1 2, ev 0 1 (by norm_num), ev 0 2 (by norm_num), ev 1 0 (by norm_num), ev 1 2 (by norm_num), ev 2 0 (by norm_num), ev 2 1 (by norm_num), wc1, wc2]
  generalize num (2 ^ 42) 1 0 0 (a : ZMod M) (b : ZMod M) (c : ZMod M) ((cR a : ℕ) : ZMod M) ((gram a b c : ℕ) : ZMod M) m = n0
  generalize num (2 ^ 42) 0 1 0 (a : ZMod M) (b : ZMod M) (c : ZMod M) ((cR a : ℕ) : ZMod M) ((gram a b c : ℕ) : ZMod M) m = n1
  generalize num (2 ^ 42) 0 0 1 (a : ZMod M) (b : ZMod M) (c : ZMod M) ((cR a : ℕ) : ZMod M) ((gram a b c : ℕ) : ZMod M) m = n2
  simp only [mul_zero, pow_zero, mul_one, Int.cast_zero, zero_add, Int.cast_one, Int.cast_pow, Int.cast_ofNat, one_mul]
  rw [mul_comm n1, mul_comm n2]

/-- **every coefficient is a rounded jet** -/
theorem cen_near {a b c s : ℕ} (h : CenD a b c) (hs : sqOk (Nat.div (Nat.pow 2 318) (gram a b c)) s = true) (m : Fin 10) {i : ℕ} (hi : i < 3) :
    |(dg 256 (cen a b c s (gram a b c)) (i + 3 * m) : ℝ) - 2 ^ 79 - 2 ^ 58 * (J (un i 0) (un i 1) (un i 2) (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) m / 72)| ≤ 1 / 2 + 1 / 2 ^ 20
      ∧ |(dg 256 (cen a b c s (gram a b c)) (i + 3 * m) : ℝ) - 2 ^ 79| ≤ 2 ^ 79 := by
  obtain ⟨g, g1, g2, g3⟩ := cf_real h hs
  have hN : ∀ m : Fin 10, ∀ i < 3, |(zN a b c i m : ℝ)| ≤ 2 ^ 512 ∧ (zN a b c i m : ℝ) = 2 ^ 504 * num 1 (un i 0) (un i 1) (un i 2) (a / 2 ^ 42 : ℝ) (b / 2 ^ 42) (c / 2 ^ 42) (1 - (a / 2 ^ 42 : ℝ) ^ 2) (Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)) m := fun m i _ => ⟨zN_bd h i m, zN_real h i m⟩
  have fN : ∀ m : Fin 10, ∀ i < 3, |((cf a s (gram a b c) : ℕ) : ℤ) * zN a b c i m| ≤ 2 ^ 638 := fun m i hi => by
    have : |((cf a s (gram a b c) : ℕ) : ℝ) * (zN a b c i m : ℝ)| ≤ 2 ^ 126 * 2 ^ 512 := by
      rw [abs_mul]; exact mul_le_mul (by rwa [abs_of_nonneg (Nat.cast_nonneg _)]) (hN m i hi).1 (abs_nonneg _) (by positivity)
    have : |((cf a s (gram a b c) : ℕ) : ℤ) * zN a b c i m| ≤ 2 ^ 126 * 2 ^ 512 := by exact_mod_cast this
    exact this.trans (by norm_num)
  have sp : ∀ m : Fin 10, rnd (cf a s (gram a b c)) (pn a b c (gram a b c) m)
      = P 1024 3 fun i => ((((cf a s (gram a b c) : ℕ) : ℤ) * zN a b c i m + 2 ^ 639 + 2 ^ 559) / 2 ^ 560).toNat := fun m => by
    obtain ⟨M, hM⟩ : ∃ M, M = 2 ^ 3072 := ⟨_, rfl⟩
    exact rnd_spec hM (fun i => zN a b c i m) (zN_c hM m) fun i hi => lt_of_le_of_lt (fN m i hi) (by norm_num)
  set z : ℤ := ((cf a s (gram a b c) : ℕ) : ℤ) * zN a b c i m with hz
  have zb := abs_le.mp (fN m i hi); rw [← hz] at zb
  have ltg : ∀ m : Fin 10, ∀ i < 3, ((((cf a s (gram a b c) : ℕ) : ℤ) * zN a b c i m + 2 ^ 639 + 2 ^ 559) / 2 ^ 560).toNat < 2 ^ 256 := fun m i hi => by
    have := abs_le.mp (fN m i hi)
    generalize ((cf a s (gram a b c) : ℕ) : ℤ) * zN a b c i m = z at *
    rw [Int.toNat_lt (Int.ediv_nonneg (by linarith [show (0:ℤ) < 2 ^ 559 by positivity, show (2:ℤ) ^ 639 = 2 * 2 ^ 638 by norm_num]) (by positivity))]
    refine Int.ediv_lt_of_lt_mul (by positivity) ?_
    have : (2:ℤ) ^ 638 + 2 ^ 639 + 2 ^ 559 < 2 ^ 256 * 2 ^ 560 := by norm_num
    push_cast; linarith
  have dc : dg 256 (cen a b c s (gram a b c)) (i + 3 * m) = ((z + 2 ^ 639 + 2 ^ 559) / 2 ^ 560).toNat := by
    have lt : ∀ x, rpk x < 2 ^ 768 := fun x => by unfold rpk; rw [land_msk]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    unfold cen
    rw [ap10 hi (lt _) (lt _) (lt _) (lt _) (lt _) (lt _) (lt _) (lt _) (lt _) m, map10 (fun p => rpk (rnd (cf a s (gram a b c)) p))]
    have e := sp m; unfold pn at e
    rw [e, rpk_spec (ltg m), dg_P (ltg m) i hi]
  have z0 : 0 ≤ (z + 2 ^ 639 + 2 ^ 559) / 2 ^ 560 := Int.ediv_nonneg (by linarith [show (0:ℤ) < 2 ^ 559 by positivity, show (2:ℤ) ^ 639 = 2 * 2 ^ 638 by norm_num]) (by positivity)
  have dr : (dg 256 (cen a b c s (gram a b c)) (i + 3 * m) : ℝ) = (((z + 2 ^ 639 + 2 ^ 559) / 2 ^ 560 : ℤ) : ℝ) := by
    rw [dc]; exact_mod_cast congrArg (Int.cast (R := ℝ)) (Int.toNat_of_nonneg z0)
  have rr := rnd_real (z := z + 2 ^ 639 + 2 ^ 559)
  rw [← dr] at rr
  have zr : (((z + 2 ^ 639 + 2 ^ 559 : ℤ) : ℝ) - 2 ^ 559) / 2 ^ 560 = z / 2 ^ 560 + 2 ^ 79 := by push_cast; field_simp; ring
  rw [zr] at rr
  generalize (dg 256 (cen a b c s (gram a b c)) (i + 3 * m) : ℝ) = y at *
  have zR : |(z:ℝ)| ≤ 2 ^ 638 := by exact_mod_cast fN m i hi
  constructor
  · have key : |(z:ℝ) / 2 ^ 560 - 2 ^ 58 * (J (un i 0) (un i 1) (un i 2) (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) m / 72)| ≤ 1 / 2 ^ 20 := by
      have nJ := num_J (un i 0) (un i 1) (un i 2) h.pos m
      obtain ⟨n1, n2⟩ := hN m i hi
      have zr : (z:ℝ) = (cf a s (gram a b c) : ℝ) * (zN a b c i m : ℝ) := by rw [hz]; push_cast; ring
      have ra := h.pos.a; have rd := h.pos.d; have rS := Loc.S_pos rd
      rw [zr]
      generalize (zN a b c i m : ℝ) = n at *
      generalize num 1 (un i 0) (un i 1) (un i 2) (a / 2 ^ 42 : ℝ) (b / 2 ^ 42) (c / 2 ^ 42) (1 - (a / 2 ^ 42 : ℝ) ^ 2) (Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42)) m = n' at *
      generalize J (un i 0) (un i 1) (un i 2) (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) m = j at *
      generalize Loc.S (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = S at *
      generalize Loc.D (a / 2 ^ 42) (b / 2 ^ 42) (c / 2 ^ 42) = d at *
      generalize (1 - (a / 2 ^ 42 : ℝ) ^ 2) = r at *
      generalize (cf a s (gram a b c) : ℝ) = f at *
      have gn : g * n = 2 ^ 618 * (j / 72) := by
        have p : 0 < 144 * r ^ 3 * d ^ 2 := by positivity
        refine mul_right_cancel₀ p.ne' ?_
        calc g * n * (144 * r ^ 3 * d ^ 2) = (g * (144 * r ^ 3 * d ^ 2)) * n := by ring
          _ = 2 ^ 114 * S * (2 ^ 504 * n') := by rw [g1, n2]
          _ = 2 ^ 618 * (n' * S) := by rw [show (2:ℝ) ^ 618 = 2 ^ 114 * 2 ^ 504 by norm_num]; ring
          _ = _ := by rw [nJ]; ring
      have e : f * n / 2 ^ 560 - 2 ^ 58 * (j / 72) = (f - g) * n / 2 ^ 560 := by
        rw [sub_mul, gn, show (2:ℝ) ^ 618 = 2 ^ 58 * 2 ^ 560 by norm_num]; field_simp
      rw [e, abs_div, abs_mul, abs_of_pos (show (0:ℝ) < 2 ^ 560 by positivity), div_le_iff₀ (by positivity)]
      calc _ ≤ (2:ℝ) ^ 28 * 2 ^ 512 := mul_le_mul g2 n1 (abs_nonneg _) (by positivity)
        _ = _ := by norm_num
    have := (abs_add_le _ _).trans (add_le_add rr key)
    refine (le_of_eq (congrArg abs ?_)).trans this
    ring
  · have k : |(z:ℝ) / 2 ^ 560| ≤ 2 ^ 78 := by
      rw [abs_div, abs_of_pos (show (0:ℝ) < 2 ^ 560 by positivity), div_le_iff₀ (by positivity)]; exact zR.trans (by norm_num)
    have := (abs_add_le _ _).trans (add_le_add rr k)
    rw [show y - (z / 2 ^ 560 + 2 ^ 79) + z / 2 ^ 560 = y - 2 ^ 79 by ring] at this
    exact this.trans (by norm_num)

theorem ap_lt {x y n : ℕ} (hx : x < 2 ^ 768) (hy : y < 2 ^ (256 * n)) : ap x y < 2 ^ (256 * (n + 3)) := by
  rw [ap_eq, show 256 * (n + 3) = 768 + 256 * n by ring, pow_add]
  calc _ < 2 ^ 768 + 2 ^ 768 * y := by omega
    _ = 2 ^ 768 * (y + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hy
theorem cen_lt (a b c s D : ℕ) : cen a b c s D < 2 ^ (256 * 30) := by
  have lt : ∀ x, rpk x < 2 ^ 768 := fun x => by unfold rpk; rw [land_msk]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  exact ap_lt (n := 27) (lt _) (ap_lt (n := 24) (lt _) (ap_lt (n := 21) (lt _) (ap_lt (n := 18) (lt _) (ap_lt (n := 15) (lt _) (ap_lt (n := 12) (lt _) (ap_lt (n := 9) (lt _) (ap_lt (n := 6) (lt _) (ap_lt (n := 3) (lt _) (lt _)))))))))

end Tammes.TayK
