import Tammes.TayCenN

/-! # The shift of the coefficients to the anchor (worker B)
`shf_dg`: the fields of `TayK.shf` are the exact integer combinations `sh` of the fields of the centre, with bias `2^200`. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

theorem dg_mod {w n x i : ℕ} (h : i < n) : dg w (x % 2 ^ (w * n)) i = dg w x i := by
  unfold dg
  rw [show w * n = w * i + w * (n - i) by rw [← mul_add]; congr 1; omega, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_mul_of_pos_right w (by omega)))]
theorem dg_div (w x k i : ℕ) : dg w (x / 2 ^ (w * k)) i = dg w x (i + k) := by unfold dg; rw [Nat.div_div_eq_div_mul, ← pow_add]; congr 3; ring

/-- the coefficients at the anchor from those at the centre; `v` = the unit -/
def sh {A : Type*} [CommRing A] (v d e f : A) (c : Fin 10 → A) : Fin 10 → A :=
  ![v ^ 2 * c 0 + v * (c 1 * d + c 2 * e + c 3 * f) + (c 4 * d ^ 2 + c 5 * (d * e) + c 6 * (d * f) + c 7 * e ^ 2 + c 8 * (e * f) + c 9 * f ^ 2),
    v * c 1 + (2 * c 4 * d + c 5 * e + c 6 * f), v * c 2 + (c 5 * d + 2 * c 7 * e + c 8 * f), v * c 3 + (c 6 * d + c 8 * e + 2 * c 9 * f), c 4, c 5, c 6, c 7, c 8, c 9]

/-- the signed coefficient of a centre number -/
def ce (C i : ℕ) (m : Fin 10) : ℤ := (dg 256 C (i + 3 * m) : ℤ) - 2 ^ 79

section
variable {N : ℕ} (hN : N = 2 ^ 768)
include hN
theorem mm_c (x y : ℕ) : ((mm x y : ℕ) : ZMod N) = x * y := (cland hN _).trans (Nat.cast_mul _ _)
theorem jt_c (C : ℕ) (m : Fin 10) : ((jt C m : ℕ) : ZMod N) = ce C 0 m + ce C 1 m * 2 ^ 256 + ce C 2 m * 2 ^ 512 := by
  have r : rep 256 3 (2 ^ 79) = 2 ^ 79 + 2 ^ 79 * 2 ^ 256 + 2 ^ 79 * 2 ^ 512 := by
    rw [rep_eq (by norm_num)]; unfold P; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have e : C / 2 ^ (768 * (m : ℕ)) % 2 ^ 768 = dg 256 C (0 + 3 * m) + dg 256 C (1 + 3 * m) * 2 ^ 256 + dg 256 C (2 + 3 * m) * 2 ^ 512 := by
    have := eq_P (w := 256) (n := 3) (x := C / 2 ^ (256 * (3 * (m : ℕ))) % 2 ^ (256 * 3)) (Nat.mod_lt _ (Nat.two_pow_pos _))
    rw [show 768 * (m : ℕ) = 256 * (3 * m) by ring, show 768 = 256 * 3 from rfl, this]
    unfold P; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, dg_mod (by norm_num), dg_mod (by norm_num), dg_mod (by norm_num), dg_div, dg_div, dg_div]
    norm_num
  have j : jt C m = Nat.land (Nat.land (Nat.shiftRight C (768 * (m : ℕ))) (msk 768) + (2 ^ 768 - rep 256 3 (2 ^ 79))) (msk 768) := rfl
  rw [j, cland hN, Nat.cast_add, land_msk, shr_eq, e, Nat.cast_sub (by rw [r]; norm_num), ← hN, ZMod.natCast_self, r]
  unfold ce; push_cast; ring
theorem up_spec {x : ℕ} (z : ℕ → ℤ) (hx : ((x : ℕ) : ZMod N) = z 0 + z 1 * 2 ^ 256 + z 2 * 2 ^ 512) (h : ∀ i < 3, |z i| ≤ 2 ^ 199) :
    up x = P 256 3 fun i => (z i + 2 ^ 200).toNat := by
  have j : up x = Nat.land (x + rep 256 3 (2 ^ 200)) (msk 768) := rfl
  rw [j, land_msk, show 768 = 256 * 3 from rfl]
  refine residue (N := N) (by rw [hN]) (fun i => z i + 2 ^ 200) (fun i hi => ?_) (fun i hi => ?_) ?_
  · have := (abs_le.mp (h i hi)).1; linarith [show (2:ℤ) ^ 199 ≤ 2 ^ 200 by norm_num]
  · have := (abs_le.mp (h i hi)).2; linarith [show (2:ℤ) ^ 199 + 2 ^ 200 < 2 ^ 256 by norm_num]
  · rw [Nat.cast_add, hx, rep_eq (by norm_num)]
    unfold P; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; push_cast; ring
end

theorem bz_add {x y A B : ℤ} (h : |x| ≤ A) (k : |y| ≤ B) : |x + y| ≤ A + B := (abs_add_le _ _).trans (add_le_add h k)
theorem bz_mul {x y A B : ℤ} (h : |x| ≤ A) (k : |y| ≤ B) : |x * y| ≤ A * B := by rw [abs_mul]; exact mul_le_mul h k (abs_nonneg _) ((abs_nonneg _).trans h)
theorem bz_pow {x A : ℤ} (n : ℕ) (h : |x| ≤ A) : |x ^ n| ≤ A ^ n := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) h n
theorem bz_two : |(2:ℤ)| ≤ 2 := by norm_num
theorem bz_fin {x A B : ℤ} (h : |x| ≤ A) (k : A ≤ B) : |x| ≤ B := h.trans k
/-- the same for integers -/
macro "bnz" : tactic => `(tactic| repeat' (with_reducible first | assumption | exact bz_two | apply bz_add | apply bz_mul | apply bz_pow))

theorem sh_bd {v d e f : ℤ} (hv : |v| ≤ 2 ^ 56) (hd : |d| ≤ 2 ^ 53) (he : |e| ≤ 2 ^ 53) (hf : |f| ≤ 2 ^ 53) {c : Fin 10 → ℤ} (hc : ∀ m, |c m| ≤ 2 ^ 79) (m : Fin 10) : |sh v d e f c m| ≤ 2 ^ 199 := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7; have h8 := hc 8; have h9 := hc 9
  fin_cases m <;> simp only [sh, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> exact bz_fin (by bnz) (by norm_num)

/-- the finer bounds -/
def shB : Fin 10 → ℤ := ![2 ^ 192, 2 ^ 137, 2 ^ 137, 2 ^ 137, 2 ^ 79, 2 ^ 79, 2 ^ 79, 2 ^ 79, 2 ^ 79, 2 ^ 79]
theorem sh_bd' {v d e f : ℤ} (hv : |v| ≤ 2 ^ 56) (hd : |d| ≤ 2 ^ 53) (he : |e| ≤ 2 ^ 53) (hf : |f| ≤ 2 ^ 53) {c : Fin 10 → ℤ} (hc : ∀ m, |c m| ≤ 2 ^ 79) (m : Fin 10) : |sh v d e f c m| ≤ shB m := by
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4; have h5 := hc 5; have h6 := hc 6; have h7 := hc 7; have h8 := hc 8; have h9 := hc 9
  fin_cases m <;> simp only [sh, shB, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> exact bz_fin (by bnz) (by norm_num)

/-- **the fields of the shifted number** -/
theorem shf_dg {C d e f : ℕ} {de ee fe : ℤ} (hC : C < 2 ^ (256 * 30)) (hd : ∀ N : ℕ, N = 2 ^ 768 → ((d : ℕ) : ZMod N) = de) (he : ∀ N : ℕ, N = 2 ^ 768 → ((e : ℕ) : ZMod N) = ee)
    (hf : ∀ N : ℕ, N = 2 ^ 768 → ((f : ℕ) : ZMod N) = fe) (bd : |de| ≤ 2 ^ 53) (be : |ee| ≤ 2 ^ 53) (bf : |fe| ≤ 2 ^ 53) {i : ℕ} (hc : ∀ i < 3, ∀ m, |ce C i m| ≤ 2 ^ 79) (hi : i < 3) (m : Fin 10) :
    (dg 256 (shf C d e f) (i + 3 * m) : ℤ) = sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200 := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 768 := ⟨_, rfl⟩
  have hd := hd N hN; have he := he N hN; have hf := hf N hN
  have bs : ∀ i < 3, ∀ m, |sh (2 ^ 56) de ee fe (ce C i) m| ≤ 2 ^ 199 := fun i hi m => sh_bd (by norm_num) bd be bf (hc i hi) m
  have v_c : ((v : ℕ) : ZMod N) = 2 ^ 56 := by rw [show v = 2 ^ 56 from rfl, Nat.cast_pow, Nat.cast_ofNat]
  have j0 := jt_c hN C 0; have j1 := jt_c hN C 1; have j2 := jt_c hN C 2; have j3 := jt_c hN C 3; have j4 := jt_c hN C 4
  have j5 := jt_c hN C 5; have j6 := jt_c hN C 6; have j7 := jt_c hN C 7; have j8 := jt_c hN C 8; have j9 := jt_c hN C 9
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 10) : ℕ) = 3 from rfl, show ((4 : Fin 10) : ℕ) = 4 from rfl, show ((5 : Fin 10) : ℕ) = 5 from rfl, show ((6 : Fin 10) : ℕ) = 6 from rfl,
    show ((7 : Fin 10) : ℕ) = 7 from rfl, show ((8 : Fin 10) : ℕ) = 8 from rfl, show ((9 : Fin 10) : ℕ) = 9 from rfl] at j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  have t0 : s0 C d e f = P 256 3 fun i => (sh (2 ^ 56) de ee fe (ce C i) 0 + 2 ^ 200).toNat := by
    unfold s0; refine up_spec hN (fun i => sh (2 ^ 56) de ee fe (ce C i) 0) ?_ fun i hi => bs i hi 0
    simp only [c_mul, c_add, mm_c hN, v_c, j0, j1, j2, j3, j4, j5, j6, j7, j8, j9, hd, he, hf, sh, Matrix.cons_val]; push_cast; ring
  have t1 : s1 C d e f = P 256 3 fun i => (sh (2 ^ 56) de ee fe (ce C i) 1 + 2 ^ 200).toNat := by
    unfold s1; refine up_spec hN (fun i => sh (2 ^ 56) de ee fe (ce C i) 1) ?_ fun i hi => bs i hi 1
    simp only [c_mul, c_add, mm_c hN, v_c, j1, j4, j5, j6, hd, he, hf, sh, Matrix.cons_val]; push_cast; ring
  have t2 : s2 C d e f = P 256 3 fun i => (sh (2 ^ 56) de ee fe (ce C i) 2 + 2 ^ 200).toNat := by
    unfold s2; refine up_spec hN (fun i => sh (2 ^ 56) de ee fe (ce C i) 2) ?_ fun i hi => bs i hi 2
    simp only [c_mul, c_add, mm_c hN, v_c, j2, j5, j7, j8, hd, he, hf, sh, Matrix.cons_val]; push_cast; ring
  have t3 : s3 C d e f = P 256 3 fun i => (sh (2 ^ 56) de ee fe (ce C i) 3 + 2 ^ 200).toNat := by
    unfold s3; refine up_spec hN (fun i => sh (2 ^ 56) de ee fe (ce C i) 3) ?_ fun i hi => bs i hi 3
    simp only [c_mul, c_add, mm_c hN, v_c, j3, j6, j8, j9, hd, he, hf, sh, Matrix.cons_val]; push_cast; ring
  have ps : ∀ m, ∀ i < 3, 0 ≤ sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200 ∧ (sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200).toNat < 2 ^ 256 := fun m i hi => by
    have := abs_le.mp (bs i hi m)
    have n0 : 0 ≤ sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200 := by linarith [show (2:ℤ) ^ 199 ≤ 2 ^ 200 by norm_num]
    refine ⟨n0, ?_⟩
    rw [Int.toNat_lt n0]; exact lt_of_le_of_lt (add_le_add this.2 le_rfl) (by norm_num)
  have lt : ∀ m, (P 256 3 fun i => (sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200).toNat) < 2 ^ 768 := fun m => P_lt (w := 256) (n := 3) fun i hi => (ps m i hi).2
  have lo : ∀ m y, dg 256 (ap (P 256 3 fun i => (sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200).toNat) y) i = (sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200).toNat := fun m y => by
    rw [dg_ap_lo _ _ hi, dg_P (fun i hi => (ps m i hi).2) i hi]
  have hH : ∀ k < 18, dg 256 (Nat.add (Nat.shiftRight C 3072) (rep 256 18 (Nat.sub (Nat.pow 2 200) (Nat.pow 2 79)))) k = dg 256 C (k + 12) + (2 ^ 200 - 2 ^ 79) := fun k hk => by
    have e : Nat.add (Nat.shiftRight C 3072) (rep 256 18 (Nat.sub (Nat.pow 2 200) (Nat.pow 2 79))) = C / 2 ^ (256 * 12) + rep 256 18 (2 ^ 200 - 2 ^ 79) := by rw [shr_eq]; rfl
    have l : C / 2 ^ (256 * 12) < 2 ^ (256 * 18) := by rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]; exact hC
    have sm : ∀ k < 18, dg 256 (C / 2 ^ (256 * 12)) k + (2 ^ 200 - 2 ^ 79) < 2 ^ 256 := fun k hk => by
      have := hc (k % 3) (Nat.mod_lt _ (by norm_num)) ⟨k / 3 + 4, by omega⟩
      unfold ce at this; simp only at this
      rw [show k % 3 + 3 * (k / 3 + 4) = k + 12 by omega] at this
      have := (abs_le.mp this).2
      have h8 : dg 256 C (k + 12) ≤ 2 ^ 80 := by zify; linarith [show (2:ℤ) ^ 80 = 2 * 2 ^ 79 by norm_num]
      rw [dg_div]; exact lt_of_le_of_lt (Nat.add_le_add_right h8 _) (by norm_num)
    rw [e, eq_P l, rep_eq (by norm_num), P_add, dg_P sm k hk, dg_div]
  have st : ∀ {x : ℕ}, x < 2 ^ 768 → ∀ y k, dg 256 (ap x y) (i + 3 * (k + 1)) = dg 256 y (i + 3 * k) := fun hx y k => by rw [show i + 3 * (k + 1) = i + 3 * k + 3 by ring, dg_ap_hi hx]
  have hi4 : ∀ k : ℕ, k < 6 → dg 256 (shf C d e f) (i + 3 * (k + 4)) = dg 256 C (i + 3 * (k + 4)) + (2 ^ 200 - 2 ^ 79) := fun k hk => by
    unfold shf
    rw [t0, t1, t2, t3, show k + 4 = k + 3 + 1 by ring, st (lt 0), show k + 3 = k + 2 + 1 by ring, st (lt 1), show k + 2 = k + 1 + 1 by ring, st (lt 2), st (lt 3), hH _ (by omega)]
    congr 2 <;> ring
  have hf4 : ∀ (k : ℕ) (hk : k < 6) (m : Fin 10), (m : ℕ) = k + 4 → sh (2 ^ 56) de ee fe (ce C i) m = ce C i m → (dg 256 (shf C d e f) (i + 3 * (m : ℕ)) : ℤ) = sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200 := fun k hk m e1 e2 => by
    rw [e2, e1, hi4 k hk]; unfold ce; rw [e1]; push_cast [show 2 ^ 79 ≤ 2 ^ 200 by norm_num]; ring
  have lo4 : ∀ (m : Fin 10), dg 256 (shf C d e f) (i + 3 * (m : ℕ)) = (sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200).toNat → (dg 256 (shf C d e f) (i + 3 * (m : ℕ)) : ℤ) = sh (2 ^ 56) de ee fe (ce C i) m + 2 ^ 200 := fun m h => by
    rw [h]; exact Int.toNat_of_nonneg (ps m i hi).1
  fin_cases m
  · refine lo4 0 ?_; unfold shf; rw [t0]; exact lo 0 _
  · refine lo4 1 ?_; unfold shf; rw [t0, t1]; exact (st (lt 0) _ 0).trans (lo 1 _)
  · refine lo4 2 ?_; unfold shf; rw [t0, t1, t2]; exact (st (lt 0) _ 1).trans ((st (lt 1) _ 0).trans (lo 2 _))
  · refine lo4 3 ?_; unfold shf; rw [t0, t1, t2, t3]; exact (st (lt 0) _ 2).trans ((st (lt 1) _ 1).trans ((st (lt 2) _ 0).trans (lo 3 _)))
  · exact hf4 0 (by norm_num) 4 rfl rfl
  · exact hf4 1 (by norm_num) 5 rfl rfl
  · exact hf4 2 (by norm_num) 6 rfl rfl
  · exact hf4 3 (by norm_num) 7 rfl rfl
  · exact hf4 4 (by norm_num) 8 rfl rfl
  · exact hf4 5 (by norm_num) 9 rfl rfl

end Tammes.TayK
