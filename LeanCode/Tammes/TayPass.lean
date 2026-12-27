import Tammes.TaySh

/-! # The controls of a column (worker B)
`ctl_eq`: the 36 fields of `TayK.ctl` are `bi + phi ..`, the exact integer controls. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

section ring
variable {A : Type*} [CommRing A] (l h : A)
/-- controls of `x, x², x³` (degree 3), `y, y²` (degree 2), without the denominators -/
def X1 : ℕ → A
  | 0 => 3 * l
  | 1 => 2 * l + h
  | 2 => l + 2 * h
  | _ => 3 * h
def X2 : ℕ → A
  | 0 => 3 * l ^ 2
  | 1 => l ^ 2 + 2 * (l * h)
  | 2 => 2 * (l * h) + h ^ 2
  | _ => 3 * h ^ 2
def X3 : ℕ → A
  | 0 => l ^ 3
  | 1 => l ^ 2 * h
  | 2 => l * h ^ 2
  | _ => h ^ 3
def Y1 : ℕ → A
  | 0 => 2 * l
  | 1 => l + h
  | _ => 2 * h
def Y2 : ℕ → A
  | 0 => l ^ 2
  | 1 => l * h
  | _ => h ^ 2
/-- the ten products -/
def phi (g : Fin 10 → A) (x1 x2 x3 y1 y2 z1 z2 : A) : A :=
  g 0 * x1 + g 1 * x2 + g 2 * (x1 * y1) + g 3 * (x1 * z1) + g 4 * x3 + g 5 * (x2 * y1) + g 6 * (x2 * z1) + g 7 * (x1 * y2) + g 8 * (x1 * (y1 * z1)) + g 9 * (x1 * z2)

theorem sum36 (z : ℕ → ℕ → ℕ → A) (B : A) :
    ∑ i ∈ Finset.range 36, z (i % 4) (i / 4 % 3) (i / 12) * B ^ i = ∑ k ∈ Finset.range 3, ∑ h ∈ Finset.range 3, ∑ s ∈ Finset.range 4, z s h k * B ^ (s + 4 * h + 12 * k) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMod, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd, zero_add, add_assoc]

theorem phi_sum (g : Fin 10 → A) (x1 x2 x3 y1 y2 z1 z2 : ℕ → A) (B : A) :
    ∑ k ∈ Finset.range 3, ∑ h ∈ Finset.range 3, ∑ s ∈ Finset.range 4, phi g (x1 s) (x2 s) (x3 s) (y1 h) (y2 h) (z1 k) (z2 k) * B ^ (s + 4 * h + 12 * k)
      = g 0 * ((∑ s ∈ Finset.range 4, x1 s * B ^ s) * (1 + B ^ 4 + B ^ 8) * (1 + B ^ 12 + B ^ 24)) + g 1 * ((∑ s ∈ Finset.range 4, x2 s * B ^ s) * (1 + B ^ 4 + B ^ 8) * (1 + B ^ 12 + B ^ 24))
        + g 2 * ((∑ s ∈ Finset.range 4, x1 s * B ^ s) * (∑ h ∈ Finset.range 3, y1 h * (B ^ 4) ^ h) * (1 + B ^ 12 + B ^ 24))
        + g 3 * ((∑ s ∈ Finset.range 4, x1 s * B ^ s) * (1 + B ^ 4 + B ^ 8) * (∑ k ∈ Finset.range 3, z1 k * (B ^ 12) ^ k))
        + g 4 * ((∑ s ∈ Finset.range 4, x3 s * B ^ s) * (1 + B ^ 4 + B ^ 8) * (1 + B ^ 12 + B ^ 24))
        + g 5 * ((∑ s ∈ Finset.range 4, x2 s * B ^ s) * (∑ h ∈ Finset.range 3, y1 h * (B ^ 4) ^ h) * (1 + B ^ 12 + B ^ 24))
        + g 6 * ((∑ s ∈ Finset.range 4, x2 s * B ^ s) * (1 + B ^ 4 + B ^ 8) * (∑ k ∈ Finset.range 3, z1 k * (B ^ 12) ^ k))
        + g 7 * ((∑ s ∈ Finset.range 4, x1 s * B ^ s) * (∑ h ∈ Finset.range 3, y2 h * (B ^ 4) ^ h) * (1 + B ^ 12 + B ^ 24))
        + g 8 * ((∑ s ∈ Finset.range 4, x1 s * B ^ s) * (∑ h ∈ Finset.range 3, y1 h * (B ^ 4) ^ h) * (∑ k ∈ Finset.range 3, z1 k * (B ^ 12) ^ k))
        + g 9 * ((∑ s ∈ Finset.range 4, x1 s * B ^ s) * (1 + B ^ 4 + B ^ 8) * (∑ k ∈ Finset.range 3, z2 k * (B ^ 12) ^ k)) := by
  have p : ∀ x : ℕ → A, ∀ y z : ℕ → A, ∑ k ∈ Finset.range 3, ∑ h ∈ Finset.range 3, ∑ s ∈ Finset.range 4, x s * (y h * z k) * B ^ (s + 4 * h + 12 * k)
      = (∑ s ∈ Finset.range 4, x s * B ^ s) * (∑ h ∈ Finset.range 3, y h * (B ^ 4) ^ h) * (∑ k ∈ Finset.range 3, z k * (B ^ 12) ^ k) := fun x y z => by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have o1 : (1 + B ^ 4 + B ^ 8) = ∑ h ∈ Finset.range 3, (fun _ => (1:A)) h * (B ^ 4) ^ h := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  have o2 : (1 + B ^ 12 + B ^ 24) = ∑ h ∈ Finset.range 3, (fun _ => (1:A)) h * (B ^ 12) ^ h := by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; ring
  rw [o1, o2, ← p, ← p, ← p, ← p, ← p, ← p, ← p, ← p, ← p, ← p]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun s _ => ?_
  unfold phi; ring
end ring

/-! ## Residues of the packs -/
section
variable {N : ℕ} (hN : N = 2 ^ 9216)
include hN
theorem mv_c (x y : ℕ) : ((mv x y : ℕ) : ZMod N) = x * y := (cland hN _).trans (Nat.cast_mul _ _)
theorem m9_c : ((m9 : ℕ) : ZMod N) = -1 := cmsk hN
theorem l9_c (x : ℕ) : ((Nat.land x m9 : ℕ) : ZMod N) = x := cland hN x
omit hN
theorem b1_c : ((b1 : ℕ) : ZMod N) = 2 ^ 256 := by rw [show b1 = 2 ^ 256 from rfl, Nat.cast_pow, Nat.cast_ofNat]
theorem b2_c : ((b2 : ℕ) : ZMod N) = (2 ^ 256) ^ 2 := by rw [show b2 = (2 ^ 256) ^ 2 from by unfold b2; norm_num, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem b3_c : ((b3 : ℕ) : ZMod N) = (2 ^ 256) ^ 3 := by rw [show b3 = (2 ^ 256) ^ 3 from by unfold b3; norm_num, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem sB_c : ((sB : ℕ) : ZMod N) = (2 ^ 256) ^ 4 := by rw [show sB = (2 ^ 256) ^ 4 from by unfold sB; norm_num, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem sC_c : ((sC : ℕ) : ZMod N) = (2 ^ 256) ^ 12 := by rw [show sC = (2 ^ 256) ^ 12 from by unfold sC; norm_num, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem o1_c : ((o1 : ℕ) : ZMod N) = 1 + (2 ^ 256) ^ 4 + (2 ^ 256) ^ 8 := by
  rw [show o1 = 1 + (2 ^ 256) ^ 4 + (2 ^ 256) ^ 8 from by unfold o1; rw [rep_eq (by norm_num)]; unfold P; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num]; push_cast; ring
theorem o2_c : ((o2 : ℕ) : ZMod N) = 1 + (2 ^ 256) ^ 12 + (2 ^ 256) ^ 24 := by
  rw [show o2 = 1 + (2 ^ 256) ^ 12 + (2 ^ 256) ^ 24 from by unfold o2; rw [rep_eq (by norm_num)]; unfold P; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num]; push_cast; ring

theorem sq_c {l : ℕ} {x : ℤ} (hl : (l : ℤ) = x + 2 ^ 53) : ((sq l : ℕ) : ℤ) = x ^ 2 := by
  have e : sq l = (l * l + 2 ^ 53 * 2 ^ 53) - 2 * 2 ^ 53 * l := rfl
  have : 2 * 2 ^ 53 * l ≤ l * l + 2 ^ 53 * 2 ^ 53 := by zify; rw [hl]; nlinarith [sq_nonneg x]
  rw [e, Nat.cast_sub this]; push_cast; rw [hl]; ring
variable {l h : ℕ} {x y : ℤ} (hl : (l : ℤ) = x + 2 ^ 53) (hh : (h : ℤ) = y + 2 ^ 53)
include hl hh
theorem lh_c : ((l : ℕ) : ZMod N) = x + 2 ^ 53 ∧ ((h : ℕ) : ZMod N) = y + 2 ^ 53 ∧ ((sq l : ℕ) : ZMod N) = x ^ 2 ∧ ((sq h : ℕ) : ZMod N) = y ^ 2 ∧ ((o : ℕ) : ZMod N) = 2 ^ 53 := by
  have c := fun {n : ℕ} {z : ℤ} (e : (n : ℤ) = z) => (by rw [← e]; simp : ((n : ℕ) : ZMod N) = ((z : ℤ) : ZMod N))
  refine ⟨(c hl).trans (by push_cast; ring), (c hh).trans (by push_cast; ring), (c (sq_c hl)).trans (by push_cast; ring), (c (sq_c hh)).trans (by push_cast; ring), ?_⟩
  rw [show o = 2 ^ 53 from rfl, Nat.cast_pow, Nat.cast_ofNat]
include hN
theorem x1_c : ((x1 l h : ℕ) : ZMod N) = ∑ s ∈ Finset.range 4, X1 (x : ZMod N) y s * (2 ^ 256) ^ s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lh_c (N := N) hl hh
  unfold x1; simp only [l9_c hN, c_add, c_mul, m9_c hN, b1_c, b2_c, b3_c, h1, h2, h5, Nat.cast_ofNat, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_zero, X1]
  generalize (2 ^ 256 : ZMod N) = B; ring
theorem x2_c : ((x2 l h : ℕ) : ZMod N) = ∑ s ∈ Finset.range 4, X2 (x : ZMod N) y s * (2 ^ 256) ^ s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lh_c (N := N) hl hh
  unfold x2 pr; simp only [l9_c hN, c_add, c_mul, m9_c hN, b1_c, b2_c, b3_c, h1, h2, h3, h4, h5, Nat.cast_ofNat, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_zero, X2]
  generalize (2 ^ 256 : ZMod N) = B; ring
theorem x3_c : ((x3 l h : ℕ) : ZMod N) = ∑ s ∈ Finset.range 4, X3 (x : ZMod N) y s * (2 ^ 256) ^ s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lh_c (N := N) hl hh
  unfold x3 x3p; simp only [l9_c hN, c_add, c_mul, m9_c hN, b1_c, b2_c, b3_c, h1, h2, h3, h4, h5, Nat.cast_ofNat, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_zero, X3]
  generalize (2 ^ 256 : ZMod N) = B; ring
theorem y1_c (B : ℕ) : ((y1 B l h : ℕ) : ZMod N) = ∑ s ∈ Finset.range 3, Y1 (x : ZMod N) y s * (B : ZMod N) ^ s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lh_c (N := N) hl hh
  unfold y1; simp only [l9_c hN, c_add, c_mul, m9_c hN, h1, h2, h5, Nat.cast_ofNat, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_zero, Y1]
  ring
theorem y2_c (B : ℕ) : ((y2 B l h : ℕ) : ZMod N) = ∑ s ∈ Finset.range 3, Y2 (x : ZMod N) y s * (B : ZMod N) ^ s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lh_c (N := N) hl hh
  unfold y2 pr; simp only [l9_c hN, c_add, c_mul, m9_c hN, h1, h2, h3, h4, h5, Nat.cast_ofNat, Nat.cast_one, Finset.sum_range_succ, Finset.sum_range_zero, Y2]
  ring
end

/-! ## The column -/
/-- coefficients with their factors -/
def gc (F c q : ℕ) (m : Fin 10) : ℤ := (fld 8 F m : ℤ) * ((dg 256 c (q + 3 * m) : ℤ) - 2 ^ 200)

theorem phi_bd {g : Fin 10 → ℤ} (hg : ∀ m, |g m| ≤ 24 * shB m) {x y x' y' x'' y'' : ℤ} (bx : |x| ≤ 2 ^ 53) (by_ : |y| ≤ 2 ^ 53) (bx' : |x'| ≤ 2 ^ 53) (by' : |y'| ≤ 2 ^ 53)
    (bx'' : |x''| ≤ 2 ^ 53) (by'' : |y''| ≤ 2 ^ 53) (s h k : ℕ) :
    |phi g (X1 x y s) (X2 x y s) (X3 x y s) (Y1 x' y' h) (Y2 x' y' h) (Y1 x'' y'' k) (Y2 x'' y'' k)| ≤ 2 ^ 253 := by
  have b3 : |(3:ℤ)| ≤ 3 := by norm_num
  have c1 : |X1 x y s| ≤ 3 * 2 ^ 53 := by unfold X1; split <;> exact bz_fin (by bnz) (by norm_num)
  have c2 : |X2 x y s| ≤ 3 * 2 ^ 106 := by unfold X2; split <;> exact bz_fin (by bnz) (by norm_num)
  have c3 : |X3 x y s| ≤ 2 ^ 159 := by unfold X3; split <;> exact bz_fin (by bnz) (by norm_num)
  have d1 : |Y1 x' y' h| ≤ 2 ^ 54 := by unfold Y1; split <;> exact bz_fin (by bnz) (by norm_num)
  have d2 : |Y2 x' y' h| ≤ 2 ^ 106 := by unfold Y2; split <;> exact bz_fin (by bnz) (by norm_num)
  have e1 : |Y1 x'' y'' k| ≤ 2 ^ 54 := by unfold Y1; split <;> exact bz_fin (by bnz) (by norm_num)
  have e2 : |Y2 x'' y'' k| ≤ 2 ^ 106 := by unfold Y2; split <;> exact bz_fin (by bnz) (by norm_num)
  have h0 := hg 0; have h1 := hg 1; have h2 := hg 2; have h3 := hg 3; have h4 := hg 4; have h5 := hg 5; have h6 := hg 6; have h7 := hg 7; have h8 := hg 8; have h9 := hg 9
  simp only [shB, Matrix.cons_val] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  unfold phi; exact bz_fin (by bnz) (by norm_num)

/-- **the fields of a column of controls**: field `s + 4 h + 12 k` -/
theorem ctl_eq {F c q l h l' h' l'' h'' : ℕ} {x y x' y' x'' y'' : ℤ} (hl : (l : ℤ) = x + 2 ^ 53) (hh : (h : ℤ) = y + 2 ^ 53) (hl' : (l' : ℤ) = x' + 2 ^ 53) (hh' : (h' : ℤ) = y' + 2 ^ 53)
    (hl'' : (l'' : ℤ) = x'' + 2 ^ 53) (hh'' : (h'' : ℤ) = y'' + 2 ^ 53) (bx : |x| ≤ 2 ^ 53) (by_ : |y| ≤ 2 ^ 53) (bx' : |x'| ≤ 2 ^ 53) (by' : |y'| ≤ 2 ^ 53)
    (bx'' : |x''| ≤ 2 ^ 53) (by'' : |y''| ≤ 2 ^ 53) (hg : ∀ m, |gc F c q m| ≤ 24 * shB m) :
    ctl F c q l h l' h' l'' h'' = P 256 36 fun i => ((2 ^ 255 + 2 ^ 225 + 2 ^ 175 : ℤ)
      + phi (gc F c q) (X1 x y (i % 4)) (X2 x y (i % 4)) (X3 x y (i % 4)) (Y1 x' y' (i / 4 % 3)) (Y2 x' y' (i / 4 % 3)) (Y1 x'' y'' (i / 12)) (Y2 x'' y'' (i / 12))).toNat := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 9216 := ⟨_, rfl⟩
  have B := fun s h k => abs_le.mp (phi_bd hg bx by_ bx' by' bx'' by'' s h k)
  have j : ctl F c q l h l' h' l'' h'' = Nat.land ((2 ^ 220 * M9 + rep 256 36 bi - tT F l h l' h' l'' h'')
    + (Nat.mul (fld 256 c q) (t0 F l h) + (Nat.mul (fld 256 c (3 + q)) (t1 F l h) + (Nat.mul (fld 256 c (6 + q)) (t2 F l h l' h')
    + (Nat.mul (fld 256 c (9 + q)) (t3 F l h l'' h'') + (Nat.mul (fld 256 c (12 + q)) (t4 F l h) + (Nat.mul (fld 256 c (15 + q)) (t5 F l h l' h')
    + (Nat.mul (fld 256 c (18 + q)) (t6 F l h l'' h'') + (Nat.mul (fld 256 c (21 + q)) (t7 F l h l' h') + (Nat.mul (fld 256 c (24 + q)) (t8 F l h l' h' l'' h'')
      + (Nat.mul (fld 256 c (27 + q)) (t9 F l h l'' h''))))))))))) ) (msk 9216) := rfl
  have tle : tT F l h l' h' l'' h'' ≤ 2 ^ 220 * M9 := by
    have mvl : ∀ x y, mv x y < M9 := fun x y => by unfold mv; rw [show m9 = msk 9216 from rfl, land_msk]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have tl : ∀ i x y, Nat.mul (fld 8 F i) (mv x y) ≤ 2 ^ 8 * M9 := fun i x y => Nat.mul_le_mul (by rw [fld_eq]; exact (dg_lt _ _ _).le) (mvl x y).le
    have e : tT F l h l' h' l'' h'' = (t0 F l h + (t1 F l h + (t2 F l h l' h' + (t3 F l h l'' h'' + (t4 F l h + (t5 F l h l' h' + (t6 F l h l'' h'' + (t7 F l h l' h' + (t8 F l h l' h' l'' h'' + t9 F l h l'' h'')))))))))
      * 2 ^ 200 := sl_eq _ _
    rw [e]
    have a0 : t0 F l h ≤ 2 ^ 8 * M9 := tl _ _ _
    have a1 : t1 F l h ≤ 2 ^ 8 * M9 := tl _ _ _
    have a2 : t2 F l h l' h' ≤ 2 ^ 8 * M9 := tl _ _ _
    have a3 : t3 F l h l'' h'' ≤ 2 ^ 8 * M9 := tl _ _ _
    have a4 : t4 F l h ≤ 2 ^ 8 * M9 := tl _ _ _
    have a5 : t5 F l h l' h' ≤ 2 ^ 8 * M9 := tl _ _ _
    have a6 : t6 F l h l'' h'' ≤ 2 ^ 8 * M9 := tl _ _ _
    have a7 : t7 F l h l' h' ≤ 2 ^ 8 * M9 := tl _ _ _
    have a8 : t8 F l h l' h' l'' h'' ≤ 2 ^ 8 * M9 := tl _ _ _
    have a9 : t9 F l h l'' h'' ≤ 2 ^ 8 * M9 := tl _ _ _
    generalize M9 = M at *
    calc _ ≤ (10 * (2 ^ 8 * M)) * 2 ^ 200 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2 ^ 220 * M := by rw [show 10 * (2 ^ 8 * M) * 2 ^ 200 = (10 * 2 ^ 8 * 2 ^ 200) * M by ring]; exact Nat.mul_le_mul_right _ (by norm_num)
  rw [j, land_msk, show 9216 = 256 * 36 from rfl]
  refine residue (N := N) (by rw [hN]) (fun i => (2 ^ 255 + 2 ^ 225 + 2 ^ 175 : ℤ)
      + phi (gc F c q) (X1 x y (i % 4)) (X2 x y (i % 4)) (X3 x y (i % 4)) (Y1 x' y' (i / 4 % 3)) (Y2 x' y' (i / 4 % 3)) (Y1 x'' y'' (i / 12)) (Y2 x'' y'' (i / 12)))
    (fun i _ => ?_) (fun i _ => ?_) ?_
  · have := (B (i % 4) (i / 4 % 3) (i / 12)).1
    have k : (2:ℤ) ^ 253 ≤ 2 ^ 255 + 2 ^ 225 + 2 ^ 175 := by norm_num
    linarith
  · have := (B (i % 4) (i / 4 % 3) (i / 12)).2
    have k : (2:ℤ) ^ 255 + 2 ^ 225 + 2 ^ 175 + 2 ^ 253 < 2 ^ 256 := by norm_num
    linarith
  · have x1' := x1_c hN hl hh; have x2' := x2_c hN hl hh; have x3' := x3_c hN hl hh
    have y1' := y1_c hN hl' hh' sB; have y2' := y2_c hN hl' hh' sB; have z1' := y1_c hN hl'' hh'' sC; have z2' := y2_c hN hl'' hh'' sC
    rw [sB_c] at y1' y2'; rw [sC_c] at z1' z2'
    have rb : ((rep 256 36 bi : ℕ) : ZMod N) = ∑ i ∈ Finset.range 36, (2 ^ 255 + 2 ^ 225 + 2 ^ 175) * (2 ^ 256) ^ i := by
      rw [rep_eq (by norm_num), show bi = 2 ^ 255 + 2 ^ 225 + 2 ^ 175 from rfl]; unfold P; rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, pow_mul]
    obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℕ → ℕ → ZMod N, Z = fun s h k => phi (fun m => ((gc F c q m : ℤ) : ZMod N)) (X1 (x : ZMod N) y s) (X2 (x : ZMod N) y s) (X3 (x : ZMod N) y s)
        (Y1 (x' : ZMod N) y' h) (Y2 (x' : ZMod N) y' h) (Y1 (x'' : ZMod N) y'' k) (Y2 (x'' : ZMod N) y'' k) := ⟨_, rfl⟩
    have rs : ((∑ i ∈ Finset.range 36, ((2 ^ 255 + 2 ^ 225 + 2 ^ 175 : ℤ)
      + phi (gc F c q) (X1 x y (i % 4)) (X2 x y (i % 4)) (X3 x y (i % 4)) (Y1 x' y' (i / 4 % 3)) (Y2 x' y' (i / 4 % 3)) (Y1 x'' y'' (i / 12)) (Y2 x'' y'' (i / 12))) * 2 ^ (256 * i) : ℤ) : ZMod N)
      = ∑ i ∈ Finset.range 36, (2 ^ 255 + 2 ^ 225 + 2 ^ 175) * (2 ^ 256) ^ i + ∑ i ∈ Finset.range 36, Z (i % 4) (i / 4 % 3) (i / 12) * (2 ^ 256) ^ i := by
      rw [← Finset.sum_add_distrib, Int.cast_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have X1c : ∀ (x y : ℤ) s, ((X1 x y s : ℤ) : ZMod N) = X1 (x : ZMod N) y s := fun x y s => by unfold X1; split <;> push_cast <;> rfl
      have X2c : ∀ (x y : ℤ) s, ((X2 x y s : ℤ) : ZMod N) = X2 (x : ZMod N) y s := fun x y s => by unfold X2; split <;> push_cast <;> rfl
      have X3c : ∀ (x y : ℤ) s, ((X3 x y s : ℤ) : ZMod N) = X3 (x : ZMod N) y s := fun x y s => by unfold X3; split <;> push_cast <;> rfl
      have Y1c : ∀ (x y : ℤ) s, ((Y1 x y s : ℤ) : ZMod N) = Y1 (x : ZMod N) y s := fun x y s => by unfold Y1; split <;> push_cast <;> rfl
      have Y2c : ∀ (x y : ℤ) s, ((Y2 x y s : ℤ) : ZMod N) = Y2 (x : ZMod N) y s := fun x y s => by unfold Y2; split <;> push_cast <;> rfl
      unfold phi; push_cast [X1c, X2c, X3c, Y1c, Y2c]; rw [pow_mul, hZ]; unfold phi; ring
    rw [rs, sum36 Z, hZ, phi_sum, ← rb, ← x1', ← x2', ← x3', ← y1', ← y2', ← z1', ← z2']
    have fe : ∀ m : Fin 10, fld 256 c (3 * (m : ℕ) + q) = dg 256 c (q + 3 * m) := fun m => by rw [fld_eq, add_comm]
    have f1 : fld 256 c (3 + q) = dg 256 c (q + 3 * ((1 : Fin 10) : ℕ)) := fe 1; have f2 : fld 256 c (6 + q) = dg 256 c (q + 3 * ((2 : Fin 10) : ℕ)) := fe 2; have f3 : fld 256 c (9 + q) = dg 256 c (q + 3 * ((3 : Fin 10) : ℕ)) := fe 3; have f4 : fld 256 c (12 + q) = dg 256 c (q + 3 * ((4 : Fin 10) : ℕ)) := fe 4; have f5 : fld 256 c (15 + q) = dg 256 c (q + 3 * ((5 : Fin 10) : ℕ)) := fe 5; have f6 : fld 256 c (18 + q) = dg 256 c (q + 3 * ((6 : Fin 10) : ℕ)) := fe 6; have f7 : fld 256 c (21 + q) = dg 256 c (q + 3 * ((7 : Fin 10) : ℕ)) := fe 7; have f8 : fld 256 c (24 + q) = dg 256 c (q + 3 * ((8 : Fin 10) : ℕ)) := fe 8; have f9 : fld 256 c (27 + q) = dg 256 c (q + 3 * ((9 : Fin 10) : ℕ)) := fe 9
    have f0 : fld 256 c q = dg 256 c (q + 3 * ((0 : Fin 10) : ℕ)) := fld_eq _ _ _
    have MN : ((M9 : ℕ) : ZMod N) = 0 := by rw [show M9 = N from hN.symm, ZMod.natCast_self]
    have tc : ((tT F l h l' h' l'' h'' : ℕ) : ZMod N) = ((t0 F l h : ℕ) + ((t1 F l h : ℕ) + ((t2 F l h l' h' : ℕ) + ((t3 F l h l'' h'' : ℕ) + ((t4 F l h : ℕ) + ((t5 F l h l' h' : ℕ) + ((t6 F l h l'' h'' : ℕ) + ((t7 F l h l' h' : ℕ)
      + ((t8 F l h l' h' l'' h'' : ℕ) + (t9 F l h l'' h'' : ℕ)))))))))) * 2 ^ 200 := by unfold tT; rw [sl_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; simp only [c_add]
    have g : ∀ m : Fin 10, ((gc F c q m : ℤ) : ZMod N) = (fld 8 F m : ℕ) * ((dg 256 c (q + 3 * m) : ℕ) - 2 ^ 200) := fun m => by unfold gc; simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
    have w : ∀ k : Fin 10, ((fld 8 F (k : ℕ) : ℕ) : ZMod N) = (fld 8 F k : ℕ) := fun _ => rfl
    rw [Nat.cast_add, Nat.cast_sub (tle.trans (Nat.le_add_right _ _)), Nat.cast_add, Nat.cast_mul, MN, tc]
    simp only [c_mul, c_add, Nat.cast_add, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, g]
    simp only [t0, t1, t2, t3, t4, t5, t6, t7, t8, t9, x1h, x2h, y1k, c_mul, mv_c hN, o1_c, o2_c]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 10) : ℕ) = 3 from rfl, show ((4 : Fin 10) : ℕ) = 4 from rfl, show ((5 : Fin 10) : ℕ) = 5 from rfl, show ((6 : Fin 10) : ℕ) = 6 from rfl,
      show ((7 : Fin 10) : ℕ) = 7 from rfl, show ((8 : Fin 10) : ℕ) = 8 from rfl, show ((9 : Fin 10) : ℕ) = 9 from rfl]
    generalize (1 + (2 ^ 256) ^ 4 + (2 ^ 256) ^ 8 : ZMod N) = O1; generalize (1 + (2 ^ 256) ^ 12 + (2 ^ 256) ^ 24 : ZMod N) = O2
    generalize (2 ^ 200 : ZMod N) = W
    ring

end Tammes.TayK
