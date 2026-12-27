import Tammes.TayCol

/-! # The controls of a column are the controls of the Taylor polynomial (worker B)
`ctl_near`: error at most `1/8` unit from the rounded coefficients of the centre. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.TayK
open Tammes.Tay

/-- shares of the ten monomials for the own edge, and the factors of the table -/
def FR (p q r : Bool) : Fin 10 → ℝ := ![fr p q r 1 0 0, fr p q r 2 0 0, fr p q r 1 1 0, fr p q r 1 0 1, fr p q r 3 0 0, fr p q r 2 1 0, fr p q r 2 0 1, fr p q r 1 2 0, fr p q r 1 1 1, fr p q r 1 0 2]
def ka : Fin 10 → ℝ := ![24, 12, 12, 12, 24, 6, 6, 24, 6, 24]

theorem X1_real (x y : ℝ) (s : Fin 4) : X1 x y s = 3 * 2 ^ 56 * B31 (x / 2 ^ 56) (y / 2 ^ 56) s := by
  fin_cases s <;> simp only [X1, B31, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
theorem X2_real (x y : ℝ) (s : Fin 4) : X2 x y s = 3 * 2 ^ 112 * B32 (x / 2 ^ 56) (y / 2 ^ 56) s := by
  fin_cases s <;> simp only [X2, B32, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
theorem X3_real (x y : ℝ) (s : Fin 4) : X3 x y s = 2 ^ 168 * B33 (x / 2 ^ 56) (y / 2 ^ 56) s := by
  fin_cases s <;> simp only [X3, B33, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
theorem Y1_real (x y : ℝ) (s : Fin 3) : Y1 x y s = 2 * 2 ^ 56 * B21 (x / 2 ^ 56) (y / 2 ^ 56) s := by
  fin_cases s <;> simp only [Y1, B21, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring
theorem Y2_real (x y : ℝ) (s : Fin 3) : Y2 x y s = 2 ^ 112 * B22 (x / 2 ^ 56) (y / 2 ^ 56) s := by
  fin_cases s <;> simp only [Y2, B22, Matrix.cons_val, Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> ring

theorem X_cast (x y : ℤ) (s : ℕ) : ((X1 x y s : ℤ) : ℝ) = X1 (x : ℝ) y s ∧ ((X2 x y s : ℤ) : ℝ) = X2 (x : ℝ) y s ∧ ((X3 x y s : ℤ) : ℝ) = X3 (x : ℝ) y s ∧ ((Y1 x y s : ℤ) : ℝ) = Y1 (x : ℝ) y s ∧ ((Y2 x y s : ℤ) : ℝ) = Y2 (x : ℝ) y s := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold X1; split <;> push_cast <;> rfl
  · unfold X2; split <;> push_cast <;> rfl
  · unfold X3; split <;> push_cast <;> rfl
  · unfold Y1; split <;> push_cast <;> rfl
  · unfold Y2; split <;> push_cast <;> rfl

theorem X_bd {x y : ℝ} (hx : |x| ≤ 2 ^ 53) (hy : |y| ≤ 2 ^ 53) (s : ℕ) : |X1 x y s| ≤ 3 * 2 ^ 53 ∧ |X2 x y s| ≤ 3 * 2 ^ 106 ∧ |X3 x y s| ≤ 2 ^ 159 ∧ |Y1 x y s| ≤ 2 * 2 ^ 53 ∧ |Y2 x y s| ≤ 2 ^ 106 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold X1; split <;> exact bd_fin (by bnd) (by norm_num)
  · unfold X2; split <;> exact bd_fin (by bnd) (by norm_num)
  · unfold X3; split <;> exact bd_fin (by bnd) (by norm_num)
  · unfold Y1; split <;> exact bd_fin (by bnd) (by norm_num)
  · unfold Y2; split <;> exact bd_fin (by bnd) (by norm_num)

/-- a control as a linear function of the ten coefficients of the centre -/
def Ph (F : ℕ) (d e f : ℝ) (c : Fin 10 → ℝ) (x1 x2 x3 y1 y2 z1 z2 : ℝ) : ℝ := phi (fun m => (fld 8 F m : ℝ) * sh (2 ^ 56) d e f c m) x1 x2 x3 y1 y2 z1 z2

theorem Ph_sub (F : ℕ) (d e f : ℝ) (c c' : Fin 10 → ℝ) (x1 x2 x3 y1 y2 z1 z2 : ℝ) :
    Ph F d e f c x1 x2 x3 y1 y2 z1 z2 - Ph F d e f c' x1 x2 x3 y1 y2 z1 z2 = Ph F d e f (fun m => c m - c' m) x1 x2 x3 y1 y2 z1 z2 := by
  unfold Ph phi; simp only [sh, Matrix.cons_val]; ring

theorem Ph_bd {F : ℕ} (hF : ∀ m : Fin 10, fld 8 F m ≤ 24) {d e f : ℝ} (hd : |d| ≤ 2 ^ 53) (he : |e| ≤ 2 ^ 53) (hf : |f| ≤ 2 ^ 53) {c : Fin 10 → ℝ} (hc : ∀ m, |c m| ≤ 1 / 2 + 1 / 2 ^ 20)
    {x1 x2 x3 y1 y2 z1 z2 : ℝ} (h1 : |x1| ≤ 3 * 2 ^ 53) (h2 : |x2| ≤ 3 * 2 ^ 106) (h3 : |x3| ≤ 2 ^ 159) (h4 : |y1| ≤ 2 * 2 ^ 53) (h5 : |y2| ≤ 2 ^ 106) (h6 : |z1| ≤ 2 * 2 ^ 53) (h7 : |z2| ≤ 2 ^ 106) :
    |Ph F d e f c x1 x2 x3 y1 y2 z1 z2| ≤ 2 ^ 173 := by
  have g : ∀ m : Fin 10, |(fld 8 F m : ℝ)| ≤ 24 := fun m => by rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hF m
  have f0 := g 0; have f1 := g 1; have f2 := g 2; have f3 := g 3; have f4 := g 4; have f5 := g 5; have f6 := g 6; have f7 := g 7; have f8 := g 8; have f9 := g 9
  have c0 := hc 0; have c1 := hc 1; have c2 := hc 2; have c3 := hc 3; have c4 := hc 4; have c5 := hc 5; have c6 := hc 6; have c7 := hc 7; have c8 := hc 8; have c9 := hc 9
  unfold Ph phi; simp only [sh, Matrix.cons_val]
  exact bd_fin (by bnd) (by norm_num)

/-- the exact coefficients give the controls of the polynomial -/
theorem Ph_J {F : ℕ} {p q r : Bool} (hF : ∀ m : Fin 10, (fld 8 F m : ℝ) = ka m * FR p q r m) (wa wb wc a b c d e f l u l' u' l'' u'' : ℝ) (s : Fin 4) (h k : Fin 3) :
    Ph F d e f (fun m => 2 ^ 58 * (J wa wb wc a b c m / 72)) (X1 l u s) (X2 l u s) (X3 l u s) (Y1 l' u' h) (Y2 l' u' h) (Y1 l'' u'' k) (Y2 l'' u'' k)
      = 2 ^ 176 * (2 ^ 50 * Vc p q r wa wb wc a b c (d / 2 ^ 56) (e / 2 ^ 56) (f / 2 ^ 56) (l / 2 ^ 56) (u / 2 ^ 56) (l' / 2 ^ 56) (u' / 2 ^ 56) (l'' / 2 ^ 56) (u'' / 2 ^ 56) s h k) := by
  rw [X1_real, X2_real, X3_real, Y1_real, Y2_real, Y1_real, Y2_real]
  unfold Ph phi Vc e100 e200 e110 e101 jq
  simp only [hF, sh, J, ka, FR, Matrix.cons_val]
  ring

theorem ctl_near {C : ℕ} {a b c : ℝ} (hC : C < 2 ^ (256 * 30)) (n : ∀ (m : Fin 10) {i : ℕ}, i < 3 →
      |(dg 256 C (i + 3 * m) : ℝ) - 2 ^ 79 - 2 ^ 58 * (J (un i 0) (un i 1) (un i 2) a b c m / 72)| ≤ 1 / 2 + 1 / 2 ^ 20 ∧ |(dg 256 C (i + 3 * m) : ℝ) - 2 ^ 79| ≤ 2 ^ 79) {d e f : ℕ} {de ee fe : ℤ}
    (hd : ∀ N : ℕ, N = 2 ^ 768 → ((d : ℕ) : ZMod N) = de) (he : ∀ N : ℕ, N = 2 ^ 768 → ((e : ℕ) : ZMod N) = ee) (hf : ∀ N : ℕ, N = 2 ^ 768 → ((f : ℕ) : ZMod N) = fe)
    (bd : |de| ≤ 2 ^ 53) (be : |ee| ≤ 2 ^ 53) (bf : |fe| ≤ 2 ^ 53) {F : ℕ} {p q r : Bool} (hF : ∀ m : Fin 10, (fld 8 F m : ℝ) = ka m * FR p q r m) (hF' : ∀ m : Fin 10, fld 8 F m ≤ 24) {i : ℕ} (hi : i < 3) :
    (∀ m, |gc F (shf C d e f) i m| ≤ 24 * shB m) ∧
    ∀ {x y x' y' x'' y'' : ℤ}, |x| ≤ 2 ^ 53 → |y| ≤ 2 ^ 53 → |x'| ≤ 2 ^ 53 → |y'| ≤ 2 ^ 53 → |x''| ≤ 2 ^ 53 → |y''| ≤ 2 ^ 53 → ∀ (s' : Fin 4) (h k : Fin 3),
      |2 ^ 50 * Vc p q r (un i 0) (un i 1) (un i 2) a b c (de / 2 ^ 56) (ee / 2 ^ 56) (fe / 2 ^ 56) (x / 2 ^ 56) (y / 2 ^ 56) (x' / 2 ^ 56) (y' / 2 ^ 56) (x'' / 2 ^ 56) (y'' / 2 ^ 56) s' h k
        - ((phi (gc F (shf C d e f) i) (X1 x y s') (X2 x y s') (X3 x y s') (Y1 x' y' h) (Y2 x' y' h) (Y1 x'' y'' k) (Y2 x'' y'' k) : ℤ) : ℝ) / 2 ^ 176| ≤ 1 / 8 := by
  have cec : ∀ (i : ℕ) (m : Fin 10), (dg 256 C (i + 3 * m) : ℝ) - 2 ^ 79 = ((ce C i m : ℤ) : ℝ) := fun i m => by unfold ce; rw [Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have ceb : ∀ i < 3, ∀ m, |ce C i m| ≤ 2 ^ 79 := fun i hi m => by
    have := (n m hi).2; rw [cec] at this; exact_mod_cast this
  have g : ∀ m, gc F (shf C d e f) i m = (fld 8 F m : ℤ) * sh (2 ^ 56) de ee fe (ce C i) m := fun m => by
    unfold gc; rw [shf_dg (hC) hd he hf bd be bf ceb hi m, add_sub_cancel_right]
  constructor
  · intro m
    rw [g, abs_mul]
    refine mul_le_mul ?_ (sh_bd' (by norm_num) bd be bf (ceb i hi) m) (abs_nonneg _) (by norm_num)
    rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hF' m
  · intro x y x' y' x'' y'' b1 b2 b3 b4 b5 b6 s' h k
    have cs : ∀ {z : ℤ}, |z| ≤ 2 ^ 53 → |(z : ℝ)| ≤ 2 ^ 53 := fun h => by exact_mod_cast h
    have v : ((phi (gc F (shf C d e f) i) (X1 x y s') (X2 x y s') (X3 x y s') (Y1 x' y' h) (Y2 x' y' h) (Y1 x'' y'' k) (Y2 x'' y'' k) : ℤ) : ℝ)
        = Ph F de ee fe (fun m => (ce C i m : ℝ)) (X1 (x : ℝ) y s') (X2 (x : ℝ) y s') (X3 (x : ℝ) y s') (Y1 (x' : ℝ) y' h) (Y2 (x' : ℝ) y' h) (Y1 (x'' : ℝ) y'' k) (Y2 (x'' : ℝ) y'' k) := by
      obtain ⟨e1, e2, e3, -, -⟩ := X_cast x y s'; obtain ⟨-, -, -, e4, e5⟩ := X_cast x' y' h; obtain ⟨-, -, -, e6, e7⟩ := X_cast x'' y'' k
      rw [← e1, ← e2, ← e3, ← e4, ← e5, ← e6, ← e7]
      unfold Ph phi
      simp only [g, sh, Matrix.cons_val]
      push_cast; ring
    have B1 := X_bd (cs b1) (cs b2) s'; have B2 := X_bd (cs b3) (cs b4) h; have B3 := X_bd (cs b5) (cs b6) k
    have dl : ∀ m, |(ce C i m : ℝ) - 2 ^ 58 * (J (un i 0) (un i 1) (un i 2) a b c m / 72)| ≤ 1 / 2 + 1 / 2 ^ 20 := fun m => by
      have := (n m hi).1; rwa [cec] at this
    have k2 := Ph_bd hF' (cs bd) (cs be) (cs bf) dl B1.1 B1.2.1 B1.2.2.1 B2.2.2.2.1 B2.2.2.2.2 B3.2.2.2.1 B3.2.2.2.2
    rw [← Ph_sub, Ph_J hF, ← v] at k2
    have e : ∀ V w : ℝ, V - w / 2 ^ 176 = -(w - 2 ^ 176 * V) / 2 ^ 176 := fun V w => by field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 2 ^ 176), div_le_iff₀ (by positivity)]
    exact k2.trans (by norm_num)

end Tammes.TayK
