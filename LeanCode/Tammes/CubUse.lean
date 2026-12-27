import Tammes.CubTab
import Mathlib.Tactic.FieldSimp

/-! # A row and the angles

`row_main`: if the weighted differences of the angles, written with Bernstein polynomials, have the sum 0, then the value of the row is at most the term of the target.
`trim`, `excl`: the two uses. -/
set_option linter.unusedSimpArgs false
namespace Tammes.Cub
open CertK.Row Finset

/-- Bernstein polynomials of degree 3 -/
noncomputable def be (s : ℕ) (x : ℝ) : ℝ := Nat.choose 3 s * x ^ s * (1 - x) ^ (3 - s)
theorem be_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (s : ℕ) : 0 ≤ be s x := by
  have : 0 ≤ 1 - x := by linarith
  unfold be; positivity
theorem be_sum (x : ℝ) : ∑ s ∈ range 4, be s x = 1 := by simp [Finset.sum_range_succ, be, Nat.choose]; ring
theorem be_lin (x : ℝ) : ∑ s ∈ range 4, be s x * s = 3 * x := by simp [Finset.sum_range_succ, be, Nat.choose]; ring

/-- the value of a chunk in the field `j` of its columns: `Σ W T` -/
def vl (l0 l1 l2 : List ℕ) (a0 a1 a2 : ℕ → ℕ → ℕ) (W c j : ℕ) : ℤ :=
  ((wt W (l0.getD c 0) : ℤ) - 2 ^ 30) * ((a0 c j : ℤ) - 2 ^ 49) + ((wt W (l1.getD c 0) : ℤ) - 2 ^ 30) * ((a1 c j : ℤ) - 2 ^ 49) + ((wt W (l2.getD c 0) : ℤ) - 2 ^ 30) * ((a2 c j : ℤ) - 2 ^ 49)
theorem wt_lt (W a : ℕ) : wt W a < 2 ^ 31 := Nat.mod_lt _ (by norm_num)

/-- what is needed of the static data: lists of the corners (vertex + 1, 0: no chunk) -/
structure Chunks (h T nv : ℕ) (l0 l1 l2 : List ℕ) : Prop where
  two : 2 * h = 16 * T
  pos : 0 < h
  le : h ≤ 96
  n0 : l0.length = 2 * h
  n1 : l1.length = 2 * h
  n2 : l2.length = 2 * h
  re : ∀ c < 2 * h, (l0.getD c 0 = 0 ∧ l1.getD c 0 = 0 ∧ l2.getD c 0 = 0) ∨ ((1 ≤ l0.getD c 0 ∧ l0.getD c 0 ≤ nv) ∧ (1 ≤ l1.getD c 0 ∧ l1.getD c 0 ≤ nv) ∧ (1 ≤ l2.getD c 0 ∧ l2.getD c 0 ≤ nv))

/-- the places with a chunk -/
def real (h : ℕ) (l0 : List ℕ) : Finset ℕ := (range (2 * h)).filter fun c => 1 ≤ l0.getD c 0

/-- the weighted tables of a pass -/
noncomputable def Uw (h T nv : ℕ) (l0 l1 l2 : List ℕ) (z0 z1 z2 W : ℕ) : ℕ := dot (k0 (kst (4 * (2 * h)) l0) z0 z1 z2) (tbs z0 z1 z2 ((List.range nv).map fun v => mk4 (4 * (2 * h)) l0 l1 l2 (v + 1))) W

/-- the numbers `z` come from columns with fields below `2^50` (0 at a place without a chunk) -/
structure Cols (h T : ℕ) (l0 : List ℕ) (z : ℕ) (a : ℕ → ℕ → ℕ) : Prop where
  eq : z = L (16 * (T * 64)) fun k => a (k % (T * 64) / 4) (4 * (k / (T * 64)) + k % (T * 64) % 4)
  lt : ∀ c < 2 * h, ∀ j < 64, a c j < 2 ^ 50
  pad : ∀ c < 2 * h, l0.getD c 0 = 0 → ∀ j < 64, a c j = 0

theorem abs_vl {l0 l1 l2 : List ℕ} {a0 a1 a2 : ℕ → ℕ → ℕ} {W c j : ℕ} (b0 : a0 c j < 2 ^ 50) (b1 : a1 c j < 2 ^ 50) (b2 : a2 c j < 2 ^ 50) : |vl l0 l1 l2 a0 a1 a2 W c j| ≤ cc W (l0.getD c 0) (l1.getD c 0) (l2.getD c 0) := by
  have one : ∀ x y : ℕ, x < 2 ^ 31 → y < 2 ^ 50 → |((x : ℤ) - 2 ^ 30) * ((y : ℤ) - 2 ^ 49)| ≤ (2 ^ 49 : ℤ) * ((x : ℤ) + 2 ^ 30) := fun x y hx hy => by
    rw [abs_mul, mul_comm]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
  unfold vl
  refine (abs_add_three _ _ _).trans ?_
  have := one _ _ (wt_lt W (l0.getD c 0)) b0
  have := one _ _ (wt_lt W (l1.getD c 0)) b1
  have := one _ _ (wt_lt W (l2.getD c 0)) b2
  have e : ((cc W (l0.getD c 0) (l1.getD c 0) (l2.getD c 0) : ℕ) : ℤ) = 2 ^ 49 * ((wt W (l0.getD c 0) : ℤ) + 2 ^ 30) + 2 ^ 49 * ((wt W (l1.getD c 0) : ℤ) + 2 ^ 30) + 2 ^ 49 * ((wt W (l2.getD c 0) : ℤ) + 2 ^ 30) := by
    unfold cc; push_cast; ring
  rw [e]; linarith

section main
variable {h T nv : ℕ} {l0 l1 l2 : List ℕ} (K : Chunks h T nv l0 l1 l2) {z0 z1 z2 : ℕ} {a0 a1 a2 : ℕ → ℕ → ℕ} (A0 : Cols h T l0 z0 a0) (A1 : Cols h T l0 z1 a1) (A2 : Cols h T l0 z2 a2) (W : ℕ)
include K A0 A1 A2

/-- **The value of a row.** `lam e`: the place in the interval of the edge `e`. `rel`: the relation of the angles for the weights `W`. -/
theorem row_main {lam : ℕ → ℝ} (l01 : ∀ e < h, 0 ≤ lam e ∧ lam e ≤ 1)
    (rel : ∀ m : ℕ → ℕ → ℤ, (∀ c ∈ real h l0, ∀ s < 4, ∀ g < 9, m c s ≤ vl l0 l1 l2 a0 a1 a2 W c (4 * g + s)) →
      ∑ c ∈ real h l0, ∑ s ∈ range 4, be s (lam (c % h)) * ((m c s - ∑ r ∈ range 7, |vl l0 l1 l2 a0 a1 a2 W c (4 * (9 + r) + s)| : ℤ) - 24 * 2 ^ 30) ≤ 0)
    {o : ℕ → ℕ} (ho : ∀ i < 4 * h, o i ≤ 2 ^ 93) (os : ∑ e ∈ range h, o (4 * e) ≤ 2 ^ 93) :
    (rowS (2 * h) h (L (4 * h) o) (Uw h T nv l0 l1 l2 z0 z1 z2 W) : ℝ) ≤ 24 * (rowB (2 * h) (Uw h T nv l0 l1 l2 z0 z1 z2 W) : ℝ) + 72 * 2 ^ 30 * (real h l0).card
      + ∑ e ∈ range h, ∑ s ∈ range 4, be s (lam e) * o (4 * e + s) := by
  have hS : 0 < 2 * h := by have := K.pos; omega
  have n4 : T * 64 = 4 * (2 * h) := by have := K.two; omega
  have n8 : 4 * (2 * h) = 8 * h := by ring
  -- the fields
  set ζ := fun (a : ℕ → ℕ → ℕ) (k : ℕ) => a (k % (T * 64) / 4) (4 * (k / (T * 64)) + k % (T * 64) % 4) with hζ
  have ζa : ∀ (a : ℕ → ℕ → ℕ) {c s g : ℕ}, c < 2 * h → s < 4 → ζ a (g * (4 * (2 * h)) + (4 * c + s)) = a c (4 * g + s) := fun a c s g hc hs => by
    have p : 0 < 4 * (2 * h) := by omega
    rw [hζ]; dsimp only
    have d : (4 * c + s) / (4 * (2 * h)) = 0 := Nat.div_eq_of_lt (by omega)
    have m : (4 * c + s) % (4 * (2 * h)) = 4 * c + s := Nat.mod_eq_of_lt (by omega)
    rw [n4, add_comm (g * _), Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ p, d, m, zero_add, show (4 * c + s) / 4 = c by omega, show (4 * c + s) % 4 = s by omega]
  have ζb : ∀ {z : ℕ} {a : ℕ → ℕ → ℕ}, Cols h T l0 z a → ∀ k < 16 * (4 * (2 * h)), ζ a k < 2 ^ 50 := fun A k hk => by
    have p : 0 < 4 * (2 * h) := by omega
    have q : k / (4 * (2 * h)) < 16 := by rw [Nat.div_lt_iff_lt_mul p]; exact hk
    have r := Nat.mod_lt k p
    rw [hζ]; dsimp only; rw [n4]
    exact A.lt _ (by omega) _ (by omega)
  have ζp : ∀ {z : ℕ} {a : ℕ → ℕ → ℕ}, Cols h T l0 z a → ∀ k < 16 * (4 * (2 * h)), l0.getD (k % (4 * (2 * h)) / 4) 0 = 0 → ζ a k = 0 := fun A k hk h0 => by
    have p : 0 < 4 * (2 * h) := by omega
    have q : k / (4 * (2 * h)) < 16 := by rw [Nat.div_lt_iff_lt_mul p]; exact hk
    have r := Nat.mod_lt k p
    rw [hζ]; dsimp only; rw [n4]
    exact A.pad _ (by omega) h0 _ (by omega)
  have eU : Uw h T nv l0 l1 l2 z0 z1 z2 W = L (17 * (4 * (2 * h))) (uf (2 * h) nv l0 l1 l2 (ζ a0) (ζ a1) (ζ a2) W) := by
    have e0 : z0 = L (16 * (4 * (2 * h))) (ζ a0) := by rw [← n4]; exact A0.eq
    have e1 : z1 = L (16 * (4 * (2 * h))) (ζ a1) := by rw [← n4]; exact A1.eq
    have e2 : z2 = L (16 * (4 * (2 * h))) (ζ a2) := by rw [← n4]; exact A2.eq
    unfold Uw
    rw [e0, e1, e2]
    exact sum_eq hS K.n0 K.n1 K.n2 (ζb A0) (ζb A1) (ζb A2) (fun k hk h0 => ⟨ζp A0 k hk h0, ζp A1 k hk h0, ζp A2 k hk h0⟩) W
  rw [eU]
  set u := uf (2 * h) nv l0 l1 l2 (ζ a0) (ζ a1) (ζ a2) W with hu
  set C : ℕ → ℕ := fun i => if l0.getD (i / 4) 0 = 0 then 0 else cc W (l0.getD (i / 4) 0) (l1.getD (i / 4) 0) (l2.getD (i / 4) 0) with hC
  have Ca : ∀ {c s : ℕ}, s < 4 → C (4 * c + s) = if l0.getD c 0 = 0 then 0 else cc W (l0.getD c 0) (l1.getD c 0) (l2.getD c 0) := fun {c s} hs => by rw [hC]; dsimp only; rw [show (4 * c + s) / 4 = c by omega]
  have split : ∀ i < 8 * h, ∃ c s, i = 4 * c + s ∧ c < 2 * h ∧ s < 4 := fun i hi => ⟨i / 4, i % 4, by omega, by omega, by omega⟩
  -- a place with a chunk
  have u1 : ∀ c < 2 * h, ∀ s < 4, 1 ≤ l0.getD c 0 → ∀ g < 16, (u (4 * c + s + g * (8 * h)) : ℤ) = C (4 * c + s) + vl l0 l1 l2 a0 a1 a2 W c (4 * g + s) := fun c hc s hs r g hg => by
    obtain ⟨x0, x1, x2⟩ := (K.re c hc).resolve_left fun h' => by omega
    rw [Ca hs, if_neg (by omega), hu, add_comm _ (g * (8 * h)), ← n8, uf_lo hc hs W x0 x1 x2 hg (by rw [ζa _ hc hs]; exact A0.lt c hc _ (by omega)) (by rw [ζa _ hc hs]; exact A1.lt c hc _ (by omega)) (by rw [ζa _ hc hs]; exact A2.lt c hc _ (by omega)),
      ζa _ hc hs, ζa _ hc hs, ζa _ hc hs]
    rfl
  have u0 : ∀ c < 2 * h, ∀ s < 4, l0.getD c 0 = 0 → ∀ g < 17, u (4 * c + s + g * (8 * h)) = 0 := fun c hc s hs r g hg => by
    obtain ⟨-, x1, x2⟩ : l0.getD c 0 = 0 ∧ l1.getD c 0 = 0 ∧ l2.getD c 0 = 0 := by rcases K.re c hc with h' | h'; exacts [h', absurd h'.1.1 (by omega)]
    rw [hu, add_comm _ (g * (8 * h)), ← n8]; exact uf_pad hc hs W r x1 x2 g hg
  have ub : ∀ c < 2 * h, ∀ j < 64, |vl l0 l1 l2 a0 a1 a2 W c j| ≤ cc W (l0.getD c 0) (l1.getD c 0) (l2.getD c 0) := fun c hc j hj => abs_vl (A0.lt c hc j hj) (A1.lt c hc j hj) (A2.lt c hc j hj)
  have cb : ∀ a b c, cc W a b c ≤ 9 * 2 ^ 79 := fun a b c => by have := wt_lt W a; have := wt_lt W b; have := wt_lt W c; unfold cc; omega
  obtain ⟨μ, hμ, hw⟩ := row_le (h := h) (Q := 9 * 2 ^ 79) (O := 2 ^ 93) (u := u) (C := C) (o := o) K.pos (by norm_num) (by norm_num) (fun i _ => by rw [hC]; dsimp only; split; exacts [Nat.zero_le _, cb _ _ _])
    (fun c _ s hs => by rw [Ca hs, ← Nat.add_zero (4 * c), Ca (by norm_num : 0 < 4)])
    (fun i hi => by
      obtain ⟨c, s, rfl, hc, hs⟩ := split i hi
      by_cases r : l0.getD c 0 = 0
      · rw [u0 c hc s hs r 16 (by norm_num), Ca hs, if_pos r]
      · obtain ⟨x0, x1, x2⟩ := (K.re c hc).resolve_left fun h' => r h'.1
        rw [Ca hs, if_neg r, hu, add_comm, ← n8]; exact uf_hi hc hs W x0 x1 x2)
    (fun g hg i hi => by
      obtain ⟨c, s, rfl, hc, hs⟩ := split i hi
      by_cases r : l0.getD c 0 = 0
      · rw [u0 c hc s hs r g (by omega)]; exact Nat.zero_le _
      · have e := u1 c hc s hs (by omega) g hg
        have b := abs_le.mp (ub c hc (4 * g + s) (by omega))
        rw [Ca hs, if_neg r] at e ⊢
        omega)
    ho (by have := K.le; have : h * (96 * (9 * 2 ^ 79)) ≤ 96 * (96 * (9 * 2 ^ 79)) := Nat.mul_le_mul_right _ this; omega)
  have t := hw (fun i => be (i % 4) (lam (i / 4))) (fun i hi => be_nonneg (l01 _ (by omega)).1 (l01 _ (by omega)).2 _) fun e _ => by
    rw [Finset.sum_congr rfl fun s hs => by rw [show (4 * e + s) % 4 = s by have := mem_range.mp hs; omega, show (4 * e + s) / 4 = e by have := mem_range.mp hs; omega]]; exact be_sum _
  rw [← n8] at t
  refine t.trans ?_
  rw [add_assoc]; refine add_le_add_right ?_ _
  -- the sum over the chunks
  set lm : ℕ → ℤ := fun i => μ i - ∑ r ∈ range 7, |(u (i + (9 + r) * (4 * (2 * h))) : ℤ) - C i| with hlm
  have s1 : ∑ i ∈ range (4 * h), be (i % 4) (lam (i / 4)) * (3 * ((lm i : ℝ) + lm (i + 4 * h)) + o i) =
      3 * ∑ c ∈ range (2 * h), ∑ s ∈ range 4, be s (lam (c % h)) * lm (4 * c + s) + ∑ e ∈ range h, ∑ s ∈ range 4, be s (lam e) * o (4 * e + s) := by
    rw [sum_four, two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have he := mem_range.mp he
    rw [Nat.mod_eq_of_lt he, Nat.add_mod_left, Nat.mod_eq_of_lt he, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs := mem_range.mp hs
    rw [show (4 * e + s) % 4 = s by omega, show (4 * e + s) / 4 = e by omega, show 4 * (h + e) + s = 4 * e + s + 4 * h by ring]
    ring
  have s2 : ∑ c ∈ range (2 * h), ∑ s ∈ range 4, be s (lam (c % h)) * (lm (4 * c + s) : ℝ) ≤ ∑ c ∈ real h l0, ∑ s ∈ range 4, be s (lam (c % h)) * (lm (4 * c + s) : ℝ) := by
    unfold real
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun c hc => ?_
    have hc := mem_range.mp hc
    split
    · exact le_rfl
    · next r =>
      have r : l0.getD c 0 = 0 := by omega
      refine Finset.sum_nonpos fun s hs => ?_
      have hs := mem_range.mp hs
      have l := l01 (c % h) (Nat.mod_lt _ K.pos)
      refine mul_nonpos_of_nonneg_of_nonpos (be_nonneg l.1 l.2 s) ?_
      have a := hμ (4 * c + s) (by omega) 0 (by norm_num)
      rw [u0 c hc s hs r 0 (by norm_num), Ca hs, if_pos r] at a
      have b : 0 ≤ ∑ r ∈ range 7, |(u (4 * c + s + (9 + r) * (4 * (2 * h))) : ℤ) - C (4 * c + s)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have : lm (4 * c + s) ≤ 0 := by rw [hlm]; dsimp only; simp at a; linarith
      exact_mod_cast this
  have s3 := rel (fun c s => μ (4 * c + s)) fun c hc s hs g hg => by
    obtain ⟨c1, c2⟩ := mem_filter.mp hc
    have c1 := mem_range.mp c1
    have a := hμ (4 * c + s) (by omega) g hg
    rw [u1 c c1 s hs c2 g (by omega)] at a; linarith
  have s4 : ∑ c ∈ real h l0, ∑ s ∈ range 4, be s (lam (c % h)) * (lm (4 * c + s) : ℝ) ≤ 24 * 2 ^ 30 * (real h l0).card := by
    have e : ∑ c ∈ real h l0, ∑ s ∈ range 4, be s (lam (c % h)) * (((μ (4 * c + s) - ∑ r ∈ range 7, |vl l0 l1 l2 a0 a1 a2 W c (4 * (9 + r) + s)| : ℤ) : ℝ) - 24 * 2 ^ 30)
        = ∑ c ∈ real h l0, ∑ s ∈ range 4, be s (lam (c % h)) * (lm (4 * c + s) : ℝ) - 24 * 2 ^ 30 * (real h l0).card := by
      rw [mul_comm (24 * 2 ^ 30 : ℝ), ← nsmul_eq_mul, ← Finset.sum_const, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c hc => ?_
      obtain ⟨c1, c2⟩ := mem_filter.mp hc
      have c1 := mem_range.mp c1
      have o1 := be_sum (lam (c % h))
      have : ∀ s ∈ range 4, be s (lam (c % h)) * (((μ (4 * c + s) - ∑ r ∈ range 7, |vl l0 l1 l2 a0 a1 a2 W c (4 * (9 + r) + s)| : ℤ) : ℝ) - 24 * 2 ^ 30)
          = be s (lam (c % h)) * (lm (4 * c + s) : ℝ) - be s (lam (c % h)) * (24 * 2 ^ 30) := fun s hs => by
        have hs := mem_range.mp hs
        have q : lm (4 * c + s) = μ (4 * c + s) - ∑ r ∈ range 7, |vl l0 l1 l2 a0 a1 a2 W c (4 * (9 + r) + s)| := by
          rw [hlm]; dsimp only
          congr 1
          refine Finset.sum_congr rfl fun r hr => ?_
          have hr := mem_range.mp hr
          rw [n8, u1 c c1 s hs c2 (9 + r) (by omega), add_sub_cancel_left]
        rw [← q]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, ← Finset.sum_mul, o1, one_mul]
    rw [e] at s3; linarith
  have s5 : ∑ i ∈ range (4 * h), be (i % 4) (lam (i / 4)) * (3 * ((lm i : ℝ) + lm (i + 4 * h)) + o i) ≤ 72 * 2 ^ 30 * (real h l0).card + ∑ e ∈ range h, ∑ s ∈ range 4, be s (lam e) * o (4 * e + s) := by
    rw [s1]; linarith
  exact s5
end main
end Tammes.Cub
