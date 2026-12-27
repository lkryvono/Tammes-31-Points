import Tammes.CubUse
import Tammes.CubStepK

/-! # All rows of a pass: the new box -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Tammes.Cub
open CertK.Row Finset

/-- the target term of a row that changes an end of the edge `e` -/
theorem single_eq {h e : ℕ} (he : e < h) (f : ℕ → ℕ) : 2 ^ (384 * e) * L 4 f = L (4 * h) fun i => if i / 4 = e then f (i % 4) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, h = e + (1 + k) := ⟨h - e - 1, by omega⟩
  rw [L, L, show 4 * (e + (1 + k)) = 4 * e + (4 + 4 * k) by ring, lan_split (4 * e), lan_split 4, lan_congr (n := 4 * e) (g := fun _ => 0) (fun i hi => by rw [if_neg (by omega)]),
    lan_congr (n := 4 * k) (g := fun _ => 0) (fun i hi => by rw [if_neg (by omega)]), lan_zero, lan_zero, mul_zero, add_zero, zero_add, show 96 * (4 * e) = 384 * e by ring]
  congr 1
  exact lan_congr fun i hi => by rw [if_pos (by omega), show (i + 4 * e) % 4 = i by omega]
theorem og_eq {h e : ℕ} (he : e < h) (t w : ℕ) : og t w e = L (4 * h) fun i => if i / 4 = e then w * 2 ^ t * (i % 4) else 0 := by
  rw [← single_eq he fun i => w * 2 ^ t * i]
  unfold og
  rw [nshl, nmul, nadd, nmul, Nat.shiftLeft_eq, pow_add]
  simp only [L, lan]; ring
theorem oh_eq {h e : ℕ} (he : e < h) (t w : ℕ) : oh t w e = L (4 * h) fun i => if i / 4 = e then w * 2 ^ t * (3 - i % 4) else 0 := by
  rw [← single_eq he fun i => w * 2 ^ t * (3 - i)]
  unfold oh
  rw [nshl, nmul, nadd, nmul, Nat.shiftLeft_eq, pow_add]
  simp only [L, lan]; ring

theorem cdiv (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / b := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]; exact_mod_cast Nat.div_mul_le_self a b

section step
variable {h T nv : ℕ} {l0 l1 l2 : List ℕ} (K : Chunks h T nv l0 l1 l2) {z0 z1 z2 : ℕ} {a0 a1 a2 : ℕ → ℕ → ℕ} (A0 : Cols h T l0 z0 a0) (A1 : Cols h T l0 z1 a1) (A2 : Cols h T l0 z2 a2)
  {ch : ℕ} (hch : 72 * 2 ^ 30 * (real h l0).card ≤ ch) {lam : ℕ → ℝ} (l01 : ∀ e < h, 0 ≤ lam e ∧ lam e ≤ 1)

/-- the relation of the angles for the weights `W` -/
def Rel (h : ℕ) (l0 l1 l2 : List ℕ) (a0 a1 a2 : ℕ → ℕ → ℕ) (lam : ℕ → ℝ) (W : ℕ) : Prop :=
  ∀ m : ℕ → ℕ → ℤ, (∀ c ∈ real h l0, ∀ s < 4, ∀ g < 9, m c s ≤ vl l0 l1 l2 a0 a1 a2 W c (4 * g + s)) →
      ∑ c ∈ real h l0, ∑ s ∈ range 4, be s (lam (c % h)) * ((m c s - ∑ r ∈ range 7, |vl l0 l1 l2 a0 a1 a2 W c (4 * (9 + r) + s)| : ℤ) - 24 * 2 ^ 30) ≤ 0
include K A0 A1 A2 hch l01

/-- **Exclusion.** -/
theorem ex_ok {W : ℕ} (rel : Rel h l0 l1 l2 a0 a1 a2 lam W) (hx : ex (2 * h) h ch (Uw h T nv l0 l1 l2 z0 z1 z2 W) = true) : False := by
  have t := row_main K A0 A1 A2 W l01 rel (o := fun _ => 0) (fun _ _ => Nat.zero_le _) (by simp)
  have z : L (4 * h) (fun _ => 0) = 0 := lan_zero _
  rw [z] at t
  unfold ex at hx
  have hx := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_ble_eq_true hx)
  have hx : 24 * rowB (2 * h) (Uw h T nv l0 l1 l2 z0 z1 z2 W) + ch < rowS (2 * h) h 0 (Uw h T nv l0 l1 l2 z0 z1 z2 W) := hx
  have a : (72 * 2 ^ 30 * (real h l0).card : ℝ) ≤ ch := by exact_mod_cast hch
  have b : (24 * rowB (2 * h) (Uw h T nv l0 l1 l2 z0 z1 z2 W) + ch : ℝ) < rowS (2 * h) h 0 (Uw h T nv l0 l1 l2 z0 z1 z2 W) := by exact_mod_cast hx
  simp at t
  linarith

/-- the gain with a target term -/
theorem gn_le {W t w e : ℕ} (he : e < h) {p : ℕ → ℕ} {y : ℝ} (hp : ∀ s < 4, p s ≤ 3) (rel : Rel h l0 l1 l2 a0 a1 a2 lam W) (hw : w * 2 ^ t ≤ 2475880078570760549798248448)
    (y0 : 0 ≤ y) (hy : ∑ s ∈ range 4, be s (lam e) * p s = 3 * y) :
    (gn (2 * h) h ch (L (4 * h) fun i => if i / 4 = e then w * 2 ^ t * p (i % 4) else 0) t (Uw h T nv l0 l1 l2 z0 z1 z2 W) : ℝ) ≤ w * y := by
  have ob : ∀ i, (if i / 4 = e then w * 2 ^ t * p (i % 4) else 0) ≤ 2 ^ 93 := fun i => by
    split
    · refine (Nat.mul_le_mul hw (hp _ (Nat.mod_lt _ (by norm_num)))).trans (by norm_num)
    · exact Nat.zero_le _
  have r := row_main K A0 A1 A2 W l01 rel (o := fun i => if i / 4 = e then w * 2 ^ t * p (i % 4) else 0) (fun i _ => ob i) (by
    rw [Finset.sum_eq_single e]
    · exact ob _
    · intro b _ hb; rw [if_neg (by omega)]
    · intro hb; exact absurd (mem_range.mpr he) hb)
  have s1 : ∑ e' ∈ range h, ∑ s ∈ range 4, be s (lam e') * (((if (4 * e' + s) / 4 = e then w * 2 ^ t * p ((4 * e' + s) % 4) else 0) : ℕ) : ℝ) = 3 * (w * y) * 2 ^ t := by
    rw [Finset.sum_eq_single e]
    · have : ∀ s ∈ range 4, be s (lam e) * (((if (4 * e + s) / 4 = e then w * 2 ^ t * p ((4 * e + s) % 4) else 0) : ℕ) : ℝ) = (be s (lam e) * p s) * (w * 2 ^ t) := fun s hs => by
        have hs := mem_range.mp hs
        rw [if_pos (by omega), show (4 * e + s) % 4 = s by omega]; push_cast; ring
      rw [Finset.sum_congr rfl this, ← Finset.sum_mul, hy]; ring
    · intro b _ hb
      exact Finset.sum_eq_zero fun s hs => by have hs := mem_range.mp hs; rw [if_neg (by omega)]; simp
    · intro hb; exact absurd (mem_range.mpr he) hb
  rw [s1] at r
  have a : (72 * 2 ^ 30 * (real h l0).card : ℝ) ≤ ch := by exact_mod_cast hch
  set R := rowS (2 * h) h (L (4 * h) fun i => if i / 4 = e then w * 2 ^ t * p (i % 4) else 0) (Uw h T nv l0 l1 l2 z0 z1 z2 W)
  set B := rowB (2 * h) (Uw h T nv l0 l1 l2 z0 z1 z2 W)
  have g : gn (2 * h) h ch (L (4 * h) fun i => if i / 4 = e then w * 2 ^ t * p (i % 4) else 0) t (Uw h T nv l0 l1 l2 z0 z1 z2 W) = (R - (24 * B + ch)) / 2 ^ t / 3 := by
    show ((R - (24 * B + ch)) >>> t) / 3 = _
    rw [Nat.shiftRight_eq_div_pow]
  have wy : 0 ≤ (w : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) y0
  have q : ((R - (24 * B + ch) : ℕ) : ℝ) ≤ 3 * (w * y) * 2 ^ t := by
    rcases le_total (24 * B + ch) R with le | le
    · rw [Nat.cast_sub le]; push_cast; linarith
    · rw [Nat.sub_eq_zero_of_le le]; simp; positivity
  rw [g]
  have d1 : (((R - (24 * B + ch)) / 2 ^ t / 3 : ℕ) : ℝ) ≤ ((R - (24 * B + ch)) / 2 ^ t : ℕ) / 3 := cdiv _ 3 (by norm_num)
  have d2 : (((R - (24 * B + ch)) / 2 ^ t : ℕ) : ℝ) ≤ ((R - (24 * B + ch) : ℕ) : ℝ) / 2 ^ t := by have := cdiv (R - (24 * B + ch)) (2 ^ t) (by positivity); rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have d3 : ((R - (24 * B + ch) : ℕ) : ℝ) / 2 ^ t ≤ 3 * (w * y) := by rw [div_le_iff₀ (by positivity)]; exact q
  linarith

omit K A0 A1 A2 hch l01 in
theorem g_le_gn {S h' ch' ob t g U : ℕ} (hg : 3 * g * 2 ^ t + (24 * rowB S U + ch') ≤ rowS S h' ob U) : g ≤ gn S h' ch' ob t U := by
  have e : gn S h' ch' ob t U = (rowS S h' ob U - (24 * rowB S U + ch')) / 2 ^ t / 3 := by
    show ((rowS S h' ob U - (24 * rowB S U + ch')) >>> t) / 3 = _
    rw [Nat.shiftRight_eq_div_pow]
  rw [e, Nat.le_div_iff_mul_le (by norm_num), Nat.le_div_iff_mul_le (by positivity)]
  have : g * 3 * 2 ^ t = 3 * g * 2 ^ t := by ring
  omega
end step
end Tammes.Cub
