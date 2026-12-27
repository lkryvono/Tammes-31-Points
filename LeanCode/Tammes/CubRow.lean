import Tammes.CubLane
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # The value of a cubic row

`row_le`: from the fields of the weighted tables to the lower bound of the sum over all edges. -/

set_option linter.unusedSimpArgs false
namespace Tammes.Cub
open CertK.Row Finset

theorem L_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : L n f = L n g := lan_congr h
theorem lt96 {x : ℕ} (h : x < 2 ^ 95) : x < 2 ^ 96 := lt_trans h (by norm_num)

/-- `ctl`: below each of the nine blocks -/
theorem ctl_eq {n m : ℕ} {u : ℕ → ℕ} (hu : ∀ i < m, u i < 2 ^ 95) (hm : 9 * n ≤ m) :
    ∃ μ : ℕ → ℕ, ctl n (L m u) = L n μ ∧ ∀ i < n, ∀ g < 9, μ i ≤ u (i + g * n) := by
  unfold ctl
  simp only [nmul]
  rw [lo_eq (fun i hi => lt96 (hu i (by omega))) (by omega), show 8 * n = 2 * (4 * n) by ring, hm_eq fun i hi => hu i (by omega), show 4 * n = 2 * (2 * n) by ring,
    hm_eq fun i hi => lt_of_le_of_lt (min_le_left _ _) (hu i (by omega)), hm_eq fun i hi => lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (hu i (by omega)),
    dr_eq (fun i hi => lt96 (hu i (by omega))) (by omega), lo_eq (fun i hi => lt96 (hu _ (by omega))) (by omega),
    mn_eq (fun i hi => lt_of_le_of_lt (((min_le_left _ _).trans (min_le_left _ _)).trans (min_le_left _ _)) (hu i (by omega))) fun i hi => hu _ (by omega)]
  refine ⟨_, rfl, fun i _ g hg => ?_⟩
  rw [show i + n + 2 * n + 2 * (2 * n) = i + 7 * n by ring, show i + n + 2 * (2 * n) = i + 5 * n by ring, show i + 2 * n + 2 * (2 * n) = i + 6 * n by ring, show i + 2 * (2 * (2 * n)) = i + 8 * n by ring,
    show i + 2 * (2 * n) = i + 4 * n by ring, show i + n + 2 * n = i + 3 * n by ring]
  interval_cases g <;> (try simp only [zero_mul, add_zero, one_mul]) <;> omega

/-- seven copies -/
theorem c7_eq {n : ℕ} {C : ℕ → ℕ} (hC : ∀ i < n, C i < 2 ^ 95) : c7 n (L n C) = L (7 * n) fun i => C (i % n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [c7, c7', db, up, lo, L, lan]
  have ex : ∀ {k m : ℕ} (_ : k ≤ m) (j : ℕ), j * n = k → L k (fun i => C (i % n)) = L m fun i => if i < k then C (i % n) else 0 := fun h _ _ => ext_eq h
  have e1 : db n (L n C) = L (2 * n) fun i => C (i % n) := by
    unfold db
    rw [up_eq, ext_eq (show n ≤ n + n by omega), add_eq, show n + n = 2 * n by ring]
    refine lan_congr fun i hi => ?_
    by_cases h : i < n
    · simp [h, Nat.mod_eq_of_lt h]
    · simp only [h, if_false, zero_add]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have sh : ∀ k i, (i + k * n) % n = i % n := fun k i => Nat.add_mul_mod_self_right i k n
  have sb : ∀ k i, k * n ≤ i → (i - k * n) % n = i % n := fun k i h => by rw [← sh k (i - k * n), Nat.sub_add_cancel h]
  have e2 : db (2 * n) (L (2 * n) fun i => C (i % n)) = L (4 * n) fun i => C (i % n) := by
    unfold db
    rw [up_eq, ext_eq (show 2 * n ≤ 2 * n + 2 * n by omega), add_eq, show 2 * n + 2 * n = 4 * n by ring]
    refine lan_congr fun i hi => ?_
    by_cases h : i < 2 * n
    · simp [h]
    · simp only [h, if_false, zero_add]; rw [sb 2 i (by omega)]
  unfold c7 c7'
  simp only [nmul]
  rw [e1, e2, lo_eq (fun i hi => lt96 (hC _ (Nat.mod_lt _ hn))) (by omega), up_eq, ext_eq (show 4 * n ≤ 4 * n + 3 * n by omega), add_eq, show 4 * n + 3 * n = 7 * n by ring]
  refine lan_congr fun i hi => ?_
  by_cases h : i < 4 * n
  · simp [h]
  · simp only [h, if_false, zero_add]; rw [sb 4 i (by omega)]

theorem abt_eq {n : ℕ} {C t : ℕ → ℕ} {Q : ℕ} (hQ : Q < 2 ^ 90) (hC : ∀ i < n, C i ≤ Q) (ht : ∀ i < 7 * n, t i ≤ 2 * C (i % n)) :
    abt n (L n C) (L (7 * n) t) = L n fun i => ∑ r ∈ range 7, max (t (i + r * n)) (2 * C i - t (i + r * n)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [abt, fo, lo, dr, mx, rl, keep', keep, hi, on, c7, c7', db, up, L, lan, nadd, nshl, nland, nshr, nmul, nsub, ndiv, npow]
  have hCm : ∀ i, C (i % n) ≤ Q := fun i => hC _ (Nat.mod_lt _ hn)
  have b : ∀ i < 7 * n, max (t i) (2 * C (i % n) - t i) ≤ 2 * Q := fun i hi => by have := ht i hi; have := hCm i; omega
  unfold abt
  simp only [nmul]
  rw [c7_eq fun i hi => by have := hC i hi; omega]
  change fo n (fo (2 * n) (fo (4 * n) (mx (7 * n) (L (7 * n) t) (Nat.sub (Nat.mul 2 _) (L (7 * n) t))))) = _
  rw [mul_eq, sub_eq ht, mx_eq (fun i hi => by have := ht i hi; have := hCm i; omega) fun i hi => by have := hCm i; omega]
  set w := fun i => max (t i) (2 * C (i % n) - t i) with hw
  replace b : ∀ i < 7 * n, w i ≤ 2 * Q := b
  have b0 : ∀ i, (if i < 7 * n then w i else 0) ≤ 2 * Q := fun i => by split; exacts [b i ‹_›, Nat.zero_le _]
  rw [fo_eq (fun i hi => by have := b i (by omega); omega) (by omega) (by omega), fo_eq (fun i hi => by have := b i (by omega); have := b0 (i + 4 * n); omega) (by omega) (by omega),
    fo_eq (fun i hi => ?_) (by omega) (by omega)]
  · refine lan_congr fun i hi => ?_
    have e : ∀ r, w (i + r * n) = max (t (i + r * n)) (2 * C i - t (i + r * n)) := fun r => by rw [hw]; simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, ← e, zero_mul, add_zero, one_mul]
    simp only [show i + 4 * n < 7 * n by omega, show i + 2 * n < 4 * n by omega, show i + 2 * n + 4 * n < 7 * n by omega, show i + n < 2 * n by omega, show i + n + 4 * n < 7 * n by omega,
      show i + n + 2 * n < 4 * n by omega, show ¬ (i + n + 2 * n + 4 * n < 7 * n) by omega, if_true, if_false, zero_add, add_zero]
    rw [show i + 2 * n + 4 * n = i + 6 * n by ring, show i + n + 4 * n = i + 5 * n by ring, show i + n + 2 * n = i + 3 * n by ring]
    ring
  · have b1 := b0 (i + 4 * n)
    have b2 := b0 (i + 2 * n + 4 * n)
    have b3 := b i (by omega)
    have b4 := b (i + 2 * n) (by omega)
    simp only [show i + 2 * n < 4 * n by omega, if_true]
    change (w i + if i + 4 * n < 7 * n then w (i + 4 * n) else 0) + (w (i + 2 * n) + if i + 2 * n + 4 * n < 7 * n then w (i + 2 * n + 4 * n) else 0) < _
    have b5 : w i ≤ 2 * Q := b3
    have b6 : w (i + 2 * n) ≤ 2 * Q := b4
    omega

/-- `low`: 8 times the bias, plus the smallest control, minus the seven distances -/
theorem low_eq {n : ℕ} {u C : ℕ → ℕ} {Q : ℕ} (hQ : Q < 2 ^ 90) (hC : ∀ i < n, C i ≤ Q) (h16 : ∀ i < n, u (i + 16 * n) = C i) (hu : ∀ g < 16, ∀ i < n, u (i + g * n) ≤ 2 * C i) :
    ∃ μ : ℕ → ℕ, low n (L (17 * n) u) = L n (fun i => μ i + 14 * C i - ∑ r ∈ range 7, max (u (i + (9 + r) * n)) (2 * C i - u (i + (9 + r) * n))) ∧
      ∀ i < n, ∀ g < 9, μ i ≤ u (i + g * n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => 0, ?_, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    simp [low, low', ctl, hm, mn, abt, fo, lo, dr, mx, rl, keep', keep, hi, on, c7, c7', db, up, L, lan, nadd, nshl, nland, nshr, nmul, nsub, ndiv, npow]
  have all : ∀ i < 17 * n, u i ≤ 2 * Q := fun i hi => by
    have hm := Nat.mod_lt i hn
    have hd := Nat.mod_add_div i n
    have hg : i / n < 17 := by rw [Nat.div_lt_iff_lt_mul hn]; exact hi
    have e : i % n + i / n * n = i := by rw [mul_comm]; exact hd
    have hQ' := hC _ hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hg with h | h
    · have := hu _ h _ hm; rw [e] at this; omega
    · have := h16 _ hm; rw [← h, e] at this; omega
  obtain ⟨μ, e, hμ⟩ := ctl_eq (n := n) (m := 17 * n) (u := u) (fun i hi => by have := all i hi; omega) (by omega)
  refine ⟨μ, ?_, hμ⟩
  unfold low low'
  simp only [nmul]
  change Nat.sub (Nat.add (ctl n (L (17 * n) u)) (Nat.mul 14 (dr (16 * n) (L (17 * n) u)))) (abt n (dr (16 * n) (L (17 * n) u)) (lo (7 * n) (dr (9 * n) (L (17 * n) u)))) = _
  rw [e, dr_eq (fun i hi => by have := all i (by omega); omega) (by omega), show 17 * n - 16 * n = n by omega, show L n (fun i => u (i + 16 * n)) = L n C from lan_congr h16,
    dr_eq (fun i hi => by have := all i (by omega); omega) (by omega), lo_eq (fun i hi => by have := all (i + 9 * n) (by omega); omega) (by omega),
    abt_eq hQ hC fun i hi => ?_, mul_eq, add_eq, sub_eq fun i hi => ?_]
  · exact lan_congr fun i hi => by simp only [show ∀ r, i + r * n + 9 * n = i + (9 + r) * n from fun r => by ring]
  · refine (Finset.sum_le_card_nsmul (range 7) _ (2 * C i) fun r hr => ?_).trans (by simp only [card_range, smul_eq_mul]; omega)
    have := hu (9 + r) (by have := mem_range.mp hr; omega) i hi
    rw [show i + r * n + 9 * n = i + (9 + r) * n by ring]
    omega
  · have hm := Nat.mod_lt i hn
    have hd := Nat.mod_add_div i n
    have hg : i / n < 7 := by rw [Nat.div_lt_iff_lt_mul hn]; exact hi
    have := hu (9 + i / n) (by omega) _ hm
    rwa [show i % n + (9 + i / n) * n = i + 9 * n by rw [add_mul, mul_comm (i / n)]; omega] at this

/-! ## the last steps -/

theorem lan_four {b : ℕ} : ∀ (S : ℕ) (f : ℕ → ℕ), lan (4 * b) S f = lan b (4 * S) fun i => if i % 4 = 0 then f (i / 4) else 0
  | 0, _ => rfl
  | S + 1, f => by
    show f 0 + 2 ^ (4 * b) * lan (4 * b) S _ = f 0 + 2 ^ b * (0 + 2 ^ b * (0 + 2 ^ b * (0 + 2 ^ b * lan b (4 * S) fun i => if (i + 1 + 1 + 1 + 1) % 4 = 0 then f ((i + 1 + 1 + 1 + 1) / 4) else 0)))
    have t : (lan b (4 * S) fun i => if (i + 1 + 1 + 1 + 1) % 4 = 0 then f ((i + 1 + 1 + 1 + 1) / 4) else 0) = lan b (4 * S) fun i => if i % 4 = 0 then f (i / 4 + 1) else 0 :=
      lan_congr fun i _ => by simp only [show (i + 1 + 1 + 1 + 1) % 4 = i % 4 by omega, show (i + 1 + 1 + 1 + 1) / 4 = i / 4 + 1 by omega]
    rw [t, lan_four S]
    rw [show 4 * b = b + b + b + b by ring]; simp only [pow_add]; ring
theorem sum_four {M : Type*} [AddCommMonoid M] : ∀ (S : ℕ) (f : ℕ → M), ∑ i ∈ range (4 * S), f i = ∑ e ∈ range S, ∑ s ∈ range 4, f (4 * e + s)
  | 0, _ => by simp
  | S + 1, f => by
    rw [show 4 * (S + 1) = 4 * S + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, sum_four S, Finset.sum_range_succ _ S]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, add_assoc]
theorem J4_eq (S : ℕ) : J4 S = L (4 * S) fun i => if i % 4 = 0 then 2 ^ 96 - 1 else 0 := by
  unfold J4
  rw [ndiv, nsub, npow, nmul, nmul, show (384 : ℕ) = 4 * 96 by norm_num,
    show (39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815 : ℕ) = 2 ^ (4 * 96) - 1 by decide +kernel, ← ones_mul,
    Nat.mul_div_cancel _ (by decide +kernel), lan_four, lan_mul]
  exact lan_congr fun i _ => by split <;> norm_num
theorem s4_eq {S : ℕ} {x : ℕ → ℕ} (hx : ∀ i < 4 * S, x i < 2 ^ 96) (hs : ∑ e ∈ range S, x (4 * e) < 2 ^ 96 - 1) : s4 (J4 S) (L (4 * S) x) = ∑ e ∈ range S, x (4 * e) := by
  have e : ∑ i ∈ range (4 * S), (if i % 4 = 0 then x i else 0) = ∑ e ∈ range S, x (4 * e) := by
    rw [sum_four]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, show (4 * e) % 4 = 0 by omega, show (4 * e + 1) % 4 ≠ 0 by omega, show (4 * e + 2) % 4 ≠ 0 by omega,
      show (4 * e + 3) % 4 ≠ 0 by omega, if_true, if_false]
  unfold s4
  rw [J4_eq, and_eq hx fun i _ => by split <;> norm_num, show L (4 * S) (fun i => x i &&& if i % 4 = 0 then 2 ^ 96 - 1 else 0) = L (4 * S) fun i => if i % 4 = 0 then x i else 0 from lan_congr fun i hi => ?_, nmod,
    show (79228162514264337593543950335 : ℕ) = 2 ^ 96 - 1 by norm_num, lan_sum (by rw [e]; exact hs), e]
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (hx i hi)]
  · exact Nat.and_zero _
theorem m4_eq {n : ℕ} {x : ℕ → ℕ} (h4 : 4 ≤ n) (hx : ∀ i < n, x i < 2 ^ 95) :
    ∃ m : ℕ → ℕ, m4 n (L n x) = L n m ∧ (∀ i < n, m i ≤ x i) ∧ ∀ e, 4 * e + 3 < n → ∀ s < 4, m (4 * e) ≤ x (4 * e + s) := by
  unfold m4
  change ∃ m : ℕ → ℕ, mn n (mn n (L n x) (dr 1 (L n x))) (dr 2 (mn n (L n x) (dr 1 (L n x)))) = L n m ∧ _
  have a1 : ∀ i < n, (if i + 1 < n then x (i + 1) else 0) < 2 ^ 95 := fun i _ => by split; exacts [hx _ ‹_›, by norm_num]
  have a2 : ∀ i < n, min (x i) (if i + 1 < n then x (i + 1) else 0) < 2 ^ 95 := fun i hi => lt_of_le_of_lt (min_le_left _ _) (hx i hi)
  rw [dr_eq' (fun i hi => lt96 (hx i (by omega))) (by omega), mn_eq hx a1, dr_eq' (fun i hi => lt96 (a2 i (by omega))) (by omega), mn_eq a2 fun i hi => by split; exacts [a2 _ ‹_›, by norm_num]]
  refine ⟨_, rfl, fun i _ => (min_le_left _ _).trans (min_le_left _ _), fun e he s hs => ?_⟩
  simp only [show 4 * e + 1 < n by omega, show 4 * e + 2 < n by omega, show 4 * e + 2 + 1 = 4 * e + 3 from rfl, show 4 * e + 3 < n by omega, if_true]
  interval_cases s <;> (try simp only [add_zero]) <;> omega

/-- **Lower bound of a row.** `u`: the fields of the weighted tables; `C`: the bias. -/
theorem row_le {h Q O : ℕ} {u C o : ℕ → ℕ} (h0 : 0 < h) (hQ : Q < 2 ^ 87) (hO : O < 2 ^ 94) (hC : ∀ i < 8 * h, C i ≤ Q) (hs : ∀ c < 2 * h, ∀ s < 4, C (4 * c + s) = C (4 * c))
    (h16 : ∀ i < 8 * h, u (i + 16 * (8 * h)) = C i) (hu : ∀ g < 16, ∀ i < 8 * h, u (i + g * (8 * h)) ≤ 2 * C i) (ho : ∀ i < 4 * h, o i ≤ O) (hsum : h * (96 * Q) + ∑ e ∈ range h, o (4 * e) < 2 ^ 96 - 1) :
    ∃ μ : ℕ → ℤ, (∀ i < 8 * h, ∀ g < 9, μ i ≤ (u (i + g * (8 * h)) : ℤ) - C i) ∧ ∀ w : ℕ → ℝ, (∀ i < 4 * h, 0 ≤ w i) → (∀ e < h, ∑ s ∈ range 4, w (4 * e + s) = 1) →
      (rowS (2 * h) h (L (4 * h) o) (L (17 * (8 * h)) u) : ℝ) ≤ 24 * (rowB (2 * h) (L (17 * (8 * h)) u) : ℝ) +
        ∑ i ∈ range (4 * h), w i * (3 * ((μ i - ∑ r ∈ range 7, |(u (i + (9 + r) * (8 * h)) : ℤ) - C i| : ℤ) + (μ (i + 4 * h) - ∑ r ∈ range 7, |(u (i + 4 * h + (9 + r) * (8 * h)) : ℤ) - C (i + 4 * h)| : ℤ)) + o i) := by
  obtain ⟨μ, e1, hμ⟩ := low_eq (n := 8 * h) (Q := Q) (by omega) hC h16 hu
  have rb : rowB (2 * h) (L (17 * (8 * h)) u) = ∑ c ∈ range (2 * h), C (4 * c) := by
    unfold rowB
    have all : ∀ i < 17 * (8 * h), u i < 2 ^ 96 := fun i hi => by
      have hn : 0 < 8 * h := by omega
      have hm := Nat.mod_lt i hn
      have hd := Nat.mod_add_div i (8 * h)
      have hg : i / (8 * h) < 17 := by rw [Nat.div_lt_iff_lt_mul hn]; exact hi
      have e : i % (8 * h) + i / (8 * h) * (8 * h) = i := by rw [mul_comm (i / (8 * h))]; exact hd
      have hQ' := hC _ hm
      rcases Nat.lt_succ_iff_lt_or_eq.mp hg with h' | h'
      · have := hu _ h' _ hm; rw [e] at this; omega
      · have := h16 _ hm; rw [← h', e] at this; omega
    rw [nmul, show 64 * (2 * h) = 16 * (8 * h) by ring, dr_eq (fun i hi => all i (by omega)) (by omega), show 17 * (8 * h) - 16 * (8 * h) = 4 * (2 * h) by omega,
      show L (4 * (2 * h)) (fun i => u (i + 16 * (8 * h))) = L (4 * (2 * h)) C from lan_congr fun i hi => h16 i (by omega)]
    refine s4_eq (fun i hi => by have := hC i (by omega); omega) ?_
    refine lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ Q fun c hc => hC _ (by have := mem_range.mp hc; omega)) ?_
    rw [card_range, smul_eq_mul]
    have : h * (96 * Q) = 48 * (2 * h * Q) := by ring
    omega
  set r : ℕ → ℕ := fun i => μ i + 14 * C i - ∑ r ∈ range 7, max (u (i + (9 + r) * (8 * h))) (2 * C i - u (i + (9 + r) * (8 * h))) with hr
  have rle : ∀ i < 8 * h, r i ≤ 16 * C i := fun i hi => by
    have a := hμ i hi 0 (by norm_num)
    have b := hu 0 (by norm_num) i hi
    exact (Nat.sub_le _ _).trans (by omega)
  have rZ : ∀ i < 8 * h, (r i : ℤ) = 8 * C i + ((μ i : ℤ) - C i - ∑ r ∈ range 7, |(u (i + (9 + r) * (8 * h)) : ℤ) - C i|) := fun i hi => by
    have t : ∀ r ∈ range 7, ((max (u (i + (9 + r) * (8 * h))) (2 * C i - u (i + (9 + r) * (8 * h))) : ℕ) : ℤ) = C i + |(u (i + (9 + r) * (8 * h)) : ℤ) - C i| := fun r hr => by
      have b := hu (9 + r) (by have := mem_range.mp hr; omega) i hi
      rw [abs_eq_max_neg]; omega
    have s1 : ((∑ r ∈ range 7, max (u (i + (9 + r) * (8 * h))) (2 * C i - u (i + (9 + r) * (8 * h))) : ℕ) : ℤ) = 7 * C i + ∑ r ∈ range 7, |(u (i + (9 + r) * (8 * h)) : ℤ) - C i| := by
      rw [Nat.cast_sum, Finset.sum_congr rfl t, Finset.sum_add_distrib, Finset.sum_const, card_range]; simp
    have s2 : ∑ r ∈ range 7, max (u (i + (9 + r) * (8 * h))) (2 * C i - u (i + (9 + r) * (8 * h))) ≤ 14 * C i := by
      refine (Finset.sum_le_card_nsmul (range 7) _ (2 * C i) fun r hr => ?_).trans (by simp only [card_range, smul_eq_mul]; omega)
      have := hu (9 + r) (by have := mem_range.mp hr; omega) i hi
      omega
    rw [hr]; dsimp only
    rw [Nat.cast_sub (by omega), s1]; push_cast; ring
  refine ⟨fun i => (μ i : ℤ) - C i, fun i hi g hg => by have := hμ i hi g hg; dsimp only; omega, fun w w0 w1 => ?_⟩
  have rs : ∃ m : ℕ → ℕ, rowS (2 * h) h (L (4 * h) o) (L (17 * (8 * h)) u) = ∑ e ∈ range h, m (4 * e) ∧ ∀ e < h, ∀ s < 4, m (4 * e) ≤ 3 * (r (4 * e + s) + r (4 * e + s + 4 * h)) + o (4 * e + s) := by
    unfold rowS
    simp only [nmul]
    rw [show 4 * (2 * h) = 8 * h by ring, e1, fo_eq (fun i hi => by have := rle i (by omega); have := hC i (by omega); omega) (by omega) (by omega)]
    change ∃ m : ℕ → ℕ, s4 (J4 h) (m4 (4 * h) (Nat.add (Nat.mul 3 _) (L (4 * h) o))) = _ ∧ _
    rw [mul_eq, add_eq, L_congr (g := fun i => 3 * (r i + r (i + 4 * h)) + o i) fun i hi => by simp only [show i + 4 * h < 8 * h by omega, if_true]]
    have fb : ∀ i < 4 * h, 3 * (r i + r (i + 4 * h)) + o i ≤ 96 * Q + o i := fun i hi => by
      have := rle i (by omega); have := hC i (by omega); have := rle (i + 4 * h) (by omega); have := hC (i + 4 * h) (by omega); omega
    obtain ⟨m, e2, m1, m2⟩ := m4_eq (n := 4 * h) (x := fun i => 3 * (r i + r (i + 4 * h)) + o i) (by omega) fun i hi => by have := fb i hi; have := ho i hi; omega
    rw [e2]
    refine ⟨m, s4_eq (fun i hi => by have : m i ≤ 3 * (r i + r (i + 4 * h)) + o i := m1 i hi; have := fb i hi; have := ho i hi; omega) ?_, fun e he s hs => m2 e (by omega) s hs⟩
    refine lt_of_le_of_lt (Finset.sum_le_sum fun e he => (m1 (4 * e) (by have := mem_range.mp he; omega)).trans (fb _ (by have := mem_range.mp he; omega))) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, card_range, smul_eq_mul]; exact hsum
  obtain ⟨m, e3, hm⟩ := rs
  rw [e3, rb, sum_four]
  have two : ∑ c ∈ range (2 * h), C (4 * c) = ∑ e ∈ range h, (C (4 * e) + C (4 * (e + h))) := by
    rw [two_mul, Finset.sum_range_add, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun e _ => by rw [add_comm h e]
  rw [two]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e he => ?_
  have he := mem_range.mp he
  have k : ∀ s ∈ range 4, w (4 * e + s) * (m (4 * e) : ℝ) ≤ w (4 * e + s) * (24 * ((C (4 * e) : ℝ) + C (4 * (e + h)))) + w (4 * e + s) * (3 * ((((μ (4 * e + s) : ℤ) - C (4 * e + s) - ∑ r ∈ range 7, |(u (4 * e + s + (9 + r) * (8 * h)) : ℤ) - C (4 * e + s)| : ℤ) : ℝ) +
      (((μ (4 * e + s + 4 * h) : ℤ) - C (4 * e + s + 4 * h) - ∑ r ∈ range 7, |(u (4 * e + s + 4 * h + (9 + r) * (8 * h)) : ℤ) - C (4 * e + s + 4 * h)| : ℤ) : ℝ)) + o (4 * e + s)) := fun s hs' => by
    have hs' := mem_range.mp hs'
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (w0 _ (by omega))
    have a := hm e he s hs'
    have b1 := rZ (4 * e + s) (by omega)
    have b2 := rZ (4 * e + s + 4 * h) (by omega)
    have c1 := hs e (by omega) s hs'
    have c2 := hs (e + h) (by omega) s hs'
    rw [show 4 * (e + h) + s = 4 * e + s + 4 * h by ring] at c2
    have z : (m (4 * e) : ℤ) ≤ 24 * ((C (4 * e) : ℤ) + C (4 * (e + h))) + (3 * (((μ (4 * e + s) : ℤ) - C (4 * e + s) - ∑ r ∈ range 7, |(u (4 * e + s + (9 + r) * (8 * h)) : ℤ) - C (4 * e + s)|) +
      ((μ (4 * e + s + 4 * h) : ℤ) - C (4 * e + s + 4 * h) - ∑ r ∈ range 7, |(u (4 * e + s + 4 * h + (9 + r) * (8 * h)) : ℤ) - C (4 * e + s + 4 * h)|)) + o (4 * e + s)) := by
      have c1' : (C (4 * e + s) : ℤ) = C (4 * e) := by exact_mod_cast c1
      have c2' : (C (4 * e + s + 4 * h) : ℤ) = C (4 * (e + h)) := by exact_mod_cast c2
      have a' : (m (4 * e) : ℤ) ≤ 3 * ((r (4 * e + s) : ℤ) + r (4 * e + s + 4 * h)) + o (4 * e + s) := by exact_mod_cast a
      rw [b1, b2] at a'
      linarith
    exact_mod_cast z
  have t := Finset.sum_le_sum k
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, w1 e he, one_mul, one_mul] at t
  push_cast at t ⊢
  exact t
end Tammes.Cub
