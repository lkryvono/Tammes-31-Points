import Tammes.Lib
import Tammes.TayK

/-! # Packed numbers: fields, masks, residues (worker B)
`P w n f` = `n` fields of `w` bits with the entries `f 0, f 1, ..`. -/

namespace Tammes.TayK

def P (w n : ℕ) (f : ℕ → ℕ) : ℕ := ∑ i ∈ Finset.range n, f i * 2 ^ (w * i)
/-- the digit `i` -/
def dg (w x i : ℕ) : ℕ := x / 2 ^ (w * i) % 2 ^ w

theorem fv_eq {α : Type} (e : ℕ) (f : ℕ → α) : fv e f = f e := rfl
theorem nd_iff {a b : Bool} : nd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [nd]
theorem msk_eq (b : ℕ) : msk b = 2 ^ b - 1 := rfl
theorem land_msk (x b : ℕ) : Nat.land x (msk b) = x % 2 ^ b := Nat.and_two_pow_sub_one_eq_mod x b
theorem shr_eq (x k : ℕ) : Nat.shiftRight x k = x / 2 ^ k := Nat.shiftRight_eq_div_pow x k
theorem sl_eq (x k : ℕ) : sl x k = x * 2 ^ k := Nat.shiftLeft_eq x k
theorem fld_eq (w x i : ℕ) : fld w x i = dg w x i := by unfold fld dg; rw [land_msk, shr_eq]; rfl

theorem P_zero (w : ℕ) (f) : P w 0 f = 0 := rfl
theorem P_succ (w n : ℕ) (f) : P w (n + 1) f = f 0 + 2 ^ w * P w n fun i => f (i + 1) := by
  unfold P; rw [Finset.sum_range_succ', Finset.mul_sum, add_comm]; simp only [mul_zero, pow_zero, mul_one]
  congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Nat.mul_succ, pow_add]; ring
theorem P_congr {w n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) : P w n f = P w n g := Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
theorem P_add (w n : ℕ) (f g : ℕ → ℕ) : P w n f + P w n g = P w n fun i => f i + g i := by unfold P; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
theorem P_mul (w n c : ℕ) (f : ℕ → ℕ) : c * P w n f = P w n fun i => c * f i := by unfold P; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring

theorem P_lt {w : ℕ} : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ w) → P w n f < 2 ^ (w * n)
  | 0, f, _ => by simp [P_zero]
  | n + 1, f, h => by
    have a := h 0 n.succ_pos
    have b := P_lt (n := n) (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by omega)
    rw [P_succ, Nat.mul_succ, pow_add]
    calc _ < 2 ^ w + 2 ^ w * P w n fun i => f (i + 1) := by omega
      _ = 2 ^ w * ((P w n fun i => f (i + 1)) + 1) := by ring
      _ ≤ 2 ^ w * 2 ^ (w * n) := Nat.mul_le_mul_left _ b
      _ = _ := mul_comm _ _

theorem dg_succ (w x i : ℕ) : dg w x (i + 1) = dg w (x / 2 ^ w) i := by unfold dg; rw [Nat.mul_succ, add_comm, pow_add, Nat.div_div_eq_div_mul]
theorem dg_zero (w x : ℕ) : dg w x 0 = x % 2 ^ w := by simp [dg]
theorem dg_lt (w x i : ℕ) : dg w x i < 2 ^ w := Nat.mod_lt _ (by positivity)

theorem dg_P {w : ℕ} : ∀ {n : ℕ} {f : ℕ → ℕ}, (∀ i < n, f i < 2 ^ w) → ∀ i < n, dg w (P w n f) i = f i
  | 0, f, _, i, hi => by omega
  | n + 1, f, h, 0, _ => by rw [P_succ, dg_zero, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 n.succ_pos)]
  | n + 1, f, h, i + 1, hi => by
    rw [P_succ, dg_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (h 0 n.succ_pos), zero_add]
    exact dg_P (f := fun i => f (i + 1)) (fun i hi => h (i + 1) (by omega)) i (by omega)

theorem eq_P {w : ℕ} : ∀ {n x : ℕ}, x < 2 ^ (w * n) → x = P w n (dg w x)
  | 0, x, h => by simpa [P_zero] using h
  | n + 1, x, h => by
    have := eq_P (w := w) (n := n) (x := x / 2 ^ w) (by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact h)
    rw [P_succ, dg_zero, P_congr (g := dg w (x / 2 ^ w)) fun i _ => dg_succ w x i, ← this, Nat.mod_add_div]

theorem rep_eq {w : ℕ} (hw : 0 < w) (n x : ℕ) : rep w n x = P w n fun _ => x := by
  have g : ∑ i ∈ Finset.range n, (2 ^ w) ^ i = ((2 ^ w) ^ n - 1) / (2 ^ w - 1) := Nat.geomSum_eq (by have := Nat.lt_two_pow_self (n := w); omega) n
  have : rep w n x = x * ((2 ^ (w * n) - 1) / (2 ^ w - 1)) := rfl
  rw [this, pow_mul, ← g, Finset.mul_sum]; unfold P; exact Finset.sum_congr rfl fun i _ => by rw [pow_mul]

theorem land_split (w a b c d : ℕ) (hb : b < 2 ^ w) (hd : d < 2 ^ w) : Nat.land (b + 2 ^ w * a) (d + 2 ^ w * c) = Nat.land b d + 2 ^ w * Nat.land a c := by
  have e : ∀ x y : ℕ, Nat.land x y = x &&& y := fun _ _ => rfl
  rw [e, e, e, add_comm b, add_comm d, add_comm (b &&& d)]
  apply Nat.eq_of_testBit_eq; intro j
  have hbd : b &&& d < 2 ^ w := lt_of_le_of_lt Nat.and_le_left hb
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul_add _ hb, Nat.testBit_two_pow_mul_add _ hd, Nat.testBit_two_pow_mul_add _ hbd]
  split <;> simp [Nat.testBit_and]

/-- a mask with equal fields acts on every field -/
theorem land_P {w q : ℕ} (hq : q < 2 ^ w) : ∀ (n x : ℕ), Nat.land x (P w n fun _ => q) = P w n fun i => Nat.land (dg w x i) q
  | 0, x => by rw [P_zero, P_zero]; exact Nat.and_zero x
  | n + 1, x => by
    rw [P_succ, P_succ]
    conv_lhs => rw [← Nat.mod_add_div x (2 ^ w)]
    rw [land_split w _ _ _ _ (Nat.mod_lt _ (by positivity)) hq, land_P hq n, dg_zero]
    congr 2; exact P_congr fun i _ => by rw [dg_succ]

theorem land_rep {w q : ℕ} (hw : 0 < w) (hq : q < 2 ^ w) (n x : ℕ) : Nat.land x (rep w n q) = P w n fun i => Nat.land (dg w x i) q := by rw [rep_eq hw, land_P hq]

/-- a field after a shift to the right by less than a field, cut to `j` bits -/
theorem dg_shr {w k j : ℕ} (h : k + j ≤ w) (x i : ℕ) : dg w (x / 2 ^ k) i % 2 ^ j = dg w x i / 2 ^ k % 2 ^ j := by
  unfold dg
  have e : x / 2 ^ (w * i) % 2 ^ w / 2 ^ k = x / 2 ^ (w * i) / 2 ^ k % 2 ^ (w - k) := by
    conv_lhs => rw [show 2 ^ w = 2 ^ k * 2 ^ (w - k) by rw [← pow_add]; congr 1; omega]
    exact Nat.mod_mul_right_div_self _ _ _
  rw [e, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : j ≤ w)), Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : j ≤ w - k)), Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm (2 ^ k)]

/-- a residue modulo `2 ^ (w n)` whose fields are in the range -/
theorem residue {w n x N : ℕ} (hN : N = 2 ^ (w * n)) (z : ℕ → ℤ) (h0 : ∀ i < n, 0 ≤ z i) (h1 : ∀ i < n, z i < 2 ^ w) (hx : ((x : ℕ) : ZMod N) = ((∑ i ∈ Finset.range n, z i * 2 ^ (w * i) : ℤ) : ZMod N)) :
    x % 2 ^ (w * n) = P w n fun i => (z i).toNat := by
  have hz : (∑ i ∈ Finset.range n, z i * 2 ^ (w * i) : ℤ) = ((P w n fun i => (z i).toNat : ℕ) : ℤ) := by
    unfold P; push_cast; exact Finset.sum_congr rfl fun i hi => by rw [Int.toNat_of_nonneg (h0 i (Finset.mem_range.mp hi))]
  rw [hz, Int.cast_natCast, ZMod.natCast_eq_natCast_iff'] at hx
  rw [← hN, hx, hN, Nat.mod_eq_of_lt (P_lt fun i hi => by have := h0 i hi; have := h1 i hi; zify; rwa [Int.toNat_of_nonneg (h0 i hi)])]

/-! ## From fields of `256 j` to pairs -/
theorem land_low {x c s w : ℕ} (h : s + c ≤ w) : Nat.land (x % 2 ^ w) ((2 ^ c - 1) * 2 ^ s) = x / 2 ^ s % 2 ^ c * 2 ^ s := by
  have e : ∀ x y : ℕ, Nat.land x y = x &&& y := fun _ _ => rfl
  rw [e, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, ← Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h1 : s ≤ j
  · by_cases h2 : j - s < c
    · have : j < w := by omega
      have e : s + (j - s) = j := by omega
      simp [h1, h2, this, e]
    · simp [h1, h2]
  · simp [h1]

theorem cmp_P {j n : ℕ} (hj : 0 < j) {f : ℕ → ℕ} (h : ∀ i < 2 * n, f i < 2 ^ (96 * j)) :
    cmp j n (P (256 * j) (2 * n) f) = P (512 * j) n fun i => f (2 * i) + 2 ^ (96 * j) * f (2 * i + 1) := by
  have w0 : 0 < 512 * j := by omega
  have pw : ∀ {a b : ℕ}, a ≤ b → 2 ^ a ≤ 2 ^ b := fun h => Nat.pow_le_pow_right (by norm_num) h
  have big : P (256 * j) (2 * n) f = P (512 * j) n fun i => f (2 * i) + 2 ^ (256 * j) * f (2 * i + 1) := by
    clear h
    induction n generalizing f with
    | zero => rfl
    | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, P_succ, P_succ, P_succ, ih]
      rw [show 512 * j = 256 * j + 256 * j by ring, pow_add]
      simp only [mul_zero, zero_add]; ring_nf
  have m0 : msk (96 * j) < 2 ^ (512 * j) := lt_of_lt_of_le (by rw [msk_eq]; have := Nat.two_pow_pos (96 * j); omega) (pw (by omega : 96 * j ≤ 512 * j))
  have lt : ∀ i < n, f (2 * i) + 2 ^ (256 * j) * f (2 * i + 1) < 2 ^ (512 * j) := fun i hi => by
    have a := h (2 * i) (by omega); have b := h (2 * i + 1) (by omega)
    have c := pw (by omega : 96 * j ≤ 256 * j)
    rw [show 512 * j = 256 * j + 256 * j by ring, pow_add]
    calc _ < 2 ^ (256 * j) + 2 ^ (256 * j) * f (2 * i + 1) := by omega
      _ = 2 ^ (256 * j) * (f (2 * i + 1) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have s1 : Nat.land (P (256 * j) (2 * n) f) (cE j n) = P (512 * j) n fun i => f (2 * i) := by
    have : cE j n = rep (512 * j) n (msk (96 * j)) := rfl
    rw [this, land_rep w0 m0, big]
    refine P_congr fun i hi => ?_
    rw [dg_P lt i hi, land_msk]
    rw [show 256 * j = 96 * j + 160 * j by ring, pow_add, mul_assoc, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h _ (by omega))]
  have s2 : Nat.land (Nat.shiftRight (P (256 * j) (2 * n) f) (Nat.mul 160 j)) (sl (cE j n) (Nat.mul 96 j)) = P (512 * j) n fun i => 2 ^ (96 * j) * f (2 * i + 1) := by
    have e1 : sl (cE j n) (Nat.mul 96 j) = P (512 * j) n fun _ => (2 ^ (96 * j) - 1) * 2 ^ (96 * j) := by
      have : cE j n = rep (512 * j) n (msk (96 * j)) := rfl
      rw [sl_eq, this, rep_eq w0, mul_comm, P_mul]; exact P_congr fun i _ => by rw [msk_eq, mul_comm]; rfl
    have m1 : (2 ^ (96 * j) - 1) * 2 ^ (96 * j) < 2 ^ (512 * j) := by
      calc _ < 2 ^ (96 * j) * 2 ^ (96 * j) := Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos (96 * j); omega) (Nat.two_pow_pos _)
        _ = 2 ^ (192 * j) := by rw [← pow_add]; congr 1; ring
        _ ≤ _ := pw (by omega)
    have e160 : Nat.mul 160 j = 160 * j := rfl
    rw [e1, shr_eq, e160, land_P m1]
    refine P_congr fun i hi => ?_
    unfold dg
    rw [land_low (by omega : 96 * j + 96 * j ≤ 512 * j), mul_comm]; congr 1
    have d := dg_P lt i hi; rw [← big] at d; unfold dg at d
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, show 2 ^ (160 * j) * (2 ^ (512 * j * i) * 2 ^ (96 * j)) = 2 ^ (512 * j * i) * 2 ^ (256 * j) by
      rw [show 256 * j = 160 * j + 96 * j by ring, pow_add]; ring, ← Nat.div_div_eq_div_mul]
    have k : P (256 * j) (2 * n) f / 2 ^ (512 * j * i) / 2 ^ (256 * j) % 2 ^ (96 * j) = P (256 * j) (2 * n) f / 2 ^ (512 * j * i) % 2 ^ (512 * j) / 2 ^ (256 * j) % 2 ^ (96 * j) := by
      rw [show 512 * j = 256 * j + 256 * j by ring, pow_add (2) (256 * j) (256 * j), Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 96 * j ≤ 256 * j))]
    rw [k, d, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (lt_of_lt_of_le (h _ (by omega)) (pw (by omega))), zero_add, Nat.mod_eq_of_lt (h _ (by omega))]
  unfold cmp
  have := P_add (512 * j) n (fun i => f (2 * i)) fun i => 2 ^ (96 * j) * f (2 * i + 1)
  rw [← this, ← s1, ← s2]; rfl

end Tammes.TayK
