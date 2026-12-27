import Tammes.LaneSem

/-! # One lane: the bits of the small functions (`O = 1`, numbers below `2 ^ 32`) -/

noncomputable section
namespace Tammes.Lane
open Finset
open scoped Classical
set_option linter.unusedSimpArgs false

/-- numbers below `2 ^ 32` -/
abbrev Lt (X : ℕ) : Prop := X < 2 ^ 32

theorem land_eq (a b : ℕ) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : ℕ) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : ℕ) : Nat.xor a b = a ^^^ b := rfl
theorem shr_eq (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
theorem shl_eq (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
theorem F_eq : F = 2 ^ 32 - 1 := by norm_num [F]
theorem LOW_eq : LOW = 2 ^ 31 - 1 := by norm_num [LOW]

theorem Lt.bit {X y : ℕ} (h : Lt X) (hy : X.testBit y = true) : y < 32 := by
  by_contra k
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hy
  exact absurd hy (by simp)
theorem lt_of_bit {X : ℕ} (h : ∀ y, X.testBit y = true → y < 32) : Lt X := by
  refine Nat.lt_pow_two_of_testBit X fun i hi => ?_
  by_contra k
  have := h i (by simpa using k)
  omega

theorem F_bit (y : ℕ) : F.testBit y = decide (y < 32) := by rw [F_eq, Nat.testBit_two_pow_sub_one]
theorem F_lt : Lt F := by norm_num [Lt, F]

/-- `F` or 0 -/
def flag (p : Prop) [Decidable p] : ℕ := if p then F else 0
theorem flag_bit (p : Prop) [Decidable p] (y : ℕ) : (flag p).testBit y = (decide p && decide (y < 32)) := by
  unfold flag; split_ifs with h <;> simp [F_bit, h]
theorem flag_lt (p : Prop) [Decidable p] : Lt (flag p) := by unfold flag; split_ifs <;> norm_num [Lt, F]
theorem mul_bit (b : ℕ) : Nat.mul F (Nat.land b 1) = flag (b % 2 = 1) := by
  rw [land_eq, Nat.and_one_is_mod]
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h] <;> simp [flag]

/-- `sp 1 i X` -/
theorem sp_eq (i X : ℕ) : Nat.mul F (Nat.land (Nat.shiftRight X i) 1) = flag (X.testBit i = true) := by
  rw [mul_bit]
  have : (Nat.shiftRight X i % 2 = 1) ↔ X.testBit i = true := by
    rw [shr_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp
  unfold flag; simp only [this]
theorem no_bit {X : ℕ} (h : Lt X) (y : ℕ) : (Nat.xor (Nat.mul F 1) X).testBit y = (decide (y < 32) && !X.testBit y) := by
  rw [xor_eq, Nat.testBit_xor, show Nat.mul F 1 = F from rfl, F_bit]
  by_cases k : y < 32
  · simp [k]
  · have : X.testBit y = false := by by_contra l; exact k (h.bit (by simpa using l))
    simp [k, this]
theorem no_lt (X : ℕ) (h : Lt X) : Lt (Nat.xor (Nat.mul F 1) X) := Nat.xor_lt_two_pow F_lt h
theorem land_lt {X : ℕ} (h : Lt X) (Y : ℕ) : Lt (Nat.land X Y) := lt_of_le_of_lt Nat.and_le_left h
theorem land_lt' {Y : ℕ} (h : Lt Y) (X : ℕ) : Lt (Nat.land X Y) := lt_of_le_of_lt Nat.and_le_right h
theorem lor_lt {X Y : ℕ} (h : Lt X) (k : Lt Y) : Lt (Nat.lor X Y) := Nat.or_lt_two_pow h k
theorem xor_lt {X Y : ℕ} (h : Lt X) (k : Lt Y) : Lt (Nat.xor X Y) := Nat.xor_lt_two_pow h k
theorem no_flag (p : Prop) [Decidable p] : Nat.xor (Nat.mul F 1) (flag p) = flag ¬p := by
  unfold flag; by_cases h : p <;> simp [h, xor_eq, show Nat.mul F 1 = F from rfl]

/-- bit 31 of a sum -/
theorem bit31 {Z : ℕ} (h : Z < 2 ^ 32) : Z.testBit 31 = decide (2 ^ 31 ≤ Z) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  congr 1
  apply propext; omega
theorem flag_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : flag p = flag q := by unfold flag; simp only [h]
/-- a number below `2 ^ 31` is not zero -/
theorem nz_aux {a : ℕ} (h : a < 2 ^ 31) : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add a (Nat.mul LOW 1)) 31) 1) = flag (a ≠ 0) := by
  have e : Nat.add a (Nat.mul LOW 1) = a + (2 ^ 31 - 1) := by rw [← LOW_eq]; exact congrArg (a + ·) (Nat.mul_one LOW)
  rw [sp_eq, e, bit31 (by omega)]
  refine flag_congr ?_
  rw [decide_eq_true_iff]; omega
theorem half (X : ℕ) : Nat.shiftRight X 1 = X / 2 := by rw [shr_eq, Nat.shiftRight_eq_div_pow, pow_one]
theorem half_lt {X : ℕ} (h : Lt X) : X / 2 < 2 ^ 31 := by unfold Lt at h; omega
/-- `nz 1 X`: is there an element of the set, not counting the bit 0 -/
theorem nz_eq {X : ℕ} (h : Lt X) : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW 1)) 31) 1) = flag (∃ y, 1 ≤ y ∧ X.testBit y = true) := by
  rw [half, nz_aux (half_lt h)]
  refine flag_congr ⟨fun k => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := Nat.exists_testBit_of_ne_zero k
    exact ⟨y + 1, by omega, by rw [Nat.testBit_succ]; exact hy⟩
  · rintro ⟨y, h1, h2⟩ k
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h1
    rw [Nat.testBit_succ, k] at h2; simp at h2
theorem gt_eq {X c : ℕ} (hX : X < 2 ^ 31) (hc : c < 2 ^ 31) : gt 1 X c = flag (c < X) := by
  unfold gt
  have e : Nat.add X (Nat.mul (Nat.sub LOW c) 1) = X + (2 ^ 31 - 1 - c) := by rw [← LOW_eq]; exact congrArg (X + ·) (Nat.mul_one _)
  rw [sp_eq, e, bit31 (by omega)]
  refine flag_congr ?_
  rw [decide_eq_true_iff]; omega
/-- without the lowest element -/
theorem pred_bits {a : ℕ} (h : a ≠ 0) : ∃ y, a.testBit y = true ∧ (∀ z < y, a.testBit z = false) ∧ ∀ z, (a &&& (a - 1)).testBit z = (decide (y < z) && a.testBit z) := by
  obtain ⟨y, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd h
  obtain ⟨k, rfl⟩ := hm
  have b : ∀ z, (2 ^ y * (2 * k + 1)).testBit z = (decide (y ≤ z) && (2 * k + 1).testBit (z - y)) := fun z => by rw [Nat.testBit_two_pow_mul]
  have e : 2 ^ y * (2 * k + 1) - 1 = 2 ^ y * (2 * k) + (2 ^ y - 1) := by have := Nat.two_pow_pos y; rw [mul_add, mul_one]; omega
  refine ⟨y, by rw [b]; simp, fun z hz => by rw [b]; simp; omega, fun z => ?_⟩
  rw [Nat.testBit_and, e, Nat.testBit_two_pow_mul_add _ (by have := Nat.two_pow_pos y; omega), b]
  rcases lt_trichotomy z y with hz | rfl | hz
  · simp [hz, show ¬y ≤ z by omega]
  · simp
  · obtain ⟨j, hj⟩ : ∃ j, z - y = j + 1 := ⟨z - y - 1, by omega⟩
    rw [if_neg (by omega), hj]
    have : (2 * k).testBit (j + 1) = (2 * k + 1).testBit (j + 1) := by rw [Nat.testBit_succ, Nat.testBit_succ]; congr 1; omega
    rw [this]; simp [hz, hz.le]
/-- `two 1 X`: at least two elements -/
theorem two_eq {X : ℕ} (h : Lt X) : two 1 X = flag (∃ y z, 1 ≤ y ∧ y < z ∧ X.testBit y = true ∧ X.testBit z = true) := by
  have ha := half_lt h
  have e1 : Nat.sub (Nat.add (Nat.shiftRight X 1) (Nat.mul 0x80000000 1)) 1 = X / 2 + 2 ^ 31 - 1 := by rw [half]; rfl
  have key : Nat.land (Nat.shiftRight X 1) (Nat.sub (Nat.add (Nat.shiftRight X 1) (Nat.mul 0x80000000 1)) 1) = X / 2 &&& (X / 2 - 1) := by
    rw [e1, half, land_eq]
    rcases eq_or_ne (X / 2) 0 with k | k
    · rw [k]; simp
    have : X / 2 + 2 ^ 31 - 1 = 2 ^ 31 * 1 + (X / 2 - 1) := by omega
    rw [this]
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_two_pow_mul_add _ (by omega)]
    split_ifs with hi
    · rfl
    · rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  unfold two
  rw [key, nz_aux (lt_of_le_of_lt Nat.and_le_left ha)]
  refine flag_congr ⟨fun k => ?_, ?_⟩
  · have k0 : X / 2 ≠ 0 := fun h => k (by rw [h]; simp)
    obtain ⟨y, h1, -, h3⟩ := pred_bits k0
    obtain ⟨z, hz⟩ := Nat.exists_testBit_of_ne_zero k
    rw [h3] at hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨y + 1, z + 1, by omega, by omega, by rw [Nat.testBit_succ]; exact h1, by rw [Nat.testBit_succ]; exact hz.2⟩
  · rintro ⟨y, z, h1, h2, h3, h4⟩ k
    obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' h1
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ z by omega)
    rw [Nat.testBit_succ] at h3 h4
    have k0 : X / 2 ≠ 0 := fun h => by rw [h] at h3; simp at h3
    obtain ⟨w, -, l, h5⟩ := pred_bits k0
    have : w ≤ y := by by_contra c; rw [l y (by omega)] at h3; exact absurd h3 (by simp)
    have := h5 z
    rw [k, h4] at this
    simp at this; omega

/-! ## Unions -/
theorem orN_zero (f : ℕ → ℕ) : orN f 0 = 0 := rfl
theorem orN_succ (f : ℕ → ℕ) (n : ℕ) : orN f (n + 1) = Nat.lor (orN f n) (f n) := rfl
theorem orN_bit (f : ℕ → ℕ) (n y : ℕ) : (orN f n).testBit y = true ↔ ∃ i < n, (f i).testBit y = true := by
  induction n with
  | zero => simp [orN_zero]
  | succ n ih =>
    rw [orN_succ, lor_eq, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, h, k⟩ | k)
      · exact ⟨i, by omega, k⟩
      · exact ⟨n, by omega, k⟩
    · rintro ⟨i, h, k⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with h | rfl
      · exact Or.inl ⟨i, h, k⟩
      · exact Or.inr k
theorem orN_lt {f : ℕ → ℕ} {n : ℕ} (h : ∀ i < n, Lt (f i)) : Lt (orN f n) := lt_of_bit fun y hy => by
  obtain ⟨i, hi, k⟩ := (orN_bit f n y).mp hy; exact (h i hi).bit k
theorem selU_succ (U : ℕ) (f : ℕ → ℕ) (X n : ℕ) : selU U 1 f X (n + 1) = if U.testBit n = true then Nat.lor (selU U 1 f X n) (Nat.land (f n) (flag (X.testBit n = true))) else selU U 1 f X n := by
  show @Bool.rec (fun _ => ℕ) (Nat.lor (selU U 1 f X n) _) (selU U 1 f X n) (Nat.beq (Nat.land (Nat.shiftRight U n) 1) 0) = _
  rw [sp_eq]
  have : Nat.land (Nat.shiftRight U n) 1 = if U.testBit n = true then 1 else 0 := by
    rw [land_eq, shr_eq, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
    rcases Nat.mod_two_eq_zero_or_one (U / 2 ^ n) with h | h <;> simp [h]
  rw [this]; split_ifs <;> rfl
/-- **`selU`** for a set with one label -/
theorem selU_one {U n x : ℕ} {f : ℕ → ℕ} (hx : x < n) (hU : U.testBit x = true) (hf : Lt (f x)) : selU U 1 f (2 ^ x) n = f x := by
  have one : ∀ i, (2 ^ x).testBit i = true ↔ x = i := fun i => by rw [Nat.testBit_two_pow]; simp
  have low : ∀ m ≤ x, selU U 1 f (2 ^ x) m = 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm; rw [selU_succ, ih (by omega)]
      have : flag ((2 ^ x).testBit m = true) = 0 := by unfold flag; rw [if_neg]; rw [one]; omega
      rw [this]; split_ifs <;> simp [land_eq, lor_eq]
  have at' : selU U 1 f (2 ^ x) (x + 1) = f x := by
    rw [selU_succ, low x le_rfl, if_pos hU]
    have : flag ((2 ^ x).testBit x = true) = F := by unfold flag; rw [if_pos]; rw [one]
    rw [this, lor_eq, land_eq, Nat.zero_or, F_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hf]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hx
  induction k with
  | zero => exact at'
  | succ k ih =>
    rw [show x + 1 + (k + 1) = (x + 1 + k) + 1 by ring, selU_succ, ih (by omega)]
    have : flag ((2 ^ x).testBit (x + 1 + k) = true) = 0 := by unfold flag; rw [if_neg]; rw [one]; omega
    rw [this]; split_ifs <;> simp [land_eq, lor_eq]
theorem selU_zero (U n : ℕ) (f : ℕ → ℕ) : selU U 1 f 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selU_succ, ih]; have : flag ((0 : ℕ).testBit n = true) = 0 := by unfold flag; simp
                 rw [this]; split_ifs <;> simp [land_eq, lor_eq]

/-- the lowest byte is taken apart -/
theorem land_byte {y m : ℕ} (z M : ℕ) (hy : y < 256) (hm : m < 256) : (y + 256 * z) &&& (m + 256 * M) = (y &&& m) + 256 * (z &&& M) := by
  have h : ∀ {a : ℕ} (b i : ℕ), a < 2 ^ 8 → (a + 2 ^ 8 * b).testBit i = if i < 8 then a.testBit i else b.testBit (i - 8) := fun b i h => by
    rw [add_comm, Nat.testBit_two_pow_mul_add _ h]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_and, h _ _ hy, h _ _ hm, h _ _ (lt_of_le_of_lt Nat.and_le_left hy)]
  split_ifs <;> rw [Nat.testBit_and]
/-- the number with the bytes `m` -/
def rp (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => m + 256 * rp m n
/-- the number of the elements of the bytes -/
def bcnt (y : ℕ) : ℕ := (y.testBit 0).toNat + (y.testBit 1).toNat + (y.testBit 2).toNat + (y.testBit 3).toNat + (y.testBit 4).toNat + (y.testBit 5).toNat + (y.testBit 6).toNat + (y.testBit 7).toNat
def bcn : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => bcnt (x % 256) + 256 * bcn n (x / 256)
def st1 (x M : ℕ) : ℕ := x - ((x / 2) &&& M)
def st2 (a M : ℕ) : ℕ := (a &&& M) + ((a / 4) &&& M)
def st3 (b M : ℕ) : ℕ := (b + b / 16) &&& M
theorem st1_byte : ∀ y < 256, ∀ e < 2, (y / 2 + 128 * e) &&& 0x55 = (y / 2) &&& 0x55 := by decide +kernel
theorem st2_byte : ∀ y < 256, ∀ e < 4, (y / 4 + 64 * e) &&& 0x33 = (y / 4) &&& 0x33 := by decide +kernel
theorem st3_byte : ∀ y < 256, ∀ e ≤ 4, let b := st2 (st1 y 0x55) 0x33; b + b / 16 + 16 * e < 256 ∧ b % 16 ≤ 4 ∧ b < 256 ∧ (b + b / 16 + 16 * e) &&& 15 = bcnt y := by decide +kernel
theorem st1_step {y : ℕ} (z M : ℕ) (hy : y < 256) : st1 (y + 256 * z) (0x55 + 256 * M) = st1 y 0x55 + 256 * st1 z M := by
  have e : (y + 256 * z) / 2 = (y / 2 + 128 * (z % 2)) + 256 * (z / 2) := by omega
  unfold st1
  rw [e, land_byte _ _ (by omega) (by norm_num), st1_byte y hy _ (Nat.mod_lt _ (by norm_num))]
  have h1 : (y / 2) &&& 0x55 ≤ y / 2 := Nat.and_le_left
  have h2 : (z / 2) &&& M ≤ z / 2 := Nat.and_le_left
  omega
theorem st2_step {y : ℕ} (z M : ℕ) (hy : y < 256) : st2 (y + 256 * z) (0x33 + 256 * M) = st2 y 0x33 + 256 * st2 z M := by
  have e : (y + 256 * z) / 4 = (y / 4 + 64 * (z % 4)) + 256 * (z / 4) := by omega
  unfold st2
  rw [e, land_byte _ _ hy (by norm_num), land_byte _ _ (show y / 4 + 64 * (z % 4) < 256 by omega) (by norm_num), st2_byte y hy _ (Nat.mod_lt _ (by norm_num))]
  ring
theorem st_all (n : ℕ) : ∀ x, st3 (st2 (st1 x (rp 0x55 n)) (rp 0x33 n)) (rp 15 n) = bcn n x ∧ st2 (st1 x (rp 0x55 n)) (rp 0x33 n) % 16 ≤ 4 := by
  induction n with
  | zero => intro x; simp [rp, st1, st2, st3, bcn]
  | succ n ih =>
    intro x
    obtain ⟨i1, i2⟩ := ih (x / 256)
    have hy : x % 256 < 256 := Nat.mod_lt _ (by norm_num)
    have ex : x = x % 256 + 256 * (x / 256) := by omega
    have l1 : st1 (x % 256) 0x55 < 256 := lt_of_le_of_lt (Nat.sub_le _ _) hy
    have e1 : st1 x (rp 0x55 (n + 1)) = st1 (x % 256) 0x55 + 256 * st1 (x / 256) (rp 0x55 n) := by
      conv_lhs => rw [ex]
      exact st1_step _ _ hy
    set b1 := st2 (st1 (x / 256) (rp 0x55 n)) (rp 0x33 n) with hb1
    have e2 : st2 (st1 x (rp 0x55 (n + 1))) (rp 0x33 (n + 1)) = st2 (st1 (x % 256) 0x55) 0x33 + 256 * b1 := by rw [e1]; exact st2_step _ _ l1
    obtain ⟨b1', b2, b3, b4⟩ := st3_byte _ hy (b1 % 16) i2
    rw [e2]
    set b0 := st2 (st1 (x % 256) 0x55) 0x33
    refine ⟨?_, by omega⟩
    have e3 : b0 + 256 * b1 + (b0 + 256 * b1) / 16 = (b0 + b0 / 16 + 16 * (b1 % 16)) + 256 * (b1 + b1 / 16) := by omega
    show (b0 + 256 * b1 + (b0 + 256 * b1) / 16) &&& (15 + 256 * rp 15 n) = _
    rw [e3, land_byte _ _ b1' (by norm_num), b4]
    show _ + 256 * st3 b1 (rp 15 n) = _
    rw [i1]; rfl
theorem bcnt_le (y : ℕ) : bcnt y ≤ 8 := by
  unfold bcnt
  have h : ∀ b : Bool, b.toNat ≤ 1 := by decide
  have := h (y.testBit 0); have := h (y.testBit 1); have := h (y.testBit 2); have := h (y.testBit 3)
  have := h (y.testBit 4); have := h (y.testBit 5); have := h (y.testBit 6); have := h (y.testBit 7); omega
theorem pop_bcn (X : ℕ) : pop 1 X = bcnt (X % 256) + bcnt (X / 256 % 256) + bcnt (X / 65536 % 256) + bcnt (X / 16777216 % 256) := by
  have e : pop 1 X = let c := st3 (st2 (st1 X (rp 0x55 4)) (rp 0x33 4)) (rp 15 4); (c + c / 256 + (c + c / 256) / 65536) &&& 63 := by
    have s : ∀ a b, Nat.shiftRight a b = a / 2 ^ b := fun a b => Nat.shiftRight_eq_div_pow a b
    unfold pop pop2 pop3
    simp only [s, land_eq]
    rfl
  have l1 := bcnt_le (X % 256); have l2 := bcnt_le (X / 256 % 256); have l3 := bcnt_le (X / 65536 % 256); have l4 := bcnt_le (X / 16777216 % 256)
  rw [e, (st_all 4 X).1]
  have d1 : X / 256 / 256 = X / 65536 := by rw [Nat.div_div_eq_div_mul]
  have d2 : X / 65536 / 256 = X / 16777216 := by rw [Nat.div_div_eq_div_mul]
  simp only [bcn, d1, d2]
  rw [show (63 : ℕ) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  generalize bcnt (X % 256) = a at *
  generalize bcnt (X / 256 % 256) = b at *
  generalize bcnt (X / 65536 % 256) = c at *
  generalize bcnt (X / 16777216 % 256) = d at *
  have q1 : (a + 256 * (b + 256 * (c + 256 * (d + 256 * 0)))) / 256 = b + 256 * (c + 256 * d) := by omega
  rw [q1]
  have q2 : (a + 256 * (b + 256 * (c + 256 * (d + 256 * 0))) + (b + 256 * (c + 256 * d))) / 65536 = (c + d) + 256 * d := by omega
  rw [q2]
  omega
/-- **the number of elements** -/
theorem pop_card {X : ℕ} (h : Lt X) : pop 1 X = ((range 32).filter fun i => X.testBit i = true).card := by
  rw [pop_bcn X, card_filter]
  have b : ∀ k, bcnt (X / 2 ^ k % 256) = ∑ i ∈ range 8, if X.testBit (k + i) = true then 1 else 0 := fun k => by
    have t : ∀ i < 8, (X / 2 ^ k % 256).testBit i = X.testBit (k + i) := fun i hi => by
      rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]; simp [hi, add_comm]
    have c : ∀ b : Bool, b.toNat = if b = true then 1 else 0 := by decide
    unfold bcnt
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, c]
    rw [t 0 (by norm_num), t 1 (by norm_num), t 2 (by norm_num), t 3 (by norm_num), t 4 (by norm_num), t 5 (by norm_num), t 6 (by norm_num), t 7 (by norm_num)]
  have b0 := b 0; have b1 := b 8; have b2 := b 16; have b3 := b 24
  rw [show X / 2 ^ 0 = X by simp] at b0
  rw [show (2 : ℕ) ^ 8 = 256 from rfl] at b1
  rw [show (2 : ℕ) ^ 16 = 65536 from rfl] at b2
  rw [show (2 : ℕ) ^ 24 = 16777216 from rfl] at b3
  rw [b0, b1, b2, b3]
  simp only [sum_range_succ, range_zero, sum_empty, zero_add]
  ring

end Tammes.Lane
