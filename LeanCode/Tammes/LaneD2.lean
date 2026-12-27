import Tammes.LaneD0
import Tammes.WidePack

/-! # The rows of the records, lane by lane (worker D)

`asm_lane`: the record of the lane `i` that is made from the rows of `2 ^ e` lanes is the record `recS` of the state of this lane alone. -/

set_option autoImplicit false
namespace Tammes.Lane.Rec
open Tammes.Wide

/-! ## The number with 1 in every lane -/
theorem F_val : F = 4294967295 := rfl
def on : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ (32 * n) * 1 + on n
theorem F_on (n : ℕ) : F * on n + 1 = 2 ^ (32 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [on, show 32 * (n + 1) = 32 * n + 32 by ring, pow_add, ← ih]
    simp only [F]; ring
theorem on_lt (n : ℕ) : on n < 2 ^ (32 * n) := by have := F_on n; simp only [F] at this; omega
theorem ones_eq (n : ℕ) : ones n = on n := by
  show (1 <<< (32 * n) - 1) / F = on n
  rw [Nat.one_shiftLeft, ← F_on, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num [F])]
theorem FO_bit (n j : ℕ) : (Nat.mul F (ones n)).testBit j = decide (j < 32 * n) := by
  have : Nat.mul F (ones n) = 2 ^ (32 * n) - 1 := by rw [ones_eq, ← F_on]; rfl
  rw [this, low_bit]
theorem FO_lt (n : ℕ) : Nat.mul F (ones n) < 2 ^ (32 * n) := by have := F_on n; rw [ones_eq]; show F * on n < _; omega
theorem one_bit (x : ℕ) : (1 : ℕ).testBit x = decide (x = 0) := by
  cases x with
  | zero => rfl
  | succ x => rw [Nat.testBit_succ]; simp
theorem ones_bit {n i x : ℕ} (hi : i < n) (hx : x < 32) : (ones n).testBit (32 * i + x) = decide (x = 0) := by
  rw [ones_eq]
  induction n with
  | zero => omega
  | succ n ih =>
    rw [on, Nat.testBit_two_pow_mul_add _ (on_lt n)]
    by_cases h : i < n
    · rw [if_pos (by omega)]; exact ih h
    · obtain rfl : i = n := by omega
      rw [if_neg (by omega), Nat.add_sub_cancel_left, one_bit]
theorem ones_lt (n : ℕ) : ones n < 2 ^ (32 * n) := by rw [ones_eq]; exact on_lt n
theorem ones_one : ones 1 = 1 := by rw [ones_eq]; rfl

/-! ## Lanes -/
theorem ln_bit (i X x : ℕ) : (ln i X).testBit x = (decide (x < 32) && X.testBit (32 * i + x)) := by
  show (X >>> (32 * i) &&& F).testBit x = _
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show F = 2 ^ 32 - 1 by norm_num [F], low_bit, Bool.and_comm]
theorem ln_lt (i X : ℕ) : ln i X < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_right (by norm_num [F])
theorem ln_dig (i X : ℕ) : ln i X = X / (2 ^ 32) ^ i % 2 ^ 32 := by
  show (X >>> (32 * i) &&& F) = _
  rw [show F = 2 ^ 32 - 1 by norm_num [F], Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, pow_mul]
theorem ln_ones {n i : ℕ} (hi : i < n) : ln i (ones n) = 1 := by
  apply Nat.eq_of_testBit_eq; intro x
  rw [ln_bit, one_bit]
  by_cases h : x < 32
  · rw [ones_bit hi h]; simp [h]
  · simp [h]; omega
theorem ln_big {n i X : ℕ} (hX : X < 2 ^ (32 * n)) (hi : n ≤ i) : ln i X = 0 := by
  apply Nat.eq_of_testBit_eq; intro x
  rw [ln_bit, Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
/-- a constant is added in every lane -/
theorem ln_addc' {n X c : ℕ} (hX : ∀ i, ln i X < 2 ^ 31) (hc : c < 2 ^ 31) : (∀ i < n, ln i (Nat.add X (Nat.mul c (ones n))) = ln i X + c) ∧
    (X < 2 ^ (32 * n) → Nat.add X (Nat.mul c (ones n)) < 2 ^ (32 * n)) := by
  have o1 : ∀ p, ln p (ones n) ≤ 1 := fun p => by
    by_cases h : p < n
    · rw [ln_ones h]
    · rw [ln_big (ones_lt n) (by omega)]; norm_num
  have m : ∀ p, ln p (c * ones n) = c * ln p (ones n) := fun p => by
    simp only [ln_dig] at o1 ⊢
    exact dig_mul (by norm_num) (fun p => by have := o1 p; nlinarith) p
  have k : ∀ p, X / (2 ^ 32) ^ p % 2 ^ 32 + (c * ones n) / (2 ^ 32) ^ p % 2 ^ 32 < 2 ^ 32 := fun p => by
    have h1 := hX p; have h2 := o1 p; have h3 := m p
    rw [← ln_dig, ← ln_dig, h3]; nlinarith
  refine ⟨fun i hi => ?_, fun lt => ?_⟩
  · have : ln i (X + c * ones n) = ln i X + ln i (c * ones n) := by simp only [ln_dig]; exact dig_sum k i
    show ln i (X + c * ones n) = _
    rw [this, m, ln_ones hi, mul_one]
  · show X + c * ones n < _
    rw [pow_mul] at lt ⊢
    have p0 : 0 < (2 ^ 32) ^ n := pow_pos (by norm_num) n
    have lt2 : c * ones n < (2 ^ 32) ^ n := by
      have := FO_lt n; rw [pow_mul] at this
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (by rw [F_val]; omega)) this
    have := dig_div k n
    rw [Nat.div_eq_of_lt lt, Nat.div_eq_of_lt lt2] at this
    exact (Nat.div_eq_zero_iff_lt p0).mp this
theorem ln_addc {n i X c : ℕ} (hX : ∀ i, ln i X < 2 ^ 31) (hc : c < 2 ^ 31) (hi : i < n) : ln i (Nat.add X (Nat.mul c (ones n))) = ln i X + c := (ln_addc' hX hc).1 i hi
theorem ln_lt0 (i X : ℕ) : ln i X < 2 ^ (32 * 2 ^ 0) := ln_lt i X
theorem ln_zero {X : ℕ} (h : X < 2 ^ 32) : ln 0 X = X := by rw [ln_dig, pow_zero, Nat.div_one, Nat.mod_eq_of_lt h]

/-! ## Bits of sets become bytes, lanes become blocks -/
theorem spr_bit {e X p c : ℕ} (hX : X < 2 ^ (32 * 2 ^ e)) (hc : c < 8) : (spr e X).testBit (8 * p + c) = true ↔ c = 0 ∧ X.testBit p = true := by
  have e5 : 2 ^ (e + 5) = 32 * 2 ^ e := by rw [pow_add]; ring
  show (spread 1 8 (e + 5) X).testBit _ = true ↔ _
  rw [spread_bit (by norm_num) (by norm_num) (by rwa [one_mul, e5]), e5, show (8 * p + c) % 8 = c by omega, show (8 * p + c) / 8 = p by omega]
  constructor
  · rintro ⟨h1, -, h2⟩
    obtain rfl : c = 0 := by omega
    exact ⟨rfl, by simpa using h2⟩
  · rintro ⟨rfl, h⟩
    refine ⟨by norm_num, ?_, by simpa using h⟩
    have : p < 32 * 2 ^ e := by
      by_contra k
      rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.mp k)))] at h
      exact Bool.false_ne_true h
    omega
theorem wid_bit {e X i j : ℕ} (hX : X < 2 ^ (32 * 2 ^ e)) (hi : i < 2 ^ e) (hj : j < 256) : (wid e X).testBit (256 * i + j) = true ↔ j < 32 ∧ X.testBit (32 * i + j) = true := by
  show (spread 32 256 e X).testBit _ = true ↔ _
  rw [spread_bit (by norm_num) (by norm_num) hX, show (256 * i + j) % 256 = j by omega, show (256 * i + j) / 256 = i by omega]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by omega, h.2⟩⟩
theorem spr_byt {e X : ℕ} (hX : X < 2 ^ (32 * 2 ^ e)) (p : ℕ) : byt (spr e X) p = if X.testBit p then 1 else 0 := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [byt_bit]
  by_cases h : c < 8
  · by_cases k : c = 0
    · subst k
      have := spr_bit (e := e) (p := p) hX h
      by_cases b : X.testBit p = true
      · rw [this.mpr ⟨rfl, b⟩, if_pos b]; rfl
      · rw [if_neg b, Bool.eq_false_iff.mpr fun k => b (this.mp k).2]; rfl
    · have := spr_bit (e := e) (p := p) hX h
      rw [Bool.eq_false_iff.mpr fun j => k (this.mp j).1, Bool.and_false]
      split_ifs
      · rw [one_bit]; simp [k]
      · simp
  · have : ¬c = 0 := by omega
    simp only [h, decide_false, Bool.false_and]
    split_ifs
    · rw [one_bit]; simp [this]
    · simp

/-- the block `i` of `W` is `W'` -/
def Blo (i W W' : ℕ) : Prop := ∀ j < 256, W.testBit (256 * i + j) = W'.testBit j
variable {i W W' X X' : ℕ}
theorem Blo.or (h : Blo i W W') (k : Blo i X X') : Blo i (Nat.lor W X) (Nat.lor W' X') := fun j hj => by
  show (W ||| X).testBit _ = (W' ||| X').testBit _
  rw [Nat.testBit_or, Nat.testBit_or, h j hj, k j hj]
theorem Blo.byt (h : Blo i W W') {x : ℕ} (hx : x < 32) : byt W (32 * i + x) = byt W' x := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [byt_bit, byt_bit]
  by_cases k : c < 8
  · rw [show 8 * (32 * i + x) + c = 256 * i + (8 * x + c) by ring, h _ (by omega)]
  · simp [k]
theorem Blo.of (h : ∀ x < 32, Wide.byt W (32 * i + x) = Wide.byt W' x) : Blo i W W' := fun j hj => by
  have := congrArg (·.testBit (j % 8)) (h (j / 8) (by omega))
  simp only [byt_bit, show j % 8 < 8 by omega, decide_true, Bool.true_and] at this
  rwa [show 8 * (32 * i + j / 8) + j % 8 = 256 * i + j by omega, show 8 * (j / 8) + j % 8 = j by omega] at this
theorem Blo.zero : Blo i 0 0 := fun j _ => by simp

variable {e : ℕ}
theorem spr_blo (hX : X < 2 ^ (32 * 2 ^ e)) : Blo i (spr e X) (spr 0 (ln i X)) := Blo.of fun x hx => by
  rw [spr_byt hX, spr_byt (by simpa using ln_lt i X), ln_bit]; simp [hx]
theorem wid_blo (hX : X < 2 ^ (32 * 2 ^ e)) (hi : i < 2 ^ e) {r k : ℕ} (hv : ∀ i, ln i X < 2 ^ r) (hr : r + k ≤ 256) :
    Blo i (Nat.shiftLeft (wid e X) k) (Nat.shiftLeft (wid 0 (ln i X)) k) := fun j hj => by
  show (wid e X <<< k).testBit _ = (wid 0 (ln i X) <<< k).testBit _
  have b0 : ∀ a < 256, (wid 0 (ln i X)).testBit a = true ↔ a < 32 ∧ X.testBit (32 * i + a) = true := fun a ha => by
    have := wid_bit (e := 0) (i := 0) (j := a) (X := ln i X) (by simpa using ln_lt i X) (by norm_num) ha
    rw [mul_zero, zero_add] at this
    rw [this, mul_zero, zero_add, ln_bit]; simp
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases h : k ≤ j
  · rw [show 256 * i + j - k = 256 * i + (j - k) by omega]
    have h1 : k ≤ 256 * i + j := by omega
    simp only [ge_iff_le, h, h1, decide_true, Bool.true_and]
    rw [Bool.eq_iff_iff, wid_bit hX hi (by omega), b0 _ (by omega)]
  · simp only [ge_iff_le, h, decide_false, Bool.false_and]
    by_cases h1 : k ≤ 256 * i + j
    swap
    · simp [h1]
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    simp only [h1, decide_true, Bool.true_and]
    rw [show 256 * (i + 1) + j - k = 256 * i + (256 + j - k) by omega, Bool.eq_false_iff]
    intro h2
    obtain ⟨h3, h4⟩ := (wid_bit hX (by omega) (by omega)).mp h2
    have := ln_bit i X (256 + j - k)
    rw [h4, Nat.testBit_lt_two_pow ((hv i).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at this
    simp [h3] at this

theorem orN_blo {f g : ℕ → ℕ} {n : ℕ} (h : ∀ k < n, Blo i (f k) (g k)) : Blo i (orN f n) (orN g n) := by
  induction n with
  | zero => exact Blo.zero
  | succ n ih => exact (ih fun k hk => h k (by omega)).or (h n (by omega))
theorem orN_lt {f : ℕ → ℕ} {n M : ℕ} (h : ∀ k < n, f k < 2 ^ M) : orN f n < 2 ^ M := by
  induction n with
  | zero => exact pow_pos (by norm_num) M
  | succ n ih => exact Nat.or_lt_two_pow (ih fun k hk => h k (by omega)) (h n (by omega))

/-! ## The rows -/
/-- all numbers of the state fit into `2 ^ e` lanes -/
structure Fits (e : ℕ) (s : St) : Prop where
  q : ∀ i, s.q i < 2 ^ (32 * 2 ^ e)
  t : ∀ i, s.t i < 2 ^ (32 * 2 ^ e)
  p : ∀ b < 5, ∀ i, s.p b i < 2 ^ (32 * 2 ^ e)
  g : ∀ i ≤ 8, s.g i < 2 ^ (32 * 2 ^ e)
  l : ∀ i < 4, s.l i < 2 ^ (32 * 2 ^ e)
  u : s.u < 2 ^ (32 * 2 ^ e)
  n : ∀ d < 4, ∀ j, ln j (s.n d) < 2 ^ 31
  n' : ∀ d < 4, s.n d < 2 ^ (32 * 2 ^ e)

variable {s : St} {K : Cas} {O y b x c : ℕ}
theorem Fits.ln (h : Fits e s) (i : ℕ) : Fits 0 (s.ln i) where
  q j := ln_lt0 i (s.q j)
  t j := ln_lt0 i (s.t j)
  p b _ j := ln_lt0 i (s.p b j)
  g j _ := ln_lt0 i (s.g j)
  l j _ := ln_lt0 i (s.l j)
  u := ln_lt0 i s.u
  n d hd j := by
    show Lane.ln j (Lane.ln i (s.n d)) < 2 ^ 31
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [ln_zero (ln_lt _ _)]; exact h.n d hd i
    · rw [ln_big (n := 1) (ln_lt i (s.n d)) hj]; norm_num
  n' d _ := ln_lt0 i (s.n d)

/-- bits of a set with one label more: the four rows of the record without case distinctions -/
def rowT (O : ℕ) (s : St) (y : ℕ) : ℕ → ℕ := fun b =>
  if y = 0 then if b = 0 then s.l 1 ||| s.l 3 else if b = 1 then s.l 2 ||| s.l 3 else if b = 2 then O ||| lab s.l else lab s.l
  else if y = 32 then
    if b = 0 then ((s.g 1 &&& ((F * O) ^^^ s.g 2)) ||| (s.g 3 &&& ((F * O) ^^^ s.g 4))) ||| ((s.g 5 &&& ((F * O) ^^^ s.g 6)) ||| s.g 7)
    else if b = 1 then ((s.g 2 &&& ((F * O) ^^^ s.g 3)) ||| (s.g 3 &&& ((F * O) ^^^ s.g 4))) ||| s.g 6
    else if b = 2 then s.g 4 else s.u
  else s.p b y
theorem rowS_eq (O : ℕ) (s : St) (b y : ℕ) : rowS O s b y = rowT O s y b := by
  unfold rowT
  cases y with
  | zero =>
    rw [if_pos rfl]
    rcases b with _ | _ | _ | b
    · rfl
    · rfl
    · rfl
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  | succ y =>
    rw [if_neg (by omega)]
    by_cases h : y + 1 = 32
    · obtain rfl : y = 31 := by omega
      rw [if_pos rfl]
      rcases b with _ | _ | _ | b
      · rfl
      · rfl
      · rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
    · rw [if_neg h]
      have : Nat.beq (y + 1) 32 = false := by rw [nbeq, decide_eq_false_iff_not]; exact h
      show @Bool.rec (fun _ => ℕ) _ _ (Nat.beq (y + 1) 32) = _
      rw [this]
theorem rowS_lt (h : Fits e s) {b : ℕ} (hb : b < 5) (y : ℕ) : rowS (ones (2 ^ e)) s b y < 2 ^ (32 * 2 ^ e) := by
  rw [rowS_eq]; unfold rowT lab
  have g : ∀ j ≤ 8, ∀ k, s.g j &&& (F * ones (2 ^ e) ^^^ s.g k) < 2 ^ (32 * 2 ^ e) := fun j hj k => lt_of_le_of_lt Nat.and_le_left (h.g j hj)
  have l : Nat.lor (Nat.lor (s.l 0) (s.l 1)) (Nat.lor (s.l 2) (s.l 3)) < 2 ^ (32 * 2 ^ e) := Nat.or_lt_two_pow (Nat.or_lt_two_pow (h.l 0 (by norm_num)) (h.l 1 (by norm_num))) (Nat.or_lt_two_pow (h.l 2 (by norm_num)) (h.l 3 (by norm_num)))
  split_ifs
  · exact Nat.or_lt_two_pow (h.l 1 (by norm_num)) (h.l 3 (by norm_num))
  · exact Nat.or_lt_two_pow (h.l 2 (by norm_num)) (h.l 3 (by norm_num))
  · exact Nat.or_lt_two_pow (ones_lt _) l
  · exact l
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (g _ (by norm_num) _) (g _ (by norm_num) _)) (Nat.or_lt_two_pow (g _ (by norm_num) _) (h.g _ (by norm_num)))
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (g _ (by norm_num) _) (g _ (by norm_num) _)) (h.g _ (by norm_num))
  · exact h.g _ (by norm_num)
  · exact h.u
  · exact h.p b hb y
theorem lab_lt (h : Fits e s) : lab s.l < 2 ^ (32 * 2 ^ e) := Nat.or_lt_two_pow (Nat.or_lt_two_pow (h.l 0 (by norm_num)) (h.l 1 (by norm_num))) (Nat.or_lt_two_pow (h.l 2 (by norm_num)) (h.l 3 (by norm_num)))
theorem lab_ln (i : ℕ) : lab (s.ln i).l = Lane.ln i (lab s.l) := by
  apply Nat.eq_of_testBit_eq; intro x
  show (((Lane.ln i (s.l 0) ||| Lane.ln i (s.l 1)) ||| (Lane.ln i (s.l 2) ||| Lane.ln i (s.l 3)))).testBit x = (Lane.ln i ((s.l 0 ||| s.l 1) ||| (s.l 2 ||| s.l 3))).testBit x
  simp only [Nat.testBit_or, ln_bit]; cases decide (x < 32) <;> simp
theorem rowS_ln (hi : i < 2 ^ e) (b y : ℕ) (hx : x < 32) : (rowS (ones (2 ^ e)) s b y).testBit (32 * i + x) = (rowS 1 (s.ln i) b y).testBit x := by
  have fo : (F * ones (2 ^ e)).testBit (32 * i + x) = true := (FO_bit _ _).trans (by simp; omega)
  have fo1 : (F * 1).testBit x = true := by rw [mul_one, show F = 2 ^ 32 - 1 by norm_num [F], low_bit]; simp [hx]
  have o : (ones (2 ^ e)).testBit (32 * i + x) = (1 : ℕ).testBit x := by rw [ones_bit hi hx, one_bit]
  have L : ∀ X, X.testBit (32 * i + x) = (Lane.ln i X).testBit x := fun X => by rw [ln_bit]; simp [hx]
  have lq : (lab s.l).testBit (32 * i + x) = (lab (s.ln i).l).testBit x := by rw [L, lab_ln]
  rw [rowS_eq, rowS_eq]; unfold rowT
  split_ifs <;> (try simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, fo, fo1, o, lq]) <;> first | rfl | (simp only [L]; rfl)

/-- bits of the rows 0 to 32 -/
theorem rowA_bit (hb : ∀ b < 5, rowS O s b y < 2 ^ (32 * 2 ^ e)) {p : ℕ} (hc : c < 8) : (rowA O e s y).testBit (8 * p + c) = true ↔ 3 ≤ c ∧ (rowS O s (c - 3) y).testBit p = true := by
  show (orN _ 5).testBit _ = true ↔ _
  rw [orN_bit]
  have go : ∀ b, (Nat.shiftLeft (spr e (rowS O s b y)) (Nat.add 3 b)).testBit (8 * p + c) = true ↔ 3 + b ≤ 8 * p + c ∧ (spr e (rowS O s b y)).testBit (8 * p + c - (3 + b)) = true := fun b => by
    show (spr e (rowS O s b y) <<< (3 + b)).testBit _ = true ↔ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨b, hb5, h⟩
    obtain ⟨h1, h2⟩ := (go b).mp h
    have := spr_bit (e := e) (X := rowS O s b y) (p := (8 * p + c - (3 + b)) / 8) (c := (8 * p + c - (3 + b)) % 8) (hb b hb5) (by omega)
    rw [Nat.div_add_mod] at this
    obtain ⟨h3, h4⟩ := this.mp h2
    have : c = 3 + b := by omega
    subst this
    refine ⟨by omega, ?_⟩
    rw [show 3 + b - 3 = b by omega]
    rwa [show (8 * p + (3 + b) - (3 + b)) / 8 = p by omega] at h4
  · rintro ⟨h1, h2⟩
    refine ⟨c - 3, by omega, (go _).mpr ⟨by omega, ?_⟩⟩
    rw [show 8 * p + c - (3 + (c - 3)) = 8 * p + 0 by omega]
    exact (spr_bit (hb _ (by omega)) (by norm_num)).mpr ⟨rfl, h2⟩

theorem rowA_blo (h : Fits e s) (hi : i < 2 ^ e) (y : ℕ) : Blo i (rowA (ones (2 ^ e)) e s y) (rowA 1 0 (s.ln i) y) := Blo.of fun x hx => by
  apply Nat.eq_of_testBit_eq; intro c
  rw [byt_bit, byt_bit]
  by_cases hc : c < 8
  · have h1 := (h.ln i)
    have := rowA_bit (e := 0) (s := s.ln i) (O := 1) (y := y) (fun b hb => by have := rowS_lt h1 hb y; rwa [pow_zero, ones_one] at this) (p := x) hc
    rw [show 8 * (32 * i + x) + c = 8 * (32 * i + x) + c from rfl]
    congr 1
    rw [Bool.eq_iff_iff, rowA_bit (fun b hb => rowS_lt h hb y) hc, this, rowS_ln hi _ _ hx]
  · simp [hc]

theorem rowR_a (h : y < 32) : rowR O e K s y = rowA O e s y ||| 0 := by
  have h1 : Nat.blt y 33 = true := by show Nat.ble (y + 1) 33 = true; rw [nble, decide_eq_true_iff]; omega
  have h2 : Nat.beq y 32 = false := by rw [nbeq, decide_eq_false_iff_not]; omega
  unfold rowR; rw [h1, h2]; rfl
theorem rowR_32 : rowR O e K s 32 = rowA O e s 32 ||| Nat.shiftLeft (wid e (pop O s.u)) 3 := rfl
theorem rowR_33 : rowR O e K s 33 = rowM O e s := rfl
theorem rowR_34 : rowR O e K s 34 = wid e O ||| spr e s.u := rfl
theorem rowR_35 : rowR O e K s 35 = orN (fun x => Nat.shiftLeft (wid e (pop O (Nat.land (s.t x) (Nat.xor (Nat.mul F O) (s.q x))))) (Nat.mul 8 x)) 32 := rfl
theorem rowR_36 : rowR O e K s 36 = orN (fun d => Nat.shiftLeft (wid e (Nat.add (s.n d) (Nat.mul (Nat.sub 255 (K.nd d)) O))) (Nat.mul 8 d)) 4 := rfl

/-- the bytes of the room, from the bits of the labels -/
theorem rowM_byt (hu : s.u < 2 ^ (32 * 2 ^ e)) (hl : lab s.l < 2 ^ (32 * 2 ^ e)) (p : ℕ) : byt (rowM O e s) p =
    (199 * if s.u.testBit p then 1 else 0) ||| ((56 * if (lab s.l).testBit p then 1 else 0) + (byt (rowA O e s 32) p &&& (56 * if (lab s.l).testBit p then 1 else 0)) -
      (byt (rowA O e s 0) p &&& (56 * if (lab s.l).testBit p then 1 else 0))) := by
  have k1 : ∀ p, byt (Nat.mul 56 (spr e (lab s.l))) p = 56 * if (lab s.l).testBit p then 1 else 0 := fun p => by
    rw [← spr_byt hl]; exact byt_mul (fun p => by rw [spr_byt hl]; split_ifs <;> norm_num) p
  have k2 : byt (Nat.mul 199 (spr e s.u)) p = 199 * if s.u.testBit p then 1 else 0 := by
    rw [← spr_byt hu]; exact byt_mul (fun p => by rw [spr_byt hu]; split_ifs <;> norm_num) p
  have le : ∀ W p, byt (Nat.land W (Nat.mul 56 (spr e (lab s.l)))) p ≤ 56 * if (lab s.l).testBit p then 1 else 0 := fun W p => by
    rw [← k1]; exact (byt_and W _ p).trans_le Nat.and_le_right
  have s1 : ∀ p, byt (Nat.add (Nat.mul 56 (spr e (lab s.l))) (Nat.land (rowA O e s 32) (Nat.mul 56 (spr e (lab s.l))))) p =
      byt (Nat.mul 56 (spr e (lab s.l))) p + byt (Nat.land (rowA O e s 32) (Nat.mul 56 (spr e (lab s.l)))) p := fun p =>
    byt_sum (fun p => by have := le (rowA O e s 32) p; rw [k1]; split_ifs at this ⊢ <;> omega) p
  show byt (Nat.mul 199 (spr e s.u) ||| (Nat.add _ _ - Nat.land (rowA O e s 0) _)) p = _
  rw [byt_or, k2, byt_dif (fun p => by have := le (rowA O e s 0) p; rw [s1, k1]; omega) p, s1, k1]
  rw [show byt (Nat.land (rowA O e s 32) (Nat.mul 56 (spr e (lab s.l)))) p = _ from byt_and _ _ p, show byt (Nat.land (rowA O e s 0) (Nat.mul 56 (spr e (lab s.l)))) p = _ from byt_and _ _ p, k1]

/-- the number of elements is computed in every lane -/
def PopLn (e : ℕ) : Prop := ∀ X < 2 ^ (32 * 2 ^ e), ∀ i < 2 ^ e, ln i (pop (ones (2 ^ e)) X) = pop 1 (ln i X)
theorem pop_small (O X : ℕ) (i : ℕ) (h : ∀ x, x < 32 → (Nat.mul 63 O).testBit (32 * i + x) = true → x < 6) : ln i (pop O X) < 2 ^ 6 := by
  refine Nat.lt_pow_two_of_testBit _ fun x hx => ?_
  rw [ln_bit]
  by_cases k : x < 32
  swap
  · simp [k]
  simp only [k, decide_true, Bool.true_and]
  unfold pop pop2 pop3
  show (_ &&& Nat.mul 63 O).testBit _ = false
  rw [Nat.testBit_and]
  exact Bool.and_eq_false_iff.mpr (Or.inr (Bool.eq_false_iff.mpr fun l => absurd (h x k l) (by omega)))

/-- **The rows of `2 ^ e` lanes hold the rows of every lane.** -/
theorem rowR_blo (P : PopLn e) (h : Fits e s) (hi : i < 2 ^ e) (hy : y < 37) : Blo i (rowR (ones (2 ^ e)) e K s y) (rowR 1 0 K (s.ln i) y) := by
  have one : ones (2 ^ 0) = 1 := ones_one
  have h1 := h.ln i
  have m63 : ∀ j < 2 ^ e, ln j (Nat.mul 63 (ones (2 ^ e))) = 63 := fun j hj => by
    have := ln_addc (n := 2 ^ e) (i := j) (X := 0) (c := 63) (fun i => by rw [ln_big (n := 0) (by norm_num) (Nat.zero_le _)]; norm_num) (by norm_num) hj
    rw [show Nat.add 0 (Nat.mul 63 (ones (2 ^ e))) = Nat.mul 63 (ones (2 ^ e)) from Nat.zero_add _, ln_big (n := 0) (i := j) (X := 0) (by norm_num) (Nat.zero_le _), zero_add] at this
    exact this
  have b63 : ∀ x, (63 : ℕ).testBit x = true → x < 6 := fun x h => by rw [show 63 = 2 ^ 6 - 1 by norm_num, low_bit] at h; simpa using h
  have pl : ∀ X j, pop (ones (2 ^ e)) X < 2 ^ (32 * 2 ^ e) ∧ ln j (pop (ones (2 ^ e)) X) < 2 ^ 6 := fun X j => by
    have lt : Nat.mul 63 (ones (2 ^ e)) < 2 ^ (32 * 2 ^ e) := by
      have := FO_lt (2 ^ e); refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (by norm_num [F])) this
    have lt2 : pop (ones (2 ^ e)) X < 2 ^ (32 * 2 ^ e) := by unfold pop pop2 pop3; exact lt_of_le_of_lt Nat.and_le_right lt
    refine ⟨lt2, ?_⟩
    by_cases hj : j < 2 ^ e
    · refine pop_small _ _ _ fun x hx k => b63 x ?_
      rw [← m63 j hj, ln_bit, k]; simp [hx]
    · rw [ln_big lt2 (by omega)]; norm_num
  rcases Nat.lt_or_ge y 32 with h32 | h32
  · rw [rowR_a h32, rowR_a h32]; exact (rowA_blo h hi y).or Blo.zero
  obtain rfl | rfl | rfl | rfl | rfl : y = 32 ∨ y = 33 ∨ y = 34 ∨ y = 35 ∨ y = 36 := by omega
  · rw [rowR_32, rowR_32]
    refine (rowA_blo h hi 32).or ?_
    have := wid_blo (k := 3) (r := 6) (pl s.u 0).1 hi (fun j => (pl s.u j).2) (by norm_num)
    rw [P _ h.u _ hi] at this; exact this
  · rw [rowR_33, rowR_33]
    refine Blo.of fun x hx => ?_
    have L : ∀ X, X.testBit (32 * i + x) = (Lane.ln i X).testBit x := fun X => by rw [ln_bit]; simp [hx]
    rw [rowM_byt h.u (lab_lt h), rowM_byt h1.u (lab_lt h1), (rowA_blo h hi 32).byt hx, (rowA_blo h hi 0).byt hx, lab_ln, L, L]; rfl
  · rw [rowR_34, rowR_34]
    have := wid_blo (k := 0) (r := 1) (ones_lt (2 ^ e)) hi (fun j => ?_) (by norm_num)
    · rw [ln_ones hi] at this; exact this.or (spr_blo h.u)
    · by_cases hj : j < 2 ^ e
      · rw [ln_ones hj]; norm_num
      · rw [ln_big (ones_lt _) (by omega)]; norm_num
  · rw [rowR_35, rowR_35]
    refine orN_blo fun x hx => ?_
    have lt : Nat.land (s.t x) (Nat.xor (Nat.mul F (ones (2 ^ e))) (s.q x)) < 2 ^ (32 * 2 ^ e) := lt_of_le_of_lt Nat.and_le_left (h.t x)
    have := wid_blo (k := Nat.mul 8 x) (r := 6) (pl (Nat.land (s.t x) (Nat.xor (Nat.mul F (ones (2 ^ e))) (s.q x))) 0).1 hi (fun j => (pl _ j).2) (by show 6 + 8 * x ≤ 256; omega)
    rw [P _ lt _ hi] at this
    convert this using 4
    apply Nat.eq_of_testBit_eq; intro z
    show (Lane.ln i (s.t x) &&& ((F * 1) ^^^ Lane.ln i (s.q x))).testBit z = (Lane.ln i (s.t x &&& ((F * ones (2 ^ e)) ^^^ s.q x))).testBit z
    have fo : (F * ones (2 ^ e)).testBit (32 * i + z) = decide (32 * i + z < 32 * 2 ^ e) := FO_bit _ _
    rw [Nat.testBit_and, Nat.testBit_xor, mul_one, show F.testBit z = decide (z < 32) by rw [show F = 2 ^ 32 - 1 by norm_num [F], low_bit], ln_bit, ln_bit, ln_bit, Nat.testBit_and, Nat.testBit_xor, fo]
    by_cases hz : z < 32
    · simp [hz, show 32 * i + z < 32 * 2 ^ e by omega]
    · simp [hz]
  · rw [rowR_36, rowR_36]
    refine orN_blo fun d hd => ?_
    have c31 : Nat.sub 255 (K.nd d) < 2 ^ 31 := lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
    have c8 : Nat.sub 255 (K.nd d) ≤ 255 := Nat.sub_le _ _
    have lanes : ∀ j, ln j (Nat.add (s.n d) (Nat.mul (Nat.sub 255 (K.nd d)) (ones (2 ^ e)))) < 2 ^ 32 := fun j => ln_lt _ _
    have lt : Nat.add (s.n d) (Nat.mul (Nat.sub 255 (K.nd d)) (ones (2 ^ e))) < 2 ^ (32 * 2 ^ e) := (ln_addc' (h.n d hd) c31).2 (h.n' d hd)
    have := wid_blo (k := Nat.mul 8 d) (r := 32) lt hi lanes (by show 32 + 8 * d ≤ 256; omega)
    rw [ln_addc (h.n d hd) c31 hi] at this
    convert this using 3
    show Lane.ln i (s.n d) + _ * 1 = _
    rw [mul_one]

/-! ## The record -/
theorem asm_bit (R : ℕ → ℕ) (i J : ℕ) : (asm R i).testBit J = true ↔ J / 256 < 37 ∧ (R (J / 256)).testBit (256 * i + J % 256) = true := by
  show (orN _ 37).testBit J = true ↔ _
  rw [orN_bit]
  have go : ∀ y, (Nat.shiftLeft (Nat.land (Nat.shiftRight (R y) (Nat.mul 256 i)) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.mul 256 y)).testBit J = true ↔
      256 * y ≤ J ∧ J - 256 * y < 256 ∧ (R y).testBit (256 * i + (J - 256 * y)) = true := fun y => by
    show ((R y >>> (256 * i) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) <<< (256 * y)).testBit J = true ↔ _
    rw [show 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff = 2 ^ 256 - 1 by norm_num, Nat.testBit_shiftLeft, Nat.testBit_and, low_bit, Nat.testBit_shiftRight]
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]; tauto
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨h1, h2, h3⟩ := (go y).mp h
    obtain rfl : y = J / 256 := by omega
    exact ⟨hy, by rwa [show J - 256 * (J / 256) = J % 256 by omega] at h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨_, h1, (go _).mpr ⟨by omega, by omega, by rwa [show J - 256 * (J / 256) = J % 256 by omega]⟩⟩

/-- **The record of the lane `i` from the rows of `2 ^ e` lanes is the record of the state of this lane.** -/
theorem asm_lane (P : PopLn e) (h : Fits e s) (hi : i < 2 ^ e) : asm (rowR (ones (2 ^ e)) e K s) i = recS K (s.ln i) := by
  apply Nat.eq_of_testBit_eq; intro J
  unfold recS
  rw [Bool.eq_iff_iff, asm_bit, asm_bit, mul_zero, zero_add]
  refine and_congr_right fun hJ => ?_
  rw [rowR_blo P h hi hJ _ (Nat.mod_lt _ (by norm_num))]

/-- the bytes of the record of one lane -/
theorem recS_byt (hy : y < 37) (hx : x < 32) : byt (recS K s) (32 * y + x) = byt (rowR 1 0 K s y) x := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [byt_bit, byt_bit]
  by_cases hc : c < 8
  · congr 1
    unfold recS
    rw [Bool.eq_iff_iff, asm_bit, mul_zero, zero_add, show (8 * (32 * y + x) + c) / 256 = y by omega, show (8 * (32 * y + x) + c) % 256 = 8 * x + c by omega]
    simp [hy]
  · simp [hc]

/-! ## One lane: values of the bytes -/
theorem byte_of {W p v : ℕ} (hv : v < 256) (h : ∀ c < 8, W.testBit (8 * p + c) = v.testBit c) : byt W p = v := by
  apply Nat.eq_of_testBit_eq; intro c
  rw [byt_bit]
  by_cases hc : c < 8
  · rw [h c hc]; simp [hc]
  · rw [Nat.testBit_lt_two_pow (hv.trans_le (show 256 ≤ 2 ^ c from (show 256 = 2 ^ 8 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [hc]
/-- numbers below 256 at the bytes 0 .. n - 1 -/
theorem orN_byt {f : ℕ → ℕ} {n : ℕ} (hf : ∀ k < n, f k < 256) : byt (orN (fun k => Nat.shiftLeft (f k) (Nat.mul 8 k)) n) x = if x < n then f x else 0 := by
  refine byte_of (by split_ifs with h; exacts [hf x h, by norm_num]) fun c hc => ?_
  have go : ∀ k < n, (Nat.shiftLeft (f k) (Nat.mul 8 k)).testBit (8 * x + c) = true ↔ k = x ∧ (f x).testBit c = true := fun k hk => by
    show (f k <<< (8 * k)).testBit _ = true ↔ _
    rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have : 8 * x + c - 8 * k < 8 := by
        by_contra l
        rw [Nat.testBit_lt_two_pow ((hf k hk).trans_le (show 256 ≤ 2 ^ (8 * x + c - 8 * k) from (show 256 = 2 ^ 8 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)))] at h2
        exact Bool.false_ne_true h2
      obtain rfl : k = x := by omega
      exact ⟨rfl, by rwa [show 8 * k + c - 8 * k = c by omega] at h2⟩
    · rintro ⟨rfl, h⟩
      exact ⟨by omega, by rwa [show 8 * k + c - 8 * k = c by omega]⟩
  rw [Bool.eq_iff_iff, orN_bit]
  split_ifs with h
  · exact ⟨fun ⟨k, hk, a⟩ => ((go k hk).mp a).2, fun a => ⟨x, h, (go x h).mpr ⟨rfl, a⟩⟩⟩
  · simp only [Nat.zero_testBit, Bool.false_eq_true, iff_false]
    rintro ⟨k, hk, a⟩
    exact h (((go k hk).mp a).1 ▸ hk)

/-- a byte of the rows 0 to 32 from the bits of the five sets -/
theorem rowA_byt (h : Fits 0 s) {v : ℕ} (hv : v < 256) (h0 : v % 8 = 0) (hb : ∀ b < 5, (rowT 1 s y b).testBit x = v.testBit (3 + b)) : byt (rowA 1 0 s y) x = v := by
  refine byte_of hv fun c hc => ?_
  have := rowA_bit (e := 0) (s := s) (O := 1) (y := y) (fun b hb => by have := rowS_lt h hb y; rwa [pow_zero, ones_one] at this) (p := x) hc
  rw [Bool.eq_iff_iff, this]
  by_cases h3 : 3 ≤ c
  · have := hb (c - 3) (by omega)
    rw [show 3 + (c - 3) = c by omega] at this
    rw [rowS_eq, this]; simp [h3]
  · have : v.testBit c = false := by
      rw [show v = 2 ^ 3 * (v / 8) by omega, Nat.testBit_two_pow_mul]; simp [h3]
    simp [h3, this]

end Tammes.Lane.Rec
