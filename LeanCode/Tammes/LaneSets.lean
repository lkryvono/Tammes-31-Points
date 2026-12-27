module
public import Tammes.LaneBits

/-! # Many lanes of 32 bits: labels, unions of rows, number of elements, labels below a label -/

@[expose] public section
set_option autoImplicit false
namespace Tammes.Lane.B
open CAP (slot slot_lt slot_eq)
open CAP.Lanes (bt bt_slot slot_testBit nib)
variable {L l j : ℕ}

/-! ## A label as a set -/

/-- One stage: `Z` has all bits of a lane, or none. -/
theorem bt_oh1' {Z S i : ℕ} (hl : l < L) (hj : j < 32) :
    bt 32 (Nat.land S (Nat.xor (Nat.mul (pat i) (ones L)) Z)) l j = (bt 32 S l j && ((pat i).testBit j ^^ bt 32 Z l j)) := by
  have h : pat i < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
  rw [CAP.Lanes.bt_land, CAP.Lanes.bt_xor, bt_con h hl hj]

theorem pat_bits : ∀ j, j < 32 → (pat 0).testBit j = Nat.testBit 1431655765 j ∧ (pat 1).testBit j = Nat.testBit 858993459 j ∧
    (pat 2).testBit j = Nat.testBit 252645135 j ∧ (pat 3).testBit j = Nat.testBit 16711935 j ∧ (pat 4).testBit j = Nat.testBit 65535 j := by
  decide +kernel

theorem start_bits : ∀ j, j < 32 → Nat.testBit 0xfffffffe j = !decide (j = 0) := by decide +kernel

/-- Five stages from the full set: the set of the label with these bits, and no label for 0. -/
theorem five {b0 b1 b2 b3 b4 : Bool} (hj : j < 32) :
    (((((Nat.testBit 0xfffffffe j && ((pat 0).testBit j ^^ b0)) && ((pat 1).testBit j ^^ b1)) && ((pat 2).testBit j ^^ b2)) && ((pat 3).testBit j ^^ b3)) &&
      ((pat 4).testBit j ^^ b4)) = (!decide (j = 0) && decide (j = 0 + 2 ^ 0 * b0.toNat + 2 ^ 1 * b1.toNat + 2 ^ 2 * b2.toNat + 2 ^ 3 * b3.toNat + 2 ^ 4 * b4.toNat)) := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := pat_bits j hj
  rw [← CAP.Lanes.oh_bits' b0 b1 b2 b3 b4 j hj, start_bits j hj, h0, h1, h2, h3, h4]
  simp only [Bool.true_and, Bool.and_assoc]

/-- The set of the label in the bits `b .. b + 4`. -/
theorem bt_oh {D b : ℕ} (hl : l < L) (hb : b + 5 ≤ 32) (hj : j < 32) : bt 32 (oh (ones L) D b) l j = (!decide (j = 0) && decide (j = nib 32 5 D l b)) := by
  have hs : ∀ i, i < 5 → bt 32 (Nat.mul F (Nat.land (Nat.shiftRight D (Nat.add b i)) (ones L))) l j = bt 32 D l (b + i) :=
    fun i hi => bt_sp hl (show b + i < 32 by omega) hj
  show bt 32 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land _ _) _) _) _) _) l j = _
  rw [bt_oh1' hl hj, bt_oh1' hl hj, bt_oh1' hl hj, bt_oh1' hl hj, bt_oh1' hl hj, bt_con (by decide) hl hj]
  have h0 := hs 0 (by decide); have h1 := hs 1 (by decide); have h2 := hs 2 (by decide); have h3 := hs 3 (by decide); have h4 := hs 4 (by decide)
  rw [h0, h1, h2, h3, h4]
  exact five hj

/-- The same with the five bits given by sets. -/
theorem bt_oh5 {Z0 Z1 Z2 Z3 Z4 : ℕ} {b0 b1 b2 b3 b4 : Bool} (hl : l < L) (hj : j < 32) (h0 : bt 32 Z0 l j = b0) (h1 : bt 32 Z1 l j = b1)
    (h2 : bt 32 Z2 l j = b2) (h3 : bt 32 Z3 l j = b3) (h4 : bt 32 Z4 l j = b4) :
    bt 32 (Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.mul 0xfffffffe (ones L)) (Nat.xor (Nat.mul (pat 4) (ones L)) Z4)) (Nat.xor (Nat.mul (pat 3) (ones L)) Z3))
      (Nat.xor (Nat.mul (pat 2) (ones L)) Z2)) (Nat.xor (Nat.mul (pat 1) (ones L)) Z1)) (Nat.xor (Nat.mul (pat 0) (ones L)) Z0)) l j =
      (!decide (j = 0) && decide (j = 0 + 2 ^ 0 * b0.toNat + 2 ^ 1 * b1.toNat + 2 ^ 2 * b2.toNat + 2 ^ 3 * b3.toNat + 2 ^ 4 * b4.toNat)) := by
  rw [bt_oh1' hl hj, bt_oh1' hl hj, bt_oh1' hl hj, bt_oh1' hl hj, bt_oh1' hl hj, bt_con (by decide) hl hj, h0, h1, h2, h3, h4, ← five hj]
  generalize Nat.testBit 0xfffffffe j = s
  simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

/-! ## Unions of rows -/

theorem bt_orN (f : ℕ → ℕ) (n l j : ℕ) : bt 32 (orN f n) l j = true ↔ ∃ i, i < n ∧ bt 32 (f i) l j = true :=
  CAP.Lanes.bt_orN f n l j

/-- The union of the rows `f i`, `i ∈ X`. -/
theorem bt_sel (f : ℕ → ℕ) (X : ℕ) {n : ℕ} (hn : n ≤ 32) (hl : l < L) (hj : j < 32) :
    bt 32 (sel (ones L) f X n) l j = true ↔ ∃ i, i < n ∧ bt 32 X l i = true ∧ bt 32 (f i) l j = true := by
  unfold sel
  rw [bt_orN]
  refine exists_congr fun i => and_congr_right fun hi => ?_
  rw [CAP.Lanes.bt_land, bt_sp hl (by omega) hj, Bool.and_eq_true, and_comm]

theorem off_eq (U i : ℕ) : Nat.beq (Nat.land (Nat.shiftRight U i) 1) 0 = !U.testBit i := by
  have h : Nat.land (Nat.shiftRight U i) 1 = (U.testBit i).toNat := by
    show (U >>> i) &&& 1 = _
    have h1 := Nat.testBit_zero (U >>> i)
    rw [Nat.testBit_shiftRight, Nat.add_zero] at h1
    rw [Nat.and_one_is_mod, h1]
    rcases Nat.mod_two_eq_zero_or_one (U >>> i) with h | h <;> simp [h]
  rw [h]; cases U.testBit i <;> rfl

/-- The same with the labels of `U` only. -/
theorem bt_selU (U : ℕ) (f : ℕ → ℕ) (X : ℕ) {n : ℕ} (hn : n ≤ 32) (hl : l < L) (hj : j < 32) :
    bt 32 (selU U (ones L) f X n) l j = true ↔ ∃ i, i < n ∧ U.testBit i = true ∧ bt 32 X l i = true ∧ bt 32 (f i) l j = true := by
  induction n with
  | zero => show bt 32 0 l j = true ↔ _; simp
  | succ n ih =>
    have ih := ih (by omega)
    show bt 32 (Bool.rec (motive := fun _ => ℕ) (Nat.lor (selU U (ones L) f X n) (Nat.land (f n) (Nat.mul F (Nat.land (Nat.shiftRight X n) (ones L)))))
      (selU U (ones L) f X n) (Nat.beq (Nat.land (Nat.shiftRight U n) 1) 0)) l j = true ↔ _
    rw [off_eq]
    have key : (∃ i, i < n + 1 ∧ U.testBit i = true ∧ bt 32 X l i = true ∧ bt 32 (f i) l j = true) ↔
        (∃ i, i < n ∧ U.testBit i = true ∧ bt 32 X l i = true ∧ bt 32 (f i) l j = true) ∨ U.testBit n = true ∧ bt 32 X l n = true ∧ bt 32 (f n) l j = true := by
      constructor
      · rintro ⟨i, hi, h⟩
        by_cases e : i = n
        · exact Or.inr (e ▸ h)
        · exact Or.inl ⟨i, by omega, h⟩
      · rintro (⟨i, hi, h⟩ | h)
        · exact ⟨i, by omega, h⟩
        · exact ⟨n, by omega, h⟩
    rw [key, ← ih]
    cases hU : U.testBit n with
    | false => show bt 32 (selU U (ones L) f X n) l j = true ↔ _; simp
    | true =>
      show bt 32 (Nat.lor _ _) l j = true ↔ _
      rw [CAP.Lanes.bt_lor, CAP.Lanes.bt_land, bt_sp hl (by omega) hj, Bool.or_eq_true, Bool.and_eq_true]
      simp [and_comm]

/-! ## Tests on all lanes -/

/-- A number whose first `L` lanes are 0. -/
theorem lanes_zero {X L : ℕ} (h : Nat.beq (Nat.land (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 L)) 1) X) 0 = true) (hl : l < L) : slot 32 X l = 0 := by
  have h1 : (2 ^ (32 * L) - 1) &&& X = 0 := by
    have := Nat.eq_of_beq_eq_true h
    have e : Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 L)) 1 = 2 ^ (32 * L) - 1 := congrArg (· - 1) ((Nat.shiftLeft_eq 1 (32 * L)).trans (Nat.one_mul _))
    rw [e] at this; exact this
  rw [CAP.Lanes.slot_eq_zero]
  intro i hi
  have h2 := congrArg (fun z => z.testBit (32 * l + i)) h1
  have h3 : 32 * l + i < 32 * L := by omega
  show X.testBit (32 * l + i) = false
  simpa [Nat.testBit_and, Nat.testBit_two_pow_sub_one, h3] using h2

/-- No label from `n` on. -/
theorem low_of {U n : ℕ} (h : Nat.beq (Nat.land U (Nat.mul (Nat.land F (Nat.shiftLeft F n)) (ones L))) 0 = true) (hl : l < L) (hj : j < 32)
    (hu : bt 32 U l j = true) : j < n := by
  by_contra hn
  have hc : Nat.land F (Nat.shiftLeft F n) < 2 ^ 32 := lt_of_le_of_lt Nat.and_le_left (by decide)
  have h1 := congrArg (fun z => bt 32 z l j) (Nat.eq_of_beq_eq_true h)
  have h2 : (Nat.land F (Nat.shiftLeft F n)).testBit j = true := by
    show (F &&& F <<< n).testBit j = true
    rw [Nat.testBit_and, Nat.testBit_shiftLeft, F_test hj, F_test (show j - n < 32 by omega)]
    simp [not_lt.mp hn]
  simp only [CAP.Lanes.bt_land, bt_con hc hl hj, h2, hu, CAP.Lanes.bt_zero] at h1
  exact absurd h1 (by decide)

end Tammes.Lane.B
