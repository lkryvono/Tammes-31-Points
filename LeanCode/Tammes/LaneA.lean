import Tammes.LaneK
import Tammes.LaneSets
import Tammes.LaneMove

/-! # The search side by side: one lane of an operation, elementary operations

For every function `f` of `Tammes/LaneK.lean`: the lane `j` of `f (ones L) X ..` is `f 1` of the lanes `j` of `X, ..`. This file has the elementary operations;
the functions of the search are in `Tammes/LaneA2.lean`. Tests for "not empty" and "two elements" need the bit 0 free in all lanes (`Free`). -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B
open CAP.Lanes (bt bt_slot slot_testBit nib)

local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "nz " O:max X:max => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X (nat_lit 1)) (Nat.mul LOW O)) (nat_lit 31)) O)

/-- The operations as functions, so that the rules below find them. -/
def nzf (O X : ℕ) : ℕ := nz O X
def spf (O i X : ℕ) : ℕ := sp O i X
theorem nz_def (O X : ℕ) : nz O X = nzf O X := rfl
theorem sp_def (O i X : ℕ) : sp O i X = spf O i X := rfl

variable {L j : ℕ}

theorem ones_one : ones 1 = 1 := by decide

theorem ln_slot (j X : ℕ) : ln j X = CAP.slot 32 X j := congrArg (Nat.land _) (by decide : F = CAP.mask 32)

theorem ln_lt (j X : ℕ) : ln j X < 2 ^ 32 := by rw [ln_slot]; exact CAP.slot_lt 32 X j

theorem bt_ln {X i : ℕ} (hi : i < 32) : bt 32 (ln j X) 0 i = bt 32 X j i := by
  rw [ln_slot]
  show (CAP.slot 32 X j).testBit (32 * 0 + i) = _
  rw [Nat.mul_zero, Nat.zero_add, bt_slot hi]

theorem tb_ln {X i : ℕ} (hi : i < 32) : (ln j X).testBit i = bt 32 X j i := by rw [← bt_ln hi]; unfold bt; rw [Nat.mul_zero, Nat.zero_add]

/-- The lane of a result is a number below `2 ^ 32` with the same bits. -/
theorem lane_eq {A B : ℕ} (hB : B < 2 ^ 32) (h : ∀ i, i < 32 → bt 32 A j i = bt 32 B 0 i) : ln j A = B := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · rw [tb_ln hi, h i hi]; unfold bt; rw [Nat.mul_zero, Nat.zero_add]
  · have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow ((ln_lt j A).trans_le hp), Nat.testBit_lt_two_pow (hB.trans_le hp)]

theorem ln_one {A : ℕ} (hA : A < 2 ^ 32) : ln 0 A = A := lane_eq hA fun _ _ => rfl

/-! ## Rules -/

theorem ln_land (X Y : ℕ) : ln j (Nat.land X Y) = Nat.land (ln j X) (ln j Y) := by rw [ln_slot, ln_slot, ln_slot, CAP.Lanes.slot_land]
theorem ln_lor (X Y : ℕ) : ln j (Nat.lor X Y) = Nat.lor (ln j X) (ln j Y) := by rw [ln_slot, ln_slot, ln_slot, CAP.Lanes.slot_lor]
theorem ln_xor (X Y : ℕ) : ln j (Nat.xor X Y) = Nat.xor (ln j X) (ln j Y) := by rw [ln_slot, ln_slot, ln_slot, CAP.Lanes.slot_xor]
theorem ln_zero : ln j 0 = 0 := by rw [ln_slot, CAP.Lanes.slot_zero]

theorem ln_con {c : ℕ} (hj : j < L) (hc : c < 2 ^ 32) : ln j (Nat.mul c (ones L)) = Nat.mul c 1 := by
  rw [ln_slot, slot_con hc hj]; exact (Nat.mul_one c).symm

theorem ln_O (hj : j < L) : ln j (ones L) = 1 := by rw [ln_slot, slot_O hj]

/-- the next lane -/
theorem ln_next (X : ℕ) : ln j (Nat.shiftRight X 32) = ln (j + 1) X := by
  rw [ln_slot, ln_slot, show Nat.shiftRight X 32 = Nat.shiftRight X (32 * 1) from rfl, CAP.Lanes.slot_shr]

theorem ln_prev (X : ℕ) : ln j (Nat.shiftLeft X 32) = if 1 ≤ j then ln (j - 1) X else 0 := by
  rw [ln_slot, ln_slot, show Nat.shiftLeft X 32 = Nat.shiftLeft X (32 * 1) from rfl, CAP.Lanes.slot_shl]

theorem mulF_lt (Z : ℕ) : Nat.mul F (Nat.land Z 1) < 2 ^ 32 := by
  have h : Nat.land Z 1 ≤ 1 := Nat.and_le_right
  exact lt_of_le_of_lt (Nat.mul_le_mul_left F h) (by decide)

theorem ln_sp {i : ℕ} (hj : j < L) (hi : i < 32) (X : ℕ) : ln j (spf (ones L) i X) = spf 1 i (ln j X) := by
  refine lane_eq (mulF_lt _) fun b hb => ?_
  have h := bt_sp (L := 1) (l := 0) (X := ln j X) (i := i) (j := b) one_pos hi hb
  rw [ones_one] at h
  show bt 32 (sp (ones L) i X) j b = bt 32 (sp 1 i (ln j X)) 0 b
  rw [h, bt_sp hj hi hb, bt_ln hi]

/-- all bits of a lane if its set is not empty -/
theorem nz_one {y : ℕ} (hy : y < 2 ^ 32) (h0 : y.testBit 0 = false) : nzf 1 y = if y = 0 then 0 else F := by
  have hf : Free y := fun k => by
    show y.testBit (32 * k + 0) = false
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h0
    · exact Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  have e : nzf 1 y = ln 0 (nzf 1 y) := (ln_one (mulF_lt _)).symm
  rw [e]
  refine lane_eq (by split_ifs <;> decide) fun b hb => ?_
  have h := bt_nz (L := 1) (l := 0) (X := y) (j := b) hf one_pos hb
  rw [ones_one] at h
  have h' : CAP.slot 32 y 0 = y := by rw [← ln_slot, ln_one hy]
  rw [h'] at h
  refine Eq.trans (b := decide (y ≠ 0)) h ?_
  by_cases hy0 : y = 0
  · rw [if_pos hy0]; simp [hy0]
  · rw [if_neg hy0]
    have := F_test hb
    show _ = F.testBit (32 * 0 + b)
    rw [Nat.mul_zero, Nat.zero_add, this]; simp [hy0]

theorem Free.ln {X : ℕ} (h : Free X) (j : ℕ) : (ln j X).testBit 0 = false := by rw [tb_ln (by decide)]; exact h j

theorem ln_nz {X : ℕ} (hj : j < L) (hX : Free X) : ln j (nzf (ones L) X) = nzf 1 (ln j X) := by
  rw [nz_one (ln_lt j X) (hX.ln j)]
  refine lane_eq (by split_ifs <;> decide) fun b hb => ?_
  refine Eq.trans (bt_nz hX hj hb) ?_
  rw [← ln_slot]
  by_cases h0 : ln j X = 0
  · rw [if_pos h0]; simp [h0]
  · rw [if_neg h0]
    show _ = F.testBit (32 * 0 + b)
    rw [Nat.mul_zero, Nat.zero_add, F_test hb]; simp [h0]

theorem ln_add {X Y : ℕ} (h : ∀ k, k ≤ j → ln k X + ln k Y < 2 ^ 32) : ln j (Nat.add X Y) = Nat.add (ln j X) (ln j Y) := by
  simp only [ln_slot] at h ⊢
  exact CAP.Lanes.slot_add h

/-- the test for a value above `c` -/
theorem ln_gt {X : ℕ} (c : ℕ) (hj : j < L) (hX : ∀ k, ln k X ≤ LOW) : ln j (gt (ones L) X c) = gt 1 (ln j X) c := by
  have e := LOW_pow
  have hs : Nat.sub LOW c ≤ LOW := Nat.sub_le _ _
  refine lane_eq (mulF_lt _) fun b hb => ?_
  have h1 := bt_carry (L := L) (l := j) (j := b) (A := X) (c := Nat.sub LOW c) (by omega) (fun k _ => by have := hX k; rw [ln_slot] at this; omega) hj hb
  have h2 := bt_carry (L := 1) (l := 0) (j := b) (A := ln j X) (c := Nat.sub LOW c) (by omega)
    (fun k hk => by rw [← ln_slot, show k = 0 by omega, ln_one (ln_lt j X)]; have := hX j; omega) one_pos hb
  rw [ones_one, ← ln_slot, ln_one (ln_lt j X)] at h2
  rw [← ln_slot] at h1
  exact h1.trans h2.symm

theorem free_of_one {y : ℕ} (hy : y < 2 ^ 32) (h0 : y.testBit 0 = false) : Free y := fun k => by
  show y.testBit (32 * k + 0) = false
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact h0
  · exact Nat.testBit_lt_two_pow (hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

theorem Free.ln' {X : ℕ} (h : Free X) (j : ℕ) : Free (Lane.ln j X) := free_of_one (ln_lt j X) (h.ln j)

theorem ln_two {X : ℕ} (hj : j < L) (hX : Free X) : ln j (two (ones L) X) = two 1 (ln j X) := by
  refine lane_eq (mulF_lt _) fun b hb => ?_
  have h := two_iff (L := 1) (l := 0) (j := b) (hX.ln' j) one_pos hb
  rw [ones_one] at h
  rw [Bool.eq_iff_iff, h, two_iff hX hj hb]
  constructor
  · rintro ⟨x, y, h1, h2, h3, h4⟩; exact ⟨x, y, h1, h2, by rw [bt_ln (by omega)]; exact h3, by rw [bt_ln h2]; exact h4⟩
  · rintro ⟨x, y, h1, h2, h3, h4⟩; exact ⟨x, y, h1, h2, by rw [bt_ln (by omega)] at h3; exact h3, by rw [bt_ln h2] at h4; exact h4⟩

theorem land_lt_left {a b n : ℕ} (h : a < n) : Nat.land a b < n := lt_of_le_of_lt Nat.and_le_left h
theorem lor_lt {a b : ℕ} (h : a < 2 ^ 32) (h' : b < 2 ^ 32) : Nat.lor a b < 2 ^ 32 := Nat.or_lt_two_pow h h'

theorem ln_oh {b : ℕ} (hj : j < L) (hb : b + 5 ≤ 32) (D : ℕ) : ln j (oh (ones L) D b) = oh 1 (ln j D) b := by
  refine lane_eq ?_ fun i hi => ?_
  · unfold oh oh1; exact land_lt_left (land_lt_left (land_lt_left (land_lt_left (land_lt_left (by decide)))))
  · have h := bt_oh (L := 1) (l := 0) (D := ln j D) (b := b) (j := i) one_pos hb hi
    rw [ones_one] at h
    rw [h, bt_oh hj hb hi]
    congr 2
    apply propext
    rw [CAP.Lanes.nib_congr (β := 5) (Y := ln j D) (b := 0) fun i h1 h2 => (bt_ln (show i < 32 by omega)).symm]

theorem orN_lt {f : ℕ → ℕ} (h : ∀ i, f i < 2 ^ 32) : ∀ n, orN f n < 2 ^ 32
  | 0 => show 0 < 2 ^ 32 by decide
  | n + 1 => lor_lt (orN_lt h n) (h n)

theorem ln_orN (f : ℕ → ℕ) : ∀ n, ln j (orN f n) = orN (fun i => ln j (f i)) n
  | 0 => ln_zero
  | n + 1 => by show ln j (Nat.lor (orN f n) (f n)) = Nat.lor (orN (fun i => ln j (f i)) n) (ln j (f n)); rw [ln_lor, ln_orN f n]

theorem ln_sel {n : ℕ} (hj : j < L) (hn : n ≤ 32) (f : ℕ → ℕ) (X : ℕ) : ln j (sel (ones L) f X n) = sel 1 (fun i => ln j (f i)) (ln j X) n := by
  refine lane_eq (orN_lt (fun i => land_lt_left (ln_lt j _)) n) fun b hb => ?_
  have h := bt_sel (L := 1) (l := 0) (j := b) (fun i => ln j (f i)) (ln j X) hn one_pos hb
  rw [ones_one] at h
  rw [Bool.eq_iff_iff, h, bt_sel f X hn hj hb]
  exact exists_congr fun i => and_congr_right fun hi => by rw [bt_ln (by omega), bt_ln hb]

theorem selU_lt (U O X : ℕ) {f : ℕ → ℕ} (h : ∀ i, f i < 2 ^ 32) : ∀ n, selU U O f X n < 2 ^ 32
  | 0 => show 0 < 2 ^ 32 by decide
  | n + 1 => by
    show (Bool.rec (motive := fun _ => ℕ) (Nat.lor (selU U O f X n) (Nat.land (f n) (sp O n X))) (selU U O f X n) (Nat.beq (Nat.land (Nat.shiftRight U n) (nat_lit 1)) (nat_lit 0)) : ℕ) < 2 ^ 32
    cases Nat.beq (Nat.land (Nat.shiftRight U n) (nat_lit 1)) (nat_lit 0)
    · exact lor_lt (selU_lt U O X h n) (land_lt_left (h n))
    · exact selU_lt U O X h n

theorem ln_selU {n : ℕ} (hj : j < L) (hn : n ≤ 32) (U : ℕ) (f : ℕ → ℕ) (X : ℕ) : ln j (selU U (ones L) f X n) = selU U 1 (fun i => ln j (f i)) (ln j X) n := by
  refine lane_eq (selU_lt U 1 _ (fun i => ln_lt j _) n) fun b hb => ?_
  have h := bt_selU (L := 1) (l := 0) (j := b) U (fun i => ln j (f i)) (ln j X) hn one_pos hb
  rw [ones_one] at h
  rw [Bool.eq_iff_iff, h, bt_selU U f X hn hj hb]
  exact exists_congr fun i => and_congr_right fun hi => by rw [bt_ln (by omega), bt_ln hb]

theorem ln_pop (hj : j < L) (X : ℕ) : ln j (pop (ones L) X) = pop 1 (ln j X) := by
  have h := slot_pop (L := 1) (l := 0) (ln j X) one_pos
  have hl : pop 1 (ln j X) < 2 ^ 32 := by unfold pop pop2 pop3; exact land_lt_right (by decide)
  rw [ones_one, ← ln_slot, ln_one hl] at h
  rw [h, ln_slot, slot_pop X hj]
  congr 1
  exact Finset.filter_congr fun i hi => by rw [bt_ln (Finset.mem_range.mp hi)]

theorem pop_le (X k : ℕ) : ln k (pop (ones L) X) ≤ 32 := by
  by_cases hk : k < L
  · rw [ln_slot, slot_pop X hk]
    exact (Finset.card_filter_le _ _).trans (by simp)
  · have : pop (ones L) X < 2 ^ (32 * L) := by unfold pop pop2 pop3; exact land_lt_right (con_lt (by decide) L)
    rw [ln_slot, slot_above this (not_lt.mp hk)]; decide

theorem ln_blw {C : ℕ} (hj : j < L) (hC : Free C) (h1 : ∀ a b, a < 32 → b < 32 → bt 32 C j a = true → bt 32 C j b = true → a = b) :
    ln j (blw (ones L) C) = blw 1 (ln j C) := by
  refine lane_eq ?_ fun b hb => ?_
  · unfold blw
    have h : Nat.land (Nat.sub (Nat.lor (Nat.shiftRight (ln j C) 1) (Nat.mul 0x80000000 1)) 1) (Nat.mul LOW 1) < 2 ^ 31 := land_lt_right (by decide)
    show Nat.land (Nat.sub (Nat.lor (Nat.shiftRight (ln j C) 1) (Nat.mul 0x80000000 1)) 1) (Nat.mul LOW 1) <<< 1 < 2 ^ 32
    rw [Nat.shiftLeft_eq]; omega
  · have h := bt_blw (L := 1) (l := 0) (j := b) (hC.ln' j) one_pos hb fun x y hx hy h2 h3 => h1 x y hx hy (by rwa [bt_ln hx] at h2) (by rwa [bt_ln hy] at h3)
    rw [ones_one] at h
    rw [Bool.eq_iff_iff, h, bt_blw hC hj hb h1]
    exact and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi => by rw [bt_ln hi]

end Tammes.Lane.B
