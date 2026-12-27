module
public import Tammes.LaneBits

/-! # Many lanes of 32 bits: the number of elements, the labels below a label, sums over the lanes -/

@[expose] public section
set_option autoImplicit false
namespace Tammes.Lane.B
open Finset
open CAP (slot slot_lt slot_eq)
open CAP.Lanes (bt bt_slot slot_testBit)
variable {L l j : ℕ}

/-! ## Fields of 2, 4, 8 bits -/

theorem ones_mul_pred (w n : ℕ) (hw : 0 < w) : CAP.ones w n * (2 ^ w - 1) = 2 ^ (w * n) - 1 := by
  rw [CAP.ones_eq w n hw]
  have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have key : ∀ n, CAP.packSum w n (fun _ => 1) * (2 ^ w - 1) + 1 = 2 ^ (w * n) := by
    intro n
    induction n with
    | zero => simp [CAP.packSum]
    | succ n ih =>
      have e : CAP.packSum w (n + 1) (fun _ => 1) = CAP.packSum w n (fun _ => 1) + 1 * 2 ^ (w * n) := by
        simp [CAP.packSum, Finset.sum_range_succ]
      rw [e, Nat.mul_succ, pow_add, one_mul, add_mul]
      generalize CAP.packSum w n (fun _ => 1) * (2 ^ w - 1) = a at ih ⊢
      rw [← ih]
      obtain ⟨c, hc⟩ : ∃ c, 2 ^ w = c + 1 := ⟨2 ^ w - 1, by omega⟩
      rw [hc, Nat.add_sub_cancel]; ring
  have := key n
  omega

/-- A constant in every lane, as a constant in every smaller field. -/
theorem con_small {w k c d : ℕ} (hw : 0 < w) (h : w * k = 32) (hc : c * (2 ^ w - 1) = d * (2 ^ 32 - 1)) : Nat.mul c (ones L) = Nat.mul d (CAP.ones w (k * L)) := by
  have h1 := ones_mul_pred 32 L (by decide)
  have h2 := ones_mul_pred w (k * L) hw
  rw [← ones_eq] at h1
  rw [← mul_assoc, h] at h2
  have h3 : 0 < 2 ^ w - 1 := by have := Nat.one_lt_two_pow hw.ne'; omega
  apply Nat.eq_of_mul_eq_mul_right h3
  show c * ones L * (2 ^ w - 1) = d * CAP.ones w (k * L) * (2 ^ w - 1)
  rw [mul_assoc d, h2, ← h1, mul_right_comm, hc]; ring

theorem slot_lo (w X m : ℕ) : slot (2 * w) X m % 2 ^ w = slot w X (2 * m) := by
  rw [slot_eq, slot_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega)), show 2 * w * m = w * (2 * m) by ring]

/-- The lower part of every field below `n`, and 0 above. -/
theorem slot_mask {w n d A i : ℕ} (hw : 0 < w) (hd : d < 2 ^ w) : slot w (Nat.land A (Nat.mul d (CAP.ones w n))) i = if i < n then Nat.land (slot w A i) d else 0 := by
  rw [CAP.Lanes.slot_land]
  split_ifs with h
  · rw [CAP.Lanes.slot_const hw hd h]
  · have h1 : Nat.mul d (CAP.ones w n) < 2 ^ (w * i) := (CAP.Lanes.con_lt hw hd).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (not_lt.mp h)))
    rw [slot_eq w (Nat.mul d _), Nat.div_eq_of_lt h1, Nat.zero_mod]; exact Nat.and_zero _

theorem land_pow (a k : ℕ) : Nat.land a (2 ^ k - 1) = a % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod a k

theorem land_lt_right {a b n : ℕ} (h : b < n) : Nat.land a b < n := lt_of_le_of_lt Nat.and_le_right h

/-- The bit `k` of `x` as a number. -/
def bitn (x k : ℕ) : ℕ := (x.testBit k).toNat

theorem bitn_le (x k : ℕ) : bitn x k ≤ 1 := Bool.toNat_le _

theorem two_bits : ∀ v, v < 4 → v = (v.testBit 0).toNat + 2 * (v.testBit 1).toNat := by decide

theorem slot2 (x m : ℕ) : slot 2 x m = bitn x (2 * m) + 2 * bitn x (2 * m + 1) := by
  have h := two_bits (slot 2 x m) (slot_lt 2 x m)
  rw [slot_testBit, slot_testBit] at h
  simpa [bitn] using h

theorem pop_a {x m : ℕ} (hm : m < 16 * L) :
    slot 2 (Nat.sub x (Nat.land (Nat.shiftRight x 1) (Nat.mul 0x55555555 (ones L)))) m = bitn x (2 * m) + bitn x (2 * m + 1) := by
  rw [con_small (w := 2) (k := 16) (d := 1) (by decide) (by decide) (by decide), show Nat.mul 1 (CAP.ones 2 (16 * L)) = CAP.ones 2 (16 * L) from Nat.one_mul _]
  have h : ∀ i, i < 16 * L → slot 2 (Nat.land (Nat.shiftRight x 1) (CAP.ones 2 (16 * L))) i = bitn x (2 * i + 1) := fun i hi => by
    rw [CAP.Lanes.slot_one (by decide) hi]
    show (if x.testBit (2 * i + 1) = true then 1 else 0) = _
    unfold bitn; cases x.testBit (2 * i + 1) <;> rfl
  rw [slot_sub (L := 16 * L) (land_lt_right (CAP.Lanes.ones_lt 2 _ (by decide))) hm fun i hi => by rw [h i hi, slot2]; omega, h m hm, slot2]
  omega

theorem pop_b {a : ℕ} (ha : ∀ i, i < 16 * L → slot 2 a i ≤ 2) (m : ℕ) :
    slot 4 (Nat.add (Nat.land a (Nat.mul 0x33333333 (ones L))) (Nat.land (Nat.shiftRight a 2) (Nat.mul 0x33333333 (ones L)))) m =
      if m < 8 * L then slot 2 a (2 * m) + slot 2 a (2 * m + 1) else 0 := by
  rw [con_small (w := 4) (k := 8) (d := 3) (by decide) (by decide) (by decide)]
  have h1 : ∀ i, slot 4 (Nat.land a (Nat.mul 3 (CAP.ones 4 (8 * L)))) i = if i < 8 * L then slot 2 a (2 * i) else 0 := fun i => by
    rw [slot_mask (by decide) (by decide), ← slot_lo 2 a i]; exact if_congr Iff.rfl (land_pow _ 2) rfl
  have h2 : ∀ i, slot 4 (Nat.land (Nat.shiftRight a 2) (Nat.mul 3 (CAP.ones 4 (8 * L)))) i = if i < 8 * L then slot 2 a (2 * i + 1) else 0 := fun i => by
    rw [slot_mask (by decide) (by decide), ← CAP.Lanes.slot_shr 2 a 1 (2 * i), ← slot_lo 2 _ i]; exact if_congr Iff.rfl (land_pow _ 2) rfl
  rw [CAP.Lanes.slot_add, h1, h2]
  · split_ifs <;> rfl
  · intro i _
    rw [h1, h2]
    split_ifs with h
    · have := ha (2 * i) (by omega); have := ha (2 * i + 1) (by omega); omega
    · decide

theorem pop_c {b : ℕ} (hb : ∀ i, slot 4 b i ≤ 4) (m : ℕ) :
    slot 8 (Nat.land (Nat.add b (Nat.shiftRight b 4)) (Nat.mul 0x0f0f0f0f (ones L))) m = if m < 4 * L then slot 4 b (2 * m) + slot 4 b (2 * m + 1) else 0 := by
  rw [con_small (w := 8) (k := 4) (d := 15) (by decide) (by decide) (by decide), slot_mask (by decide) (by decide)]
  refine if_congr Iff.rfl ?_ rfl
  rw [show (15 : ℕ) = 2 ^ 4 - 1 by decide, land_pow, slot_lo 4, CAP.Lanes.slot_add, show Nat.shiftRight b 4 = Nat.shiftRight b (4 * 1) from rfl, CAP.Lanes.slot_shr]
  intro i _
  rw [show Nat.shiftRight b 4 = Nat.shiftRight b (4 * 1) from rfl, CAP.Lanes.slot_shr]
  have := hb i; have := hb (i + 1); omega

theorem slot_pop3 {b : ℕ} (hb : ∀ i, slot 4 b i ≤ 4) (hl : l < L) : slot 32 (pop3 (ones L) b) l = ∑ i ∈ range 8, slot 4 b (8 * l + i) := by
  have hc := pop_c (L := L) hb
  unfold pop3
  show slot 32 (Nat.land (Nat.add (Nat.add _ _) (Nat.shiftRight (Nat.add _ _) 16)) _) l = _
  generalize Nat.land (Nat.add b (Nat.shiftRight b 4)) (Nat.mul 0x0f0f0f0f (ones L)) = c at hc ⊢
  have c8 : ∀ i, slot 8 c i ≤ 8 := fun i => by
    rw [hc]; split_ifs
    · have := hb (2 * i); have := hb (2 * i + 1); omega
    · decide
  have hd : ∀ i, slot 8 (Nat.add c (Nat.shiftRight c 8)) i = slot 8 c i + slot 8 c (i + 1) := fun i => by
    rw [CAP.Lanes.slot_add, show Nat.shiftRight c 8 = Nat.shiftRight c (8 * 1) from rfl, CAP.Lanes.slot_shr]
    intro k _
    rw [show Nat.shiftRight c 8 = Nat.shiftRight c (8 * 1) from rfl, CAP.Lanes.slot_shr]
    have := c8 k; have := c8 (k + 1); omega
  generalize Nat.add c (Nat.shiftRight c 8) = d at hd ⊢
  have he : slot 8 (Nat.add d (Nat.shiftRight d 16)) (4 * l) = slot 8 d (4 * l) + slot 8 d (4 * l + 2) := by
    rw [CAP.Lanes.slot_add, show Nat.shiftRight d 16 = Nat.shiftRight d (8 * 2) from rfl, CAP.Lanes.slot_shr]
    intro k _
    rw [show Nat.shiftRight d 16 = Nat.shiftRight d (8 * 2) from rfl, CAP.Lanes.slot_shr, hd, hd]
    have := c8 k; have := c8 (k + 1); have := c8 (k + 2); have := c8 (k + 2 + 1); omega
  rw [CAP.Lanes.slot_land, slot_con (by decide) hl]
  refine (land_pow _ 6).trans ?_
  have e : slot 32 (Nat.add d (Nat.shiftRight d 16)) l % 2 ^ 8 = slot 8 (Nat.add d (Nat.shiftRight d 16)) (4 * l) := by
    rw [slot_eq, slot_eq, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by decide)), show 32 * l = 8 * (4 * l) by ring]
  have e' : ∀ z : ℕ, z % 2 ^ 6 = z % 2 ^ 8 % 2 ^ 6 := fun z => (Nat.mod_mod_of_dvd z (pow_dvd_pow 2 (by decide))).symm
  rw [e', e, he, hd, hd, hc, hc, hc, hc, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  have s : ∑ i ∈ range 8, slot 4 b (8 * l + i) = slot 4 b (2 * (4 * l)) + slot 4 b (2 * (4 * l) + 1) + (slot 4 b (2 * (4 * l + 1)) + slot 4 b (2 * (4 * l + 1) + 1)) +
      (slot 4 b (2 * (4 * l + 2)) + slot 4 b (2 * (4 * l + 2) + 1) + (slot 4 b (2 * (4 * l + 2 + 1)) + slot 4 b (2 * (4 * l + 2 + 1) + 1))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_add, ← mul_assoc, Nat.reduceMul, add_assoc, Nat.reduceAdd, mul_one, zero_add, add_zero]
  rw [← s]
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt (Finset.sum_le_card_nsmul _ _ 4 fun i _ => hb _) (by simp))

/-- The number of elements. -/
theorem slot_pop (x : ℕ) (hl : l < L) : slot 32 (pop (ones L) x) l = ((range 32).filter fun j => bt 32 x l j = true).card := by
  have ha : ∀ i, i < 16 * L → _ := fun i hi => pop_a (L := L) (x := x) hi
  unfold pop pop2
  generalize Nat.sub x (Nat.land (Nat.shiftRight x 1) (Nat.mul 0x55555555 (ones L))) = a at ha ⊢
  have hb := pop_b (L := L) (a := a) fun i hi => by rw [ha i hi]; have := bitn_le x (2 * i); have := bitn_le x (2 * i + 1); omega
  generalize Nat.add (Nat.land a (Nat.mul 0x33333333 (ones L))) (Nat.land (Nat.shiftRight a 2) (Nat.mul 0x33333333 (ones L))) = b at hb ⊢
  have hc : ∀ i, i < 8 * L → slot 4 b i = bitn x (4 * i) + bitn x (4 * i + 1) + (bitn x (4 * i + 2) + bitn x (4 * i + 3)) := fun i hi => by
    rw [hb, if_pos hi, ha _ (by omega), ha _ (by omega)]
    simp only [Nat.mul_add, ← mul_assoc, Nat.reduceMul, add_assoc, Nat.reduceAdd, mul_one]
  rw [slot_pop3 (fun i => ?_) hl]
  · have h1 : ∑ i ∈ range 8, slot 4 b (8 * l + i) = ∑ i ∈ range 8, (bitn x (4 * (8 * l + i)) + bitn x (4 * (8 * l + i) + 1) + (bitn x (4 * (8 * l + i) + 2) + bitn x (4 * (8 * l + i) + 3))) :=
      Finset.sum_congr rfl fun i hi => hc _ (by have := Finset.mem_range.mp hi; omega)
    have h2 : ((range 32).filter fun j => bt 32 x l j = true).card = ∑ i ∈ range 32, bitn x (32 * l + i) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      show (if x.testBit (32 * l + i) = true then 1 else 0) = _
      unfold bitn; cases x.testBit (32 * l + i) <;> rfl
    rw [h1, h2]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.mul_add, ← mul_assoc, Nat.reduceMul, add_assoc, Nat.reduceAdd, mul_one, zero_add, add_zero, mul_zero]
  · by_cases hi : i < 8 * L
    · rw [hc i hi]
      have := bitn_le x (4 * i); have := bitn_le x (4 * i + 1); have := bitn_le x (4 * i + 2); have := bitn_le x (4 * i + 3); omega
    · rw [hb, if_neg hi]; decide

end Tammes.Lane.B
