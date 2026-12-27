import Tammes.LaneA3
import Tammes.LaneMove
import Tammes.LaneC1
import Mathlib.Tactic.Positivity

/-! # Prices, first part: the list of pairs is moved as a whole; shifts inside a lane -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

variable {L j : ℕ}

/-! ## Moves of lanes, the same for all numbers -/
theorem mapT_mapT (f g : ℕ → ℕ) (x : Tr) : mapT f (mapT g x) = mapT (fun X => f (g X)) x := rfl
/-- the numbers of `y` are those of `x`, moved in the same way -/
def Mv (x y : Tr) : Prop := ∃ f, Cs f ∧ y = mapT f x
theorem Mv.refl (x : Tr) : Mv x x := ⟨fun X => X, Cs.id, rfl⟩
theorem Mv.map {x y : Tr} (h : Mv x y) {g : ℕ → ℕ} (hg : Cs g) : Mv x (mapT g y) := by
  obtain ⟨f, hf, rfl⟩ := h; exact ⟨_, hg.comp hf, rfl⟩

theorem ms_F (Z L : ℕ) : Ms (Nat.mul F (Nat.land Z (ones L))) := by
  have := ms_mul Z L; exact this
theorem ms_shr' {M : ℕ} (h : Ms M) (k : ℕ) : Ms (Nat.shiftRight M (Nat.shiftLeft 32 k)) := fun l => by
  rw [shl_eq, CAP.Lanes.slot_shr]; exact h _
theorem ms_shl' {M : ℕ} (h : Ms M) (k : ℕ) : Ms (Nat.shiftLeft M (Nat.shiftLeft 32 k)) := fun l => by
  rw [shl_eq, CAP.Lanes.slot_shl]; split_ifs
  · exact h _
  · exact Or.inl rfl
theorem ms_land' {M N : ℕ} (h : Ms M) (k : Ms N) : Ms (Nat.land M N) := fun l => by
  rw [CAP.Lanes.slot_land]
  rcases h l with h | h <;> rcases k l with k | k <;> rw [h, k]
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)
theorem ms_lor' {M N : ℕ} (h : Ms M) (k : Ms N) : Ms (Nat.lor M N) := fun l => by
  have e : CAP.slot 32 (Nat.lor M N) l = Nat.lor (CAP.slot 32 M l) (CAP.slot 32 N l) := by rw [← ln_slot, ← ln_slot, ← ln_slot]; exact ln_lor M N
  rw [e]
  rcases h l with h | h <;> rcases k l with k | k <;> rw [h, k]
  · exact Or.inl (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)
  · exact Or.inr (by decide)

theorem mv_comp (L m : ℕ) (x : Tr) : ∀ (n C : ℕ) (y : Tr), Mv x y → Mv x ((Nat.rec (motive := fun _ => ℕ → Tr → Tr) (fun _ x => x) (fun j ih C x =>
    ih (Nat.lor (Nat.land C (Nat.xor (Nat.mul F (ones L)) (Nat.lor (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L))) (Nat.shiftRight (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L))) (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j))))))
        (Nat.shiftRight (Nat.land C (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L)))) (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j))))
      (mapT (fun X => Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j)))) (Nat.shiftRight (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L))) (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j))))) x)) n) C y : Tr)
  | 0, _, _, h => h
  | n + 1, C, y, h => mv_comp L m x n _ _ (h.map (Cs.dn (ms_shr' (ms_F _ L) _) _))

/-- the masks of the exchange: lanes with an even quotient by `2 ^ k` -/
theorem msk_ms (k : ℕ) : ∀ n, Ms (Nat.rec (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 32 k)) 1) (fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft (Nat.shiftLeft 64 k) i))) n : ℕ)
  | 0 => fun l => by
    show CAP.slot 32 (1 <<< (32 <<< k) - 1) l = 0 ∨ CAP.slot 32 (1 <<< (32 <<< k) - 1) l = F
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq]
    by_cases h : l < 2 ^ k
    · right
      apply Nat.eq_of_testBit_eq; intro i
      rw [← ln_slot]
      show (((2 ^ (32 * 2 ^ k) - 1) >>> (32 * l)) &&& F).testBit i = _
      rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < 32
      · simp only [hi, decide_true, Bool.and_true, decide_eq_true_eq]; omega
      · simp [hi]
    · left
      rw [← ln_slot]
      have h1 : 2 ^ (32 * 2 ^ k) - 1 < 2 ^ (32 * l) := lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide)) (Nat.pow_le_pow_right (by decide) (by omega))
      show ((2 ^ (32 * 2 ^ k) - 1) >>> (32 * l)) &&& F = 0
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h1, Nat.zero_and]
  | n + 1 => by
    have h := msk_ms k n
    refine ms_lor' h ?_
    have e : Nat.shiftLeft (Nat.shiftLeft 64 k) n = Nat.shiftLeft 32 (k + n + 1) := by
      show (64 <<< k) <<< n = 32 <<< (k + n + 1)
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_succ, pow_add]; ring
    rw [e]; exact ms_shl' h _
theorem msk_even (k : ℕ) : ∀ n x, (Nat.rec (Nat.sub (Nat.shiftLeft 1 (Nat.shiftLeft 32 k)) 1) (fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft (Nat.shiftLeft 64 k) i))) n : ℕ).testBit x = true → x / (32 * 2 ^ k) % 2 = 0
  | 0, x, h => by
    have h1 : (1 <<< (32 <<< k) - 1).testBit x = true := h
    rw [Nat.one_shiftLeft, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at h1
    rw [Nat.div_eq_of_lt h1]
  | n + 1, x, h => by
    have h1 : (_ ||| _ <<< ((64 <<< k) <<< n)).testBit x = true := h
    rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases h1 with h1 | ⟨h1, h2⟩
    · exact msk_even k n x h1
    · have h3 := msk_even k n _ h2
      have e : (64 <<< k) <<< n = 32 * 2 ^ k * (2 * 2 ^ n) := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]; ring
      rw [e] at h1 h3
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.add_sub_cancel_left] at h3
      rw [Nat.mul_add_div (by positivity)]; omega

theorem swp_ok (A m k : ℕ) (hA : Ms A) : Cs (swp k (Nat.land A (msk 32 64 m k))) := by
  refine cs_swp (ms_land' hA (msk_ms k _)) fun i => ?_
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  have hb : ∀ i, CAP.slot 32 (Nat.land A (msk 32 64 m k)) i ≠ 0 → i / 2 ^ k % 2 = 0 := fun i hi => by
    have h3 := (ms_land' hA (msk_ms k (Nat.sub m k)) i).resolve_left hi
    have h4 : (CAP.slot 32 (Nat.land A (msk 32 64 m k)) i).testBit 0 = true := by
      have : CAP.slot 32 (Nat.land A (msk 32 64 m k)) i = F := h3
      rw [this]; decide
    rw [CAP.Lanes.slot_land] at h4
    have h5 : (CAP.slot 32 A i &&& CAP.slot 32 (msk 32 64 m k) i).testBit 0 = true := h4
    rw [Nat.testBit_and, Bool.and_eq_true, ← ln_slot _ (msk 32 64 m k)] at h5
    have h6 : (((msk 32 64 m k) >>> (32 * i)) &&& F).testBit 0 = true := h5.2
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_shiftRight] at h6
    have h7 := msk_even k (Nat.sub m k) _ h6.1
    rw [Nat.add_zero, Nat.mul_div_mul_left _ _ (by decide)] at h7; exact h7
  have a := hb _ h1
  have b := hb _ h2
  rw [Nat.add_div_right _ (by positivity)] at b
  omega

theorem mv_ben (L B b : ℕ) (x : Tr) : ∀ (n : ℕ) (y : Tr), Mv x y → Mv x ((Nat.rec (motive := fun _ => Tr → Tr) (fun x => x) (fun k ih x =>
    Nat.rec (motive := fun _ => Tr) (ih (mapT (swp k (Nat.land (Nat.mul F (Nat.land (Nat.shiftRight B k) (ones L))) (msk 32 64 (Nat.pred b) k))) x))
      (fun _ _ => mapT (swp k (Nat.land (Nat.shiftRight (Nat.mul F (Nat.land (Nat.shiftRight B k) (ones L))) (Nat.shiftLeft 32 k)) (msk 32 64 (Nat.pred b) k))) (ih (mapT (swp k (Nat.land (Nat.mul F (Nat.land (Nat.shiftRight B k) (ones L))) (msk 32 64 (Nat.pred b) k))) x))) k) n) y : Tr)
  | 0, _, h => h
  | n + 1, y, h => by
    have h1 := mv_ben L B b x n _ (h.map (swp_ok (Nat.mul F (Nat.land (Nat.shiftRight B n) (ones L))) (Nat.pred b) n (ms_F _ L)))
    cases n with
    | zero => exact h1
    | succ n => exact h1.map (swp_ok _ _ _ (ms_shr' (ms_F _ L) _))

/-- **The list of pairs of a block**: every lane is a lane of the dictionary, the same for the three numbers. -/
theorem pairs_mv (d : Tr) (S : Sd) : Mv d (pairs d S) :=
  mv_ben _ _ _ d _ _ ((mv_comp _ _ d _ _ _ (Mv.refl d)).map ((cs_net _ _ _).comp (Cs.mask (by
    have : Nat.mul F (ones (Nat.shiftLeft 1 S.bb)) = Nat.mul F (Nat.land (ones (Nat.shiftLeft 1 S.bb)) (ones (Nat.shiftLeft 1 S.bb))) := congrArg _ (Nat.and_self _).symm
    rw [this]; exact ms_F _ _))))

/-! ## Shifts inside a lane -/
theorem ln_shr {X k : ℕ} (hk : k ≤ 32) (h : ∀ i, i < k → (ln (j + 1) X).testBit i = false) : ln j (Nat.shiftRight X k) = Nat.shiftRight (ln j X) k := by
  apply Nat.eq_of_testBit_eq; intro i
  show (((X >>> k) >>> (32 * j)) &&& F).testBit i = (((X >>> (32 * j)) &&& F) >>> k).testBit i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight, F_bit, F_bit]
  by_cases h1 : k + i < 32
  · rw [show k + (32 * j + i) = 32 * j + (k + i) by omega]; simp [h1, show i < 32 by omega]
  · by_cases h2 : i < 32
    · have h3 := h (k + i - 32) (by omega)
      have h4 : ((X >>> (32 * (j + 1))) &&& F).testBit (k + i - 32) = false := h3
      rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.and_true, show 32 * (j + 1) + (k + i - 32) = k + (32 * j + i) by omega] at h4
      rw [h4]; simp [h1]
    · simp [h1, h2]
theorem ln_shl {X k : ℕ} (hk : k ≤ 32) (h : ln j X < 2 ^ (32 - k)) (h' : ∀ i, i + 1 = j → ln i X < 2 ^ (32 - k)) : ln j (Nat.shiftLeft X k) = Nat.shiftLeft (ln j X) k := by
  apply Nat.eq_of_testBit_eq; intro i
  show (((X <<< k) >>> (32 * j)) &&& F).testBit i = ((ln j X) <<< k).testBit i
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, F_bit]
  by_cases h1 : i < 32
  · by_cases h2 : k ≤ i
    · have e : (ln j X).testBit (i - k) = X.testBit (32 * j + (i - k)) := by
        show ((X >>> (32 * j)) &&& F).testBit (i - k) = _
        rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.and_true]
      rw [e, show 32 * j + i - k = 32 * j + (i - k) by omega]; simp [h1, h2, show k ≤ 32 * j + i by omega]
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [h2]
      · have h3 := h' (j - 1) (by omega)
        have h4 : (ln (j - 1) X).testBit (32 + i - k) = false := Nat.testBit_lt_two_pow (h3.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
        have h5 : ((X >>> (32 * (j - 1))) &&& F).testBit (32 + i - k) = false := h4
        rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight, decide_eq_true (by omega), Bool.and_true, show 32 * (j - 1) + (32 + i - k) = 32 * j + i - k by omega] at h5
        rw [h5]; simp [h2]
  · have h4 : (ln j X).testBit (i - k) = false := Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h4]; simp [h1]
theorem ln_smul {X : ℕ} : ∀ (c : ℕ), (∀ k, k ≤ j → c * ln k X < 2 ^ 32) → ∀ k, k ≤ j → ln k (Nat.mul c X) = c * ln k X
  | 0, _, k, _ => by rw [show Nat.mul 0 X = 0 from Nat.zero_mul X, ln_zero, Nat.zero_mul]
  | c + 1, h, k, hk => by
    have h1 : ∀ k, k ≤ j → c * ln k X + ln k X < 2 ^ 32 := fun k hk => by have := h k hk; rwa [Nat.succ_mul] at this
    have ih := ln_smul c fun k hk => lt_of_le_of_lt (Nat.le_add_right _ _) (h1 k hk)
    have e : Nat.mul (c + 1) X = Nat.add (Nat.mul c X) X := Nat.succ_mul c X
    rw [e, ln_add (fun i hi => by rw [ih i (by omega)]; exact h1 i (by omega)), ih k hk, Nat.succ_mul]; rfl

end Tammes.Lane.B
