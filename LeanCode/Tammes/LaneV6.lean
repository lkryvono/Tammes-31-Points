/- Unchanged copy of CAP.Lanes.Gather of Lean4CAP (commit 6fd1338); only the imports have other names. -/
module

public import Tammes.LaneV7

/-!
# A network that brings any lane to any lane

In one stage a lane keeps its value, or it takes the value of the lane `d` places before it or after it. The control bits are part of the
certificate. Whatever they are, every lane of the result holds the value of one lane of the argument, or zero, and this
lane is the same for all arguments. So a second number that takes the same way tells what has arrived.
-/

@[expose] public section

namespace CAP.Lanes

/-- One stage: the lanes of `A` take the value from below, and those of `B` the value from above. -/
def mv2 (A B s X : Nat) : Nat :=
  Nat.xor (Nat.xor X (Nat.land (Nat.xor X (Nat.shiftLeft X s)) A)) (Nat.land (Nat.xor X (Nat.shiftRight X s)) B)

/-- The network. A stage `(d, c, b)` has the distance `d`; its control bits are the bits `b` and `b + 1` of the numbers `c`. -/
noncomputable def gather (ω O : Nat) (st : List (Nat × Nat × Nat)) (X : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun X => X)
    (fun e _ ih X => ih (mv2 (sp ω O e.2.2 e.2.1) (Nat.land (sp ω O (Nat.succ e.2.2) e.2.1) (no ω O (sp ω O e.2.2 e.2.1))) (Nat.mul ω e.1) X)) st X

open CAP

variable {ω L : ℕ}

theorem slot_sp_all (X i l : ℕ) (hi : i < ω) : slot ω (sp ω (ones ω L) i X) l = if l < L ∧ bt ω X l i = true then full ω else 0 := by
  by_cases hl : l < L
  · rw [slot_sp hl hi]; simp [hl]
  · have hω : 0 < ω := by omega
    rw [if_neg (fun h => hl h.1), slot_eq, Nat.div_eq_of_lt, Nat.zero_mod]
    have h1 : sp ω (ones ω L) i X < 2 ^ (ω * L) := by
      have h2 : Nat.land (Nat.shiftRight X i) (ones ω L) ≤ ones ω L := Nat.and_le_right
      exact lt_of_le_of_lt (Nat.mul_le_mul_left (full ω) h2) (con_lt hω (full_lt ω))
    exact h1.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left ω (not_lt.mp hl)))

theorem land_low {x : ℕ} (h : x < 2 ^ ω) : Nat.land x (full ω) = x := by
  rw [full_eq]
  show x &&& (2 ^ ω - 1) = x
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem slot_mv2 (c b d l : ℕ) (hb : b + 1 < ω) :
    (∃ k, ∀ X, slot ω (mv2 (sp ω (ones ω L) b c) (Nat.land (sp ω (ones ω L) (Nat.succ b) c) (no ω (ones ω L) (sp ω (ones ω L) b c))) (Nat.mul ω d) X) l = slot ω X k) ∨
      ∀ X, slot ω (mv2 (sp ω (ones ω L) b c) (Nat.land (sp ω (ones ω L) (Nat.succ b) c) (no ω (ones ω L) (sp ω (ones ω L) b c))) (Nat.mul ω d) X) l = 0 := by
  have xx : ∀ x y : ℕ, Nat.xor x (Nat.xor x y) = y := fun x y => by
    show x ^^^ (x ^^^ y) = y
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have x0 : ∀ x : ℕ, Nat.xor x 0 = x := Nat.xor_zero
  have hs := slot_sp_all (ω := ω) (L := L) c b l (by omega)
  have hs' := slot_sp_all (ω := ω) (L := L) c (Nat.succ b) l hb
  have e : ∀ X, slot ω (mv2 (sp ω (ones ω L) b c) (Nat.land (sp ω (ones ω L) (Nat.succ b) c) (no ω (ones ω L) (sp ω (ones ω L) b c))) (Nat.mul ω d) X) l =
      Nat.xor (Nat.xor (slot ω X l) (Nat.land (Nat.xor (slot ω X l) (slot ω (Nat.shiftLeft X (ω * d)) l)) (slot ω (sp ω (ones ω L) b c) l)))
        (Nat.land (Nat.xor (slot ω X l) (slot ω X (l + d))) (Nat.land (slot ω (sp ω (ones ω L) (Nat.succ b) c) l) (slot ω (no ω (ones ω L) (sp ω (ones ω L) b c)) l))) := by
    intro X
    unfold mv2
    rw [slot_xor, slot_xor, slot_land, slot_xor, slot_land, slot_xor, slot_land, show Nat.mul ω d = ω * d from rfl, slot_shr]
  have xlt : ∀ X m Y k, Nat.xor (slot ω X m) (slot ω Y k) < 2 ^ ω := fun X m Y k => Nat.xor_lt_two_pow (n := ω) (slot_lt ω X m) (slot_lt ω Y k)
  by_cases h1 : l < L ∧ bt ω c l b = true
  · rw [if_pos h1] at hs
    have hno : slot ω (no ω (ones ω L) (sp ω (ones ω L) b c)) l = 0 := by
      rw [slot_eq_zero]
      intro j hj
      rw [bt_no h1.1 hj, bt_sp h1.1 (by omega) hj, h1.2]; rfl
    by_cases h2 : d ≤ l
    · refine Or.inl ⟨l - d, fun X => ?_⟩
      rw [e, hs, hno, show Nat.land (slot ω (sp ω (ones ω L) (Nat.succ b) c) l) 0 = 0 from Nat.and_zero _, show ∀ y, Nat.land y 0 = 0 from Nat.and_zero, x0,
        land_low (xlt X l _ l), xx, slot_shl, if_pos h2]
    · refine Or.inr fun X => ?_
      rw [e, hs, hno, show Nat.land (slot ω (sp ω (ones ω L) (Nat.succ b) c) l) 0 = 0 from Nat.and_zero _, show ∀ y, Nat.land y 0 = 0 from Nat.and_zero, x0,
        land_low (xlt X l _ l), xx, slot_shl, if_neg h2]
  · rw [if_neg h1] at hs
    by_cases h2 : l < L ∧ bt ω c l (Nat.succ b) = true
    · rw [if_pos h2] at hs'
      have hno : slot ω (no ω (ones ω L) (sp ω (ones ω L) b c)) l = full ω := by
        refine Nat.eq_of_testBit_eq fun j => ?_
        by_cases hj : j < ω
        · rw [bt_slot hj, bt_no h2.1 hj, bt_sp h2.1 (by omega) hj, full_test hj]
          have : bt ω c l b = false := by
            rw [Bool.eq_false_iff]; exact fun h => h1 ⟨h2.1, h⟩
          rw [this]; rfl
        · have hp : 2 ^ ω ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (not_lt.mp hj)
          rw [Nat.testBit_lt_two_pow ((slot_lt ω _ l).trans_le hp), Nat.testBit_lt_two_pow (lt_of_lt_of_le (full_lt ω) hp)]
      refine Or.inl ⟨l + d, fun X => ?_⟩
      rw [e, hs, hs', hno, show ∀ y, Nat.land y 0 = 0 from Nat.and_zero, x0, show Nat.land (full ω) (full ω) = full ω from land_low (full_lt ω), land_low (xlt X l X (l + d)), xx]
    · rw [if_neg h2] at hs'
      refine Or.inl ⟨l, fun X => ?_⟩
      rw [e, hs, hs', show ∀ y, Nat.land y 0 = 0 from Nat.and_zero, x0, show ∀ y, Nat.land 0 y = 0 from Nat.zero_and, show ∀ y, Nat.land y 0 = 0 from Nat.and_zero, x0]

theorem slot_gather : ∀ (st : List (ℕ × ℕ × ℕ)), (∀ e ∈ st, e.2.2 + 1 < ω) → ∀ l,
    (∃ k, ∀ X, slot ω (gather ω (ones ω L) st X) l = slot ω X k) ∨ ∀ X, slot ω (gather ω (ones ω L) st X) l = 0
  | [], _, l => Or.inl ⟨l, fun _ => rfl⟩
  | e :: st, h, l => by
    rcases slot_gather st (fun e' he => h e' (List.mem_cons_of_mem _ he)) l with ⟨k, hk⟩ | h0
    · rcases slot_mv2 (L := L) e.2.1 e.2.2 e.1 k (h e List.mem_cons_self) with ⟨m, hm⟩ | h1
      · exact Or.inl ⟨m, fun X => (hk _).trans (hm X)⟩
      · exact Or.inr fun X => (hk _).trans (h1 X)
    · exact Or.inr fun X => h0 _

end CAP.Lanes
