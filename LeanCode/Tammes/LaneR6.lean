import Tammes.LaneR5

/-! # A triangle in one lane: rows that are not used, the empty triangle, sets with one label -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
local notation:max "off " U:max i:max => Nat.beq (Nat.land (Nat.shiftRight U i) (nat_lit 1)) (nat_lit 0)

theorem z_land (a : ℕ) : Nat.land 0 a = 0 := Nat.zero_and a
theorem land_z (a : ℕ) : Nat.land a 0 = 0 := Nat.and_zero a
theorem lor_z (a : ℕ) : Nat.lor a 0 = a := Nat.or_zero a

theorem dis_iff {A y : ℕ} : Nat.land (set1 y) A = 0 ↔ y = 0 ∨ A.testBit y = false := by
  rw [land_zero_iff]
  constructor
  · intro h
    by_cases h0 : y = 0
    · exact Or.inl h0
    · exact Or.inr (h y ((set1_bit y y).mpr ⟨h0, rfl⟩))
  · rintro h i hi
    obtain ⟨h1, rfl⟩ := (set1_bit y i).mp hi
    exact h.resolve_left h1
theorem no_bit' {A : ℕ} (hA : A < 2 ^ 32) (y : ℕ) : (no 1 A).testBit y = (decide (y < 32) && !A.testBit y) := no_bit hA y
theorem sub_iff {A y : ℕ} (hA : A < 2 ^ 32) (hy : y < 32) : Nat.land (set1 y) (no 1 A) = 0 ↔ y = 0 ∨ A.testBit y = true := by
  rw [dis_iff, no_bit' hA]; simp [hy]
theorem lor_land_zero {a b c : ℕ} : Nat.land (Nat.lor a b) c = 0 ↔ Nat.land a c = 0 ∧ Nat.land b c = 0 := by
  show (a ||| b) &&& c = 0 ↔ a &&& c = 0 ∧ b &&& c = 0
  rw [Nat.and_or_distrib_right, Nat.or_eq_zero_iff]

theorem set1_zero : set1 0 = 0 := if_pos rfl

theorem selU_set1 {U n x : ℕ} {f : ℕ → ℕ} (hf : ∀ i, f i < 2 ^ 32) (h : x = 0 ∨ x < n ∧ U.testBit x = true) : selU U 1 f (set1 x) n = if x = 0 then 0 else f x := by
  by_cases h0 : x = 0
  · rw [if_pos h0, h0, set1_zero]; exact selU_zero U n f
  · obtain ⟨h1, h2⟩ := h.resolve_left h0
    rw [if_neg h0, set1_ne h0]; exact selU_one h1 h2 (hf x)

/-- a state of one lane -/
structure Lt' (s : St) : Prop where
  q : ∀ i, s.q i < 2 ^ 32
  t : ∀ i, s.t i < 2 ^ 32
  p : ∀ b i, s.p b i < 2 ^ 32
  g : ∀ i, s.g i < 2 ^ 32
  l : ∀ i, s.l i < 2 ^ 32
  h : ∀ i, s.h i < 2 ^ 32
  u : s.u < 2 ^ 32
  c : s.c < 2 ^ 32
theorem ln_Lt (l : ℕ) (s : St) : Lt' (s.ln l) := ⟨fun _ => ln_lt _ _, fun _ => ln_lt _ _, fun _ _ => ln_lt _ _, fun _ => ln_lt _ _, fun _ => ln_lt _ _, fun _ => ln_lt _ _, ln_lt _ _, ln_lt _ _⟩

/-- a label that is in the slot -/
def Us (U n x : ℕ) : Prop := x = 0 ∨ x < n ∧ U.testBit x = true
theorem Us.full {U n x : ℕ} (hn : n ≤ 32) (h : Us U n x) : Us F 32 x := by
  rcases h with h | h
  · exact Or.inl h
  · exact Or.inr ⟨by omega, F_test (by omega)⟩

theorem filt_more {U n : ℕ} (hn : n ≤ 32) {K : Cas} {s : St} (h : Lt' s) {x y : ℕ} (hx : Us U n x) (hy : Us U n y) :
    filt U 1 ⟨n, K.all, K.nd⟩ s (set1 x) (set1 y) = filS K s x y := by
  have e1 := fun (f : ℕ → ℕ) (hf : ∀ i, f i < 2 ^ 32) => (selU_set1 hf hx).trans (selU_set1 hf (hx.full hn)).symm
  have e2 := fun (f : ℕ → ℕ) (hf : ∀ i, f i < 2 ^ 32) => (selU_set1 hf hy).trans (selU_set1 hf (hy.full hn)).symm
  unfold filS K32 filt
  simp only [e1 _ h.q, e1 _ h.t, e2 _ h.q, e2 _ h.t]
  rfl

theorem off_false {U i : ℕ} (h : U.testBit i = true) : off U i = false := by
  have h1 := spf_fl i U
  by_contra h2
  rw [Bool.not_eq_false] at h2
  have h3 : Nat.land (Nat.shiftRight U i) 1 = 0 := Nat.eq_of_beq_eq_true h2
  have h4 : spf 1 i U = 0 := by show Nat.mul F (Nat.land (Nat.shiftRight U i) 1) = 0; rw [h3]; rfl
  rw [h4] at h1; exact fl_zero.mp h1.symm h

theorem new_more {U : ℕ} (hU : U < 2 ^ 32) (i a b : ℕ) (h : U.testBit i = false → b = a) :
    (Bool.rec (motive := fun _ => ℕ) b a (off U i) : ℕ) = Bool.rec (motive := fun _ => ℕ) b a (off F i) := by
  rcases Nat.lt_or_ge i 32 with hi | hi
  · rw [off_false (F_test hi)]
    cases h1 : U.testBit i
    · rw [h h1]; cases off U i <;> rfl
    · rw [off_false h1]
  · rw [off_true hU hi, off_true F_lt hi]

theorem sp_dead {X i : ℕ} (h : X.testBit i = false) : sp 1 i X = 0 := by
  have h1 := spf_fl i X
  rw [h] at h1; exact h1.trans (fl_zero.mpr (by decide))
theorem sp_dead' {x a i : ℕ} (h : ¬ (x ≠ 0 ∧ i = x)) : sp 1 i (Nat.land (set1 x) a) = 0 := by
  refine sp_dead ?_
  show (set1 x &&& a).testBit i = false
  rw [Nat.testBit_and]
  have : (set1 x).testBit i = false := by
    by_contra h1; rw [Bool.not_eq_false] at h1; exact h ((set1_bit x i).mp h1)
  rw [this, Bool.false_and]
theorem sp_dead'' {x i : ℕ} (h : ¬ (x ≠ 0 ∧ i = x)) : sp 1 i (set1 x) = 0 := by
  refine sp_dead ?_
  by_contra h1; rw [Bool.not_eq_false] at h1; exact h ((set1_bit x i).mp h1)

theorem Us.ne {U n x i : ℕ} (h : Us U n x) (hi : U.testBit i = false) : ¬ (x ≠ 0 ∧ i = x) := by
  rintro ⟨h1, rfl⟩
  rw [(h.resolve_left h1).2] at hi; exact absurd hi (by decide)

theorem tri_more {U n : ℕ} (hU : U < 2 ^ 32) (hn : n ≤ 32) {s : St} (h : Lt' s) (f : Fl) {x y c : ℕ} (hx : Us U n x) (hy : Us U n y) (hc : Us U n c) (T : ℕ) :
    tri U 1 n s f (set1 x) (set1 y) (set1 c) T = tri F 1 32 s f (set1 x) (set1 y) (set1 c) T := by
  have e1 := fun (g : ℕ → ℕ) (hg : ∀ i, g i < 2 ^ 32) => (selU_set1 hg hc).trans (selU_set1 hg (hc.full hn)).symm
  unfold tri
  simp only [e1 _ h.q, e1 _ h.t]
  refine St.eq (fun i => ?_) (fun i => ?_) (fun b i => ?_) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) rfl
  all_goals
    refine new_more hU i _ _ fun hi => ?_
    simp only [sp_dead' (hx.ne hi), sp_dead' (hy.ne hi), sp_dead'' (hc.ne hi), z_land, lor_z]

/-- no triangle -/
theorem tri_zero (U n : ℕ) {s : St} (hg : s.g 0 = 0xfffffffe) (f : Fl) : tri U 1 n s f 0 0 0 0 = s := by
  have hz : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight 0 (nat_lit 1)) (Nat.mul LOW 1)) (nat_lit 31)) 1) = 0 := by decide
  have hr : ∀ (b : Bool) (a : ℕ), (Bool.rec (motive := fun _ => ℕ) a a b : ℕ) = a := fun b a => by cases b <;> rfl
  have hs : ∀ i, sp 1 i 0 = 0 := fun i => sp_dead (Nat.zero_testBit i)
  unfold tri
  simp only [z_land, land_z, hz, lor_z, zero_lor, hs]
  refine St.eq (fun i => hr _ _) (fun i => hr _ _) (fun b i => hr _ _) (fun k => ?_) (fun _ => rfl) (fun _ => rfl) rfl (fun _ => rfl) rfl
  cases k with
  | zero => exact hg.symm
  | succ k => rfl

/-- no edge, no label -/
theorem filt_zero (U : ℕ) (K : Cas) (s : St) : (filt U 1 K s 0 0).a = 0 := by
  have hz : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight 0 (nat_lit 1)) (Nat.mul LOW 1)) (nat_lit 31)) 1) = 0 := by decide
  unfold filt
  simp only [selU_zero, z_land, land_z, hz, lor_z, zero_lor]

/-! ## The word of a triangle -/
theorem tword {t : ℕ} (ht : t < 2 ^ 16) (h0 : t % 2 = 0) : 2 * (t / 2 % 32) + 64 * (t / 64 % 32) + 2048 * (t / 2048 % 32) = t := by omega

theorem blw_set1 {c : ℕ} (hc : 1 ≤ c) (hc' : c < 32) (i : ℕ) : (blw 1 (set1 c)).testBit i = true ↔ 1 ≤ i ∧ i < c := by
  rw [set1_ne (by omega)]
  have h : ∀ c < 32, 1 ≤ c → blw 1 (2 ^ c) = 2 ^ c - 2 := by decide
  rw [h c hc' hc]
  have h2 : ∀ c < 32, 1 ≤ c → ∀ i < 32, (2 ^ c - 2).testBit i = true ↔ 1 ≤ i ∧ i < c := by decide
  rcases Nat.lt_or_ge i 32 with hi | hi
  · exact h2 c hc' hc i hi
  · have h3 : 2 ^ c - 2 < 2 ^ i := lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h3]
    constructor
    · intro h; exact absurd h (by decide)
    · rintro ⟨_, h⟩; omega

end Tammes.Lane.B
