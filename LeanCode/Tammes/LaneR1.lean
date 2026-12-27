import Tammes.LaneA3
import Tammes.LanePath
import Tammes.LaneC1

/-! # The search side by side: the rules of one path

A path has two words for every slot: at the even depth `2 i` the event (0: none; bit 0 set: the label in the bits 1 .. 5 gets the degree in the bits 8, 9; else: a set of labels is divided),
at the odd depth `2 i + 1` the triangle (0: none; `2 x + 64 y + 2048 c`). The state of a path does not depend on the block: all rows, all labels. -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

/-- the set of the label `c`, empty for 0 -/
def set1 (c : ℕ) : ℕ := if c = 0 then 0 else 2 ^ c
def K32 (K : Cas) : Cas := ⟨32, K.all, K.nd⟩
/-- the state at the beginning of a slot, with the forced degrees -/
def beg (K : Cas) (s : St) : St := cnt 1 (pass 1 K s s.n)
def fix (K : Cas) (s : St) : St := pass 1 K s s.n
def filS (K : Cas) (s : St) (x y : ℕ) : Fl := filt F 1 (K32 K) s (set1 x) (set1 y)
def triS (K : Cas) (s : St) (x y c : ℕ) : St := cnt 1 (tri F 1 32 s (filS K s x y) (set1 x) (set1 y) (set1 c) (2 * x + 64 * y + 2048 * c))

def rul (K : Cas) : Rules St (ℕ × ℕ) where
  act d w := if d % 2 = 0 then w.testBit 0 = true else w ≠ 0
  foc d w := if d % 2 = 0 then (w / 2 % 32, 0) else (w / 2 % 32, w / 64 % 32)
  cho d w := if d % 2 = 0 then w / 256 % 4 else w / 2048 % 32
  chs d s φ i := if d % 2 = 0 then fix K (degS 1 (beg K s) (2 ^ φ.1) (onl i)) else triS K s φ.1 φ.2 i
  aut d s w := if d % 2 = 0 then fix K (if w = 0 then beg K s else splS 1 32 (beg K s) w F) else cnt 1 s
  adm d s φ i := if d % 2 = 0 then i < 4 ∧ (op 1 K (beg K s) (beg K s).n i).testBit φ.1 = true else 1 ≤ i ∧ i ≤ 31 ∧ (filS K s φ.1 φ.2).a.testBit i = true

def Real (W G : St → Prop) (d : ℕ) (s : St) : Prop := if d % 2 = 0 then G s else W s

/-- The conditions for the word `w` in the state `s`. -/
def Loc (K : Cas) (d : ℕ) (s : St) (w : ℕ) : Prop :=
  if d % 2 = 0 then (w.testBit 0 = true → (op 1 K (beg K s) (beg K s).n (w / 256 % 4)).testBit (w / 2 % 32) = true) ∧
      (w.testBit 0 = false → w ≠ 0 → two 1 (wayS 1 32 (beg K s) w F) = 0) ∧ w < 2 ^ 32
  else w ≠ 0 → 1 ≤ w / 2 % 32 ∧ 1 ≤ w / 64 % 32 ∧ (filS K s (w / 2 % 32) (w / 64 % 32)).qx.testBit (w / 64 % 32) = false ∧
    (filS K s (w / 2 % 32) (w / 64 % 32)).tx.testBit (w / 64 % 32) = true ∧ (filS K s (w / 2 % 32) (w / 64 % 32)).qy.testBit (w / 2 % 32) = true ∧ (filS K s (w / 2 % 32) (w / 64 % 32)).h.testBit (w / 2 % 32) = true ∧
    (filS K s (w / 2 % 32) (w / 64 % 32)).h.testBit (w / 64 % 32) = true

theorem set1_pos {c : ℕ} (h : 1 ≤ c) : set1 c = 2 ^ c := if_neg (by omega)

/-- A realized state has a realized continuation. -/
theorem steps_of {Q : Rt} {W G : St → Prop} (sem : Sem Q W G) {a : ℕ → ℕ} {D : ℕ} (loc : ∀ d, d < D → Loc Q.K d ((rul Q.K).st Q.root a d) (a d)) :
    Steps (rul Q.K) Q.root (Real W G) D a := by
  intro d hd hr
  have hl := loc d hd
  generalize (rul Q.K).st Q.root a d = s at hr hl ⊢
  generalize a d = w at hl ⊢
  by_cases h2 : d % 2 = 0
  · have h2' : (d + 1) % 2 ≠ 0 := by omega
    simp only [Real, Loc, rul, h2, h2', if_true, if_false] at hr hl ⊢
    have hb : G (beg Q.K s) := sem.pass s hr
    constructor
    · intro h
      obtain ⟨i, h3, h4, h5⟩ := sem.deg (beg Q.K s) (w / 2 % 32) hb ⟨w / 256 % 4, Nat.mod_lt _ (by decide), hl.1 h⟩
      exact ⟨i, ⟨h3, h4⟩, sem.fix _ h5⟩
    · intro h
      refine sem.fix _ ?_
      split_ifs with h0
      · exact sem.weak _ hb
      · exact sem.spl _ w hl.2.2 hb (hl.2.1 (by simpa using h) h0)
  · have h2' : (d + 1) % 2 = 0 := by omega
    simp only [Real, Loc, rul, h2, h2', if_true, if_false] at hr hl ⊢
    constructor
    · intro h
      obtain ⟨h3, h4, h5, h6, h6', h7, h8⟩ := hl h
      have hx : w / 2 % 32 < 32 := Nat.mod_lt _ (by decide)
      have hy : w / 64 % 32 < 32 := Nat.mod_lt _ (by decide)
      generalize w / 2 % 32 = x at *
      generalize w / 64 % 32 = y at *
      have h := sem.tri s x y hr h3 hx h4 hy
      simp only [filS, set1_pos h3, set1_pos h4] at h5 h6 h6' h7 h8 ⊢
      obtain ⟨c, h9, h10, h11, h12⟩ := h h5 h6 h6' h7 h8
      refine ⟨c, ⟨h9, by omega, h11⟩, ?_⟩
      simp only [triS, filS, set1_pos h3, set1_pos h4, set1_pos h9]
      exact h12
    · intro _
      exact sem.cnt s hr

/-! ## Flags -/

theorem flag_land (p q : Prop) : Nat.land (flag p) (flag q) = flag (p ∧ q) := by
  by_cases h : p <;> by_cases k : q <;> simp only [flag, h, k, if_true, if_false, and_self, and_true, true_and, and_false, false_and] <;> decide
theorem flag_lor (p q : Prop) : Nat.lor (flag p) (flag q) = flag (p ∨ q) := by
  by_cases h : p <;> by_cases k : q <;> simp only [flag, h, k, if_true, if_false, or_self, or_true, true_or, or_false, false_or] <;> decide
theorem flag_zero {p : Prop} : flag p = 0 ↔ ¬ p := by
  by_cases h : p <;> simp only [flag, h, if_true, if_false] <;> decide
theorem flag_F {p : Prop} : flag p = F ↔ p := by
  by_cases h : p <;> simp only [flag, h, if_true, if_false] <;> decide
theorem lor_zero {a b : ℕ} : Nat.lor a b = 0 ↔ a = 0 ∧ b = 0 := Nat.or_eq_zero_iff
theorem land_flag {X : ℕ} (hX : X < 2 ^ 32) (p : Prop) : Nat.land X (flag p) = if p then X else 0 := by
  by_cases h : p
  · rw [if_pos h, flag, if_pos h, land_F hX]
  · rw [if_neg h, flag, if_neg h]; exact Nat.and_zero X
theorem flag_land' {X : ℕ} (hX : X < 2 ^ 32) (p : Prop) : Nat.land (flag p) X = if p then X else 0 := (Nat.land_comm _ _).trans (land_flag hX p)
/-- a set with an element, among the first 32 bits -/
theorem land_zero_iff {X Y : ℕ} : Nat.land X Y = 0 ↔ ∀ i, X.testBit i = true → Y.testBit i = false := by
  constructor
  · intro h i hi
    have := congrArg (fun z => z.testBit i) h
    simp only [show Nat.land X Y = X &&& Y from rfl, Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at this
    exact this
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    show (X &&& Y).testBit i = _
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases hx : X.testBit i
    · rfl
    · rw [h i hx]; rfl

theorem set1_bit (c i : ℕ) : (set1 c).testBit i = true ↔ c ≠ 0 ∧ i = c := by
  unfold set1
  split_ifs with h
  · simp [h]
  · rw [Nat.testBit_two_pow]; simp [h, eq_comm]

theorem set1_lt {c : ℕ} (h : c < 32) : set1 c < 2 ^ 32 := by
  unfold set1
  split_ifs
  · decide
  · exact Nat.pow_lt_pow_right (by decide) h

/-- The label in a word. -/
theorem oh_set1 (D : ℕ) {b : ℕ} (hb : b + 5 ≤ 32) : oh 1 D b = set1 (D / 2 ^ b % 32) := by
  have hlt : oh 1 D b < 2 ^ 32 := by unfold oh oh1; exact land_lt_left (land_lt_left (land_lt_left (land_lt_left (land_lt_left (by decide)))))
  have hn : CAP.Lanes.nib 32 5 D 0 b = D / 2 ^ b % 32 := by
    have h1 : ∀ k : ℕ, CAP.Lanes.bt 32 D 0 (b + k) = (D / 2 ^ b).testBit k := fun k => by
      unfold CAP.Lanes.bt; rw [Nat.testBit_div_two_pow, Nat.mul_zero, Nat.zero_add, Nat.add_comm]
    show 0 + 2 ^ 0 * _ + 2 ^ 1 * _ + 2 ^ 2 * _ + 2 ^ 3 * _ + 2 ^ 4 * _ = _
    simp only [h1]
    have h2 : ∀ v, v < 32 → 0 + 2 ^ 0 * (v.testBit 0).toNat + 2 ^ 1 * (v.testBit 1).toNat + 2 ^ 2 * (v.testBit 2).toNat + 2 ^ 3 * (v.testBit 3).toNat + 2 ^ 4 * (v.testBit 4).toNat = v := by
      decide +kernel
    have h3 : ∀ k, k < 5 → (D / 2 ^ b).testBit k = (D / 2 ^ b % 32).testBit k := fun k hk => by
      rw [show (32 : ℕ) = 2 ^ 5 by decide, Nat.testBit_mod_two_pow]; simp [hk]
    rw [h3 0 (by decide), h3 1 (by decide), h3 2 (by decide), h3 3 (by decide), h3 4 (by decide)]
    exact h2 _ (Nat.mod_lt _ (by decide))
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · have h := bt_oh (L := 1) (l := 0) (D := D) (b := b) (j := i) one_pos hb hi
    rw [ones_one, hn] at h
    have h' : (oh 1 D b).testBit i = CAP.Lanes.bt 32 (oh 1 D b) 0 i := by unfold CAP.Lanes.bt; rw [Nat.mul_zero, Nat.zero_add]
    rw [h', h, Bool.eq_iff_iff, set1_bit]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · have hp : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (hlt.trans_le hp), Nat.testBit_lt_two_pow ((set1_lt (Nat.mod_lt _ (by decide))).trans_le hp)]

end Tammes.Lane.B
