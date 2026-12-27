import Tammes.LaneR6

/-! # The second half of a slot: triangles -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

def hiF (O : ℕ) (f : Fl) (C : ℕ) : ℕ := Nat.land f.a (no O (Nat.lor (blw O C) C))
def kF (O X C : ℕ) : ℕ := Nat.land (nzf O X) (no O (nzf O C))

theorem evT_eq (U O : ℕ) (K : Cas) (r : Rs) (T : ℕ) : evT U O K r T =
    (let X := oh O T (nat_lit 1)
     let Y := oh O T (nat_lit 6)
     let C := oh O T (nat_lit 11)
     let f := filt U O K r.s X Y
     { r with
       s := tri U O K.n r.s f X Y C T
       v := Nat.lor r.v (nowF O r.v T)
       w := Nat.lor r.w (Nat.shiftLeft (nowF O r.v T) (nat_lit 32))
       e1 := Nat.lor r.e1 (Nat.lor (Nat.lor (Nat.lor (Nat.land Y f.qx) (Nat.land (Nat.lor X (Nat.lor Y C)) (Nat.mul (Nat.xor F U) O))) (Nat.lor (Nat.lor (Nat.land Y (no O f.tx)) (Nat.land X (no O f.qy))) (Nat.land (Nat.lor X Y) (no O f.h))))
         (Nat.lor (Nat.land C (no O f.a)) (Nat.lor (Nat.land (kF O X C) f.a) (Nat.land (Nat.land r.w (nzf O C)) (Nat.land (blw O C) f.a)))))
       e2 := Nat.lor r.e2 (Nat.lor (Nat.land (Nat.land r.v (nzf O C)) (hiF O f C)) (Nat.land (nowF O r.v T) (Nat.lor (Nat.lor (no O (nzf O C)) (Nat.land (hiF O f C) (Nat.shiftRight (blw O C) (nat_lit 32))))
         (Nat.lor (Nat.land (Nat.shiftRight C (nat_lit 32)) (Nat.lor (blw O C) C)) (Nat.land (Nat.xor T (Nat.shiftRight T (nat_lit 32))) (Nat.mul (nat_lit 0x7fe) O))))))
       k := Nat.lor r.k (kF O X C) }) := rfl

/-- The words of the triangles: 16 bits, the bit 0 is free. -/
structure TrOk (L T : ℕ) : Prop where
  lt : ∀ k, ln k T < 2 ^ 16
  ev : ∀ k, (ln k T).testBit 0 = false

theorem TrOk.free {T : ℕ} (h : TrOk L T) : Free T := free_ln h.ev
theorem TrOk.even {T : ℕ} (h : TrOk L T) (k : ℕ) : ln k T % 2 = 0 := by
  have := h.ev k; rw [Nat.testBit_zero] at this; simpa using this

theorem oh_free' (T b : ℕ) : Free (oh (ones L) T b) := free_oh _ _ _

theorem oh_one {T b : ℕ} (hl : l < L) (hb : b + 5 ≤ 32) : ln l (oh (ones L) T b) = set1 (ln l T / 2 ^ b % 32) := by rw [ln_oh hl hb, oh_set1 _ hb]

theorem blw_ln {T b : ℕ} (hl : l < L) (hb : b + 5 ≤ 32) : ln l (blw (ones L) (oh (ones L) T b)) = blw 1 (set1 (ln l T / 2 ^ b % 32)) := by
  rw [ln_blw hl (oh_free' T b), oh_one hl hb]
  intro i j hi hj h1 h2
  rw [← tb_ln hi, oh_one hl hb] at h1
  rw [← tb_ln hj, oh_one hl hb] at h2
  rw [((set1_bit _ _).mp h1).2, ((set1_bit _ _).mp h2).2]

theorem nz_set (x : ℕ) (h : x < 32) : nzf 1 (set1 x) = fl (x ≠ 0) := by
  have h0 : (set1 x).testBit 0 = false := by
    by_contra h1; rw [Bool.not_eq_false] at h1; have := (set1_bit x 0).mp h1; omega
  rw [nzf_fl (set1_lt h) h0]
  refine fl_congr (not_congr ?_)
  constructor
  · intro h1; by_contra h2
    have := (set1_bit x x).mpr ⟨h2, rfl⟩
    rw [h1, Nat.zero_testBit] at this; exact absurd this (by decide)
  · intro h1; rw [h1, set1_zero]

theorem and7fe {a b : ℕ} (h : Nat.land (Nat.xor a b) 0x7fe = 0) : a / 2 % 32 = b / 2 % 32 ∧ a / 64 % 32 = b / 64 % 32 := by
  have h1 : ∀ i, 1 ≤ i → i ≤ 10 → a.testBit i = b.testBit i := fun i h1 h2 => by
    have h3 : ((a ^^^ b) &&& 0x7fe).testBit i = false := by rw [show (a ^^^ b) &&& 0x7fe = 0 from h]; exact Nat.zero_testBit _
    have h4 : (0x7fe : ℕ).testBit i = true := by interval_cases i <;> decide
    rw [Nat.testBit_and, h4, Bool.and_true, Nat.testBit_xor] at h3
    revert h3; cases a.testBit i <;> cases b.testBit i <;> simp
  constructor
  · apply Nat.eq_of_testBit_eq; intro i
    rw [show (2 : ℕ) = 2 ^ 1 by decide, show (32 : ℕ) = 2 ^ 5 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 5
    · rw [h1 (i + 1) (by omega) (by omega)]
    · simp [hi]
  · apply Nat.eq_of_testBit_eq; intro i
    rw [show (64 : ℕ) = 2 ^ 6 by decide, show (32 : ℕ) = 2 ^ 5 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
    by_cases hi : i < 5
    · rw [h1 (i + 6) (by omega) (by omega)]
    · simp [hi]

/-- The sets of a lane, with all labels and all rows. -/
theorem fil_ln {U : ℕ} (hU : U < 2 ^ 32) (hK : K.n ≤ 32) (ha : K.all < 2 ^ 32) (ha0 : K.all.testBit 0 = false) (h : Cm r.s) {T : ℕ} (hl : l < L) :
    (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))).ln l = filt U 1 K (r.s.ln l) (set1 (ln l T / 2 % 32)) (set1 (ln l T / 64 % 32)) := by
  rw [filt_ln hl hK ha ha0 U h (oh_free' T _) (oh_free' T _), oh_one hl (by decide), oh_one hl (by decide)]; rfl

/-- What the tests say about one lane; `t`: the word. -/
structure TF (K0 : Cas) (n : ℕ) (s : St) (t : ℕ) (w v : ℕ) (own : Prop) : Prop where
  xy : t ≠ 0 → 1 ≤ t / 2 % 32 ∧ 1 ≤ t / 64 % 32
  loc : Loc K0 1 s t
  a : t / 2048 % 32 ≠ 0 → (filS K0 s (t / 2 % 32) (t / 64 % 32)).a.testBit (t / 2048 % 32) = true
  k : t ≠ 0 → t / 2048 % 32 = 0 → (filS K0 s (t / 2 % 32) (t / 64 % 32)).a = 0
  lo : w = F → ∀ i, 1 ≤ i → i < t / 2048 % 32 → (filS K0 s (t / 2 % 32) (t / 64 % 32)).a.testBit i = false
  hi : own → v = F → ∀ i, t / 2048 % 32 ≠ 0 → t / 2048 % 32 < i → (filS K0 s (t / 2 % 32) (t / 64 % 32)).a.testBit i = false

end Tammes.Lane.B
