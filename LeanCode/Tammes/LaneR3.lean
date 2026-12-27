import Tammes.LaneR2

/-! # The degree event in all lanes -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

/-- all bits if `p` -/
def fl (p : Prop) : ℕ := if p then F else 0
theorem fl_land (p q : Prop) : Nat.land (fl p) (fl q) = fl (p ∧ q) := by
  by_cases h : p <;> by_cases k : q <;> simp only [fl, h, k, if_true, if_false, and_self, and_true, true_and, and_false, false_and] <;> decide
theorem fl_lor (p q : Prop) : Nat.lor (fl p) (fl q) = fl (p ∨ q) := by
  by_cases h : p <;> by_cases k : q <;> simp only [fl, h, k, if_true, if_false, or_self, or_true, true_or, or_false, false_or] <;> decide
theorem fl_zero {p : Prop} : fl p = 0 ↔ ¬ p := by
  by_cases h : p <;> simp only [fl, h, if_true, if_false, not_true, not_false_iff, iff_true, iff_false] <;> decide
theorem fl_F {p : Prop} : fl p = F ↔ p := by
  by_cases h : p <;> simp only [fl, h, if_true, if_false, iff_true, iff_false] <;> decide
theorem fl_no (p : Prop) : no 1 (fl p) = fl ¬ p := by
  by_cases h : p <;> simp only [fl, h, if_true, if_false, not_true, not_false_iff] <;> decide
theorem fl_lt (p : Prop) : fl p < 2 ^ 32 := by
  by_cases h : p <;> simp only [fl, h, if_true, if_false] <;> decide
theorem fl_congr {p q : Prop} (h : p ↔ q) : fl p = fl q := by rw [propext h]
theorem land_fl {X : ℕ} (hX : X < 2 ^ 32) (p : Prop) : Nat.land X (fl p) = if p then X else 0 := by
  by_cases h : p
  · rw [if_pos h, fl, if_pos h, land_F hX]
  · rw [if_neg h, fl, if_neg h]; exact Nat.and_zero X
theorem fl_land' {X : ℕ} (hX : X < 2 ^ 32) (p : Prop) : Nat.land (fl p) X = if p then X else 0 := (Nat.land_comm _ _).trans (land_fl hX p)
theorem lor_F {X : ℕ} (hX : X < 2 ^ 32) : Nat.lor F X = F := by
  apply Nat.eq_of_testBit_eq; intro i
  show (F ||| X).testBit i = _
  rw [Nat.testBit_or, F_bit]
  by_cases h : i < 32
  · simp [h]
  · rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp h)))]; simp
theorem xor_iff {a b : ℕ} : Nat.xor a b = 0 ↔ a = b := Nat.xor_eq_zero_iff
theorem spf_fl (i X : ℕ) : spf 1 i X = fl (X.testBit i = true) := by
  unfold spf fl; rw [sp_eq]; unfold flag; split_ifs <;> rfl
theorem nzf_fl {y : ℕ} (hy : y < 2 ^ 32) (h0 : y.testBit 0 = false) : nzf 1 y = fl (y ≠ 0) := by
  rw [nz_one hy h0, fl]; by_cases h : y = 0 <;> simp [h]
/-- a lane is 0 or `F` -/
def Fg (x : ℕ) : Prop := x = 0 ∨ x = F
theorem Fg.eq {x : ℕ} (h : Fg x) : x = fl (x = F) := by
  rcases h with h | h
  · rw [h]; exact (fl_zero.mpr (by decide)).symm
  · rw [h]; exact (fl_F.mpr rfl).symm
theorem Fg.iff {x : ℕ} (h : Fg x) : ¬ x = F ↔ x = 0 := by
  rcases h with h | h
  · rw [h]; exact ⟨fun _ => rfl, fun _ => by decide⟩
  · rw [h]; exact ⟨fun h => absurd rfl h, fun h => absurd h (by decide)⟩

/-- a label in a set -/
theorem nz_set1 {A x : ℕ} (hA : A < 2 ^ 32) (h0 : A.testBit 0 = false) (p : Prop) : nzf 1 (Nat.land A (Nat.land (set1 x) (fl p))) = fl (p ∧ A.testBit x = true) := by
  have h1 : (Nat.land A (Nat.land (set1 x) (fl p))) = 0 ↔ ¬ (p ∧ A.testBit x = true) := by
    by_cases hp : p
    · rw [land_zero_iff]
      constructor
      · rintro h ⟨_, h2⟩
        have h3 := h x h2
        have hx : x ≠ 0 := by rintro rfl; rw [h0] at h2; exact absurd h2 (by decide)
        have h4 : (Nat.land (set1 x) (fl p)).testBit x = true := by
          show (set1 x &&& fl p).testBit x = true
          have hx32 : x < 32 := by
            by_contra hh
            rw [Nat.testBit_lt_two_pow (hA.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hh)))] at h2; exact absurd h2 (by decide)
          rw [Nat.testBit_and, (set1_bit x x).mpr ⟨hx, rfl⟩, fl, if_pos hp, F_bit]; simp [hx32]
        rw [h4] at h3; exact absurd h3 (by decide)
      · intro h i hi
        by_contra h2
        rw [Bool.not_eq_false] at h2
        have h3 : (set1 x).testBit i = true := by
          have : (set1 x &&& fl p).testBit i = true := h2
          rw [Nat.testBit_and, Bool.and_eq_true] at this; exact this.1
        obtain ⟨_, rfl⟩ := (set1_bit x i).mp h3
        exact h ⟨hp, hi⟩
    · have : fl p = 0 := fl_zero.mpr hp
      rw [this]
      simp only [hp, false_and, not_false_iff, iff_true]
      show A &&& (set1 x &&& 0) = 0
      simp
  rw [nzf_fl (land_lt_left hA)]
  · exact fl_congr (by rw [ne_eq, h1, not_not])
  · show (A &&& _).testBit 0 = false
    rw [Nat.testBit_and, h0, Bool.false_and]

/-- the lanes with the choice `d` -/
def mF (O f E d : ℕ) : ℕ := Nat.land f (Nat.rec (no O (Nat.lor (spf O (nat_lit 8) E) (spf O (nat_lit 9) E))) (fun d _ => Nat.rec (Nat.land (spf O (nat_lit 8) E) (no O (spf O (nat_lit 9) E)))
  (fun d _ => Nat.rec (Nat.land (spf O (nat_lit 9) E) (no O (spf O (nat_lit 8) E))) (fun _ _ => Nat.land (spf O (nat_lit 8) E) (spf O (nat_lit 9) E)) d) d) d)

theorem deg_bits (e : ℕ) : e / 256 % 4 = (e.testBit 8).toNat + 2 * (e.testBit 9).toNat := by
  have h8 : e.testBit 8 = decide (e / 256 % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq]
  have h9 : e.testBit 9 = decide (e / 512 % 2 = 1) := by rw [Nat.testBit_eq_decide_div_mod_eq]
  rw [h8, h9]
  have : e / 512 = e / 256 / 2 := by omega
  by_cases h1 : e / 256 % 2 = 1 <;> by_cases h2 : e / 512 % 2 = 1 <;> simp only [h1, h2, decide_true, decide_false, Bool.toNat_true, Bool.toNat_false] <;> omega

variable {L l : ℕ}

theorem mF_ln (hl : l < L) {f E : ℕ} {p : Prop} (hf : ln l f = fl p) (d : ℕ) : ln l (mF (ones L) f E d) = fl (p ∧ ln l E / 256 % 4 = min d 3) := by
  have h8 : ln l (spf (ones L) (nat_lit 8) E) = fl ((ln l E).testBit 8 = true) := by rw [ln_sp hl (by decide), spf_fl]
  have h9 : ln l (spf (ones L) (nat_lit 9) E) = fl ((ln l E).testBit 9 = true) := by rw [ln_sp hl (by decide), spf_fl]
  rw [deg_bits]
  match d with
  | 0 =>
    show ln l (Nat.land f (no (ones L) (Nat.lor (spf (ones L) (nat_lit 8) E) (spf (ones L) (nat_lit 9) E)))) = _
    rw [ln_land, ln_no hl, ln_lor, h8, h9, hf, fl_lor, fl_no, fl_land]
    apply fl_congr; cases (ln l E).testBit 8 <;> cases (ln l E).testBit 9 <;> simp
  | 1 =>
    show ln l (Nat.land f (Nat.land (spf (ones L) (nat_lit 8) E) (no (ones L) (spf (ones L) (nat_lit 9) E)))) = _
    rw [ln_land, ln_land, ln_no hl, h8, h9, hf, fl_no, fl_land, fl_land]
    apply fl_congr; cases (ln l E).testBit 8 <;> cases (ln l E).testBit 9 <;> simp
  | 2 =>
    show ln l (Nat.land f (Nat.land (spf (ones L) (nat_lit 9) E) (no (ones L) (spf (ones L) (nat_lit 8) E)))) = _
    rw [ln_land, ln_land, ln_no hl, h8, h9, hf, fl_no, fl_land, fl_land]
    apply fl_congr; cases (ln l E).testBit 8 <;> cases (ln l E).testBit 9 <;> simp
  | n + 3 =>
    show ln l (Nat.land f (Nat.land (spf (ones L) (nat_lit 8) E) (spf (ones L) (nat_lit 9) E))) = _
    rw [ln_land, ln_land, h8, h9, hf, fl_land, fl_land]
    apply fl_congr; cases (ln l E).testBit 8 <;> cases (ln l E).testBit 9 <;> simp

def vF (O f E : ℕ) : ℕ := Nat.land (oh O E (nat_lit 1)) f
def zF (O : ℕ) (K : Cas) (s : St) (f E d : ℕ) : ℕ := nzf O (Nat.land (op O K s s.n d) (vF O f E))
def nowF (O v E : ℕ) : ℕ := Nat.land (nzf O (Nat.xor E (Nat.shiftRight E (nat_lit 32)))) (no O v)

theorem evF_eq (O : ℕ) (K : Cas) (r : Rs) (E f : ℕ) : evF O K r E f =
    (let z := zF O K r.s f E
     let m := mF O f E
     let nx := fun d => Nat.shiftRight (m d) (nat_lit 32)
     { r with
       s := degS O r.s (vF O f E) m
       v := Nat.lor r.v (nowF O r.v E)
       w := Nat.lor r.w (Nat.shiftLeft (nowF O r.v E) (nat_lit 32))
       e1 := Nat.lor r.e1 (Nat.lor (Nat.land f (no O (Nat.lor (Nat.lor (Nat.lor (Nat.lor 0 (Nat.land (m 0) (z 0))) (Nat.land (m 1) (z 1))) (Nat.land (m 2) (z 2))) (Nat.land (m 3) (z 3)))))
         (Nat.land r.w (Nat.lor (Nat.land (m 1) (z 0)) (Nat.lor (Nat.land (m 2) (Nat.lor (z 0) (z 1))) (Nat.land (m 3) (Nat.lor (z 0) (Nat.lor (z 1) (z 2))))))))
       e2 := Nat.lor r.e2 (Nat.lor (Nat.land r.v (Nat.lor (Nat.land (m 2) (z 3)) (Nat.lor (Nat.land (m 1) (Nat.lor (z 2) (z 3))) (Nat.land (m 0) (Nat.lor (z 3) (Nat.lor (z 1) (z 2)))))))
         (Nat.land (nowF O r.v E) (Nat.lor (no O (Nat.lor (Nat.land (m 0) (Nat.lor (nx 1) (Nat.land (no O (z 1)) (Nat.lor (nx 2) (Nat.land (no O (z 2)) (nx 3))))))
           (Nat.lor (Nat.land (m 1) (Nat.lor (nx 2) (Nat.land (no O (z 2)) (nx 3)))) (Nat.land (m 2) (nx 3))))) (Nat.land (Nat.xor E (Nat.shiftRight E (nat_lit 32))) (Nat.mul (nat_lit 62) O))))) }) := rfl

/-- What a degree event does. `p l`: the lane has one; `e l`: its word without the bit 0. -/
structure SF (K : Cas) (L : ℕ) (p : ℕ → Prop) (e : ℕ → ℕ) (r r' : Rs) : Prop where
  st : ∀ l, l < L → (p l → e l / 2 % 32 ≠ 0) → r'.s.ln l = if p l then degS 1 (r.s.ln l) (2 ^ (e l / 2 % 32)) (onl (e l / 256 % 4)) else r.s.ln l
  e1 : ∀ l, l < L → ln l r'.e1 = 0 → ln l r.e1 = 0 ∧ (p l → (op 1 K (r.s.ln l) (r.s.ln l).n (e l / 256 % 4)).testBit (e l / 2 % 32) = true) ∧
    (ln l r.w = F → p l → ∀ i, i < e l / 256 % 4 → ¬ (op 1 K (r.s.ln l) (r.s.ln l).n i).testBit (e l / 2 % 32) = true)
  e2 : ∀ l, l < L → ln l r'.e2 = 0 → ln l r.e2 = 0 ∧
    (ln l r.v = F → p l → ∀ i, i < 4 → e l / 256 % 4 < i → ¬ (op 1 K (r.s.ln l) (r.s.ln l).n i).testBit (e l / 2 % 32) = true) ∧
    (l + 1 < L → ln l r.v = 0 → e l ≠ e (l + 1) → p l ∧ p (l + 1) ∧ e l / 2 % 32 = e (l + 1) / 2 % 32 ∧ e l / 256 % 4 < e (l + 1) / 256 % 4 ∧
      ∀ i, e l / 256 % 4 < i → i < e (l + 1) / 256 % 4 → ¬ (op 1 K (r.s.ln l) (r.s.ln l).n i).testBit (e l / 2 % 32) = true)
  vv : ∀ l, l + 1 < L → Fg (ln l r.v) → ln l r'.v = if ln l r.v = F ∨ e l ≠ e (l + 1) then F else 0
  vl : ∀ l, l < L → ln l r.v = F → ln l r'.v = F
  wl : ∀ l, l < L → ln l r.w = F → ln l r'.w = F
  wn : ∀ l, l + 1 < L → ln l r.v = 0 → e l ≠ e (l + 1) → ln (l + 1) r'.w = F
  k : r'.k = r.k
  u : r'.s.u = r.s.u
  cm : Cm r'.s

section
variable {K : Cas} {r : Rs} {E f : ℕ} {p : ℕ → Prop}

theorem vF_ln (hl : l < L) (hf : ln l f = fl (p l)) : ln l (vF (ones L) f E) = Nat.land (set1 (ln l E / 2 % 32)) (fl (p l)) := by
  rw [vF, ln_land, ln_oh hl (by decide), oh_set1 _ (by decide), hf]; rfl

theorem zF_ln (hl : l < L) (h : Cm r.s) (hf : ln l f = fl (p l)) (d : ℕ) :
    ln l (zF (ones L) K r.s f E d) = fl (p l ∧ (op 1 K (r.s.ln l) (r.s.ln l).n d).testBit (ln l E / 2 % 32) = true) := by
  have h1 : ln l (op (ones L) K r.s r.s.n d) = op 1 K (r.s.ln l) (r.s.ln l).n d := op_ln hl K d h.n
  rw [zF, ln_nz hl (Free.land_l (h.op _ _ _ _) _), ln_land, vF_ln hl hf, h1]
  refine nz_set1 ?_ ?_ (p l)
  · rw [← h1]; exact ln_lt _ _
  · rw [← h1]; exact (h.op _ _ _ _).ln l

theorem nowF_ln (hl : l < L) (hE : Free E) (hv : Fg (ln l r.v)) : ln l (nowF (ones L) r.v E) = fl (ln l E ≠ ln (l + 1) E ∧ ln l r.v = 0) := by
  have h1 : ln l (Nat.xor E (Nat.shiftRight E (nat_lit 32))) = Nat.xor (ln l E) (ln (l + 1) E) := by rw [ln_xor]; exact congrArg _ (ln_next E)
  have h2 : Free (Nat.xor E (Nat.shiftRight E (nat_lit 32))) := hE.xor hE.shr
  rw [nowF, ln_land, ln_nz hl h2, h1, ln_no hl]
  have h3 : ln l r.v = fl (ln l r.v = F) := hv.eq
  have h4 : nzf 1 (Nat.xor (ln l E) (ln (l + 1) E)) = fl (ln l E ≠ ln (l + 1) E) := by
    rw [← h1, nzf_fl (ln_lt _ _) (h2.ln l), h1]; exact fl_congr (not_congr xor_iff)
  rw [h4]
  conv_lhs => rw [h3]
  rw [fl_no, fl_land, hv.iff]

theorem and62 {a b : ℕ} (h : Nat.land (Nat.xor a b) 62 = 0) : a / 2 % 32 = b / 2 % 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (32 : ℕ) = 2 ^ 5 by decide, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, Nat.testBit_div_two, Nat.testBit_div_two]
  by_cases hi : i < 5
  · have h1 : ((a ^^^ b) &&& 62).testBit (i + 1) = false := by
      rw [show (a ^^^ b) &&& 62 = 0 from h]; exact Nat.zero_testBit _
    have h2 : (62 : ℕ).testBit (i + 1) = true := by interval_cases i <;> decide
    rw [Nat.testBit_and, h2, Bool.and_true, Nat.testBit_xor] at h1
    simp only [hi, decide_true, Bool.true_and]
    revert h1; cases a.testBit (i + 1) <;> cases b.testBit (i + 1) <;> simp
  · simp [hi]

theorem fl_true : fl True = F := if_pos trivial
theorem fl_false : fl False = 0 := if_neg not_false

theorem onl_fl (D d : ℕ) {p : Prop} (hp : p) : fl (p ∧ D = min d 3) = onl D d := by
  unfold fl onl; simp only [hp, true_and, eq_comm]

theorem degS_zero {s : St} (h : ∀ d, s.l d < 2 ^ 32) : degS 1 s 0 (fun _ => 0) = s := by
  refine St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun d => ?_) (fun d => ?_) rfl (fun _ => rfl) rfl
  · show s.l d ||| (0 &&& 0) = s.l d; simp
  · show s.n d + (0 &&& 1) = s.n d; simp

theorem set1_ne {c : ℕ} (h : c ≠ 0) : set1 c = 2 ^ c := if_neg h

theorem zero_lor (a : ℕ) : Nat.lor 0 a = a := Nat.zero_or a
theorem land_F' {X : ℕ} (hX : X < 2 ^ 32) : Nat.land F X = X := (Nat.land_comm _ _).trans (land_F hX)
theorem land_F_fl {X : ℕ} {q : Prop} (hX : X = F) (h : Nat.land X (fl q) = 0) : ¬ q := by rw [hX, land_F' (fl_lt _), fl_zero] at h; exact h
theorem ln_nx (X : ℕ) : ln l (Nat.shiftRight X (nat_lit 32)) = ln (l + 1) X := ln_next X

/-- **The degree event.** -/
theorem evF_SF (h : Cm r.s) (hn : ∀ d k, ln k (r.s.n d) ≤ 99) (hf : ∀ l, l < L → ln l f = fl (p l)) (hE : Free E) (he : ∀ l, l < L → ¬ p l → ln l E = 0) :
    SF K L p (fun l => ln l E) r (evF (ones L) K r E f) where
  st l hl h0 := by
    rw [evF_eq]
    show (degS (ones L) r.s (vF (ones L) f E) (mF (ones L) f E)).ln l = _
    rw [degS_ln hl h.n, vF_ln hl (hf l hl)]
    have hm : (fun d => ln l (mF (ones L) f E d)) = fun d => fl (p l ∧ ln l E / 256 % 4 = min d 3) := funext fun d => mF_ln hl (hf l hl) d
    rw [hm]
    split_ifs with hp
    · rw [set1_ne (h0 hp), land_fl (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))), if_pos hp]
      exact congrArg _ (funext fun d => onl_fl _ _ hp)
    · have e1 : fl (p l) = 0 := fl_zero.mpr hp
      have e2 : (fun d => fl (p l ∧ ln l E / 256 % 4 = min d 3)) = fun _ => 0 := funext fun d => fl_zero.mpr fun h => hp h.1
      rw [e1, e2, show Nat.land (set1 (ln l E / 2 % 32)) 0 = 0 from Nat.and_zero _]
      exact degS_zero fun d => ln_lt _ _
  e1 l hl h1 := by
    rw [evF_eq] at h1
    simp only [ln_lor, ln_land, ln_no hl, mF_ln hl (hf l hl), zF_ln hl h (hf l hl), hf l hl, ln_zero, zero_lor, fl_land, fl_lor, fl_no, lor_zero, fl_zero] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have hD : ln l E / 256 % 4 < 4 := Nat.mod_lt _ (by decide)
    generalize ln l E / 256 % 4 = D at *
    generalize ln l E / 2 % 32 = x at *
    generalize op 1 K (r.s.ln l) (r.s.ln l).n = o at *
    refine ⟨h1, fun hp => ?_, fun hw hp i hi => ?_⟩
    · by_contra h4
      refine h2 ⟨hp, ?_⟩
      interval_cases D <;> simp [h4]
    · have h5 := land_F_fl hw h3
      interval_cases D <;> interval_cases i <;> simp_all
  e2 l hl h1 := by
    rw [evF_eq] at h1
    simp only [ln_lor, ln_land, ln_no hl, mF_ln hl (hf l hl), zF_ln hl h (hf l hl), hf l hl, ln_zero, zero_lor, fl_land, fl_lor, fl_no, lor_zero, fl_zero, ln_nx] at h1
    obtain ⟨h1, h2, h3⟩ := h1
    have hD : ln l E / 256 % 4 < 4 := Nat.mod_lt _ (by decide)
    refine ⟨h1, fun hv hp i hi hi' => ?_, fun hl' hv hne => ?_⟩
    · have h5 := land_F_fl hv h2
      generalize ln l E / 256 % 4 = D at *
      generalize ln l E / 2 % 32 = x at *
      generalize op 1 K (r.s.ln l) (r.s.ln l).n = o at *
      interval_cases D <;> interval_cases i <;> simp_all
    · rw [nowF_ln hl hE (Or.inl hv), fl_F.mpr ⟨hne, hv⟩] at h3
      simp only [mF_ln hl' (hf _ hl'), fl_land, fl_lor, fl_no] at h3
      have h4 : Nat.lor (fl _) (Nat.land (ln l (Nat.xor E (Nat.shiftRight E (nat_lit 32)))) (ln l (Nat.mul (nat_lit 62) (ones L)))) = 0 := (land_F' (lor_lt (fl_lt _) (land_lt_left (ln_lt _ _)))).symm.trans h3
      rw [lor_zero, fl_zero, not_not] at h4
      obtain ⟨h4, h5⟩ := h4
      have h6 : ln l E / 2 % 32 = ln (l + 1) E / 2 % 32 := by
        refine and62 ?_
        rw [ln_xor, show ln l (Nat.shiftRight E (nat_lit 32)) = ln (l + 1) E from ln_next E, show ln l (Nat.mul (nat_lit 62) (ones L)) = 62 from ln_con hl (by decide)] at h5
        exact h5
      have hD' : ln (l + 1) E / 256 % 4 < 4 := Nat.mod_lt _ (by decide)
      clear h3 h5 h2
      generalize ln l E / 256 % 4 = D at *
      generalize ln (l + 1) E / 256 % 4 = D' at *
      generalize hx : ln l E / 2 % 32 = x at *
      generalize op 1 K (r.s.ln l) (r.s.ln l).n = o at *
      refine ⟨?_, ?_, h6, ?_, ?_⟩
      · tauto
      · tauto
      · interval_cases D <;> interval_cases D' <;> simp_all
      · intro i h7 h8
        interval_cases D <;> interval_cases D' <;> interval_cases i <;> simp_all
  vv l hl hv := by
    rw [evF_eq]
    show ln l (Nat.lor r.v (nowF (ones L) r.v E)) = _
    rw [ln_lor, nowF_ln (by omega) hE hv]
    rcases hv with h1 | h1
    · rw [h1, zero_lor]; unfold fl; simp only [F_ne.symm, false_or, and_true]
    · rw [h1, lor_F (fl_lt _), if_pos (Or.inl rfl)]
  vl l hl h1 := by
    rw [evF_eq]
    show ln l (Nat.lor r.v (nowF (ones L) r.v E)) = _
    rw [ln_lor, h1]; exact lor_F (ln_lt _ _)
  wl l hl h1 := by
    rw [evF_eq]
    show ln l (Nat.lor r.w _) = _
    rw [ln_lor, h1]; exact lor_F (ln_lt _ _)
  wn l hl h1 h2 := by
    rw [evF_eq]
    show ln (l + 1) (Nat.lor r.w (Nat.shiftLeft (nowF (ones L) r.v E) (nat_lit 32))) = _
    have h3 : ln (l + 1) (Nat.shiftLeft (nowF (ones L) r.v E) (nat_lit 32)) = ln l (nowF (ones L) r.v E) := by
      have := ln_prev (j := l + 1) (nowF (ones L) r.v E)
      rw [if_pos (by omega)] at this; exact this
    rw [ln_lor, h3, nowF_ln (by omega) hE (Or.inl h1), fl_F.mpr ⟨h2, h1⟩, show ∀ a b, Nat.lor a b = Nat.lor b a from Nat.lor_comm]
    exact lor_F (ln_lt _ _)
  k := rfl
  u := rfl
  cm := h.degS hn (Free.land_l (free_oh _ _ _) _) _ _

/-- no lane has a degree event -/
theorem SF.none (h : Cm r.s) (hp : ∀ l, l < L → ¬ p l) {e : ℕ → ℕ} (he : ∀ l, l < L → e l = 0) : SF K L p e r r where
  st l hl _ := by rw [if_neg (hp l hl)]
  e1 l hl h1 := ⟨h1, fun h => absurd h (hp l hl), fun _ h => absurd h (hp l hl)⟩
  e2 l hl h1 := ⟨h1, fun _ h => absurd h (hp l hl), fun hl' _ h => absurd ((he l hl).trans (he _ hl').symm) h⟩
  vv l hl hv := by
    rw [he l (by omega), he _ hl]
    rcases hv with h1 | h1 <;> simp [h1, F_ne.symm]
  vl _ _ h := h
  wl _ _ h := h
  wn l hl _ h := absurd ((he l (by omega)).trans (he _ hl).symm) h
  k := rfl
  u := rfl
  cm := h

end
end Tammes.Lane.B
