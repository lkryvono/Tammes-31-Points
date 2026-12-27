import Tammes.LaneR3

/-! # A set of labels is divided; the first half of a slot -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

theorem evH_eq (O n : ℕ) (r : Rs) (E f : ℕ) : evH O n r E f =
    { r with
      s := splS O n r.s (Nat.land E f) (nzf O (Nat.land E f))
      e1 := Nat.lor r.e1 (two O (wayS O n r.s (Nat.land E f) (nzf O (Nat.land E f))))
      e2 := Nat.lor r.e2 (Nat.land (no O r.v) (nzf O (Nat.xor (Nat.land E f) (Nat.shiftRight (Nat.land E f) (nat_lit 32))))) } := rfl

theorem splS_zero {n : ℕ} {s : St} (h : ∀ j, s.h j < 2 ^ 32) : splS 1 n s 0 0 = s := by
  have h1 : ∀ X, X < 2 ^ 32 → Nat.land X (no 1 0) = X := fun X hX => by
    have : no 1 0 = F := by decide
    rw [this]; exact land_F hX
  have h2 : rstS 1 s 0 0 = 0 := by
    show (hset 1 s 0 &&& 0) &&& _ = 0; simp
  have h3 : wayS 1 n s 0 0 = 0 := by unfold wayS; exact Nat.and_zero _
  refine St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun j => ?_) rfl
  cases j with
  | zero =>
    show Nat.lor (Nat.lor (rstS 1 s 0 0) (wayS 1 n s 0 0)) (Nat.land (s.h 0) (no 1 0)) = _
    rw [h2, h3, h1 _ (h 0)]; exact Nat.zero_or _
  | succ j =>
    show Nat.lor (Nat.land 0 _) (Nat.land (s.h (j + 1)) (no 1 0)) = _
    rw [h1 _ (h _), show ∀ a, Nat.land 0 a = 0 from Nat.zero_and]; exact Nat.zero_or _

/-- What a splitting event does; `q l`: the set, 0 for no event. -/
structure SH (n L : ℕ) (q : ℕ → ℕ) (r r' : Rs) : Prop where
  st : ∀ l, l < L → r'.s.ln l = if q l = 0 then r.s.ln l else splS 1 n (r.s.ln l) (q l) F
  e1 : ∀ l, l < L → ln l r'.e1 = 0 → ln l r.e1 = 0 ∧ (q l ≠ 0 → two 1 (wayS 1 n (r.s.ln l) (q l) F) = 0)
  e2 : ∀ l, l < L → ln l r'.e2 = 0 → ln l r.e2 = 0 ∧ (l + 1 < L → ln l r.v = 0 → q l = q (l + 1))
  v : r'.v = r.v
  w : r'.w = r.w
  k : r'.k = r.k
  u : r'.s.u = r.s.u
  n : r'.s.n = r.s.n
  cm : Cm r'.s

theorem evH_SH {n : ℕ} (hn : n ≤ 32) (h : Cm r.s) {E f : ℕ} (hP : Free (Nat.land E f)) : SH n L (fun l => ln l (Nat.land E f)) r (evH (ones L) n r E f) := by
  rw [evH_eq]
  generalize Nat.land E f = P at *
  have hf : ∀ l, l < L → ln l (nzf (ones L) P) = fl (ln l P ≠ 0) := fun l hl => by rw [ln_nz hl hP, nzf_fl (ln_lt _ _) (hP.ln l)]
  refine ⟨fun l hl => ?_, fun l hl h1 => ?_, fun l hl h1 => ?_, rfl, rfl, rfl, rfl, rfl, h.splS hP _ _ _⟩
  · show (splS (ones L) n r.s P (nzf (ones L) P)).ln l = _
    rw [splS_ln hl hn hP, hf l hl]
    split_ifs with h1
    · rw [h1, fl_zero.mpr (fun h => h rfl)]; exact splS_zero fun j => ln_lt _ _
    · rw [fl_F.mpr h1]
  · have h2 : ln l (Nat.lor r.e1 (two (ones L) (wayS (ones L) n r.s P (nzf (ones L) P)))) = 0 := h1
    rw [ln_lor, lor_zero, ln_two hl (h.wayS _ _ _ _), wayS_ln hl hn hP, hf l hl] at h2
    refine ⟨h2.1, fun h3 => ?_⟩
    have h4 := h2.2
    rw [fl_F.mpr h3] at h4; exact h4
  · have h2 : ln l (Nat.lor r.e2 (Nat.land (no (ones L) r.v) (nzf (ones L) (Nat.xor P (Nat.shiftRight P (nat_lit 32)))))) = 0 := h1
    have hF : Free (Nat.xor P (Nat.shiftRight P (nat_lit 32))) := hP.xor hP.shr
    rw [ln_lor, lor_zero, ln_land, ln_no hl, ln_nz hl hF, nzf_fl (ln_lt _ _) (hF.ln l), ln_xor, ln_nx] at h2
    refine ⟨h2.1, fun _ h3 => ?_⟩
    have h4 := h2.2
    rw [h3, show no 1 0 = F by decide, land_F' (fl_lt _), fl_zero, not_not, xor_iff] at h4; exact h4

theorem SH.none {n : ℕ} (h : Cm r.s) {q : ℕ → ℕ} (hq : ∀ l, l < L → q l = 0) : SH n L q r r where
  st l hl := by rw [if_pos (hq l hl)]
  e1 l hl h1 := ⟨h1, fun h => absurd (hq l hl) h⟩
  e2 l hl h1 := ⟨h1, fun hl' _ => (hq l hl).trans (hq _ hl').symm⟩
  v := rfl
  w := rfl
  k := rfl
  u := rfl
  n := rfl
  cm := h

/-! ## Rows above the largest label -/

theorem orN_more {f : ℕ → ℕ} {n m : ℕ} (hn : n ≤ m) (h : ∀ i, n ≤ i → i < m → f i = 0) : orN f m = orN f n := by
  induction m, hn using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    show Nat.lor (orN f m) (f m) = _
    rw [ih fun i h1 h2 => h i h1 (by omega), h m hm (by omega)]; exact Nat.or_zero _

theorem hset_sub (O : ℕ) (s : St) (P i : ℕ) (h : (hset O s P).testBit i = true) : s.u.testBit i = true := by
  have : ∀ m, (Nat.rec (motive := fun _ => ℕ) s.u (fun j r => Nat.land r (Nat.lor (s.h j) (no O (con O s P j)))) m : ℕ).testBit i = true → s.u.testBit i = true := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih =>
      intro h1
      refine ih ?_
      have h2 : ((Nat.rec (motive := fun _ => ℕ) s.u (fun j r => Nat.land r (Nat.lor (s.h j) (no O (con O s P j)))) m : ℕ) &&& (Nat.lor (s.h m) (no O (con O s P m)))).testBit i = true := h1
      rw [Nat.testBit_and, Bool.and_eq_true] at h2; exact h2.1
  exact this JH h

theorem wayS_more {n : ℕ} (hn : n ≤ 32) {s : St} (hu : ∀ i, s.u.testBit i = true → i < n) (P f : ℕ) : wayS 1 32 s P f = wayS 1 n s P f := by
  unfold wayS
  rw [orN_more hn]
  intro i h1 _
  have h2 : (rstS 1 s P f).testBit i = false := by
    by_contra h3
    rw [Bool.not_eq_false] at h3
    have h4 : ((hset 1 s P &&& f) &&& _).testBit i = true := h3
    rw [Nat.testBit_and, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_true] at h4
    have := hu i (hset_sub 1 s P i h4.1.1); omega
  have h3 : Nat.mul F (Nat.land (Nat.shiftRight (rstS 1 s P f) i) 1) = 0 := by
    have := spf_fl i (rstS 1 s P f)
    rw [h2] at this; exact this.trans (fl_zero.mpr (by decide))
  show Nat.land _ (Nat.mul F (Nat.land (Nat.shiftRight (rstS 1 s P f) i) 1)) = 0
  rw [h3]; exact Nat.and_zero _

theorem splS_more {n : ℕ} (hn : n ≤ 32) {s : St} (hu : ∀ i, s.u.testBit i = true → i < n) (P f : ℕ) : splS 1 32 s P f = splS 1 n s P f := by
  unfold splS; rw [wayS_more hn hu]

end Tammes.Lane.B
