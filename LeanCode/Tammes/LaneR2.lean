import Tammes.LaneR1

/-! # The invariant of all lanes

`Stg`: what one stage (an event or a triangle) does in the lanes, with the words `W l`. `Inv`: the lanes `l < L` hold the states of the paths `P l` after `d` words, and all tests
for neighbouring paths hold up to there. There is no arithmetic of bits in this file. -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

/-- no error in the own lanes; all labels are below `n` -/
structure Fin' (L v n : ℕ) (r : Rs) : Prop where
  e1 : ∀ l, l < L → ln l r.e1 = 0
  e2 : ∀ l, l < L → (l + 1 < L ∨ v = 1) → ln l r.e2 = 0
  u : ∀ l, l < L → ∀ i, (ln l r.s.u).testBit i = true → i < n

section
variable (K : Cas) (d : ℕ)
def Hi (s : St) (w : ℕ) : Prop := (rul K).act d w → ∀ i, (rul K).cho d w < i → ¬ (rul K).adm d s ((rul K).foc d w) i
def Lo (s : St) (w : ℕ) : Prop := (rul K).act d w → ∀ i, i < (rul K).cho d w → ¬ (rul K).adm d s ((rul K).foc d w) i
def Mi (s : St) (w w' : ℕ) : Prop := (rul K).act d w ∧ (rul K).act d w' ∧ (rul K).foc d w = (rul K).foc d w' ∧ (rul K).cho d w < (rul K).cho d w' ∧
  ∀ i, (rul K).cho d w < i → i < (rul K).cho d w' → ¬ (rul K).adm d s ((rul K).foc d w) i
def Ki (s : St) (w : ℕ) : Prop := (rul K).act d w ∧ ∀ i, ¬ (rul K).adm d s ((rul K).foc d w) i
end

structure Stg (K : Cas) (L v d : ℕ) (W : ℕ → ℕ) (r r' : Rs) : Prop where
  st : ∀ l, l < L → r'.s.ln l = (rul K).upd d (r.s.ln l) (W l)
  loc : ∀ l, l < L → Loc K d (r.s.ln l) (W l)
  vv : ∀ l, l + 1 < L → ln l r'.v = if ln l r.v = F ∨ W l ≠ W (l + 1) then F else 0
  vl : ∀ l, l < L → ln l r.v = F → ln l r'.v = F
  wl : ∀ l, l < L → ln l r.w = F → ln l r'.w = F
  wn : ∀ l, l + 1 < L → ln l r.v = 0 → W l ≠ W (l + 1) → ln (l + 1) r'.w = F
  mid : ∀ l, l + 1 < L → ln l r.v = 0 → r.s.ln l = r.s.ln (l + 1) → W l ≠ W (l + 1) → Mi K d (r.s.ln l) (W l) (W (l + 1))
  high : ∀ l, l < L → (l + 1 < L ∨ v = 1) → ln l r.v = F → Hi K d (r.s.ln l) (W l)
  low : ∀ l, l < L → ln l r.w = F → Lo K d (r.s.ln l) (W l)
  kill : ∀ l, l < L → ln l r'.k ≠ 0 → ln l r.k ≠ 0 ∨ Ki K d (r.s.ln l) (W l)

def Dif (a b : ℕ → ℕ) (d : ℕ) : Prop := ∃ e, e < d ∧ a e ≠ b e

structure Inv (K : Cas) (root : St) (L v w : ℕ) (P : ℕ → ℕ → ℕ) (d : ℕ) (r : Rs) : Prop where
  st : ∀ l, l < L → r.s.ln l = (rul K).st root (P l) d
  z : ∀ l e, d ≤ e → P l e = 0
  loc : ∀ l, l < L → ∀ e, e < d → Loc K e ((rul K).st root (P l) e) (P l e)
  vv : ∀ l, l + 1 < L → ln l r.v = if Dif (P l) (P (l + 1)) d then F else 0
  v1 : v = 1 → ln (L - 1) r.v = F
  w1 : w = 1 → ln 0 r.w = F
  ww : ∀ l, l + 1 < L → Dif (P l) (P (l + 1)) d → ln (l + 1) r.w = F
  mid : ∀ l, l + 1 < L → ∀ e, e < d → ¬ Dif (P l) (P (l + 1)) e → P l e ≠ P (l + 1) e → Mi K e ((rul K).st root (P l) e) (P l e) (P (l + 1) e)
  high : ∀ l, l + 1 < L → ∀ e, e < d → Dif (P l) (P (l + 1)) e → Hi K e ((rul K).st root (P l) e) (P l e)
  hl : v = 1 → ∀ e, e < d → Hi K e ((rul K).st root (P (L - 1)) e) (P (L - 1) e)
  low : ∀ l, l + 1 < L → ∀ e, e < d → Dif (P l) (P (l + 1)) e → Lo K e ((rul K).st root (P (l + 1)) e) (P (l + 1) e)
  lo0 : w = 1 → ∀ e, e < d → Lo K e ((rul K).st root (P 0) e) (P 0 e)
  kill : ∀ l, l < L → ln l r.k ≠ 0 → ∃ e, e < d ∧ Ki K e ((rul K).st root (P l) e) (P l e)

def ext (P : ℕ → ℕ → ℕ) (d : ℕ) (W : ℕ → ℕ) (l e : ℕ) : ℕ := if e = d then W l else P l e

variable {K : Cas} {root : St} {L v w : ℕ} {P : ℕ → ℕ → ℕ} {d : ℕ} {W : ℕ → ℕ} {r r' : Rs}

theorem ext_lt {l e : ℕ} (h : e < d) : ext P d W l e = P l e := if_neg (by omega)
theorem ext_eq (l : ℕ) : ext P d W l d = W l := if_pos rfl
theorem ext_st (l : ℕ) {e : ℕ} (h : e ≤ d) : (rul K).st root (ext P d W l) e = (rul K).st root (P l) e := Rules.st_congr e fun i hi => ext_lt (by omega)
theorem ext_dif (l m : ℕ) {e : ℕ} (h : e ≤ d) : Dif (ext P d W l) (ext P d W m) e ↔ Dif (P l) (P m) e := by
  constructor
  · rintro ⟨i, hi, h1⟩; rw [ext_lt (by omega), ext_lt (by omega)] at h1; exact ⟨i, hi, h1⟩
  · rintro ⟨i, hi, h1⟩; exact ⟨i, hi, by rw [ext_lt (by omega), ext_lt (by omega)]; exact h1⟩
theorem ext_dif' (l m : ℕ) : Dif (ext P d W l) (ext P d W m) (d + 1) ↔ Dif (P l) (P m) d ∨ W l ≠ W m := by
  constructor
  · rintro ⟨i, hi, h1⟩
    rcases Nat.lt_or_ge i d with h | h
    · exact Or.inl ((ext_dif l m le_rfl).mp ⟨i, h, h1⟩)
    · obtain rfl : i = d := by omega
      rw [ext_eq, ext_eq] at h1; exact Or.inr h1
  · rintro (h | h)
    · obtain ⟨i, hi, h1⟩ := (ext_dif (W := W) l m le_rfl).mpr h; exact ⟨i, by omega, h1⟩
    · exact ⟨d, by omega, by rw [ext_eq, ext_eq]; exact h⟩

theorem F_ne : F ≠ 0 := by decide

theorem Inv.v_iff (h : Inv K root L v w P d r) {l : ℕ} (hl : l + 1 < L) : (ln l r.v = F ↔ Dif (P l) (P (l + 1)) d) ∧ (ln l r.v = 0 ↔ ¬ Dif (P l) (P (l + 1)) d) := by
  rw [h.vv l hl]; split_ifs with h1 <;> simp [h1, F_ne, F_ne.symm]

theorem Inv.same (h : Inv K root L v w P d r) {l : ℕ} (hl : l + 1 < L) (h1 : ¬ Dif (P l) (P (l + 1)) d) : r.s.ln l = r.s.ln (l + 1) := by
  rw [h.st l (by omega), h.st (l + 1) hl]
  exact Rules.st_congr d fun e he => by_contra fun h2 => h1 ⟨e, he, h2⟩

/-- **One stage.** -/
theorem Inv.step (h : Inv K root L v w P d r) (g : Stg K L v d W r r') (hL : 0 < L) : Inv K root L v w (ext P d W) (d + 1) r' where
  st l hl := by
    rw [g.st l hl, h.st l hl]
    show _ = (rul K).upd d ((rul K).st root (ext P d W l) d) (ext P d W l d)
    rw [ext_eq, ext_st l le_rfl]
  z l e he := by rw [ext, if_neg (by omega)]; exact h.z l e (by omega)
  loc l hl e he := by
    rw [ext_st l (by omega)]
    rcases Nat.lt_or_ge e d with h1 | h1
    · rw [ext_lt h1]; exact h.loc l hl e h1
    · obtain rfl : e = d := by omega
      rw [ext_eq, ← h.st l hl]; exact g.loc l hl
  vv l hl := by rw [g.vv l hl]; simp only [(h.v_iff hl).1, ext_dif']
  v1 hv := g.vl _ (by omega) (h.v1 hv)
  w1 hw := g.wl _ hL (h.w1 hw)
  ww l hl h1 := by
    by_cases h2 : Dif (P l) (P (l + 1)) d
    · exact g.wl _ hl (h.ww l hl h2)
    · exact g.wn l hl ((h.v_iff hl).2.mpr h2) (((ext_dif' l (l + 1)).mp h1).resolve_left h2)
  mid l hl e he h1 h2 := by
    rw [ext_dif _ _ (by omega)] at h1
    rw [ext_st l (by omega)]
    rcases Nat.lt_or_ge e d with h3 | h3
    · rw [ext_lt h3, ext_lt h3] at h2 ⊢; exact h.mid l hl e h3 h1 h2
    · obtain rfl : e = d := by omega
      rw [ext_eq, ext_eq] at h2 ⊢; rw [← h.st l (by omega)]
      exact g.mid l hl ((h.v_iff hl).2.mpr h1) (h.same hl h1) h2
  high l hl e he h1 := by
    rw [ext_dif _ _ (by omega)] at h1
    rw [ext_st l (by omega)]
    rcases Nat.lt_or_ge e d with h3 | h3
    · rw [ext_lt h3]; exact h.high l hl e h3 h1
    · obtain rfl : e = d := by omega
      rw [ext_eq, ← h.st l (by omega)]; exact g.high l (by omega) (Or.inl hl) ((h.v_iff hl).1.mpr h1)
  hl hv e he := by
    rw [ext_st _ (by omega)]
    rcases Nat.lt_or_ge e d with h3 | h3
    · rw [ext_lt h3]; exact h.hl hv e h3
    · obtain rfl : e = d := by omega
      rw [ext_eq, ← h.st _ (by omega)]; exact g.high _ (by omega) (Or.inr hv) (h.v1 hv)
  low l hl e he h1 := by
    rw [ext_dif _ _ (by omega)] at h1
    rw [ext_st _ (by omega)]
    rcases Nat.lt_or_ge e d with h3 | h3
    · rw [ext_lt h3]; exact h.low l hl e h3 h1
    · obtain rfl : e = d := by omega
      rw [ext_eq, ← h.st _ hl]; exact g.low _ hl (h.ww l hl h1)
  lo0 hw e he := by
    rw [ext_st _ (by omega)]
    rcases Nat.lt_or_ge e d with h3 | h3
    · rw [ext_lt h3]; exact h.lo0 hw e h3
    · obtain rfl : e = d := by omega
      rw [ext_eq, ← h.st _ hL]; exact g.low _ hL (h.w1 hw)
  kill l hl h1 := by
    rcases g.kill l hl h1 with h2 | h2
    · obtain ⟨e, he, h3⟩ := h.kill l hl h2
      exact ⟨e, by omega, by rw [ext_st l (by omega), ext_lt he]; exact h3⟩
    · exact ⟨d, by omega, by rw [ext_st l le_rfl, ext_eq, ← h.st l hl]; exact h2⟩

/-- the tests of the invariant are those of `Next` -/
theorem Inv.next (h : Inv K root L v w P d r) {l : ℕ} (hl : l + 1 < L) : Next (rul K) root d (P l) (P (l + 1)) (Dif (P l) (P (l + 1))) where
  zero := by rintro ⟨e, he, _⟩; omega
  mono e _ := by rintro ⟨i, hi, h1⟩; exact ⟨i, by omega, h1⟩
  same e _ h1 := by_contra fun h2 => h1 ⟨e, by omega, h2⟩
  mid e he h1 h2 := by
    refine h.mid l hl e he h1 fun h3 => h1 ?_
    obtain ⟨i, hi, h4⟩ := h2
    rcases Nat.lt_or_ge i e with h5 | h5
    · exact ⟨i, h5, h4⟩
    · obtain rfl : i = e := by omega
      exact absurd h3 h4
  high e he h1 := h.high l hl e he h1
  low e he h1 := h.low l hl e he h1

/-- **The own lanes of a block**: the object that reaches the first path reaches the last one. -/
theorem Inv.reach {Q : Rt} {W G : St → Prop} (sem : Sem Q W G) (h : Inv Q.K Q.root L v w P d r) (hL : 0 < L)
    (own : ∀ l, l + 1 < L → ¬ Follows (rul Q.K) Q.root (Real W G) (P l) d) (h0 : w = 1 ∨ Reach (rul Q.K) Q.root (Real W G) d (P 0)) :
    Reach (rul Q.K) Q.root (Real W G) d (P (L - 1)) := by
  have hs : ∀ l, l < L → Steps (rul Q.K) Q.root (Real W G) d (P l) := fun l hl => steps_of sem (h.loc l hl)
  refine Reach.chain (V := fun l => Dif (P l) (P (l + 1))) (L - 1) (fun l hl => hs l (by omega)) (fun l hl => h.next (by omega)) (fun l hl => own l (by omega)) ?_
  rcases h0 with h0 | h0
  · exact Reach.first (hs 0 hL) (by show Real W G 0 Q.root; simp only [Real]; exact sem.root) fun e he => h.lo0 h0 e he
  · exact h0

/-- a killed lane is not followed -/
theorem Inv.killed {Q : Rt} {W G : St → Prop} (sem : Sem Q W G) (h : Inv Q.K Q.root L v w P d r) {l : ℕ} (hl : l < L) (hk : ln l r.k ≠ 0) :
    ¬ Follows (rul Q.K) Q.root (Real W G) (P l) d := fun hf => by
  obtain ⟨e, he, h1, h2⟩ := h.kill l hl hk
  obtain ⟨i, h3, _⟩ := (steps_of sem (h.loc l hl) e he (hf e he.le)).1 h1
  exact h2 i h3

end Tammes.Lane.B
