module
public import Mathlib.Order.Basic
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Data.Nat.Init
public import Mathlib.Tactic.Common

/-! # Completeness of a search from tests on neighbouring paths

As `CAP.Lanes.Reach`, for paths with two kinds of steps. A path is a sequence of words, one for each depth. A word with a choice (`act`) has a focus and the number of the choice; a word
without a choice changes the state in a fixed way, for example it divides a set of labels. `Real d s`: the object of the search realizes the state `s` at the depth `d`.

`Reach a`: the object follows the path `a` to its end, or up to a depth where it leaves it with a larger choice. `Reach.next` moves this from a path to the next one: up to the first
difference the two paths have the same words; there the choice increases and no admissible choice lies between; below it the first path has last choices, the second one first choices. -/

@[expose] public section
set_option autoImplicit false
namespace Tammes.Lane.B

structure Rules (σ φ : Type) where
  act : ℕ → ℕ → Prop
  foc : ℕ → ℕ → φ
  cho : ℕ → ℕ → ℕ
  /-- the next state after the choice `i` -/
  chs : ℕ → σ → φ → ℕ → σ
  /-- the next state without a choice -/
  aut : ℕ → σ → ℕ → σ
  adm : ℕ → σ → φ → ℕ → Prop

variable {σ φ : Type} (R : Rules σ φ) (root : σ) (Real : ℕ → σ → Prop) (D : ℕ)

open Classical in
noncomputable def Rules.upd (d : ℕ) (s : σ) (w : ℕ) : σ := if R.act d w then R.chs d s (R.foc d w) (R.cho d w) else R.aut d s w

/-- The state of the path before the depth `d`. -/
noncomputable def Rules.st (a : ℕ → ℕ) : ℕ → σ
  | 0 => root
  | d + 1 => R.upd d (Rules.st a d) (a d)

variable {R root Real D}

theorem Rules.st_act {a : ℕ → ℕ} {d : ℕ} (h : R.act d (a d)) :
    R.st root a (d + 1) = R.chs d (R.st root a d) (R.foc d (a d)) (R.cho d (a d)) := by simp [Rules.st, Rules.upd, h]

theorem Rules.st_idle {a : ℕ → ℕ} {d : ℕ} (h : ¬ R.act d (a d)) : R.st root a (d + 1) = R.aut d (R.st root a d) (a d) := by simp [Rules.st, Rules.upd, h]

theorem Rules.st_congr {a b : ℕ → ℕ} : ∀ d, (∀ e, e < d → a e = b e) → R.st root a d = R.st root b d
  | 0, _ => rfl
  | d + 1, h => by simp only [Rules.st]; rw [Rules.st_congr d fun e he => h e (by omega), h d (by omega)]

variable (R root Real D)

/-- The object realizes all states of the path up to the depth `d`. -/
def Follows (a : ℕ → ℕ) (d : ℕ) : Prop := ∀ e, e ≤ d → Real e (R.st root a e)

def Reach (a : ℕ → ℕ) : Prop := ∃ d, d ≤ D ∧ Follows R root Real a d ∧ (d = D ∨
  d < D ∧ R.act d (a d) ∧ ∃ i, R.cho d (a d) < i ∧ R.adm d (R.st root a d) (R.foc d (a d)) i ∧ Real (d + 1) (R.chs d (R.st root a d) (R.foc d (a d)) i))

/-- A realized state has a realized admissible choice, and it stays realized without a choice. -/
def Steps (a : ℕ → ℕ) : Prop := ∀ d, d < D → Real d (R.st root a d) →
  (R.act d (a d) → ∃ i, R.adm d (R.st root a d) (R.foc d (a d)) i ∧ Real (d + 1) (R.chs d (R.st root a d) (R.foc d (a d)) i)) ∧
    (¬ R.act d (a d) → Real (d + 1) (R.aut d (R.st root a d) (a d)))

/-- The tests for two consecutive paths. `v d` says that the paths differ before the depth `d`. -/
structure Next (a b : ℕ → ℕ) (v : ℕ → Prop) : Prop where
  zero : ¬ v 0
  mono : ∀ d, d < D → v d → v (d + 1)
  same : ∀ d, d < D → ¬ v (d + 1) → a d = b d
  mid : ∀ d, d < D → ¬ v d → v (d + 1) → R.act d (a d) ∧ R.act d (b d) ∧ R.foc d (a d) = R.foc d (b d) ∧ R.cho d (a d) < R.cho d (b d) ∧
    ∀ i, R.cho d (a d) < i → i < R.cho d (b d) → ¬ R.adm d (R.st root a d) (R.foc d (a d)) i
  high : ∀ d, d < D → v d → R.act d (a d) → ∀ i, R.cho d (a d) < i → ¬ R.adm d (R.st root a d) (R.foc d (a d)) i
  low : ∀ d, d < D → v d → R.act d (b d) → ∀ i, i < R.cho d (b d) → ¬ R.adm d (R.st root b d) (R.foc d (b d)) i

variable {R root Real D}

/-- From a depth on, below which the path has only first choices, the object follows the path or leaves it above. -/
theorem descend {b : ℕ → ℕ} (hs : Steps R root Real D b) : ∀ m d, d + m = D → Follows R root Real b d →
    (∀ e, d ≤ e → e < D → R.act e (b e) → ∀ i, i < R.cho e (b e) → ¬ R.adm e (R.st root b e) (R.foc e (b e)) i) → Reach R root Real D b := by
  intro m
  induction m with
  | zero => intro d hd h _; exact ⟨d, by omega, h, Or.inl (by omega)⟩
  | succ m ih =>
    intro d hd h low
    have hd' : d < D := by omega
    have ext : Real (d + 1) (R.st root b (d + 1)) → Follows R root Real b (d + 1) := fun h1 e he => by
      rcases Nat.lt_or_ge e (d + 1) with h2 | h2
      · exact h e (by omega)
      · rw [show e = d + 1 by omega]; exact h1
    by_cases ha : R.act d (b d)
    · obtain ⟨i, i1, i2⟩ := (hs d hd' (h d le_rfl)).1 ha
      rcases lt_trichotomy i (R.cho d (b d)) with hi | hi | hi
      · exact absurd i1 (low d le_rfl hd' ha i hi)
      · exact ih (d + 1) (by omega) (ext (by rw [Rules.st_act ha, ← hi]; exact i2)) fun e he => low e (by omega)
      · exact ⟨d, hd'.le, h, Or.inr ⟨hd', ha, i, hi, i1, i2⟩⟩
    · exact ih (d + 1) (by omega) (ext (by rw [Rules.st_idle ha]; exact (hs d hd' (h d le_rfl)).2 ha)) fun e he => low e (by omega)

theorem Reach.first {a : ℕ → ℕ} (hs : Steps R root Real D a) (hr : Real 0 root)
    (low : ∀ d, d < D → R.act d (a d) → ∀ i, i < R.cho d (a d) → ¬ R.adm d (R.st root a d) (R.foc d (a d)) i) : Reach R root Real D a :=
  descend hs D 0 (by omega) (fun e he => by rw [show e = 0 by omega]; exact hr) fun e _ he => low e he

theorem Reach.last {a : ℕ → ℕ} (h : Reach R root Real D a)
    (high : ∀ d, d < D → R.act d (a d) → ∀ i, R.cho d (a d) < i → ¬ R.adm d (R.st root a d) (R.foc d (a d)) i) : Follows R root Real a D := by
  obtain ⟨d, _, h1, h2 | ⟨h2, h3, i, h4, h5, _⟩⟩ := h
  · rwa [h2] at h1
  · exact absurd h5 (high d h2 h3 i h4)

theorem Next.st_eq {a b : ℕ → ℕ} {v : ℕ → Prop} (h : Next R root D a b v) : ∀ d, d ≤ D → ¬ v d → R.st root a d = R.st root b d := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro hd hv
    show R.upd d (R.st root a d) (a d) = R.upd d (R.st root b d) (b d)
    rw [ih (by omega) fun h' => hv (h.mono d hd h'), h.same d hd hv]

theorem Next.mono' {a b : ℕ → ℕ} {v : ℕ → Prop} (h : Next R root D a b v) {d : ℕ} (hd : v d) : ∀ k, d + k ≤ D → v (d + k)
  | 0, _ => hd
  | k + 1, hk => h.mono (d + k) (by omega) (h.mono' hd k (by omega))

/-- **From a path to the next one.** -/
theorem Reach.next {a b : ℕ → ℕ} {v : ℕ → Prop} (h : Reach R root Real D a) (hn : Next R root D a b v)
    (hs : Steps R root Real D b) : Follows R root Real a D ∨ Reach R root Real D b := by
  obtain ⟨d, hd, h1, h2 | ⟨h2, h3, i, h4, h5, h6⟩⟩ := h
  · rw [h2] at h1; exact Or.inl h1
  right
  have hvd : ¬ v d := fun hv => hn.high d h2 hv h3 i h4 h5
  have hf : Follows R root Real b d := fun e he => by
    rw [← hn.st_eq e (by omega) fun hv => hvd (by have := hn.mono' hv (d - e) (by omega); rwa [show e + (d - e) = d by omega] at this)]; exact h1 e he
  have est := hn.st_eq d hd hvd
  by_cases hv : v (d + 1)
  · obtain ⟨_, m2, m3, m4, m5⟩ := hn.mid d h2 hvd hv
    rcases lt_trichotomy i (R.cho d (b d)) with hi | hi | hi
    · exact absurd h5 (m5 i h4 hi)
    · refine descend hs (D - (d + 1)) (d + 1) (by omega) (fun e he => ?_) fun e he heD ha => hn.low e heD ?_ ha
      · rcases Nat.lt_or_ge e (d + 1) with h7 | h7
        · exact hf e (by omega)
        · rw [show e = d + 1 by omega, Rules.st_act m2, ← hi, ← est, ← m3]; exact h6
      · have := hn.mono' hv (e - (d + 1)) (by omega)
        rwa [show d + 1 + (e - (d + 1)) = e by omega] at this
    · exact ⟨d, hd, hf, Or.inr ⟨h2, m2, i, hi, by rw [← est, ← m3]; exact h5, by rw [← est, ← m3]; exact h6⟩⟩
  · have e := hn.same d h2 hv
    exact ⟨d, hd, hf, Or.inr ⟨h2, by rw [← e]; exact h3, i, by rw [← e]; exact h4, by rw [← est, ← e]; exact h5, by rw [← est, ← e]; exact h6⟩⟩

/-- The end of a path may be moved over depths without a choice; the words above both ends do not matter. -/
theorem Reach.len {a b : ℕ → ℕ} {D' : ℕ} (h : Reach R root Real D a) (hs : Steps R root Real D' b) (e : ∀ d, d < D → d < D' → a d = b d)
    (ha : ∀ d, D' ≤ d → d < D → ¬ R.act d (a d)) (hb : ∀ d, D ≤ d → d < D' → ¬ R.act d (b d)) : Reach R root Real D' b := by
  obtain ⟨d, hd, h1, h2⟩ := h
  have hst : ∀ c, c ≤ D → c ≤ D' → R.st root a c = R.st root b c := fun c h3 h4 => Rules.st_congr c fun i hi => e i (by omega) (by omega)
  by_cases hdD : d < D'
  · have hf : Follows R root Real b d := fun c hc => by rw [← hst c (by omega) (by omega)]; exact h1 c hc
    rcases h2 with h2 | ⟨h2, h3, i, h4, h5, h6⟩
    · exact descend hs (D' - d) d (by omega) hf fun c hc hc' hact => absurd hact (hb c (by omega) hc')
    · have e1 := e d h2 hdD
      have e2 := hst d (by omega) (by omega)
      exact ⟨d, by omega, hf, Or.inr ⟨hdD, by rw [← e1]; exact h3, i, by rw [← e1]; exact h4, by rw [← e1, ← e2]; exact h5, by rw [← e1, ← e2]; exact h6⟩⟩
  · exact ⟨D', le_rfl, fun c hc => by rw [← hst c (by omega) hc]; exact h1 c (by omega), Or.inl rfl⟩

/-- **A list of consecutive paths.** `own`: the paths `0 .. n - 1` cannot be followed to the end; then the object reaches the path `n`. -/
theorem Reach.chain {P : ℕ → ℕ → ℕ} {V : ℕ → ℕ → Prop} (n : ℕ) (hs : ∀ l, l ≤ n → Steps R root Real D (P l)) (hn : ∀ l, l < n → Next R root D (P l) (P (l + 1)) (V l))
    (own : ∀ l, l < n → ¬ Follows R root Real (P l) D) (h : Reach R root Real D (P 0)) : Reach R root Real D (P n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have h1 := ih (fun l hl => hs l (by omega)) (fun l hl => hn l (by omega)) fun l hl => own l (by omega)
    exact (h1.next (hn n (by omega)) (hs (n + 1) le_rfl)).resolve_left (own n (by omega))

end Tammes.Lane.B
