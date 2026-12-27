import Tammes.CubMap

/-! # The relation of a pass, and a pass for a configuration -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset

theorem lsub {α : Type*} (f g : α → ℝ) : ∀ L : List α, (L.map fun a => f a - g a).sum = (L.map f).sum - (L.map g).sum
  | [] => by simp
  | a :: L => by simp only [List.map_cons, List.sum_cons, lsub f g L]; ring

/-- **the angle sums**: for all integer weights of the vertices the weighted angles of all faces have the sum `2 π Σ w` -/
def AngS (nv : ℕ) (fs : List Fc) (x : ℕ → ℝ) : Prop := ∀ w : ℕ → ℤ, (fs.map fun f => Om3 (fun r => w (f.v r)) fun o => x (f.e o)).sum = 2 * Real.pi * ∑ v ∈ range nv, (w v : ℝ)

section
variable {h T nv : ℕ} {fs : List Fc} {ls : List (List Ch)} {l0 l1 l2 : List ℕ} (S : Stat h T nv fs ls l0 l1 l2) {t an pf Lo Hi : ℕ} {A : ℕ → ℝ}
  (FL : ∀ f ∈ fs, FaceLine t an pf Lo Hi f.a f.b f.c fun o => A (f.e o)) (aA : AngS nv fs A) {x : ℕ → ℝ} (ax : AngS nv fs x)
  {l u : ℕ → ℕ} (bl : Bx h Lo l) (bu : Bx h Hi u) {X : ℕ → ℝ} (hX : ∀ e < h, (l e : ℝ) ≤ X e ∧ X e ≤ u e) (hx : ∀ f ∈ fs, ∀ o < 3, X (f.e o) = 2 ^ 42 * x (f.e o))
include S FL aA ax bl bu hX hx

theorem Stat.rel (W : ℕ) : Rel h l0 l1 l2 (av t an pf Lo Hi ls 0) (av t an pf Lo Hi ls 1) (av t an pf Lo Hi ls 2) (pl l u X) W := by
  intro m hm
  set w : ℕ → ℤ := fun v => (wt W (v + 1) : ℤ) - 2 ^ 30 with hw
  have wb : ∀ v, |w v| ≤ 2 ^ 30 := fun v => by have := wt_lt W (v + 1); rw [hw, abs_le]; dsimp only; constructor <;> omega
  rw [S.sum]
  have each : ∀ f ∈ fs, ∑ o ∈ range 3, ∑ s ∈ range 4, be s (pl l u X (f.p h o % h)) * ((m (f.p h o) s - ∑ r ∈ range 7, |Cub.vl l0 l1 l2 (av t an pf Lo Hi ls 0) (av t an pf Lo Hi ls 1) (av t an pf Lo Hi ls 2) W (f.p h o) (4 * (9 + r) + s)| : ℤ) - 24 * 2 ^ 30)
      ≤ 2 ^ 50 * (Om3 (fun r => w (f.v r)) (fun o => x (f.e o)) - Om3 (fun r => w (f.v r)) fun o => A (f.e o)) := fun f hf => by
    have pm : ∀ o < 3, f.p h o % h = f.e o := fun o ho => by unfold Fc.p; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (S.el f hf o ho)]
    have ve : ∀ o < 3, ∀ j, Cub.vl l0 l1 l2 (av t an pf Lo Hi ls 0) (av t an pf Lo Hi ls 1) (av t an pf Lo Hi ls 2) W (f.p h o) j = va t an pf Lo Hi f.a f.b f.c (fun r => w (f.v r)) o j := fun o ho j => by
      obtain ⟨c0, c1, c2⟩ := S.co f hf o ho
      unfold Cub.vl va av ent
      rw [c0, c1, c2, S.ch f hf o ho]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hw]
      rfl
    have rm : ∀ o < 3, f.p h o ∈ real h l0 := fun o ho => by
      rw [S.real_eq, List.mem_toFinset]
      refine List.mem_flatMap.mpr ⟨f, hf, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false]
      interval_cases o <;> simp
    have k := (FL f hf).low (fun o => x (f.e o)) (fun o => pl l u X (f.e o)) (fun o ho => by
      have eh := S.el f hf o ho
      obtain ⟨h1, h2⟩ := hX _ eh
      refine ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith), ?_⟩
      show 2 ^ 42 * x (f.e o) = (fe Lo (f.e o) : ℝ) + _ * ((fe Hi (f.e o) : ℝ) - fe Lo (f.e o))
      rw [← hx f hf o ho, fe_eq bl eh, fe_eq bu eh, pl]
      rcases eq_or_ne ((u (f.e o) : ℝ) - l (f.e o)) 0 with z | z
      · rw [z, mul_zero]; linarith
      · field_simp; ring) (fun r => w (f.v r)) (fun r _ => wb _) (fun o s => m (f.p h o) s) (fun o ho s hs g hg => by
        have := hm _ (rm o ho) s hs g hg
        rw [ve o ho] at this; exact this)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun o ho => Finset.sum_congr rfl fun s _ => ?_)) k
    have ho := mem_range.mp ho
    rw [pm o ho]
    simp only [ve o ho]
  refine (List.sum_le_sum each).trans (le_of_eq ?_)
  rw [List.sum_map_mul_left, lsub, ax w, aA w, sub_self, mul_zero]

variable {ks ch : ℕ} {ms : List (ℕ × ℕ × ℕ × ℕ)} (hk : ks = kst (4 * (2 * h)) l0) (hm : ms = (List.range nv).map fun v => mk4 (4 * (2 * h)) l0 l1 l2 (v + 1)) (hc : 72 * 2 ^ 30 * (3 * fs.length) ≤ ch)
include hk hm hc

/-- **A pass shrinks the box of a configuration.** -/
theorem Stat.pass (rs : List ℕ) (ck : pas t an pf Lo Hi h ks ch ls ms rs = true) :
    ∃ l' u' : ℕ → ℕ, Bx h (nLo h Lo (acc rs 0)) l' ∧ Bx h (nHi h Hi (acc rs 0)) u' ∧ ∀ e < h, (l' e : ℝ) ≤ X e ∧ X e ≤ u' e :=
  pass_ok (ch := ch) S.chunks (S.cols FL (r := 0) (by norm_num)) (S.cols FL (r := 1) (by norm_num)) (S.cols FL (r := 2) (by norm_num)) (by rw [S.card]; exact hc) bl bu hX (S.rel FL aA ax bl bu hX hx) rs
    (by rw [← hk, ← hm]; exact ck) rfl

/-- **An exclusion.** -/
theorem Stat.excl (W : ℕ) (ck : exc t an pf Lo Hi h ks ch ls ms W = true) : False :=
  pass_ex (ch := ch) S.chunks (S.cols FL (r := 0) (by norm_num)) (S.cols FL (r := 1) (by norm_num)) (S.cols FL (r := 2) (by norm_num)) (by rw [S.card]; exact hc) bl bu hX (S.rel FL aA ax bl bu hX hx) (W := W)
    (by rw [← hk, ← hm]; exact ck)
end
end Tammes.Cub
