import Tammes.FastStep

/-! # Soundness of the loop with the fast steps

`Fast.runs` reads the same tokens as `Big.runs`. A unit that it finishes is closed in the sense of `Tammes/BigUnit.lean`, so that both kinds of units can be used side by side. -/

noncomputable section
namespace Tammes.Fast
open Tammes.Wide Tammes.Packed Tammes.Big.W
open Hull27 Hull27.Atlas
open scoped Classical

theorem selrot (p B l : ℕ) : @Bool.rec (fun _ => ℕ) (Fast.rot p B l) (Nat.shiftRight B 0) (Nat.beq p 0) = Fast.rot p B l := by
  rw [Wide.sel_eq, nbeq]
  by_cases h : p = 0
  · subst h; rw [if_pos (by rfl)]; exact (rot0 _ _).symm
  · rw [if_neg (by simpa using h)]
theorem selrot8 (p H : ℕ) : @Bool.rec (fun _ => ℕ) (Fast.rot p (Nat.shiftRight H (nat_lit 8)) (Nat.land H (nat_lit 255))) (Nat.shiftRight H (nat_lit 8)) (Nat.beq p (nat_lit 0)) =
    Fast.rot p (Nat.shiftRight H (nat_lit 8)) (Nat.land H (nat_lit 255)) := selrot p (Nat.shiftRight H 8) _

theorem thr0G_eq {M p w s : ℕ} (hs : List ℕ) (r : Ag) : thr0G M p w s hs r = Big.thr M (Wide.nth 0 hs) p (Wide.del 0 hs) w s r (Ag.cons w s hs r) := by
  cases hs with
  | nil =>
    show Ag.cons w s [] r = Big.thr M 0 p [] w s r (Ag.cons w s [] r)
    unfold Big.thr
    rw [show Nat.land 0 255 = 0 from rfl]
    rfl
  | cons H os =>
    rw [← thr1F_eq]
    unfold thr0G thr1F
    dsimp only
    simp only [selrot8, thr2F]
    generalize e : Fast.rot p (Nat.shiftRight H 8) (Nat.land H 255) = B
    cases h : Nat.beq p 0 with
    | false => rw [← e]; rfl
    | true =>
      have p0 : p = 0 := Nat.eq_of_beq_eq_true h
      subst p0
      rw [← e, rot0]
      rfl

/-! ## The bank -/

variable {nv : ℕ} {T : Atlas nv} {s : ℕ → Fin nv → ℕ} {v0 : Fin nv} {C0 : Wide.Cls} {C : Big.Cls} {G : ℕ → ℕ → List ℕ → Prop}
  {w b : ℕ} {hs : List ℕ} {r : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool} {T1 m1 T2 m2 : ℕ}

theorem bankG_ok (X : Big.Ctx T z0 C0) (K : Slk T s v0 C) (hT : okT T1 m1 C = true) (hT2 : okT T2 m2 C = true) (S : St T s v0 w b hs) {i u : ℕ} (hi : i ≤ 31) (hu : u ≤ 31) (r : Ag) :
    (bankG T1 m1 T2 m2 C (8 * i) (8 * u) w b hs r).has (St T s v0) := by
  have S' := S
  obtain ⟨V, φ, Hs, R, E, -, -⟩ := S'
  have n28 := E.n28
  have ht : ∀ a b, V.τ a b ≤ 31 := fun a b => by
    by_cases k : V.τ a b = 0
    · omega
    · have := (R.map.dom _ _ k).2.2.2; omega
  have t0 : ∀ b, V.τ 0 b = 0 := fun b => by
    by_contra k
    have := (R.map.dom _ _ k).1.1; omega
  rw [bankG_eq E ht t0 hT hT2 hi hu]
  exact Big.W.bankT_ok X K S hi hu r

theorem bank2_tail {T m v u : ℕ} (hr : r.has G) (K : ℕ) : (bank2 T m C v u w b hs r K).has G := has_sel (has_sel (Or.inr hr) hr) (Big.W.bankT_tail hr)
theorem bank1G_tail {T m T2 m2 v u : ℕ} (hr : r.has G) (K : ℕ) : (bank1G T m T2 m2 C v u w b hs r K).has G := has_sel (has_sel (Or.inr hr) hr) (bank2_tail hr K)
theorem bankG_tail {T m T2 m2 v u : ℕ} (hr : r.has G) : (bankG T m T2 m2 C v u w b hs r).has G := bank1G_tail hr _

/-! ## The loop -/

theorem step3_eq (S : ℕ) (r : Ag) : step3 C ok S w b hs r = @Bool.rec (fun _ => Ag) (Big.fin C.m ok (Nat.land (Nat.shiftRight S 3) 1023) w b hs r)
    ((fun i => Big.thr C.m (Wide.nth i hs) (Nat.land (Nat.shiftRight S 5) 248) (Wide.del i hs) w b r (Ag.cons w b hs r)) (Nat.land (Nat.shiftRight S 3) 31)) (Nat.beq (Nat.land S 7) 0) := by
  unfold step3
  dsimp only
  rw [thr1F_eq]
  rfl

theorem step_ok (X : Big.Ctx T z0 C0) (K : Slk T s v0 C) (hT : okT T1 m1 C = true) (hT2 : okT T2 m2 C = true) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs)
    (S : St T s v0 w b hs) (t : ℕ) (r : Ag) : (step T1 m1 T2 m2 C ok t w b hs r).has (St T s v0) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
  unfold step
  rw [splitF_eq, thr0G_eq, step3_eq]
  refine has_sel ?_ (has_sel ?_ (has_sel ?_ (has_sel ?_ ?_)))
  · show (bankG T1 m1 T2 m2 C (Nat.land t 248) (Nat.land (Nat.shiftRight t 5) 248) w b hs r).has _
    rw [e1, e2]; exact bankG_ok X K hT hT2 S hi hj r
  · show (Big.split (Nat.land t 248) w b hs r).has _
    rw [e1]; exact Big.W.split_ok X S hi r
  · show (Big.thr C.m _ (Nat.land (Nat.shiftRight t 5) 248) _ w b r _).has _
    rw [e2, K.m]; exact Big.W.thr_ok X S 0 _ _
  · show (Big.thr C.m (nth _ hs) (Nat.land (Nat.shiftRight t 5) 248) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e2, K.m]; exact Big.W.thr_ok X S _ _ _
  · rw [K.m]; exact Big.W.fin_ok X hok S _ _

theorem step_tail (hr : r.has G) (t : ℕ) : (step T1 m1 T2 m2 C ok t w b hs r).has G := by
  unfold step
  rw [splitF_eq, thr0G_eq, step3_eq]
  exact has_sel (bankG_tail hr) (has_sel (Big.split_tail hr) (has_sel (Big.thr2_tail hr (Or.inr hr)) (has_sel (Big.thr2_tail hr (Or.inr hr)) (Big.W.fin_tail hr _))))

/-- a step for the first state of an agenda -/
def one (F : ℕ → ℕ → ℕ → List ℕ → Ag → Ag) (S : ℕ) (A : Ag) : Ag := Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => F S w b hs r) A

variable {F : ℕ → ℕ → ℕ → List ℕ → Ag → Ag}

theorem go_succ (f S : ℕ) (A : Ag) : go F (f + 1) S A =
    go F f (Nat.shiftRight S 52) (one F (Nat.shiftRight S 39) (one F (Nat.shiftRight S 26) (one F (Nat.shiftRight S 13) (one F S A)))) := rfl

/-- `F` keeps `G`: if `G` holds for some state of an agenda, then also after a step. -/
def Keeps (F : ℕ → ℕ → ℕ → List ℕ → Ag → Ag) (G : ℕ → ℕ → List ℕ → Prop) : Prop :=
  (∀ t w b hs r, G w b hs → (F t w b hs r).has G) ∧ ∀ t w b hs r, r.has G → (F t w b hs r).has G

theorem Keeps.one (k : Keeps F G) (t : ℕ) : ∀ A : Ag, A.has G → (one F t A).has G
  | .nil, h => h.elim
  | .cons w b hs r, h => h.elim (k.1 t w b hs r) (k.2 t w b hs r)

theorem Keeps.go (k : Keeps F G) (f : ℕ) : ∀ t A, A.has G → (go F f t A).has G := by
  induction f with
  | zero => intro t A h; exact h
  | succ f ih => intro t A h; rw [go_succ]; exact ih _ _ (k.one _ _ (k.one _ _ (k.one _ _ (k.one _ _ h))))

theorem Keeps.loops (k : Keeps F G) (L : List ℕ) : ∀ A : Ag, A.has G → (loops F L A).has G := by
  induction L with
  | nil => intro A h; exact h
  | cons t L ih =>
    intro A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ (k.go _ _ _ h)

theorem step_keeps (X : Big.Ctx T z0 C0) (K : Slk T s v0 C) (hT : okT T1 m1 C = true) (hT2 : okT T2 m2 C = true) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) :
    Keeps (step T1 m1 T2 m2 C ok) (St T s v0) :=
  ⟨fun t _ _ _ r S => step_ok X K hT hT2 hok S t r, fun t _ _ _ _ hr => step_tail hr t⟩

/-- If the fast checker ends with an empty agenda, no state of the first agenda is a part of `T`. -/
theorem runs_sound (X : Big.Ctx T z0 C0) (K : Slk T s v0 C) (hT : okT T1 m1 C = true) (hT2 : okT T2 m2 C = true) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs)
    {L : List ℕ} {A : Ag} (h : (runs T1 m1 T2 m2 C ok L A).done = true) : ¬A.has (St T s v0) := by
  intro hA
  have := (step_keeps X K hT hT2 hok).loops L A hA
  unfold runs at h
  cases hr : loops (step T1 m1 T2 m2 C ok) L A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h

/-- **A unit whose ends are closed is closed**: the same statement as `Big.W.unit_shut`, for the fast steps. -/
theorem unit_shut {J K : List ℕ → ℕ → Bool} {E : List Big.End} {L : List ℕ} (hT : okT T1 m1 C = true) (hT2 : okT T2 m2 C = true)
    (h : (runs T1 m1 T2 m2 C (Big.hook J K E) L (.cons w b hs .nil)).done = true) (hE : Closes.All nv C J K E) : Closes nv C J K w b hs :=
  fun _ _ _ X S no nc St => runs_sound X S hT hT2 (hook_ok X no nc (hE.ok X S no nc)) h (Or.inl St)

end Tammes.Fast
