import Tammes.FastPlain
import Tammes.FastRun

/-! # Soundness of the fast steps without tables

`runs0` in place of `Big.runs`, `hookF` in place of `Big.hook` and `unit_shut0` in place of `Big.W.unit_shut`: nothing else changes in a unit. -/

noncomputable section
namespace Tammes.Fast
open Tammes.Wide Tammes.Packed Tammes.Big.W
open Hull27 Hull27.Atlas
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {s : ℕ → Fin nv → ℕ} {v0 : Fin nv} {C0 : Wide.Cls} {C : Big.Cls} {G : ℕ → ℕ → List ℕ → Prop}
  {w b : ℕ} {hs : List ℕ} {r : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

/-! ## The ends -/

theorem eqF_eq (l : List ℕ) : ∀ m, eqF l m = eqs l m := by
  induction l with
  | nil => intro m; cases m <;> rfl
  | cons x l ih =>
    intro m
    cases m with
    | nil => rfl
    | cons y m =>
      show @Bool.rec (fun _ => Bool) false (eqF l m) (Nat.beq x y) = and (Nat.beq x y) (eqs l m)
      rw [ih]; cases Nat.beq x y <;> rfl
theorem isEndF_eq (J K : List ℕ → ℕ → Bool) (w b : ℕ) (hs : List ℕ) (e : Big.End) : isEndF J K w b hs e = Big.isEnd J K w b hs e := by
  cases e with
  | st w' b' hs' =>
    show @Bool.rec (fun _ => Bool) false (@Bool.rec (fun _ => Bool) false (eqF hs hs') (Nat.beq b b')) (Nat.beq w w') = and (Nat.beq w w') (and (Nat.beq b b') (eqs hs hs'))
    rw [eqF_eq]; cases Nat.beq w w' <;> cases Nat.beq b b' <;> rfl
  | fin d => cases hs <;> rfl
  | cut d => rfl
theorem endAt_eq (P : Big.End → Bool) (i : ℕ) : ∀ E, endAt P i E = List.rec (motive := fun _ => Bool) false (fun e _ _ => P e) (List.drop i E) := by
  induction i with
  | zero => intro E; rfl
  | succ i ih =>
    intro E
    cases E with
    | nil => rfl
    | cons e E => exact ih E
theorem hookF_eq (J K : List ℕ → ℕ → Bool) (E : List Big.End) : hookF J K E = Big.hook J K E := by
  funext i w b hs
  unfold hookF Big.hook
  rw [endAt_eq, show isEndF J K w b hs = Big.isEnd J K w b hs from funext (isEndF_eq J K w b hs)]

/-! ## The steps -/

theorem step0_ok (X : Big.Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs)
    (S : St T s v0 w b hs) (t : ℕ) (r : Ag) : (step0 C ok t w b hs r).has (St T s v0) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
  unfold step0
  rw [splitF_eq, thr0G_eq, step3_eq]
  refine has_sel ?_ (has_sel ?_ (has_sel ?_ (has_sel ?_ ?_)))
  · show (Big.thr C.m _ (Nat.land (Nat.shiftRight t 5) 248) _ w b r _).has _
    rw [e2, K.m]; exact Big.W.thr_ok X S 0 _ _
  · show (Big.split (Nat.land t 248) w b hs r).has _
    rw [e1]; exact Big.W.split_ok X S hi r
  · show (Big.bankT C (Nat.land t 248) (Nat.land (Nat.shiftRight t 5) 248) w b hs r).has _
    rw [e1, e2]; exact Big.W.bankT_ok X K S hi hj r
  · show (Big.thr C.m (nth _ hs) (Nat.land (Nat.shiftRight t 5) 248) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e2, K.m]; exact Big.W.thr_ok X S _ _ _
  · rw [K.m]; exact Big.W.fin_ok X hok S _ _

theorem step0_tail (hr : r.has G) (t : ℕ) : (step0 C ok t w b hs r).has G := by
  unfold step0
  rw [splitF_eq, thr0G_eq, step3_eq]
  exact has_sel (Big.thr2_tail hr (Or.inr hr)) (has_sel (Big.split_tail hr) (has_sel (Big.W.bankT_tail hr) (has_sel (Big.thr2_tail hr (Or.inr hr)) (Big.W.fin_tail hr _))))

theorem step0_keeps (X : Big.Ctx T z0 C0) (K : Slk T s v0 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) : Keeps (step0 C ok) (St T s v0) :=
  ⟨fun t _ _ _ r S => step0_ok X K hok S t r, fun t _ _ _ _ hr => step0_tail hr t⟩

theorem loops_sound {F : ℕ → ℕ → ℕ → List ℕ → Ag → Ag} (k : Keeps F G) {L : List ℕ} {A : Ag} (h : (loops F L A).done = true) : ¬A.has G := by
  intro hA
  have := k.loops L A hA
  cases hr : loops F L A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h

/-- **A unit whose ends are closed is closed**: the same statement as `Big.W.unit_shut`, for `runs0` and `hookF`. -/
theorem unit_shut0 {J K : List ℕ → ℕ → Bool} {E : List Big.End} {L : List ℕ}
    (h : (runs0 C (hookF J K E) L (.cons w b hs .nil)).done = true) (hE : Closes.All nv C J K E) : Closes nv C J K w b hs :=
  fun _ _ _ X S no nc St => loops_sound (step0_keeps X S (by rw [hookF_eq]; exact hook_ok X no nc (hE.ok X S no nc))) h (Or.inl St)
/-- the same for the fast steps with tables -/
theorem unit_shutF {J K : List ℕ → ℕ → Bool} {E : List Big.End} {L : List ℕ} {T1 m1 T2 m2 : ℕ} (hT : okT T1 m1 C = true) (hT2 : okT T2 m2 C = true)
    (h : (runs T1 m1 T2 m2 C (hookF J K E) L (.cons w b hs .nil)).done = true) (hE : Closes.All nv C J K E) : Closes nv C J K w b hs :=
  unit_shut hT hT2 (by rw [← hookF_eq]; exact h) hE

end Tammes.Fast
