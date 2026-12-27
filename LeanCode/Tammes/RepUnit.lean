import Tammes.RepRun
import Tammes.RepUnitK
import Tammes.BigUnit

/-! # Units and roots with the rule of the representative

`ClosesR … J K R w b hs`: the pending state is closed for every triangulation and every pair (root, first neighbour) to which the test `R` never applies. `Closes.rep`: every
state that is closed without the rule is closed with it, so units of both kinds can be used together. -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed Tammes.Big.W
open Hull27 Hull27.Atlas Finset
open Tammes.Fast (runs0 loops_sound hookF hookF_eq)
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {s : ℕ → Fin nv → ℕ} {v0 : Fin nv × Fin nv} {C0 : Wide.Cls} {C : Big.Cls} {w b : ℕ} {hs : List ℕ} {E : List End}
  {J K R : List ℕ → ℕ → Bool} {N : List ℕ}

theorem St.toW (S : St T s v0 w b hs) : W.St T s v0.1 w b hs := by
  obtain ⟨V, φ, Hs, R, En, e, h1, -, h⟩ := S
  exact ⟨V, φ, Hs, R, En, e, h1, h⟩

/-- The test `R` never applies to a part of `T` in which the root `v0.1` has the label 1 and its neighbour `v0.2` the label 2. -/
def NoRep (R : List ℕ → ℕ → Bool) (T : Atlas nv) (v0 : Fin nv × Fin nv) : Prop :=
  ∀ d w V φ Hs, R d w = true → Enc w V → φ 1 = v0.1 → 2 ≤ V.n → φ 2 = v0.2 → ¬Wide.Real T z0 V 0 (fun _ => False) Hs φ

theorem mix_ok {d : List ℕ} {w : ℕ} (h : mix K R d w = true) : K d w = true ∨ R d w = true := by
  unfold mix at h
  cases e : tag7 d <;> rw [e] at h
  · exact Or.inl h
  · exact Or.inr h

/-- a pending state that is closed for all triangulations and all roots with a first neighbour to which `R` never applies -/
def ClosesR (nv : ℕ) (C : Cls) (J K R : List ℕ → ℕ → Bool) (w b : ℕ) (hs : List ℕ) : Prop :=
  ∀ (T : Atlas nv) (s : ℕ → Fin nv → ℕ) (v0 : Fin nv × Fin nv), Ctx T z0 (free0 nv) → Slk T s v0.1 C → Never J T → NoCut K T → NoRep R T v0 → ¬St T s v0 w b hs
/-- all ends of a unit are closed -/
def ClosesR.All (nv : ℕ) (C : Cls) (J K R : List ℕ → ℕ → Bool) (E : List End) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun e _ ih => End.rec (motive := fun _ => Prop) (fun w b hs => ClosesR nv C J K R w b hs ∧ ih) (fun _ => ih) (fun _ => ih) e) E

/-- **Weakening**: what is closed without the rule is closed with the rule. -/
theorem Closes.rep (h : Closes nv C J K w b hs) : ClosesR nv C J K R w b hs := fun T s v0 X S no nc _ st => h T s v0.1 X S no nc st.toW

def EndOk (T : Atlas nv) (s : ℕ → Fin nv → ℕ) (v0 : Fin nv × Fin nv) : End → Prop
  | .st w b hs => ¬St T s v0 w b hs
  | _ => True

theorem ClosesR.All.ok (X : Ctx T z0 (free0 nv)) (S : Slk T s v0.1 C) (no : Never J T) (nc : NoCut K T) (nr : NoRep R T v0) :
    ∀ {E : List End}, ClosesR.All nv C J K R E → ∀ e ∈ E, EndOk T s v0 e
  | [], _, _, h => absurd h (by simp)
  | .st _ _ _ :: _, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ h.1 T s v0 X S no nc nr) fun he => ClosesR.All.ok X S no nc nr h.2 _ he
  | .fin _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => ClosesR.All.ok (E := E) X S no nc nr h _ he
  | .cut _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => ClosesR.All.ok (E := E) X S no nc nr h _ he

theorem hook_ok (X : Ctx T z0 C0) (no : Never J T) (nc : NoCut K T) (nr : NoRep R T v0) (hE : ∀ e ∈ E, EndOk T s v0 e) :
    ∀ i w b hs, hook J (mix K R) E i w b hs = true → ¬St T s v0 w b hs := by
  intro i w b hs h
  have sub : ∀ e ∈ List.drop i E, EndOk T s v0 e := fun e he => hE e (List.mem_of_mem_drop he)
  unfold hook at h
  generalize List.drop i E = D at h sub
  cases D with
  | nil => exact absurd h (by simp)
  | cons e D =>
    have ok := sub e (by simp)
    cases e with
    | st w' b' hs' =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      obtain ⟨h2, h3⟩ := and_iff.mp h2
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eqs_ok h3]; exact ok
    | fin d =>
      obtain ⟨h1, h2⟩ := and_iff.mp h
      cases hs with
      | nil => exact fun S => let ⟨φ, F⟩ := W.St.shape (φ0 := fun _ => v0.1) X S.toW; no d w φ h2 F
      | cons _ _ => exact absurd h1 (by simp [isNil])
    | cut d =>
      rintro ⟨V, φ, Hs, Re, En, -, h1, ⟨h2, h3⟩, -⟩
      rcases mix_ok h with h | h
      · exact nc d w V φ Hs h En Re
      · exact nr d w V φ Hs h En h1 h2 h3 Re

/-- **A unit whose ends are closed is closed**, with the rule. -/
theorem unit_shutR {L : List ℕ} (h : (runs0 C (hookF J (mix K R) E) L (.cons w b hs .nil)).done = true) (hE : ClosesR.All nv C J K R E) : ClosesR nv C J K R w b hs :=
  fun _ _ _ X S no nc nr St => loops_sound (step0_keeps X S (by rw [hookF_eq]; exact hook_ok X no nc nr (hE.ok X S no nc nr))) h (Or.inl St)

/-- a state with a witness -/
theorem rep_shut {d : List ℕ} (h : R d w = true) : ClosesR nv C J K R w b hs := by
  rintro T s v0 X S no nc nr ⟨V, φ, Hs, Re, En, -, h1, ⟨h2, h3⟩, -⟩
  exact nr d w V φ Hs h En h1 h2 h3 Re

/-! ## Roots -/

/-- No triangulation to which the tests never apply has the word `r` at the root `v0.1`, read from `v0.2`. -/
def ClosedR (nv : ℕ) (C : Cls) (J K R : List ℕ → ℕ → Bool) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas nv) (s : ℕ → Fin nv → ℕ) (v0 : Fin nv × Fin nv),
  Ctx T z0 (free0 nv) → Cap T → Slk T s v0.1 C → (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → Never J T → NoCut K T → NoRep R T v0 → T.edge v0.1 v0.2 → T.word v0.1 v0.2 ≠ r

theorem closed_shutR {r : List ℕ} {w : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 31)
    (h : ClosesR nv C J K R w 0 [hole (List.range' 2 r.length)]) : ClosedR nv C J K R N r := by
  intro T s v0 X cap S hN no nc nr e hd
  exact h T s v0 X S no nc nr (star_st X (cap.lone v0.1) hN e hd hw h28)
theorem Closed.rep {r : List ℕ} (h : Closed nv C J K N r) : ClosedR nv C J K R N r := fun T s v0 X cap S hN no nc _ e hd => h T s v0.1 X cap S hN no nc ⟨v0.2, e, hd⟩

def ShutsR (nv : ℕ) (C : Cls) (J K R : List ℕ → ℕ → Bool) (N : List ℕ) (L : List (List ℕ)) : Prop := ∀ r ∈ L, ClosedR nv C J K R N r
theorem ShutsR.nil : ShutsR nv C J K R N [] := fun _ h => absurd h (by simp)
theorem ShutsR.cons {r : List ℕ} {L : List (List ℕ)} (h : ClosedR nv C J K R N r) (H : ShutsR nv C J K R N L) : ShutsR nv C J K R N (r :: L) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem ShutsR.append {L M : List (List ℕ)} (h : ShutsR nv C J K R N L) (k : ShutsR nv C J K R N M) : ShutsR nv C J K R N (L ++ M) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)
theorem Shuts.rep {L : List (List ℕ)} (h : Shuts nv C J K N L) : ShutsR nv C J K R N L := fun r hr => Closed.rep (h r hr)

end Tammes.Big.Rep
