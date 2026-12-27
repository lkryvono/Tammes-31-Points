import Tammes.OctStep
import Tammes.BiggUnit

/-! # Units and roots of a search with degrees 4 to 8 and a closed hub

As `Tammes/BiggUnit.lean` (written by work/e/oct/mk2.py). A unit is a stream `L` of tokens with its ends `E`: first states of other units, or finished states, which the test `J` closes
with data, or states that a cut `K` closes. -/

noncomputable section
namespace Tammes.Bigg.Oct
open Tammes.Wide hiding Cls ent End hook isEnd
open Tammes.Packed
open Tammes.Big (End hook isEnd)
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {s : Fin nv → ℕ} {w b : ℕ} {hs : List ℕ} {E : List End} {J K : List ℕ → ℕ → Bool} {N : List ℕ} {φ : ℕ → Fin nv} {v0 : Fin nv}

/-- The number `w` of a finished state describes the triangulation `T` with the labelling `φ`. -/
structure Shape (T : Atlas nv) (w : ℕ) (φ : ℕ → Fin nv) : Prop where
  inj : ∀ x y, lb nv x → lb nv y → φ x = φ y → x = y
  onto : ∀ v, ∃ x, lb nv x ∧ φ x = v
  edge : ∀ x y, lb nv x → lb nv y → (T.edge (φ x) (φ y) ↔ fld w (32 * y + x) ≠ 0)
  tri : ∀ x y, lb nv x → lb nv y → fld w (32 * y + x) ≠ 0 → ∃ z, lb nv z ∧ fld w (32 * y + x) = 8 * z ∧ T.Tri (φ x) (φ y) (φ z)
  out : ∀ x y, 1 ≤ x → x ≤ 32 → ¬lb nv x → lb nv y → fld w (32 * y + x) = 0

/-- A finished state is the whole triangulation. -/
theorem St.shape (X : Ctx T s) (S : St T s w b []) : ∃ φ, Shape T w φ := by
  obtain ⟨V, φ, Hs, R, En, h⟩ := S
  obtain rfl : Hs = [] := by simpa using h.symm
  obtain ⟨n27, on, ed, tn⟩ := R.done X.ht X.conn En.n1
  have id : ∀ x, lb nv x → V.id x := fun x h => ⟨h.1, by have := h.2; omega⟩
  have n28 := X.n28
  have third : ∀ x y, lb nv x → lb nv y → fld w (32 * y + x) = 8 * V.τ x y := fun x y hx hy => En.third x y hx.1 (by have := hx.2; omega) hy.1 (hy.2.trans n28)
  refine ⟨φ, fun x y hx hy => R.map.inj x y (id x hx) (id y hy), fun v => ?_, fun x y hx hy => ?_, fun x y hx hy h => ?_, fun x y hx1 hx nx hy => ?_⟩
  · obtain ⟨x, i, h⟩ := on v
    exact ⟨x, ⟨i.1, by have := i.2; omega⟩, h⟩
  · rw [ed x y (id x hx) (id y hy), third x y hx hy]; omega
  · rw [third x y hx hy] at h ⊢
    have nz : V.τ x y ≠ 0 := by omega
    have i := (R.map.dom x y nz).2.2
    obtain ⟨z, t⟩ := X.pure _ _ (R.map.edge x y nz).1
    rw [← t.a.next, tn x y nz] at t
    exact ⟨V.τ x y, ⟨i.1, by have := i.2; omega⟩, rfl, t⟩
  · rw [En.third x y hx1 hx hy.1 (hy.2.trans n28)]
    have : V.τ x y = 0 := by
      by_contra k
      have i := (R.map.dom x y k).1
      exact nx ⟨i.1, by have := i.2; omega⟩
    rw [this]

/-- The test `J` never applies to `T`. -/
def Never (J : List ℕ → ℕ → Bool) (T : Atlas nv) : Prop := ∀ d w φ, J d w = true → ¬Shape T w φ
/-- The test `K` of a cut never applies to a part of `T`. -/
def NoCut (K : List ℕ → ℕ → Bool) (T : Atlas nv) (s : Fin nv → ℕ) : Prop := ∀ d w V φ Hs, K d w = true → Enc w V → ¬Real T s V 0 (fun _ => False) Hs φ

/-- a pending state that is closed for all triangulations -/
def Closes (nv : ℕ) (J K : List ℕ → ℕ → Bool) (w b : ℕ) (hs : List ℕ) : Prop := ∀ (T : Atlas nv) (s : Fin nv → ℕ), Ctx T s → Never J T → NoCut K T s → ¬St T s w b hs
/-- all ends of a unit are closed -/
def Closes.All (nv : ℕ) (J K : List ℕ → ℕ → Bool) (E : List End) : Prop :=
  List.rec (motive := fun _ => Prop) True (fun e _ ih => End.rec (motive := fun _ => Prop) (fun w b hs => Closes nv J K w b hs ∧ ih) (fun _ => ih) (fun _ => ih) e) E

def EndOk (T : Atlas nv) (s : Fin nv → ℕ) : End → Prop
  | .st w b hs => ¬St T s w b hs
  | _ => True

theorem Closes.All.ok (X : Ctx T s) (no : Never J T) (nc : NoCut K T s) : ∀ {E : List End}, Closes.All nv J K E → ∀ e ∈ E, EndOk T s e
  | [], _, _, h => absurd h (by simp)
  | .st _ _ _ :: _, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ h.1 T s X no nc) fun he => Closes.All.ok X no nc h.2 _ he
  | .fin _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => Closes.All.ok (E := E) X no nc h _ he
  | .cut _ :: E, h, _, he => (List.mem_cons.mp he).elim (fun e => e ▸ trivial) fun he => Closes.All.ok (E := E) X no nc h _ he

theorem hook_ok (X : Ctx T s) (no : Never J T) (nc : NoCut K T s) (hE : ∀ e ∈ E, EndOk T s e) : ∀ i w b hs, hook J K E i w b hs = true → ¬St T s w b hs := by
  intro i w b hs h
  have sub : ∀ e ∈ List.drop i E, EndOk T s e := fun e he => hE e (List.mem_of_mem_drop he)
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
      | nil => exact fun S => let ⟨φ, F⟩ := St.shape X S; no d w φ h2 F
      | cons _ _ => exact absurd h1 (by simp [isNil])
    | cut d => exact fun ⟨V, φ, Hs, R, En, _⟩ => nc d w V φ Hs h En R

/-- **A unit whose ends are closed is closed.** -/
theorem unit_shut {L : List ℕ} (h : (runs (8 * nv) (hook J K E) L (.cons w b hs .nil)).done = true) (hE : Closes.All nv J K E) : Closes nv J K w b hs :=
  fun _ _ X no nc St => runs_sound X (hook_ok X no nc (hE.ok X no nc)) h (Or.inl St)

/-! ## Roots -/

/-- No triangulation to which the test never applies has a hub with the word `r`: `h` is the only vertex of degree above 8, if there is one, and its degree is at most 9. -/
def Closed (nv : ℕ) (J K : List ℕ → ℕ → Bool) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas nv) (s : Fin nv → ℕ) (h : Fin nv), Ctx T s → Lone T s h →
  (∀ k, 4 ≤ k → k ≤ 8 → num T k = cn N k) → Never J T → NoCut K T s → ¬Bigg.W.Has T h r

/-- **A root is closed if its first state is closed.** -/
theorem closed_shut {r : List ℕ} {w : ℕ} (hw : encB w (stV r (cn N)) = true) (h28 : ∀ k, cn N k ≤ 32)
    (c : Closes nv J K w 0 [hole (List.range' 2 r.length)]) : Closed nv J K N r := by
  intro T s h X lone hN no nc ⟨u, e, hd⟩
  exact c T s X no nc (star_st X lone hN e hd hw h28)

def Shuts (nv : ℕ) (J K : List ℕ → ℕ → Bool) (N : List ℕ) (R : List (List ℕ)) : Prop := ∀ r ∈ R, Closed nv J K N r
theorem Shuts.nil : Shuts nv J K N [] := fun _ h => absurd h (by simp)
theorem Shuts.cons {r : List ℕ} {R : List (List ℕ)} (h : Closed nv J K N r) (H : Shuts nv J K N R) : Shuts nv J K N (r :: R) := fun x hx => by
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact H x hx
theorem Shuts.append {R S : List (List ℕ)} (h : Shuts nv J K N R) (k : Shuts nv J K N S) : Shuts nv J K N (R ++ S) := fun x hx =>
  (List.mem_append.mp hx).elim (h x) (k x)

theorem has_turn (X : Ctx T s) {r : List ℕ} {k : ℕ} (h : Bigg.W.Has T v0 (r.rotate k)) : Bigg.W.Has T v0 r := by
  obtain ⟨u, e, h⟩ := h
  have reg := X.ht.toRegular
  by_cases r0 : r = []
  · subst r0; exact ⟨u, e, by simpa using h⟩
  have len : 0 < r.length := List.length_pos_iff.mpr r0
  refine ⟨T.ringAt v0 u (r.length - k % r.length), ringAt_edge reg e _, ?_⟩
  rw [word_rotate reg e, h, List.rotate_rotate]
  have m := Nat.mod_lt k len
  have d := Nat.div_add_mod k r.length
  rw [show k + (r.length - k % r.length) = r.length * (k / r.length + 1) by rw [Nat.mul_succ]; omega]
  exact List.rotate_length_mul r _

theorem has_rev (X : Ctx T s) {r : List ℕ} (h : Bigg.W.Has T v0 r.reverse) : Bigg.W.Has (Wide.flip T) v0 r := by
  obtain ⟨u, e, h⟩ := h
  obtain ⟨x, a⟩ := X.ht.toRegular.pre e
  refine ⟨x, X.ht.toRegular.rev a.edge, ?_⟩
  rw [word_flip X.pure X.ht.toRegular (X.ht.toRegular.rev a.edge), a.next, h, List.reverse_reverse]

theorem has_imgs (X : Ctx T s) {r l : List ℕ} (hl : l ∈ imgs r) (h : Bigg.W.Has T v0 l) : Bigg.W.Has T v0 r ∨ Bigg.W.Has (Wide.flip T) v0 r := by
  unfold Wide.imgs at hl
  obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hl
  have hk := List.mem_range.mp hk
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [turned_eq _ hk.le] at h; exact Or.inl (has_turn X h)
  · rw [List.mem_singleton.mp hl, turned_eq _ (by rw [List.length_reverse]; exact hk.le)] at h
    exact Or.inr (has_rev X (has_turn X h))

end Tammes.Bigg.Oct
