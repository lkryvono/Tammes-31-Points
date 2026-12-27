module

public import Tammes.CertRowK

/-! # The numerals of a triangulation, faster test (worker B), Init only

`Row.mapOK` and `P = Row.mkMr N F EL` (`Tammes/CertRowK.lean`, worker F) cost 1.1 s for every triangulation, as much as ten certificates: the place of an edge in the list is looked up by structural
recursion, twice for every edge and again in each of the two theorems. Here the recursions are plain `List.rec`, an edge is found once (`nth` is not needed: a place that is found is right), and both
statements are tested in ONE declaration (`row_map1`, `Tammes/RowMapText.lean`), so that the kernel knows the places when it comes to the numerals. `mapF` gives the two old statements. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Row.F
open FaceK (force and2)

def posF (x y : Nat) (L : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Bool.rec (motive := fun _ => Nat) (Nat.succ ih) 0 (and2 (Nat.beq p.1 x) (Nat.beq p.2 y))) L
def eidF (EL : List (Nat × Nat)) (x y : Nat) : Nat := Bool.rec (motive := fun _ => Nat) (posF y x EL) (posF x y EL) (Nat.blt x y)
def lenF (L : List (Nat × Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) L
def allF {α : Type} (f : α → Bool) (L : List α) : Bool := List.rec (motive := fun _ => Bool) true (fun a _ ih => and2 (f a) ih) L
def sideF (N : Nat) (EL : List (Nat × Nat)) (x y : Nat) : Bool := and2 (Nat.blt x N) (Nat.blt (eidF EL x y) (lenF EL))
def mapF (N F : Nat) (EL : List (Nat × Nat)) : Bool :=
  and2 (Nat.ble N 32) (and2 (allF (fun p => and2 (Nat.blt p.1 N) (Nat.blt p.2 N)) EL)
    (allF (fun t => and2 (sideF N EL t.1 t.2.1) (and2 (sideF N EL t.2.1 t.2.2) (sideF N EL t.2.2 t.1))) (dec (Nat.sub (Nat.mul 2 N) 4) F)))

def mkFrF (EL : List (Nat × Nat)) (k : Nat) (t : Nat × Nat × Nat) : Fr :=
  ⟨Nat.mul 20 (eidF EL t.1 t.2.1), Nat.mul 20 (eidF EL t.2.1 t.2.2), Nat.mul 20 (eidF EL t.2.2 t.1), dirB t.1 t.2.1, dirB t.2.1 t.2.2, dirB t.2.2 t.1,
    Nat.add 64 (Nat.mul 24 (ix t.1 t.2.1)), Nat.add 64 (Nat.mul 24 (ix t.2.1 t.2.2)), Nat.add 64 (Nat.mul 24 (ix t.2.2 t.1)), Nat.mul 48 k⟩
def mkGF (EL : List (Nat × Nat)) (L : List (Nat × Nat × Nat)) : Nat → List Fr :=
  List.rec (motive := fun _ => Nat → List Fr) (fun _ => []) (fun t _ ih k => mkFrF EL k t :: ih (Nat.succ k)) L
def lanesF (b c n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun _ ih => Nat.add c (Nat.mul (Nat.pow 2 b) ih)) n
def muF (u : Nat) (L : List (Nat × Nat)) : Nat :=
  List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.add (Nat.add (ind p.1 u) (ind p.2 u)) (Nat.mul 1048576 ih)) L
def mkPZF (L : List (Nat × Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => Nat.add (Nat.add 64 (Nat.mul 24 (ix p.1 p.2))) (Nat.mul 1048576 ih)) L
def musF (EL : List (Nat × Nat)) (n : Nat) : Nat → List Nat := Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun _ ih a => muF a EL :: ih (Nat.succ a)) n
def mkMrF (N F : Nat) (EL : List (Nat × Nat)) : Mr :=
  ⟨mkGF EL (dec (Nat.sub (Nat.mul 2 N) 4) F) 0, musF EL N 0, lanesF 20 1 (lenF EL), mkPZF EL, lanesF 48 34359738367 (Nat.sub (Nat.mul 2 N) 4), lanesF 20 32767 N, Nat.sub (Nat.mul 2 N) 4, N⟩

/-! ## The same as the old definitions -/
theorem pos_eq (x y : Nat) (L) : posF x y L = Blk.pos x y L := by
  induction L with
  | nil => rfl
  | cons p l ih => show Bool.rec (motive := fun _ => Nat) (Nat.succ (posF x y l)) 0 (and2 (Nat.beq p.1 x) (Nat.beq p.2 y)) = _; rw [ih]; rfl
theorem eid_eq (EL) (x y : Nat) : eidF EL x y = Blk.eid EL x y := by unfold eidF Blk.eid; rw [pos_eq, pos_eq]
theorem len_eq (L) : lenF L = L.length := by
  induction L with
  | nil => rfl
  | cons p l ih => show Nat.succ (lenF l) = _; rw [ih]; rfl
theorem all_eq {α : Type} (f : α → Bool) (L) : allF f L = L.all f := by
  induction L with
  | nil => rfl
  | cons p l ih => show and2 (f p) (allF f l) = _; rw [ih, List.all_cons]; cases f p <;> rfl
theorem mkFr_eq (EL k t) : mkFrF EL k t = mkFr EL k t := by unfold mkFrF mkFr; simp only [eid_eq]
theorem mkG_eq (EL L) : ∀ k, mkGF EL L k = mkG EL k L := by
  induction L with
  | nil => intro k; rfl
  | cons t l ih => intro k; show mkFrF EL k t :: mkGF EL l (Nat.succ k) = _; rw [ih, mkFr_eq]; rfl
theorem lanes_eq (b c n : Nat) : lanesF b c n = lanes b c n := by
  induction n with
  | zero => rfl
  | succ n ih => show Nat.add c (Nat.mul (Nat.pow 2 b) (lanesF b c n)) = _; rw [ih]; rfl
theorem mu_eq (u L) : muF u L = mu u L := by
  induction L with
  | nil => rfl
  | cons p l ih => show Nat.add (Nat.add (ind p.1 u) (ind p.2 u)) (Nat.mul 1048576 (muF u l)) = _; rw [ih]; rfl
theorem mkPZ_eq (L) : mkPZF L = mkPZ L := by
  induction L with
  | nil => rfl
  | cons p l ih => show Nat.add (Nat.add 64 (Nat.mul 24 (ix p.1 p.2))) (Nat.mul 1048576 (mkPZF l)) = _; rw [ih]; rfl
theorem mus_eq (EL n) : ∀ a, musF EL n a = mus EL a n := by
  induction n with
  | zero => intro a; rfl
  | succ n ih => intro a; show muF a EL :: musF EL n (Nat.succ a) = _; rw [ih, mu_eq]; rfl
theorem mkMr_eq (N F EL) : mkMrF N F EL = mkMr N F EL := by unfold mkMrF mkMr; rw [mkG_eq, mus_eq, lanes_eq, lanes_eq, lanes_eq, mkPZ_eq, len_eq]

theorem nth_pos (z : Nat × Nat) (x y : Nat) (L) : Blk.pos x y L < L.length → Blk.nth z L (Blk.pos x y L) = (x, y) := by
  induction L with
  | nil => intro h; exact absurd h (Nat.not_lt_zero _)
  | cons p l ih =>
    intro h
    have e : Blk.pos x y (p :: l) = Bool.rec (motive := fun _ => Nat) (Nat.succ (Blk.pos x y l)) 0 (and2 (Nat.beq p.1 x) (Nat.beq p.2 y)) := rfl
    cases c : and2 (Nat.beq p.1 x) (Nat.beq p.2 y) with
    | true =>
      rw [e, c]; show p = (x, y)
      cases c1 : Nat.beq p.1 x with
      | false => rw [c1] at c; cases c
      | true => rw [c1] at c; exact Prod.ext (Nat.eq_of_beq_eq_true c1) (Nat.eq_of_beq_eq_true c)
    | false =>
      rw [e, c] at h ⊢; show Blk.nth z l (Blk.pos x y l) = (x, y)
      exact ih (Nat.lt_of_succ_lt_succ h)
theorem side_of {N EL} {x y : Nat} (h : sideF N EL x y = true) : sideR N EL x y = true := by
  unfold sideF at h; rw [eid_eq, len_eq] at h
  cases a : Nat.blt x N with
  | false => rw [a] at h; cases h
  | true =>
    rw [a] at h; have h : Nat.blt (Blk.eid EL x y) EL.length = true := h
    have l := Nat.le_of_ble_eq_true h
    unfold sideR Blk.sideOK; rw [h, a]
    have e : Blk.nth (0, 0) EL (Blk.eid EL x y) = (Nat.min x y, Nat.max x y) := by
      cases c : Nat.blt x y with
      | true =>
        have g : Blk.eid EL x y = Blk.pos x y EL := by unfold Blk.eid; rw [c]
        have m : x ≤ y := Nat.le_of_lt (Nat.le_of_ble_eq_true c)
        rw [g] at l ⊢; rw [nth_pos _ _ _ _ l]; exact Prod.ext (Nat.min_eq_left m).symm (Nat.max_eq_right m).symm
      | false =>
        have g : Blk.eid EL x y = Blk.pos y x EL := by unfold Blk.eid; rw [c]
        have m : y ≤ x := Nat.le_of_not_lt fun k => by have : Nat.blt x y = true := Nat.ble_eq_true_of_le k; rw [c] at this; cases this
        rw [g] at l ⊢; rw [nth_pos _ _ _ _ l]; exact Prod.ext (Nat.min_eq_right m).symm (Nat.max_eq_left m).symm
    rw [e]; show and2 (and2 true (and2 (Nat.beq (Nat.min x y) (Nat.min x y)) (Nat.beq (Nat.max x y) (Nat.max x y)))) true = true
    rw [Nat.beq_refl, Nat.beq_refl]; rfl
theorem and2_of {a b : Bool} (h : and2 a b = true) : a = true ∧ b = true := by cases a; cases h; exact ⟨rfl, h⟩
theorem and2_mk {a b : Bool} (h : a = true) (k : b = true) : and2 a b = true := by rw [h, k]; rfl

/-- **the two old statements from the fast test** -/
theorem of_fast {N F EL P} (h : mapF N F EL = true ∧ P = mkMrF N F EL) : mapOK N F EL = true ∧ P = mkMr N F EL := by
  refine ⟨?_, h.2.trans (mkMr_eq N F EL)⟩
  have h := h.1; unfold mapF at h; obtain ⟨a, h⟩ := and2_of h; obtain ⟨b, c⟩ := and2_of h
  rw [all_eq] at b c; unfold mapOK; refine and2_mk a (and2_mk b ?_)
  rw [List.all_eq_true] at c ⊢; intro t ht; obtain ⟨u, k⟩ := and2_of (c t ht); obtain ⟨v, w⟩ := and2_of k
  exact and2_mk (side_of u) (and2_mk (side_of v) (side_of w))
end Tammes.CertK.Row.F
end
