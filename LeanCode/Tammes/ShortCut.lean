import Tammes.BigCutK

/-! # Cuts in a short form, Init only

The test `K` of a cut reads a list of 7, 12 or 16 numbers, and most of their bits are zeros. In the short form a cut is one single number `x`; the function `ex` writes the usual list from it and
gives it to the test. Lists of another length go to `K` unchanged. Nothing has to be known about the way in which `ex` writes the numbers: `K` checks them. The only property that is used is
`Expands ex`: if `ex x k` is true, then `k` is true for some list. -/

noncomputable section
namespace Tammes.Big.C

def cutS (ex : Nat → (List Nat → Bool) → Bool) (K : List Nat → Nat → Bool) (d : List Nat) (S : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) (K [] S) (fun x xs _ => List.rec (motive := fun _ => Bool) (ex x fun e => K e S) (fun _ _ _ => K d S) xs) d

def Expands (ex : Nat → (List Nat → Bool) → Bool) : Prop := ∀ x k, ex x k = true → ∃ d, k d = true

/-- the test `K` accepts a list whenever `cutS` accepts one -/
theorem cutS_ex {ex : Nat → (List Nat → Bool) → Bool} (h : Expands ex) {K : List Nat → Nat → Bool} {d : List Nat} {S : Nat} (H : cutS ex K d S = true) : ∃ e, K e S = true := by
  cases d with
  | nil => exact ⟨[], H⟩
  | cons x xs => cases xs with
    | nil => exact h x _ H
    | cons y ys => exact ⟨x :: y :: ys, H⟩

/-- `w` bits of `x` from the bit `p` on -/
def bits (x p w : Nat) : Nat := Nat.land (Nat.shiftRight x p) (Nat.sub (Nat.shiftLeft 1 w) 1)

theorem force_elim {P : Prop} {e : Nat} {f : Nat → Bool} (h : force e f = true) (g : ∀ v, f v = true → P) : P := g e h

end Tammes.Big.C
end
