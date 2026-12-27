module
public import Tammes.FastKernel
public import Tammes.BigCheck

/-! # The fast steps without tables of prices

`step0` has the steps of `Tammes/FastKernel.lean`, but it reads the price of a star from the trees of the class, as `Tammes/BigKernel.lean` does. So nothing has to be prepared: the same
tokens, the same class, the same ends. `hookF` is `Big.hook` with plain recursors, which the kernel evaluates faster. -/

@[expose] public noncomputable section
namespace Tammes.Fast
open Tammes.Wide (Tr Ag eqs isNil)
open Tammes.Big (Cls bankT End isEnd)
set_option linter.unusedVariables false

local infixl:75 " >>' " => Nat.shiftRight
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b

def step0 (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S (nat_lit 255)) (nat_lit 0), thr0G C.m (Nat.land (S >>' (nat_lit 5)) (nat_lit 248)) w b hs r,
    sel(Nat.beq (Nat.land S (nat_lit 7)) (nat_lit 1), splitF (Nat.land S (nat_lit 248)) w b hs r,
      sel(Nat.beq (Nat.land S (nat_lit 7)) (nat_lit 2), bankT C (Nat.land S (nat_lit 248)) (Nat.land (S >>' (nat_lit 5)) (nat_lit 248)) w b hs r, step3 C ok S w b hs r)))
def runs0 (C : Cls) (ok : Nat → Nat → Nat → List Nat → Bool) (L : List Nat) : Ag → Ag := loops (step0 C ok) L

local notation "selb(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Bool) e t b

/-- equality of two lists of numbers -/
def eqF (l : List Nat) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun m => List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) m)
    (fun x _ ih m => List.rec (motive := fun _ => Bool) false (fun y t _ => selb(Nat.beq x y, ih t, false)) m) l
def isEndF (J K : List Nat → Nat → Bool) (w b : Nat) (hs : List Nat) (e : End) : Bool :=
  End.rec (motive := fun _ => Bool) (fun w' b' hs' => selb(Nat.beq w w', selb(Nat.beq b b', eqF hs hs', false), false))
    (fun d => List.rec (motive := fun _ => Bool) (J d w) (fun _ _ _ => false) hs) (fun d => K d w) e
/-- the end with the number `i`, if there is one -/
def endAt (P : End → Bool) (i : Nat) : List End → Bool :=
  Nat.rec (motive := fun _ => List End → Bool) (fun E => List.rec (motive := fun _ => Bool) false (fun e _ _ => P e) E)
    (fun _ ih E => List.rec (motive := fun _ => Bool) false (fun _ t _ => ih t) E) i
def hookF (J K : List Nat → Nat → Bool) (E : List End) (i w b : Nat) (hs : List Nat) : Bool := endAt (isEndF J K w b hs) i E

end Tammes.Fast
