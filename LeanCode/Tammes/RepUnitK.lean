module
public import Tammes.FastPlain

/-! # A cut that may be the rule of the representative

A cut whose first number has the low bits 7 is a witness of the rule and goes to the test `R`, all other cuts go to the test `K`. -/

@[expose] public noncomputable section
namespace Tammes.Big.Rep
set_option linter.unusedVariables false

def tag7 (d : List Nat) : Bool := List.rec (motive := fun _ => Bool) false (fun z _ _ => Nat.beq (Nat.land z (nat_lit 7)) (nat_lit 7)) d
def mix (K R : List Nat → Nat → Bool) (d : List Nat) (w : Nat) : Bool := Bool.rec (motive := fun _ => Bool) (K d w) (R d w) (tag7 d)

end Tammes.Big.Rep
