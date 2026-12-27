import Tammes.ColBulkK

/-! # The test of a finished state with the colour test of Tammes/ColBulkK.lean (kernel part, Init only)

A finished state has the data `[C, F]` (the colours, two bits each; the places of the faces) or longer data for the old test. `newF` is the test of Tammes/ColBulkK.lean with all constants written out. -/

noncomputable section
namespace Tammes.ColB
def JC (newF : Nat → Nat → Nat → Bool) (old : List Nat → Nat → Bool) (d : List Nat) (w : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun C t _ => List.rec (motive := fun _ => Bool) false (fun F t' _ => List.rec (motive := fun _ => Bool) (newF C F w) (fun _ _ _ => old d w) t') t) d
end Tammes.ColB
