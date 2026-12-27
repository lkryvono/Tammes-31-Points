import Tammes.SlimPK
import Tammes.SlimInst

/-! # The test of a cut with PACK without a list of faces (worker A), Init only

`cutPl U B K`: a cut `[9, r, RW, m, z]` is tested by `Sl.packS` (Tammes/SlimPK.lean), all other lists go to `K`, and their form does not change. Soundness: Tammes/SlimPcuts.lean. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C
open StarK (Vl)
def cutPl (U : Vl) (B : Nat) (K : List Nat → Nat → Bool) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.beq k 9)
    (pop e fun r e => pop e fun RW e => pop e fun m e => pop e fun z _ => force S fun S => Sl.packSF U B S r RW m z) (K d S)
end Tammes.Big.C
