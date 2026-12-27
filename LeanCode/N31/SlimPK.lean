import N31.SlimK
import Tammes.SlimPcutK

/-! # The test of the cuts of 31 points with PACK without a list of faces (worker A), Init only

`KP` is `KS` of N31/SlimK.lean with one more kind of cut: `[9, r, RW, m, z]`, PACK with `r` rows `RW` (24 bits each, as before), scale `m`, price `z`; the sum of the amounts and `3 m` are at most 127.
All other cuts stay as they are. Soundness: N31/SlimPcut.lean. -/

noncomputable section
namespace N31.B
open Tammes.Big.C

/-- the test of a cut -/
abbrev KP0 : List Nat → Nat → Bool := cutPl StarJ.VF Jc.B KS0
/-- the test of a cut in the short form; a list with more than one number is not changed -/
abbrev KP : List Nat → Nat → Bool := cutS Short.ex KP0

end N31.B
end
