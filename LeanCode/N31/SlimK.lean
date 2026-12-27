import N31.B.Data
import N31.SlimA16
import N31.SlimA32

/-! # The test of the cuts of 31 points with the faster ANGLE and JOINT (worker A), Init only

`KS` is the test `K` of N31/B/Data.lean with the ANGLE and JOINT checks of N31/Slim16.lean, N31/Slim32.lean, N31/SlimA16.lean and N31/SlimA32.lean; the cuts themselves stay as they are. Soundness: N31/SlimCut.lean. -/

noncomputable section
namespace N31.B
open Tammes.Big.C

/-- the test of a cut, as `K0` -/
abbrev KS0 : List Nat → Nat → Bool :=
  cutSkF (Slim16.angleF CG16.G) (Slim32.angleF CG32.G) (Slim16.jointF StarJ.VF Jc CG16.G) (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF 31 Jc.B
/-- the test of a cut in the short form, as `K` -/
abbrev KS : List Nat → Nat → Bool := cutS Short.ex KS0

end N31.B
end
