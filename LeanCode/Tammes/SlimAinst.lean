import Tammes.SlimInst
import Tammes.SlimAK

/-! # The test of a cut with the faster ANGLE and JOINT, written out for the kernel (worker A), Init only

`cutSkF` is `cutSk` (Tammes/SlimAK.lean) with PACK in the written-out form of Tammes/FastCutK.lean; the checks for ANGLE and JOINT are arguments. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C
write_out cutSkF := cutSk keep [] using [pack => packF]
theorem cutSkF_eq : @cutSkF = @cutSk := by by_kernel_rfl
end Tammes.Big.C
