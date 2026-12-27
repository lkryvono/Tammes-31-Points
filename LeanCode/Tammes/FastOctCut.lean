import Tammes.OctCutK
import Tammes.WriteOut

/-! # The kernel check ANGLE for degrees 4 to 8, written out for the kernel (worker E, in the way of Tammes/FastCutK.lean)

`cutOF` is the test `cutO` of Tammes/OctCutK.lean with all small definitions written out; `cutOF_eq` is the proof that nothing has changed. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C.L32.O

write_out angleOF := angle keep []
write_out cutOF := cutO keep [] using [angle => angleOF]
theorem cutOF_eq : @cutOF = @cutO := by by_kernel_rfl
theorem cutOF_apply (t N : Nat) (G G' : Gr) : cutOF t N G G' = cutO t N G G' := by rw [cutOF_eq]

end Tammes.Big.C.L32.O
