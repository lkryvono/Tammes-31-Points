import Tammes.BigCut8K
import Tammes.FastCutK

/-! # The test ANGLE from a vertex of degree 8 with all auxiliary functions written out

`cutF8` is the test `cutK8` of Tammes/BigCut8K.lean, and `cutF8_eq` is the proof (as in Tammes/FastCutK.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C

write_out angleF8 := angle8 keep []
write_out cutF8 := cutK8 keep [] using [angle8 => angleF8]

theorem cutF8_eq : @cutF8 = @cutK8 := by by_kernel_rfl

theorem cutF8_apply (N : Nat) (G G' : Gr) : cutF8 N G G' = cutK8 N G G' := by rw [cutF8_eq]

end Tammes.Big.C
