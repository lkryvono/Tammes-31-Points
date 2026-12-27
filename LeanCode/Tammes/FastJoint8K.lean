import Tammes.BigJoint8K
import Tammes.FastCut8K
import Tammes.FastJointK

/-! # The kernel check of a cut with JOINT in the search from a vertex of degree 8, written out for the kernel

`cutJF8` is the test `cutJ8` of Tammes/BigJoint8K.lean, and `cutJF8_eq` is the proof (as in Tammes/FastJointK.lean). -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C

write_out Jn.jointF8 := Jn.joint8 keep []
theorem Jn.jointF8_eq : @Jn.jointF8 = @Jn.joint8 := by by_kernel_rfl

write_out cutJF8 := cutJ8 keep [] using [angle8 => angleF8, Jn.joint8 => Jn.jointF8]
theorem cutJF8_eq : @cutJF8 = @cutJ8 := by by_kernel_rfl

theorem cutJF8_apply (V : Tammes.StarK.Vl) (J : Jn.Jc) (N : Nat) (G G' : Gr) : cutJF8 V J N G G' = cutJ8 V J N G G' := by rw [cutJF8_eq]

end Tammes.Big.C
