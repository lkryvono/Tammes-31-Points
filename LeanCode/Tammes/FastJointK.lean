import Tammes.JointCutK
import Tammes.FastCutK

/-! # The kernel check of a cut with JOINT, written out for the kernel

`jointF` is the test `joint` of Tammes/JointK.lean and `cutJF` the test `cutJ` of Tammes/JointCutK.lean (kinds PACK, ANGLE, JOINT), with all small definitions written out and all numbers as
literals; `jointF_eq` and `cutJF_eq` are the proofs that nothing has changed. The three tests stay definitions of their own, so that reading the data does not copy their bodies.
Measured for 31 points: JOINT with 16 levels 21 ms instead of 68 ms, with 32 levels 43 ms instead of 88 ms. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C

write_out Jn.jointF := Jn.joint keep []
theorem Jn.jointF_eq : @Jn.jointF = @Jn.joint := by by_kernel_rfl

write_out cutJF := cutJ keep [] using [pack => packF, angle => angleF, Jn.joint => Jn.jointF]
theorem cutJF_eq : @cutJF = @cutJ := by by_kernel_rfl

theorem cutJF_apply (V : Tammes.StarK.Vl) (J : Jn.Jc) (N : Nat) (G G' : Gr) : cutJF V J N G G' = cutJ V J N G G' := by rw [cutJF_eq]

end Tammes.Big.C
