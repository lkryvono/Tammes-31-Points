import Tammes.SlimQK
import Tammes.SlimCutK
import Tammes.FastJointK

/-! # The faster JOINT, written out for the kernel: what the files with the tables need (worker A), Init only

`cutSlF` is `cutSl` (Tammes/SlimCutK.lean) with PACK and ANGLE in the written-out forms of Tammes/FastCutK.lean; the two JOINT checks are arguments. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C
/-- `k a`, for the comparison of the written-out form with the definition -/
abbrev fo {α : Type} (a : Nat) (k : Nat → α) : α := k a
theorem fo_eq : @force = @fo := by funext α a k; cases a <;> rfl

write_out cutSlF := cutSl keep [] using [pack => packF, angle => angleF]
theorem cutSlF_eq : @cutSlF = @cutSl := by by_kernel_rfl
end Tammes.Big.C
