import Tammes.Unroll
import Tammes.SlimTab

/-! # The constants of the faster JOINT as numerals (worker A), Init only -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Tammes.WriteOut

-- the constants as numerals
eval_lits Q := Q0
theorem Q_eq : Q = Q0 := by by_kernel_rfl
end Tammes.Big.C.Sl
