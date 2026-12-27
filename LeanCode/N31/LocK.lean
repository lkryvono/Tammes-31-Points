import Tammes.LocSevenK
import N31.LocData

/-! # The three kernel checks of the local certificate for 31 points -/

namespace N31
open Tammes.Loc.K
theorem loc1 : LocData.inst.ok1 = true := by decide +kernel
theorem loc2 : LocData.inst.ok27 LocData.acute = true := by decide +kernel
theorem loc3 : LocData.inst.ok37 LocData.acute = true := by decide +kernel
end N31
