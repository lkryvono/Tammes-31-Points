import N31.RefA
import N31.RefB
import N31.RefC

/-! # Reference for 31 points: the whole check -/

namespace N31
open Tammes.RefK

theorem refData_ok : refData.check = true := by rw [Data.check, ref1, ref2, ref3, ref4, ref5, ref6, ref7]; rfl

end N31
