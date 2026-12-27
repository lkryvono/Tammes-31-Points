import N31.None.All

/-! # 31 points: no 32 points at this cutoff

Proved from prices alone (N31/None/*): 33 points do not fit, a hull of 32 points has degrees 4 to 7, and the prices of the stars exclude all numbers of degrees. The theorem for 32 points is not used. -/

namespace N31
open Tammes

theorem none32 : SNone 32 c0 := No32.none32

end N31
#print axioms N31.none32
