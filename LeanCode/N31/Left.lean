import Tammes.GenBlocks
import N31.Maps
import N31.Base

/-! # The 19124 triangulations with 31 vertices that the search leaves (written by work/C/n31/mkall31.py)

Number 0 is the triangulation `N31.faces` of the reference. The others are to be excluded one by one. -/

set_option maxRecDepth 100000
noncomputable section
namespace N31
open Tammes Tammes.Gen

/-- the triangulations 1 to 19123 -/
def left : List (List (Triple 31)) := mapsB 31 HB 1 (nH - 1)
theorem map0 : mapOf 31 (hullB 31 HB 0) = faces := by decide +kernel
theorem all_maps : mapsB 31 HB 0 nH = faces :: left := mapsB_cons map0

end N31
end
