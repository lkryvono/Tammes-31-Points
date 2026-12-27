import Tammes.GenBlocks
import N31.B.MapsE2
import N31.Base

/-! # The 146 triangulations with 31 vertices that the search from a vertex of degree 8 leaves (written by work/C/n31/mkall31.py) -/

noncomputable section
namespace N31
open Tammes Tammes.Gen
/-- the number of triangulations with a vertex of degree 8 -/
abbrev nH8 : Nat := 146
/-- the block `b` -/
abbrev HB8 : Nat → Nat := HBe2
/-- the triangulations with a vertex of degree 8 -/
def left8 : List (List (Triple 31)) := mapsB 31 HB8 0 nH8
end N31
end
