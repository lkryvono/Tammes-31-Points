import N31.B.MapsO6

/-! # The list of the triangulations that the search leaves, in blocks of 128 (written by work/C/n31/mkall31.py), Init only

`HB b`: the triangulations `128 b, …, 128 b + 127`. -/

noncomputable section
namespace N31
/-- the number of triangulations; number 0 is the reference -/
abbrev nH : Nat := 19124
/-- the block `b` -/
abbrev HB : Nat → Nat := HBo6
end N31
end
