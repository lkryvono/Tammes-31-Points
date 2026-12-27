import Tammes.LocCase7
import N31.LocK
import N31.Main

/-! # 31 points: local uniqueness

A configuration with inner products at most `c` whose inner products on `edges` differ by at most `133 / 200000` from those of the reference (and with the same orientation of
the faces) is congruent to the reference. This is the field `unique` of `Rest31`. -/

namespace N31
open Tammes

theorem local_unique (c : ℝ) (X : Fin 31 → V) (H : IsX c X) : SUnique c X edges faces prod (133 / 200000) :=
  LocData.inst.unique_ref7 loc1 loc2 loc3 rfl H id (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by norm_num [LocData.inst])

end N31
#print axioms N31.local_unique
