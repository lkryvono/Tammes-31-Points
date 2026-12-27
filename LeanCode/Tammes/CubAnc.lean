import Tammes.CubText
import Tammes.TayLine
import Tammes.TayAncG

/-! # Tables and anchors as theorems

`tables`: B's `face_line` is the hypothesis `Tables` of the steps. `cub_anc ns nm "P s"`: the anchor of the node `nm` from its points (`P`: for each vertex 128 bits, `u + 2^56`, `v + 2^56` with 60 bits each and the bit of the
sign; `s` = 1 if the faces are negatively oriented). Needs `ns.es` and `ns.ring : Ring ns.M.nv ns.M.fs ns.es ns.chn`. -/
namespace Tammes.Cub
theorem tables : Tables := fun _ _ _ _ _ _ _ _ _ h => face_line h
theorem anc_mk (M : Map) (es : List (ℕ × ℕ)) (ch : List (ℕ × ℕ × List ℕ)) (R : Ring M.nv M.fs es ch) (P s an : ℕ) (k : ancB M.nv M.fs es P s an = true) : Anc M an := anc_of R k
namespace Text
open Lean Elab Command Meta
elab "cub_anc " ns:ident nm:ident s:str : command => do
  let nm ← full nm.getId
  liftCoreM do match nums s.getString with
  | [P, s] =>
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    thm (nm ++ `anc) (mkApp2 (mkConst ``Anc) (c "M") (mkConst (nm ++ `an))) (mkAppN (mkConst ``anc_mk) #[c "M", c "es", c "chn", c "ring", nat P, nat s, mkConst (nm ++ `an), yes])
  | _ => throwError "cub_anc: two numbers"
end Text
end Tammes.Cub
