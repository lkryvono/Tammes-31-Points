import Tammes.CubAnc

/-! # Leaves of the tree of boxes that are closed by an empty box of products

`cub_leaf ns doc nm "X"`: the theorem `nm : Dead c0 (triples N F) X` from `ns.dead` (the exit of the map) and the empty box `doc : Void ns.M Lo Hi`; the kernel checks that the box `X` lies in it. -/
namespace Tammes.Cub.Text
open Lean Elab Command Meta
elab "cub_leaf " ns:ident doc:ident nm:ident s:str : command => do
  let nm ← full nm.getId
  liftCoreM do match nums s.getString with
  | [X] =>
    let some d := (← getEnv).find? doc.getId | throwError "no document {doc.getId}"
    let (Lo, Hi) ← boxOf d.type
    let ex := ns.getId ++ `dead
    let some t := (← getEnv).find? ex | throwError "no exit {ex}"
    let args := #[nat Lo, nat Hi, mkConst doc.getId, nat X, yes]
    let mut ty := t.type
    for a in args do
      let .forallE _ _ b _ := ty | throwError "exit: five arguments"
      ty := b.instantiate1 a
    thm nm ty (mkAppN (mkConst ex) args)
  | _ => throwError "cub_leaf: one number"
end Tammes.Cub.Text
