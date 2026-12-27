import Tammes.CubText

/-! # A tree with cubic rows whose first box is divided before any pass

`cub_tree_at ns pre nm "Lo Hi" "shape"`: as `cub_tree` (Tammes/CubText.lean), with the first box given. `cub_tree` reads the first box from the first step; a tree that begins with a cut has
no step there. The kernel checks the same term. (worker D) -/
namespace Tammes.Cub.Text
open Lean Elab Command Meta
elab "cub_tree_at " ns:ident pre:ident nm:ident b:str s:str : command => do
  let pre := pre.getId; let nm ← full nm.getId
  liftCoreM do match nums b.getString with
  | [Lo0, Hi0] =>
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    let (e, (Lo, Hi), ts) ← build c pre ((s.getString.splitOn " ").filter (· ≠ "")) (some (Lo0, Hi0))
    unless ts.isEmpty do throwError "cub_tree_at: rest"
    thm nm (mkApp3 (mkConst ``Void) (c "M") (nat Lo) (nat Hi)) e
  | _ => throwError "cub_tree_at: two numbers"
end Tammes.Cub.Text
