import Lean
import Tammes.StarThreeK

/-! # Words around a neighbour of a vertex of degree 3 with their rows, from text (worker D)

`e3_rows E "..."` declares a list of entries `E3` (Tammes/StarThreeK.lean), one entry per line: the number of letters, the word, the number of rows, the rows in the format of `out_rows`
(Tammes/StarOutPack.lean), each followed by `z Fh Fa Fb Ma Mb Mc`. Nothing here is trusted: the kernel checks the entries. -/

namespace Tammes.StarK
open Lean Meta Elab Command

private structure Rd' where
  (a : Array Nat) (i : Nat)
private abbrev RM := StateM Rd'
private def nx : RM Nat := modifyGet fun s => (s.a[s.i]!, { s with i := s.i + 1 })
private def nxs (n : Nat) : RM (List Nat) := (List.range n).mapM fun _ => nx
private def nat := mkConst ``Nat
private def lst (t : Expr) (l : List Expr) : Expr := l.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) t a l) (mkApp (mkConst ``List.nil [.zero]) t)
private def one : RM Expr := return mkRawNatLit (← nx)
private def many (n : Nat) : RM Expr := return lst nat ((← nxs n).map mkRawNatLit)
private def owR : RM Expr := do
  let k ← one; let d ← nx; let w ← nxs d
  let ls := mkApp (mkConst ``List [.zero]) nat
  let m0 ← one; let m ← many d; let me ← many 3; let W ← many d; let Z ← many d
  let U ← w.mapM fun n => many (n + 1)
  let X ← many 9; let MC ← many d; let MO ← many d
  let MF ← w.mapM many
  let q ← many 3; let c ← nx
  let C ← (List.range c).mapM fun _ => many 5
  return mkAppN (mkConst ``Ow.mk) #[k, lst nat (w.map mkRawNatLit), m0, m, me, W, Z, lst ls U, X, MC, MO, lst ls MF, q, lst ls C]
private def o3R : RM Expr := do
  let r ← owR
  let v ← (List.range 7).mapM fun _ => one
  return mkAppN (mkConst ``O3.mk) (#[r] ++ v.toArray)
private def enR : RM Expr := do
  let d ← nx; let w ← many d; let c ← nx
  let R ← (List.range c).mapM fun _ => o3R
  return mkApp2 (mkConst ``E3.mk) w (lst (mkConst ``O3) R)

elab "e3_rows " nm:ident s:str : command => do
  let mut es : List Expr := []
  for l in (s.getString.splitOn "\n").filter (· ≠ "") do
    let a := (l.splitOn " ").toArray.map String.toNat!
    let (e, s) := enR.run ⟨a, 0⟩
    unless s.i = a.size do throwError "row {l}"
    es := e :: es
  let ty := mkConst ``E3
  let nm := (← getCurrNamespace) ++ nm.getId
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := mkApp (mkConst ``List [.zero]) ty, value := lst ty es.reverse, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm
end Tammes.StarK
