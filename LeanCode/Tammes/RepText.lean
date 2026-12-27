module

public import Tammes.RepKernel
public meta import Tammes.BigText

/-! # The table of the rule of the representative from the plain table

`rep_table Tb X d b`: the table `Tb` for the plain table `X : Tammes.Wide.Cls`, the degree `d` of the root and `b` vertices of this degree, as in Tammes/RepKernel.lean. Not trusted: the
kernel checks it with `tabR`. -/

public meta section
open Lean Elab Command
namespace Tammes.RepText

/-- the number to which `e` reduces -/
def natK (e : Expr) : CommandElabM Nat := do
  match (← liftCoreM (ofExceptKernelException (Kernel.whnf (← getEnv) {} e))) with
  | .lit (.natVal n) => return n
  | e => match e with
    | .const ``Nat.zero _ => return 0
    | _ => throwError "rep_table: no number: {e}"

syntax (name := repTable) "rep_table " ident ident num num : command
@[command_elab repTable] def elabRepTable : CommandElab := fun stx => do
  let nm := stx[1].getId.toString
  let X ← liftCoreM (realizeGlobalConstNoOverload stx[2])
  let d := stx[3].isNatLit?.getD 0
  let b := stx[4].isNatLit?.getD 0
  let B ← natK (mkApp (mkConst `Tammes.Wide.Cls.B) (mkConst X))
  let mut E : Array Nat := Array.replicate 32768 0
  for h in [4:8] do
    let mut rows : Array Nat := #[]
    for hi in [0:max 1 (5 ^ (h - 5))] do
      rows := rows.push (← natK (mkApp2 (mkConst `Tammes.Wide.Tr.get) (mkApp (mkConst `Tammes.Wide.Cls.t) (mkConst X)) (mkRawNatLit (h % 4 + 12 + 16 * hi))))
    for a in [0:4 ^ h] do
      let mut i := 0
      let mut k := 0
      for j in [0:h] do
        let p := a / 4 ^ (h - 1 - j) % 4
        i := 5 * i + p + 1
        if p + 4 == d then k := k + 1
      let x := rows[i / 3125]! >>> (16 * (i % 3125)) % 65536
      if x ≤ B then E := E.set! (4 ^ h + a) (b * x / k + b * x * 2 ^ 24 + (256 + k) * 2 ^ 48)
  let mut leaf : Array Expr := #[]
  for r in [0:32] do
    let mut v := 0
    for j in [0:1024] do v := v + E[1024 * r + j]! <<< (64 * j)
    let n := s!"{nm}_{r}"
    BigText.store (mkConst ``Nat) n (mkRawNatLit v)
    leaf := leaf.push (mkApp (mkConst `Tammes.Wide.Tr.row) (mkConst ((← getCurrNamespace) ++ Name.mkSimple n)))
  let mut s := 16
  let mut T := leaf
  for _ in [0:5] do
    let T' := T
    T := (Array.range s).map fun i => mkApp2 (mkConst `Tammes.Wide.Tr.node) T'[i]! T'[i + s]!
    s := s / 2
  BigText.store (mkConst `Tammes.Wide.Tr) nm T[0]!

end Tammes.RepText
