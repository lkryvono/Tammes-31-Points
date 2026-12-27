module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.WHNF
public meta import Lean.Meta.Reduce
public meta import Lean.Compiler.NoncomputableAttr

/-! # A definition with all its auxiliary functions written out

`write_out new := old keep [f, g]` defines `new` as the function `old`, in whose body all functions of the project (names `Tammes...`) are replaced by their bodies, except those in the list; literals become bare
numerals; `Bool.rec` at a constant is evaluated; and a wrapper `force e f` that evaluates a number before it is used becomes `f e` (the kernel remembers the value of a closed term, so
the wrapper only costs time). The kernel evaluates `new` in about half the time.

Not trusted: `new` is an ordinary definition, and the equality `new = old` is proved by `rfl` where it is used. -/

public meta section
open Lean Meta Elab Command Term
namespace Tammes.WriteOut

/-- `e` with the functions in `S` written out -/
partial def small (S : NameSet) (R : NameMap Name) (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun e => do
    if e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[0]!.isConstOf ``Nat then
      if let some n := e.getAppArgs[1]!.rawNatLit? then return .done (mkRawNatLit n)
    if let .const n us := e then if let some m := R.find? n then return .done (.const m us)
    match e.getAppFn with
    | .const n us =>
      let a := e.getAppArgs
      if isForce n && a.size ≥ 3 then return .visit (a[2]!.beta (#[a[1]!] ++ a.extract 3 a.size))
      if S.contains n then return .visit (((← getConstInfo n).instantiateValueLevelParams! us).beta a)
      return .continue
    | .lam .. => if e.isApp then return .visit e.headBeta else return .continue
    | _ => return .continue)
   (post := fun e => do
    if e.isAppOfArity ``Bool.rec 4 then
      let a := e.getAppArgs
      if a[3]!.isConstOf ``Bool.true then return .done a[2]!
      if a[3]!.isConstOf ``Bool.false then return .done a[1]!
    if e.isApp && e.getAppFn.isLambda then return .visit e.headBeta
    return .done e)
where isForce (n : Name) : Bool := n == `Tammes.Big.C.force || n == `Tammes.FaceK.force

/-- the functions of the project that occur in `e`, directly or in the bodies of others -/
partial def collect (keep : NameSet) (e : Expr) (S : NameSet) : MetaM NameSet := do
  let mut S := S
  for n in e.getUsedConstants do
    if (`Tammes).isPrefixOf n && !S.contains n && !keep.contains n then
      if let .defnInfo c := ← getConstInfo n then
        if c.type.isForall && !(← isProjectionFn n) && !(← isMatcher n) then S ← collect keep c.value (S.insert n)
  return S

/-- `write_out new := old keep [f, g] using [p => q]`: also puts `q` in the place of the function `p` -/
elab "write_out " a:ident " := " b:ident " keep " "[" l:ident,* "]" " using " "[" r:(ident " => " ident),* "]" : command => liftTermElabM do
  let b ← realizeGlobalConstNoOverloadWithInfo b
  let mut K : NameSet := {}
  let mut R : NameMap Name := {}
  for x in r.getElems do
    let p ← realizeGlobalConstNoOverloadWithInfo x.raw[0]; let q ← realizeGlobalConstNoOverloadWithInfo x.raw[2]
    K := K.insert p; R := R.insert p q
  for x in l.getElems do K := K.insert (← realizeGlobalConstNoOverloadWithInfo x)
  let c ← getConstInfo b
  let v ← small (← collect K c.value! {}) R c.value!
  let n := (← getCurrNamespace) ++ a.getId
  addDecl (forceExpose := true) (.defnDecl { name := n, levelParams := c.levelParams, type := c.type, value := v, hints := .abbrev, safety := .safe })
  modifyEnv (addNoncomputable · n)

macro "write_out " a:ident " := " b:ident " keep " "[" l:ident,* "]" : command => `(write_out $a := $b keep [$l,*] using [])

/-- closes `new = old` by the kernel -/
elab "by_kernel_rfl" : tactic => do
  let g ← Tactic.getMainGoal
  let some (α, a, _) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equality"
  let u ← getLevel α
  g.assign (mkApp2 (.const ``Eq.refl [u]) α a)

end Tammes.WriteOut
