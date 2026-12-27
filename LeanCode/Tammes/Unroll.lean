module

public meta import Tammes.WriteOut

/-! # A definition with its loops written out

`unroll new := t using [p => q]` defines `new` as the closed term `t` in which all functions of the project are replaced by their bodies (`p` by `q`), and in addition to `write_out`: recursors of
numbers and lists at constructors are evaluated, so are fields of a structure given by its constructor, and `+ - * / <<<` of two numerals. The loops over the parts and the faces of a block become one
long expression without a loop; the kernel needs a few microseconds for each step of a loop, and less than one for an operation with numbers of some kilobytes.

(`0 + x` stays, because it is not `x` by definition.)

Not trusted: `new` is an ordinary definition, and `new = t` is proved by `rfl` where it is used. -/

public meta section
open Lean Meta Elab Command Term
namespace Tammes.WriteOut

private def lits (e : Expr) : Option (Nat × Nat) :=
  if e.getAppNumArgs == 2 then match e.appFn!.appArg!.rawNatLit?, e.appArg!.rawNatLit? with | some x, some y => some (x, y) | _, _ => none else none

partial def unr (S : NameSet) (R : NameMap Name) (e : Expr) : CoreM Expr :=
  Core.transform e (pre := fun e => do
    if e.isAppOfArity ``OfNat.ofNat 3 && e.getAppArgs[0]!.isConstOf ``Nat then
      let x := e.getAppArgs[1]!
      if let some n := x.rawNatLit? then return .done (mkRawNatLit n)
      if x.isAppOfArity ``OfNat.ofNat 3 then if let some n := x.getAppArgs[1]!.rawNatLit? then return .done (mkRawNatLit n)
    if let .const n us := e then if let some m := R.find? n then return .done (.const m us)
    match e.getAppFn with
    | .const n us =>
      let a := e.getAppArgs
      if (n == `Tammes.Big.C.force || n == `Tammes.FaceK.force) && a.size ≥ 3 && !R.contains n then return .visit (a[2]!.beta (#[a[1]!] ++ a.extract 3 a.size))
      if let some p := (← getEnv).getProjectionFnInfo? n then
        if a.size > p.numParams then
          let m := a[p.numParams]!
          let m ← if m.isConst && S.contains m.constName! then pure ((← getConstInfo m.constName!).value!) else pure m
          let m := m.headBeta
          let m ← match m.getAppFn with
            | .const c vs => if S.contains c then do let ci ← getConstInfo c; pure ((ci.instantiateValueLevelParams! vs).beta m.getAppArgs) else pure m
            | _ => pure m
          if m.isAppOf p.ctorName then return .visit (mkAppN m.getAppArgs[p.numParams + p.i]! (a.extract (p.numParams + 1) a.size))
      if S.contains n then return .visit (((← getConstInfo n).instantiateValueLevelParams! us).beta a)
      if n == ``List.rec && a.size ≥ 5 then
        let m ← unr S R a[4]!
        let ex := a.extract 5 a.size
        if m.isAppOf ``List.nil then return .visit (a[2]!.beta ex)
        if m.isAppOfArity ``List.cons 3 then
          let t := m.getAppArgs[2]!
          return .visit (a[3]!.beta (#[m.getAppArgs[1]!, t, mkAppN e.getAppFn ((a.extract 0 4).push t)] ++ ex))
      if n == ``Nat.rec && a.size ≥ 4 then
        let m ← unr S R a[3]!
        if let some k := m.rawNatLit? then
          let ex := a.extract 4 a.size
          if k = 0 then return .visit (a[1]!.beta ex)
          return .visit (a[2]!.beta (#[mkRawNatLit (k-1), mkAppN e.getAppFn ((a.extract 0 3).push (mkRawNatLit (k-1)))] ++ ex))
      return .continue
    | .lam .. => if e.isApp then return .visit e.headBeta else return .continue
    | _ => return .continue)
   (post := fun e => do
    if e.isAppOfArity ``Bool.rec 4 then
      let a := e.getAppArgs
      if a[3]!.isConstOf ``Bool.true then return .done a[2]!
      if a[3]!.isConstOf ``Bool.false then return .done a[1]!
    if e.isApp && e.getAppFn.isLambda then return .visit e.headBeta
    if let some (x, y) := lits e then
      if e.isAppOf ``Nat.add then return .done (mkRawNatLit (x + y))
      if e.isAppOf ``Nat.sub then return .done (mkRawNatLit (x - y))
      if e.isAppOf ``Nat.mul then return .done (mkRawNatLit (x * y))
      if e.isAppOf ``Nat.div then return .done (mkRawNatLit (x / y))
      if e.isAppOf ``Nat.shiftLeft then return .done (mkRawNatLit (x <<< y))
    if e.getAppNumArgs == 2 then
      if e.isAppOf ``Nat.shiftLeft && e.appArg!.rawNatLit? == some 0 then return .done e.appFn!.appArg!
      if e.isAppOf ``Nat.shiftRight && e.appArg!.rawNatLit? == some 0 then return .done e.appFn!.appArg!
    return .done e)

/-- all definitions of the project in `e`, constants as well -/
partial def collectAll (kp : NameSet) (e : Expr) (S : NameSet) : MetaM NameSet := do
  let mut S := S
  let e' := e
  for n in e'.getUsedConstants do
    if !((`Lean).isPrefixOf n) && !S.contains n && !kp.contains n then
      let root := n.getRoot
      if root == `Tammes || (n.toString.startsWith "N") && !(root == `Nat) then
        if let .defnInfo c := ← getConstInfo n then
          if !(← isProjectionFn n) && !(← isMatcher n) then S ← collectAll kp c.value (S.insert n)
  return S

elab "unroll " a:ident " := " t:term " using " "[" r:(ident " => " ident),* "]" : command => liftTermElabM do
  let e ← Term.elabTerm t none; Term.synthesizeSyntheticMVarsNoPostponing; let e ← instantiateMVars e
  let mut K : NameSet := {}
  let mut R : NameMap Name := {}
  for x in r.getElems do
    let p ← realizeGlobalConstNoOverloadWithInfo x.raw[0]; let q ← realizeGlobalConstNoOverloadWithInfo x.raw[2]
    K := K.insert p; R := R.insert p q
  let mut U ← collectAll K e {}
  let v ← unr U R e
  let n := (← getCurrNamespace) ++ a.getId
  addDecl (forceExpose := true) (.defnDecl { name := n, levelParams := [], type := ← inferType e, value := v, hints := .abbrev, safety := .safe })
  modifyEnv (addNoncomputable · n)

/-- `abstract_const new := old for c`: the value of `old` as a function of the constant `c`. With `c = force` the proof that nothing has changed has three steps: `new force = t` by `rfl`,
`force a k = k a` by a theorem, and `new (fun _ a k => k a) = ` the written-out form by `rfl`. In one step the kernel meets `a + 0` instead of `a` and unfolds operations with long numbers. -/
elab "abstract_const " a:ident " := " b:ident " for " c:ident : command => liftTermElabM do
  let b ← realizeGlobalConstNoOverloadWithInfo b; let c ← realizeGlobalConstNoOverloadWithInfo c
  let some v := (← getConstInfo b).value? | throwError "abstract_const: no value"
  withLocalDeclD `f (← getConstInfo c).type fun f => do
    let v ← mkLambdaFVars #[f] (v.replace fun e => if e.isConstOf c then some f else none)
    let n := (← getCurrNamespace) ++ a.getId
    addDecl (forceExpose := true) (.defnDecl { name := n, levelParams := [], type := ← inferType v, value := v, hints := .abbrev, safety := .safe })
    modifyEnv (addNoncomputable · n)

/-- numbers, lists and structures are evaluated by the kernel, down to numerals -/
partial def evalLits (e : Expr) : MetaM Expr := do
  let v ← match Lean.Kernel.whnf (← getEnv) {} e with
    | .ok v => pure v
    | .error _ => throwError "eval_lits: the kernel does not evaluate this term"
  if v.isRawNatLit then return v
  match v.getAppFn with
  | .const c _ =>
    let .ctorInfo i ← getConstInfo c | throwError "eval_lits: {c}"
    let a := v.getAppArgs
    return mkAppN v.getAppFn ((a.extract 0 i.numParams) ++ (← (a.extract i.numParams a.size).mapM evalLits))
  | _ => throwError "eval_lits"

/-- `eval_lits new := t`: `t` evaluated; that `new = t` is to be proved where it is used -/
elab "eval_lits " a:ident " := " t:term : command => liftTermElabM do
  let e ← Term.elabTerm t none; Term.synthesizeSyntheticMVarsNoPostponing; let e ← instantiateMVars e
  let n := (← getCurrNamespace) ++ a.getId
  addDecl (forceExpose := true) (.defnDecl { name := n, levelParams := [], type := ← inferType e, value := ← evalLits e, hints := .abbrev, safety := .safe })
  modifyEnv (addNoncomputable · n)

end Tammes.WriteOut
