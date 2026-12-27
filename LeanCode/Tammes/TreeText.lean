module

public meta import Tammes.CertRowText
public import Tammes.CertRowText

/-! # `dead_tree` (worker F)

`dead_tree K7_1 n "k u v s cut a b, ..."` declares `into7_1 : Into c0 (triples N K7_1.F) K7_1.X0 []` for a tree in which every end is empty. The text lists the case distinctions: box `k`
is divided at the edge `u v` into the boxes `a` and `b`; `s` is 0 or 1, and 2 or 3 if the images of the edge under the symmetries take part. All other boxes `k` are ends, their certificates are
`K7_1.f<k>_ok`. `n` is the number of triangles. The theorems `ok7_1`, `sp7_1`, `so7_1`, `in7_1` have to stand before. The whole tree is one theorem; nothing here is trusted, the kernel
checks it. (With three theorems in ordinary text for every certificate the text cost more time than the kernel.) -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.TreeText
open Tammes.CertK.Blk.Text (nat)

elab "dead_tree " K:ident n:num t:str : command => do
  let ns ← getCurrNamespace
  let I := (K.getId.toString.drop 1).toString
  let k (s : String) : Expr := mkConst (ns ++ K.getId ++ .mkSimple s)
  let c (s : String) : Expr := mkConst (ns ++ .mkSimple (s ++ I))
  let n := nat n.getNat
  let tr := mkConst ``Bool.true
  let bo := mkConst ``Bool
  let rfl := mkApp2 (mkConst ``Eq.refl [1]) bo tr
  let env ← getEnv
  let mut S : Std.HashMap Nat (Array Nat) := {}
  let mut E : Std.HashSet (Nat × Nat) := {}
  for x in (t.getString.replace "\n" " ").splitOn "," do
    let a := ((x.splitOn " ").filter (· ≠ "")).toArray.map String.toNat!
    unless a.size == 7 do throwError "seven numbers expected: {x}"
    S := S.insert a[0]! a
    if a[3]! < 2 then E := E.insert (a[1]!, a[2]!)
  let add (x : Name) (t v : Expr) := liftCoreM <| addDecl <| .thmDecl { name := x, levelParams := [], type := t, value := v }
  let side (u v : Nat) := s!"d_{u}_{v}"
  for (u, v) in E.toArray.qsort (fun a b => a.1 < b.1 || a.1 == b.1 && a.2 < b.2) do
    add (ns ++ K.getId ++ .mkSimple (side u v)) (mkApp3 (mkConst ``Eq [1]) bo (mkAppN (mkConst ``Tammes.CertK.dartF) #[nat u, nat v, n, k "F"]) tr) rfl
  let rec go (fuel i : Nat) : CommandElabM Expr := do
    match fuel with
    | 0 => throwError "the tree is too deep"
    | fuel + 1 =>
      match S[i]? with
      | some a =>
        let l ← go fuel a[5]!
        let r ← go fuel a[6]!
        let x := #[k s!"X{i}", nat a[1]!, nat a[2]!, nat (a[3]! % 2), nat a[4]!, k s!"X{a[5]!}", k s!"X{a[6]!}"]
        return if a[3]! < 2 then mkAppN (c "sp") (x ++ #[k (side a[1]! a[2]!), rfl, l, r]) else mkAppN (c "so") (x ++ #[rfl, l, r])
      | none =>
        let some z := env.find? (ns ++ K.getId ++ .mkSimple s!"f{i}_ok") | throwError "no certificate for the box {i}"
        -- the statement is `Row.one T P f (Row.salt X s) = true`
        let q := z.type.getAppArgs[1]!.getAppArgs
        let y := q.back!.getAppArgs
        unless y.size == 2 && y[0]! == k s!"X{i}" do throwError "the certificate {i} belongs to another box"
        return mkAppN (c "ok") #[q[q.size - 2]!, y[0]!, y[1]!, k s!"f{i}_ok"]
  let e ← go 100000 0
  let some z := env.find? (ns ++ .mkSimple ("in" ++ I)) | throwError "in{I} is missing"
  add (ns ++ .mkSimple ("into" ++ I)) (z.type.bindingBody!.instantiate1 (k "X0")).bindingBody! (mkApp2 (c "in") (k "X0") e)
end Tammes.CertK.TreeText
