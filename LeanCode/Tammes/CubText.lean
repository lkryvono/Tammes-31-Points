import Tammes.CubStp
import Lean

/-! # Certificates of trees with cubic rows as text

Numbers are written in base 64 (digits `0-9 A-Z a-z - _`, the first digit is the highest), separated by blanks. The namespace `ns` has the map `ns.M`, the theorem `ns.ok : ns.M.Ok` and the theorem `ns.tb : Tables`.
- `cub_node ns nm "t an pf"` defines the numbers `nm.t, nm.an, nm.pf` (centre, anchor, preferred edges).
- `cub_pass ns nd nm "Lo Hi R1 .. Rk"`: a pass with the numbers of the node `nd`; result `nm : Void M Lo' Hi' -> Void M Lo Hi`.
- `cub_excl ns nd nm "Lo Hi W"`: an exclusion, `nm : Void M Lo Hi`.
- `cub_tree ns pre nm "shape"`: puts the steps `pre.s0, pre.s1, ..` of a tree together, `nm : Void M Lo Hi` for the first box. Shape: `p i` a pass and what follows, `x i` an exclusion,
  `c e` two ends of the edge `e` have changed places, `s e c` a cut and then the two subtrees (upper end lowered first).
The kernel does every evaluation; the elaborator only builds the terms. -/
namespace Tammes.Cub.Text
open Lean Elab Command Meta

def dig (c : Char) : Nat :=
  let n := c.toNat
  if n ≥ 97 then n - 61 else if n == 95 then 63 else if n ≥ 65 then n - 55 else if n == 45 then 62 else n - 48
/-- eight digits at a time -/
def num (s : String) : Nat := Id.run do
  let mut r := 0; let mut a := 0; let mut k := 0
  for c in s.toList do
    a := a * 64 + dig c; k := k + 1
    if k == 9 then r := (r <<< 54) ||| a; a := 0; k := 0
  return (r <<< (6 * k)) ||| a
def nums (s : String) : List Nat := (s.splitOn " ").filterMap fun t => if t.isEmpty then none else some (num t)

def nat (n : Nat) : Expr := .lit (.natVal n)
def natL (l : List Nat) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Nat) (nat a) b) (mkApp (mkConst ``List.nil [0]) (mkConst ``Nat))
def yes : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
def thm (n : Name) (ty v : Expr) : CoreM Unit := addDecl (.thmDecl { name := n, levelParams := [], type := ty, value := v })
def litDef (n : Name) (v : Nat) : CoreM Unit := addDecl (.defnDecl { name := n, levelParams := [], type := mkConst ``Nat, value := nat v, hints := .abbrev, safety := .safe })
/-- the number that a term evaluates to -/
def value (e : Expr) : CoreM Nat := do match Kernel.whnf (← getEnv) {} e with
  | .ok (.lit (.natVal v)) => return v
  | _ => throwError "no number"
def acc' (l : List Nat) : Nat := Id.run do
  let mut q := 0; let mut a := 0
  for r in l do
    q := q + r % 256; a := a + (((r >>> 14) % 281474976710656) <<< (48 * q)); q := q + 1
  return a
def full (n : Name) : CommandElabM Name := return (← getCurrNamespace) ++ n

/-- the masks: `cub_masks ns nv n` from the lists `ns.l0, ns.l1, ns.l2`; `n` = fields of a block -/
elab "cub_masks " ns:ident nv:num n:num : command => liftCoreM do
  let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
  let b := nat n.getNat
  let mut l := mkApp (mkConst ``List.nil [0]) (← liftM (m := CoreM) (pure (mkConst ``Nat)))
  let nt := mkConst ``Nat
  let p2 := mkApp2 (mkConst ``Prod [0, 0]) nt nt
  let p3 := mkApp2 (mkConst ``Prod [0, 0]) nt p2
  let p4 := mkApp2 (mkConst ``Prod [0, 0]) nt p3
  l := mkApp (mkConst ``List.nil [0]) p4
  for i in [0:nv.getNat] do
    let v := nv.getNat - i
    let mut xs := #[]
    for (li, s) in [("l0", "a"), ("l1", "b"), ("l2", "c")] do
      let nm := ns.getId ++ .mkSimple s!"{s}{v}"
      litDef nm (← value (mkApp3 (mkConst ``mk1) b (nat v) (c li))); xs := xs.push (mkConst nm)
    let nm := ns.getId ++ .mkSimple s!"d{v}"
    litDef nm (← value (mkAppN (mkConst ``bs) #[b, nat v, c "l0", c "l1", c "l2"]))
    let e := mkApp4 (mkConst ``Prod.mk [0, 0]) nt p3 xs[0]! (mkApp4 (mkConst ``Prod.mk [0, 0]) nt p2 xs[1]! (mkApp4 (mkConst ``Prod.mk [0, 0]) nt nt xs[2]! (mkConst nm)))
    l := mkApp3 (mkConst ``List.cons [0]) p4 e l
  addDecl (.defnDecl { name := ns.getId ++ `ms, levelParams := [], type := mkApp (mkConst ``List [0]) p4, value := l, hints := .abbrev, safety := .safe })
  litDef (ns.getId ++ `ks) (← value (mkApp2 (mkConst ``kst) b (c "l0")))

elab "cub_node " _ns:ident nm:ident s:str : command => do
  let nm ← full nm.getId
  liftCoreM do match nums s.getString with
  | [t, an, pf] => litDef (nm ++ `t) t; litDef (nm ++ `an) an; litDef (nm ++ `pf) pf
  | _ => throwError "cub_node: three numbers"

elab "cub_pass " ns:ident nd:ident nm:ident s:str : command => do
  let nd ← full nd.getId; let nm ← full nm.getId
  liftCoreM do match nums s.getString with
  | Lo :: Hi :: rs =>
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    let G := acc' rs; let h ← value (mkApp (mkConst ``Map.h) (c "M"))
    let Lo' := Lo + G % 2 ^ (48 * h); let Hi' := Hi - (G >>> (48 * h))
    let v := mkApp3 (mkConst ``Void) (c "M")
    thm nm (.forallE `n (v (nat Lo') (nat Hi')) (v (nat Lo) (nat Hi)) .default)
      (mkAppN (mkConst ``stp_pass) #[c "M", c "ok", c "tb", mkConst (nd ++ `an), mkConst (nd ++ `anc), mkConst (nd ++ `t), mkConst (nd ++ `pf), nat Lo, nat Hi, natL rs, nat Lo', nat Hi', yes])
  | _ => throwError "cub_pass"

elab "cub_excl " ns:ident nd:ident nm:ident s:str : command => do
  let nd ← full nd.getId; let nm ← full nm.getId
  liftCoreM do match nums s.getString with
  | [Lo, Hi, W] =>
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    thm nm (mkApp3 (mkConst ``Void) (c "M") (nat Lo) (nat Hi))
      (mkAppN (mkConst ``stp_excl) #[c "M", c "ok", c "tb", mkConst (nd ++ `an), mkConst (nd ++ `anc), mkConst (nd ++ `t), mkConst (nd ++ `pf), nat Lo, nat Hi, nat W, yes])
  | _ => throwError "cub_excl"

/-- the two numbers of a statement `Void M Lo Hi` -/
def boxOf (e : Expr) : CoreM (Nat × Nat) := do
  match e.getAppArgs with
  | #[_, .lit (.natVal a), .lit (.natVal b)] => return (a, b)
  | _ => throwError "no box"
def fe' (x e : Nat) : Nat := (x >>> (48 * e)) % 281474976710656
partial def build (c : String → Expr) (pre : Name) : List String → Option (Nat × Nat) → CoreM (Expr × (Nat × Nat) × List String)
  | "p" :: i :: ts, _ => do
    let n := pre ++ .mkSimple s!"s{i}"
    let some ci := (← getEnv).find? n | throwError "no step {n}"
    let .forallE _ a b _ := ci.type | throwError "no pass {n}"
    let (e, _, ts) ← build c pre ts (← boxOf a)
    return (mkApp (mkConst n) e, ← boxOf b, ts)
  | "x" :: i :: ts, _ => do
    let n := pre ++ .mkSimple s!"s{i}"
    let some ci := (← getEnv).find? n | throwError "no step {n}"
    return (mkConst n, ← boxOf ci.type, ts)
  | "c" :: e :: ts, some (Lo, Hi) => return (mkAppN (mkConst ``stp_cross) #[c "M", nat Lo, nat Hi, nat (e.toNat?.getD 0), yes], (Lo, Hi), ts)
  | "s" :: e :: k :: ts, some (Lo, Hi) => do
    let e := e.toNat?.getD 0; let k := k.toNat?.getD 0
    let Lo' := Lo + ((k - fe' Lo e) <<< (48 * e)); let Hi' := Hi - ((fe' Hi e - k) <<< (48 * e))
    let (a, _, ts) ← build c pre ts (some (Lo, Hi'))
    let (b, _, ts) ← build c pre ts (some (Lo', Hi))
    return (mkAppN (mkConst ``stp_cut) #[c "M", nat Lo, nat Hi, nat e, nat k, nat Lo', nat Hi', yes, a, b], (Lo, Hi), ts)
  | _, _ => throwError "cub_tree: shape"
elab "cub_tree " ns:ident pre:ident nm:ident s:str : command => do
  let pre := pre.getId; let nm ← full nm.getId
  liftCoreM do
    let c (s : String) := mkConst (ns.getId ++ .mkSimple s)
    let (e, (Lo, Hi), ts) ← build c pre ((s.getString.splitOn " ").filter (· ≠ "")) none
    unless ts.isEmpty do throwError "cub_tree: rest"
    thm nm (mkApp3 (mkConst ``Void) (c "M") (nat Lo) (nat Hi)) e
end Tammes.Cub.Text
