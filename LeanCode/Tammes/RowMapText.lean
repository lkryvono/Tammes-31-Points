module

public meta import Tammes.CertRowText
public import Tammes.CertRowText
public import Tammes.RowMapK

/-! # `row_map1`, `ker%` (worker B)

`row_map1 N "…"` reads the same text as `row_map` (`Tammes/CertRowText.lean`, worker F) and declares `EL`, `P`, `mp` and also `mok`, with the faster test of `Tammes/RowMapK.lean`.
`ker%` stands for `by decide +kernel` in the statements `a = true`. Nothing here is trusted: the kernel checks every theorem. -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.Row.Text
open Tammes.Text (num inflate declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits)

elab "row_map1 " n:num t:str : command => do
  let B := Tammes.CertK.Blk.Text.raw t.getString
  let N := n.getNat
  let F := ((List.range (2 * N - 4)).map fun f => ((B.get! (3 * f)).toNat, (B.get! (3 * f + 1)).toNat, (B.get! (3 * f + 2)).toNat)).toArray
  let ix (u v : Nat) := if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v
  let mut ed : Array (Nat × Nat) := #[]
  for u in [0:N] do
    for v in [u + 1:N] do
      if F.any fun (x, y, z) => [(x, y), (y, z), (z, x), (y, x), (z, y), (x, z)].contains (u, v) then ed := ed.push (u, v)
  let id (u v : Nat) := (ed.idxOf? (min u v, max u v)).getD 0
  let bool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)
  let G := F.mapIdx fun k (x, y, z) =>
    let S := #[(x, y), (y, z), (z, x)]
    mk "Fr" (S.map (fun (u, v) => nat (20 * id u v)) ++ S.map (fun (u, v) => bool (u < v)) ++ S.map (fun (u, v) => nat (64 + 24 * ix u v)) ++ #[nat (48 * k)])
  let sum (l c : Nat) (f : Nat → Nat) : Nat := Id.run do
    let mut s := 0
    for i in [0:c] do s := s + f i <<< (l * i)
    return s
  let E := ed.size
  let mu := (List.range N).toArray.map fun u => sum 20 E fun i => (if ed[i]!.1 == u then 1 else 0) + (if ed[i]!.2 == u then 1 else 0)
  let natE := mkConst ``Nat
  let pr := mkApp2 (mkConst ``Prod [0, 0]) natE natE
  declare (mkApp (mkConst ``List [0]) pr) "EL" (listE pr (ed.map fun (u, v) => mkApp4 (mkConst ``Prod.mk [0, 0]) natE natE (nat u) (nat v)))
  let ty := mkConst (rs ++ `Mr)
  declare ty "P" (mk "Mr" #[listE (mkConst (rs ++ `Fr)) G, natL mu, nat (sum 20 E fun _ => 1), nat (sum 20 E fun i => 64 + 24 * ix ed[i]!.1 ed[i]!.2), nat (sum 48 (2 * N - 4) fun _ => 2 ^ 35 - 1),
    nat (sum 20 N fun _ => 32767), nat (2 * N - 4), nat N])
  let ns ← getCurrNamespace
  let P := mkConst (ns ++ `P)
  let F1 := mkConst (rs ++ `F ++ `mkMrF); let bo := mkConst ``Bool; let tr := mkConst ``Bool.true; let a3 := #[nat N, mkConst (ns ++ `F), mkConst (ns ++ `EL)]
  let eq (t a b : Expr) := mkApp3 (mkConst ``Eq [1]) t a b
  let t1 := eq bo (mkAppN (mkConst (rs ++ `F ++ `mapF)) a3) tr; let t2 := eq ty P (mkAppN F1 a3)
  let add (x : String) (t v : Expr) := liftCoreM <| addDecl <| .thmDecl { name := ns ++ .mkSimple x, levelParams := [], type := t, value := v }
  -- one declaration for both: the kernel remembers the places of the edges
  add "mm" (mkApp2 (mkConst ``And) t1 t2) (mkApp4 (mkConst ``And.intro) t1 t2 (mkApp2 (mkConst ``Eq.refl [1]) bo tr) (mkApp2 (mkConst ``Eq.refl [1]) ty P))
  let o1 := eq bo (mkAppN (mkConst (rs ++ `mapOK)) a3) tr; let o2 := eq ty P (mkAppN (mkConst (rs ++ `mkMr)) a3)
  let m := mkAppN (mkConst (rs ++ `F ++ `of_fast)) (a3 ++ #[P, mkConst (ns ++ `mm)])
  add "mok" o1 (mkApp3 (mkConst ``And.left) o1 o2 m)
  add "mp" o2 (mkApp3 (mkConst ``And.right) o1 o2 m)

/-- `ker%` for a statement `a = true`: the proof `Eq.refl true`; only the kernel looks at `a`, once -/
elab "ker%" : term <= t => do
  return mkApp2 (mkConst ``id [.zero]) t (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))

end Tammes.CertK.Row.Text
