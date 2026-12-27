module

public meta import Tammes.MainBlkText
public import Tammes.MainBlkText
public import Tammes.CertRowK

/-! # Rows of packed fields as compressed data (worker F)

`row_steps "…"` reads the same texts as `blk_steps` of `Tammes/MainBlkText.lean` (worker E) and declares the lists of steps and the single certificates in the format of `Tammes/CertRowK.lean`;
`row_map N "…"` declares `EL`, the numerals `P : Mr` of a triangulation and the theorem `mp : P = mkMr N F EL`.

This program only writes numerals. It is not trusted: the kernel checks every theorem about them. -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.Row.Text
open Tammes.Text (num inflate declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits)

def rs : Name := `Tammes.CertK.Row
def mk (s : String) (a : Array Expr) : Expr := mkAppN (mkConst (rs ++ Name.mkSimple s ++ `mk)) a
def natL (a : Array Nat) : Expr := listE (mkConst ``Nat) (a.map nat)

elab "row_steps " t:str : command => do
  let B := Tammes.CertK.Blk.Text.raw t.getString
  let g (i : Nat) : Nat := (B.get! i).toNat
  let N := g 0; let E := g 1; let H := g 2; let R := num B 3 5; let S := num B 5 7
  let ed := ((List.range E).map fun e => (g (7 + 2 * e), g (8 + 2 * e))).toArray
  let ls := 7 + 2 * E
  let p := ls + 6 * S
  let pw := p + 5 * R
  let col (o c pl r c' : Nat) : Nat := Id.run do
    let mut v := 0
    for i in [0:pl] do v := v ||| g (o + (i * c + c') * R + r) <<< (8 * i)
    return v
  let p0 := pw + 2 * N * R; let pn := p0 + 3 * E * R; let pq := pn + 2 * E * R; let pb := pq + 2 * E * R; let pm := pb + 2 * E * R; let pk := pm + 5 * H * R
  unless B.size == pk + H * R do throwError "{B.size} bytes, expected {pk + H * R}"
  let row (r : Nat) : CommandElabM Expr := do
    let w := ((List.range N).map fun v => unzig (col pw N 2 r v)).toArray
    let mut W := 0
    for v in [0:N] do W := W ||| (← fits (w[v]! + 16384).toNat 15 "w") <<< (20 * v)
    let mut A := 0; let mut b := 0; let mut n := 0; let mut q := 0; let mut X : Array Nat := #[]
    let sgn (c : Int) : Nat := if 0 ≤ c then 1 <<< 19 else 0
    for i in [0:E] do
      let e := E - 1 - i
      let (u, v) := ed[e]!
      let n0 := unzig (col p0 E 3 r e); let a := w[u]! + w[v]! + n0; let q1 := unzig (col pq E 2 r e); let b1 := unzig (col pb E 2 r e)
      A := A <<< 20 ||| (← fits a.natAbs 17 "W") ||| sgn a
      b := b <<< 20 ||| (← fits b1.natAbs 14 "b") ||| sgn b1
      n := n <<< 20 ||| (← fits (col pn E 2 r e) 14 "n")
      q := q <<< 20 ||| (← fits q1.natAbs 14 "q") ||| sgn q1
      if n0 < 0 || q1 < 0 then X := X.push (20 * e)
    let mut M := 0
    for i in [0:H] do
      let f := H - 1 - i
      M := M <<< 48 ||| (← fits (col pm H 5 r f) 35 "m") ||| (← fits (g (pk + f * R + r)) 3 "grid") <<< 40
    return mk "Rw" #[nat W, nat A, nat b, nat n, nat q, nat M, natL X.reverse]
  let mut r := 0
  for i in [0:S] do
    let o := ls + 6 * i
    let id := num B (o + 1) (o + 4); let n := num B (o + 4) (o + 6)
    if g o == 1 then
      declare (mkConst (rs ++ `Rw)) s!"f{id}" (← row r); r := r + 1
    else
      let mut a : Array Expr := #[]
      for _ in [0:n] do
        a := a.push (mk "St" #[nat (g (p + r) % 2), nat (g (p + R + r)), nat (g (p + 2 * R + r)), nat (g (p + r) / 2 % 2), nat (g (p + 3 * R + r) + 256 * g (p + 4 * R + r)), ← row r]); r := r + 1
      let ty := mkConst (rs ++ `St)
      declare (mkApp (mkConst ``List [0]) ty) s!"l{id}" (listE ty a)
  unless r == R do throwError "{r} rows used of {R}"

elab "row_map " n:num t:str : command => do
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
  let tp := mkApp3 (mkConst ``Eq [1]) ty P (mkApp3 (mkConst (rs ++ `mkMr)) (nat N) (mkConst (ns ++ `F)) (mkConst (ns ++ `EL)))
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ `mp, levelParams := [], type := tp, value := mkApp2 (mkConst ``Eq.refl [1]) ty P }

end Tammes.CertK.Row.Text
