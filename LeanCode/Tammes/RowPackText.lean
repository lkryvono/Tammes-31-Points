module

public meta import Tammes.RowFlatText
public import Tammes.RowFlatText
public import Tammes.RowPackK

/-! # `pack_boxes`, `pack_parts`, `pack_join` (worker F)

A tree of boxes is cut into parts with a few certificates each; the parts are numbered so that the boxes at which a part ends have smaller numbers. `b17` is the number of the edge fields of the box at which part 17 begins,
`h17` the theorem about part 17: `M.Pt k b17 [b3, b9]`, "some number `D` leads from the box `b17` to the boxes `b3`, `b9`" (`Tammes/RowPackK.lean`). The number `D` stands only in the proof.

`pack_boxes 31 M "…"` declares `b0, b1, …`, one for each line `k:path`: the first `k` steps of the path are those of the line before; a step `u.v.s.cut.b` goes to the branch `b` (0 or 1) of a division at the edge `u v`.

`pack_parts M "…" "…"` declares `h17`, … for the lines `17|tree` of the first text, the tree in the order "node, first branch, second branch", `u.v.s.cut` for a division (`s` is 0 or 1, and 2 or 3 if the images of
the edge under the symmetries are divided as well), `*` for the next certificate of the second text, `#3` for the box `b3`. The second text has the form of `row_steps` (`Tammes/CertRowText.lean`). The bounds of the faces
are rounded up as far as the sum of the certificate allows. Before it stand `M.Pt` and `M.mk : M.chk k y L D = true → M.Pt k y L`.

`pack_comps In pt "…"` proves for a line `17|3|5 9` that `In b17` follows from `In b5` and `In b9`, with the parts 3 to 17 (`c17 : In b5 → In b9 → In b17`).

`pack_join "name" 58` proves `name : In b57` from `h0, …, h57` and `pt : ∀ k y L, M.Pt k y L → (∀ z ∈ L, In z) → In y`; a box without a part needs a theorem `x<i> : In b<i>`.

This program only writes numerals and terms. It is not trusted: the kernel checks every theorem. -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.Pack.Text
open Tammes.Text (num inflate declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits)
open Tammes.CertK.Flat.Text (Sp readSp two full dense perms places tot width pack sig)

/-- the certificates of a text of `row_steps`, in their order, as numbers with their lengths; the first bit is 1 -/
def rows (B : ByteArray) : CommandElabM (Array (Nat × Nat)) := do
  let g (i : Nat) : Nat := (B.get! i).toNat
  let N := g 0; let E := g 1; let H := g 2; let R := num B 3 5; let S := num B 5 7
  let ed := ((List.range E).map fun e => (g (7 + 2 * e), g (8 + 2 * e))).toArray
  let ls := 7 + 2 * E; let p := ls + 6 * S; let pw := p + 5 * R
  let col (o c pl r c' : Nat) : Nat := Id.run do
    let mut v := 0
    for i in [0:pl] do v := v ||| g (o + (i * c + c') * R + r) <<< (8 * i)
    return v
  let p0 := pw + 2 * N * R; let pn := p0 + 3 * E * R; let pq := pn + 2 * E * R; let pb := pq + 2 * E * R; let pm := pb + 2 * E * R; let pk := pm + 5 * H * R
  unless B.size == pk + H * R do throwError "{B.size} bytes, expected {pk + H * R}"
  let row (r : Nat) : CommandElabM (Nat × Nat) := do
    let w := ((List.range N).map fun v => unzig (col pw N 2 r v)).toArray
    let w' ← w.mapM fun x => fits (x + 16384).toNat 15 "w"
    let n0 := ((List.range E).map fun e => unzig (col p0 E 3 r e)).toArray
    for e in [0:E] do discard <| fits (Int.natAbs (w[ed[e]!.1]! + w[ed[e]!.2]! + n0[e]!)) 17 "W"
    let q := ((List.range E).map fun e => unzig (col pq E 2 r e)).toArray
    let b := ((List.range E).map fun e => unzig (col pb E 2 r e)).toArray
    let n := ((List.range E).map fun e => col pn E 2 r e).toArray
    let X := (List.range E).toArray.filter fun e => n0[e]! < 0 || q[e]! < 0
    let z0 (e : Nat) : Int := n0[e]!
    let Z := (List.range E).toArray.filter fun e => (z0 e).natAbs > 0
    let kz := width (n0.map Int.natAbs)
    let m ← ((List.range H).map fun f => col pm H 5 r f).toArray.mapM (fits · 35 "m")
    let t ← ((List.range H).map fun f => g (pk + f * R + r)).toArray.mapM (fits · 3 "grid")
    let sw := w'.foldl (· + ·) 0
    -- the bounds of the faces are rounded up to `km` bits
    let mut km := 14; let mut m' := m
    for k in [14:36] do
      km := k; m' := m.map fun x => (x + 2 ^ (35 - k) - 1) >>> (35 - k)
      if m'.all (· < 2 ^ k) && tot H (m'.foldl (· + ·) 0 <<< (35 - k)) sw (N * 16384) then break
    let (kb, zb) := sig b; let (kq, zq) := sig q; let kn := width n
    discard <| fits kz 5 "width of n0"; discard <| fits (max kb (max kn kq)) 4 "width"
    let hd := 1 ||| kb <<< 2 ||| kn <<< 6 ||| kq <<< 10 ||| kz <<< 14 ||| km <<< 19 ||| Z.size <<< 25 ||| X.size <<< 32
    let mut D := hd; let mut o := 39
    for (x, l) in #[(pack 15 w', 15 * N), (zb, kb * E), (pack kn n, kn * E), (zq, kq * E), (pack (km + 3) (m'.mapIdx fun i x => x + t[i]! <<< km), (km + 3) * H),
        (pack (8 + kz) (Z.map fun e => e + (if 0 ≤ z0 e then 128 else 0) + 256 * (z0 e).natAbs), (8 + kz) * Z.size), (pack 7 X.reverse, 7 * X.size)] do
      D := D ||| x <<< o; o := o + l
    return (D, o)
  let mut out := #[]
  for i in [0:S] do
    unless g (ls + 6 * i) == 1 do throwError "a chain of certificates: this tree needs the old form"
    out := out.push (← row i)
  return out

/-- a tree in the order "node, first branch, second branch": its number with the length, the boxes at which it ends, the depth, the rest of the text and of the certificates -/
partial def number (l : List String) (R : List (Nat × Nat)) : CommandElabM (Nat × Nat × Array Nat × Nat × List String × List (Nat × Nat)) := do
  match l with
  | [] => throwError "the tree ends too early"
  | "*" :: l => match R with
    | (D, k) :: R => return (D, k, #[], 1, l, R)
    | [] => throwError "not enough certificates"
  | x :: l =>
    if x.startsWith "#" then return (2, 2, #[(x.drop 1).toString.toNat!], 1, l, R)
    let s ← readSp (x.splitOn "."); let (x, lx, hx, dx, l, R) ← number l R; let (y, ly, hy, dy, l, R) ← number l R
    let h := (if s.s < 2 then 0 else 3) ||| s.u <<< 2 ||| s.v <<< 7 ||| (s.s % 2) <<< 12 ||| s.cut <<< 13
    return (h ||| x <<< 25 ||| y <<< (25 + lx), 25 + lx + ly, hx ++ hy, max dx dy + 1, l, R)

def nm (ns : Name) (s : String) (i : Nat) : Name := ns ++ .mkSimple s!"{s}{i}"
/-- the name space of the triangulation: below the present one or a full name -/
def mapName (M : Name) : CommandElabM Name := do let n := (← getCurrNamespace) ++ M; return if (← getEnv).contains (n ++ `F) then n else M

elab "pack_boxes " N:num M:ident t:str : command => do
  let ns ← getCurrNamespace; let N := N.getNat; let n := 2 * N - 4; let M ← mapName M.getId
  let F ← Tammes.CertText.numeral (M ++ `F); let e ← places (M ++ `EL); let As ← perms (M ++ `Aut)
  let mut path : Array Nat := #[]  -- the boxes after the steps
  let mut i := 0
  for l in t.getString.splitOn "\n" do
    if l.isEmpty then continue
    let [k, p] := l.splitOn ":" | throwError "{l}"
    path := path.extract 0 k.toNat!
    for x in p.splitOn " " do
      if x.isEmpty then continue
      let y := x.splitOn "."; let s ← readSp (y.take 4)
      let q := two n F As s (if path.isEmpty then full N else path.back!)
      path := path.push (if y[4]!.toNat! == 0 then q.1 else q.2)
    let X := if path.isEmpty then full N else path.back!
    liftCoreM <| addDecl <| .defnDecl { name := nm ns "b" i, levelParams := [], type := mkConst ``Nat, value := nat (dense e X), hints := .abbrev, safety := .safe }
    i := i + 1

elab "pack_parts " M:ident t:str r:str : command => do
  let ns ← getCurrNamespace; let M ← mapName M.getId
  let mut R := (← rows (Tammes.CertK.Blk.Text.raw r.getString)).toList
  let rf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true); let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat); let cons := mkApp (mkConst ``List.cons [0]) (mkConst ``Nat)
  for l in t.getString.splitOn "\n" do
    if l.isEmpty then continue
    let [i, l] := l.splitOn "|" | throwError "{l}"
    let i := i.toNat!
    let (D, _, L, d, z, R') ← number ((l.splitOn " ").filter (!·.isEmpty)) R
    unless z.isEmpty do throwError "too long: {l}"
    R := R'
    let L := L.foldr (fun j s => mkApp2 cons (mkConst (nm ns "b" j)) s) nil; let k := nat (d + 1); let y := mkConst (nm ns "b" i)
    liftCoreM <| addDecl <| .thmDecl { name := nm ns "h" i, levelParams := [], type := mkApp3 (mkConst (M ++ `Pt)) k y L, value := mkApp5 (mkConst (M ++ `mk)) k y L (nat D) rf }
  unless R.isEmpty do throwError "{R.length} certificates are left over"

elab "pack_join " s:str n:num : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let In := mkConst (ns ++ `In); let pt := mkConst (ns ++ `pt); let no := mkApp (mkConst `Tammes.CertK.Pack.alln) In; let al := mkApp (mkConst `Tammes.CertK.Pack.allc) In
  -- the boxes at which a part ends have smaller numbers
  let mut P : Array Expr := #[]
  for i in [0:n.getNat] do
    if env.contains (nm ns "x" i) then P := P.push (mkConst (nm ns "x" i)); continue
    let some z := env.find? (nm ns "h" i) | throwError "part {i} is missing"
    let a := z.type.getAppArgs
    let mut l := a[2]!; let mut L : Array (Expr × Expr) := #[]
    while l.isAppOf ``List.cons do L := L.push (l.getAppArgs[1]!, l.appArg!); l := l.appArg!
    let mut p := no
    for (y, l') in L.reverse do
      let .const (.str _ y') _ := y | throwError "part {i}"
      let some q := P[(y'.drop 1).toString.toNat!]? | throwError "part {i} ends at {y'}"
      p := mkApp4 al y l' q p
    P := P.push (mkApp5 pt a[0]! a[1]! a[2]! (mkConst (nm ns "h" i)) p)
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ s.getString.toName, levelParams := [], type := .app In (mkConst (nm ns "b" (n.getNat - 1))), value := P.back! }

elab "pack_comps " In:ident pt:ident t:str : command => do
  let ns ← getCurrNamespace; let env ← getEnv
  let In := mkConst (← liftCoreM <| realizeGlobalConstNoOverload In); let pt := mkConst (← liftCoreM <| realizeGlobalConstNoOverload pt)
  let no := mkApp (mkConst `Tammes.CertK.Pack.alln) In; let al := mkApp (mkConst `Tammes.CertK.Pack.allc) In
  for l in t.getString.splitOn "\n" do
    if l.isEmpty then continue
    let [rt, st, ex] := l.splitOn "|" | throwError "{l}"
    let ex := (((ex.splitOn " ").filter (!·.isEmpty)).map String.toNat!).toArray; let st := st.toNat!; let rt := rt.toNat!
    let mut P : Array Expr := #[]
    for i in [st:rt + 1] do
      if let some k := ex.findIdx? (· == i) then P := P.push (mkBVar (ex.size - 1 - k)); continue
      let some z := env.find? (nm ns "h" i) | throwError "part {i} is missing"
      let a := z.type.getAppArgs
      let mut l := a[2]!; let mut L : Array (Expr × Expr) := #[]
      while l.isAppOf ``List.cons do L := L.push (l.getAppArgs[1]!, l.appArg!); l := l.appArg!
      let mut p := no
      for (y, l') in L.reverse do
        let .const (.str _ y') _ := y | throwError "part {i}"
        let j := (y'.drop 1).toString.toNat!
        if j < st || i ≤ j then throwError "part {i} ends at {y'}"
        p := mkApp4 al y l' P[j - st]! p
      P := P.push (mkApp5 pt a[0]! a[1]! a[2]! (mkConst (nm ns "h" i)) p)
    let box (i : Nat) : Expr := .app In (mkConst (nm ns "b" i))
    let ty := ex.foldr (fun e s => .forallE `h (box e) s .default) (box rt)
    let v := ex.foldr (fun e s => .lam `h (box e) s .default) P.back!
    liftCoreM <| addDecl <| .thmDecl { name := nm ns "c" rt, levelParams := [], type := ty, value := v }
end Tammes.CertK.Pack.Text
