module

public meta import Tammes.CertRowText
public meta import Tammes.CertText
public import Tammes.CertRowText
public import Tammes.RowFlatK

/-! # `row_base`, `row_parts`, `row_parts_into` (worker F)

A tree of boxes is cut into parts with a few certificates each; every part is one theorem about one number (`Tammes/RowFlatK.lean`).

`row_base` stands in the name space `M` of a triangulation, after `F` and `P`; it declares `B0`, the box that is open at all pairs that are not edges and 0 at the edges.

`row_parts 31 M Ts 4 "…" "…"` declares the theorems `h4_0, h4_1, …`, one for each line of the first text. A line is `k:path|tree`. The first `k` steps of the path are those of the line before; a step `u.v.s.cut.b` goes
to the branch `b` (0 or 1) of a division at the edge `u v`. The tree is written in the order "node, first branch, second branch": `u.v.s.cut` for a division (`s` is 0 or 1, and 2 or 3 if the images of the edge under the
symmetries are divided as well), `*` for the next certificate of the second text, `#` for a box that another part follows. The second text has the form of `row_steps` (`Tammes/CertRowText.lean`).
The theorem says `Flat.part T P N n E F A k D X L = true`; `X` and the boxes `L` are written as `Flat.bx B0 P.PZ E y`. The bounds of the faces are rounded up as far as the sum of the certificate allows.

`row_parts_into 31 M 57 "name" Xs` puts the theorems of the modules 0 to 56 together: `name : Into c0 (triples N M.F) X Xs` for the box `X` without bounds. Before it `M.pt : ∀ k D X L, Flat.part … k D X L = true → Into c0 t X L`
has to stand; boxes that no part follows need a theorem `x<i>` (`Dead c0 t (Flat.bx …)`, i = 0, 1, …).

This program only writes numerals and terms. It is not trusted: the kernel checks every theorem. -/

public meta section
open Lean Elab Command

namespace Tammes.CertK.Flat.Text
open Tammes.Text (num inflate declare listE)
open Tammes.CertK.Blk.Text (nat unzig fits)

/-! ## Boxes -/
def ix (u v : Nat) : Nat := if u < v then v * (v - 1) / 2 + u else u * (u - 1) / 2 + v
def fld (X j : Nat) : Nat := (X >>> (24 * j)) % 16777216
def put (X j v : Nat) : Nat := X % 2 ^ (24 * j) + 2 ^ (24 * j) * (v + 16777216 * (X >>> (24 * (j + 1))))
def pm (p u : Nat) : Nat := (p >>> (5 * u)) % 32
def tri (F f : Nat) : Nat × Nat × Nat := let x := F >>> (15 * f); (x % 32, (x >>> 5) % 32, (x >>> 10) % 32)
def stab (X p n F : Nat) : Bool := (List.range n).all fun f => let (x, y, z) := tri F f; [(x, y), (y, z), (z, x)].all fun (a, b) => fld X (ix (pm p a) (pm p b)) == fld X (ix a b)
def putO (X n F u v r : Nat) (A : List Nat) : Nat := A.foldr (fun p Y => if stab X p n F then put Y (ix (pm p u) (pm p v)) r else Y) (put X (ix u v) r)

/-! ## Certificates -/
/-- the sum of a certificate, as `Row.tot` -/
def tot (n s a b : Nat) : Bool :=
  if a ≤ b then s * 10000000000 + 4117748322926592 * (b - a) < n * 171798691840000000000 else s * 10000000000 < n * 171798691840000000000 + 4117748322795520 * (a - b)
def width (a : Array Nat) : Nat := a.foldl (fun m x => max m (if x == 0 then 0 else x.log2 + 1)) 0
def pack (w : Nat) (a : Array Nat) : Nat := a.foldr (fun x s => s <<< w ||| x) 0
/-- numbers with a sign: the highest bit is 1 for `≥ 0` -/
def sig (a : Array Int) : Nat × Nat := let k := width (a.map Int.natAbs) + 1; (k, pack k (a.map fun x => x.natAbs + if 0 ≤ x then 2 ^ (k - 1) else 0))
/-- the certificates of a text of `row_steps`, in their order, as numbers with their lengths; the first bit is 1 -/
def rows (B : ByteArray) : CommandElabM (Std.HashMap Nat (Nat × Nat)) := do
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
    let W := (List.range E).toArray.map fun e => w[ed[e]!.1]! + w[ed[e]!.2]! + n0[e]!
    let q := ((List.range E).map fun e => unzig (col pq E 2 r e)).toArray
    let b := ((List.range E).map fun e => unzig (col pb E 2 r e)).toArray
    let n := ((List.range E).map fun e => col pn E 2 r e).toArray
    let X := (List.range E).toArray.filter fun e => n0[e]! < 0 || q[e]! < 0
    let m ← ((List.range H).map fun f => col pm H 5 r f).toArray.mapM (fits · 35 "m")
    let t ← ((List.range H).map fun f => g (pk + f * R + r)).toArray.mapM (fits · 3 "grid")
    let sw := w'.foldl (· + ·) 0
    -- the bounds of the faces are rounded up to `km` bits
    let mut km := 14; let mut m' := m
    for k in [14:36] do
      km := k; m' := m.map fun x => (x + 2 ^ (35 - k) - 1) >>> (35 - k)
      if m'.all (· < 2 ^ k) && tot H (m'.foldl (· + ·) 0 <<< (35 - k)) sw (N * 16384) then break
    let (kW, zW) := sig W; let (kb, zb) := sig b; let (kq, zq) := sig q; let kn := width n
    discard <| fits kW 5 "width of W"; discard <| fits (max kb (max kn kq)) 4 "width"; discard <| fits X.size 6 "number of edges"
    let hd := pack 1 #[1, 0] ||| kW <<< 2 ||| kb <<< 7 ||| kn <<< 11 ||| kq <<< 15 ||| km <<< 19 ||| X.size <<< 25
    let mut D := hd; let mut o := 31
    for (x, l) in #[(pack 15 w', 15 * N), (zW, kW * E), (zb, kb * E), (pack kn n, kn * E), (zq, kq * E), (pack (km + 3) (m'.mapIdx fun i x => x + t[i]! <<< km), (km + 3) * H), (pack 7 X.reverse, 7 * X.size)] do
      D := D ||| x <<< o; o := o + l
    return (D, o)
  let mut r := 0; let mut out : Std.HashMap Nat (Nat × Nat) := {}
  for i in [0:S] do
    let o := ls + 6 * i
    unless g o == 1 do throwError "a chain of certificates: this tree needs the old form"
    out := out.insert r (← row r); r := r + 1
  return out

/-- one step of a tree -/
structure Sp where
  (u v s cut : Nat)
instance : Inhabited Sp := ⟨⟨0, 0, 0, 0⟩⟩
/-- a tree -/
inductive Tr where
  | leaf | open | node (s : Sp) (a b : Tr)
instance : Inhabited Tr := ⟨.leaf⟩

def readSp (l : List String) : CommandElabM Sp := do
  let [u, v, s, c] := l.map String.toNat! | throwError "four numbers expected: {l}"
  return ⟨u, v, s, c⟩
partial def readTr (l : List String) : CommandElabM (Tr × List String) := do
  match l with
  | [] => throwError "the tree ends too early"
  | "*" :: l => return (.leaf, l)
  | "#" :: l => return (.open, l)
  | x :: l => let s ← readSp (x.splitOn "."); let (a, l) ← readTr l; let (b, l) ← readTr l; return (.node s a b, l)

/-- the two boxes after a division -/
def two (n F : Nat) (A : List Nat) (s : Sp) (X : Nat) : Nat × Nat :=
  let f := fld X (ix s.u s.v); let lo := f % 4096 + 4096 * s.cut; let hi := s.cut + 4096 * (f / 4096)
  let (r, e) := if s.s % 2 == 1 then (lo, hi) else (hi, lo)
  (if s.s < 2 then put X (ix s.u s.v) r else putO X n F s.u s.v r A, put X (ix s.u s.v) e)

/-- the number of a tree with its length, the open boxes, the depth, the certificates that are left -/
partial def number (n F : Nat) (A : List Nat) (X : Nat) (t : Tr) (R : List (Nat × Nat)) : CommandElabM (Nat × Nat × Array Nat × Nat × List (Nat × Nat)) := do
  match t with
  | .leaf => match R with
    | (D, l) :: R => return (D, l, #[], 1, R)
    | [] => throwError "not enough certificates"
  | .open => return (2, 2, #[X], 1, R)
  | .node s a b =>
    let (Xa, Xb) := two n F A s X
    let (x, lx, hx, dx, R) ← number n F A Xa a R; let (y, ly, hy, dy, R) ← number n F A Xb b R
    let h := (if s.s < 2 then 0 else 3) ||| s.u <<< 2 ||| s.v <<< 7 ||| (s.s % 2) <<< 12 ||| s.cut <<< 13
    return (h ||| x <<< 25 ||| y <<< (25 + lx), 25 + lx + ly, hx ++ hy, max dx dy + 1, R)

/-- the numbers of a constant list of permutations `(p, q, s)` -/
def perms (n : Name) : CommandElabM (List Nat) := do
  let some z := (← getEnv).find? n | throwError "{n} is missing"
  let some (_, l) := z.value!.listLit? | throwError "{n} is not a list"
  l.mapM fun x => match x.getAppArgs[2]!.nat? <|> x.getAppArgs[2]!.rawNatLit? with | some k => pure k | none => throwError "{n}"
/-- places of the edges -/
def places (n : Name) : CommandElabM (Array Nat) := do
  let some z := (← getEnv).find? n | throwError "{n} is missing"
  let some (_, l) := z.value!.listLit? | throwError "{n} is not a list"
  l.toArray.mapM fun x => match x.getAppArgs[2]!.rawNatLit?, x.getAppArgs[3]!.rawNatLit? with | some u, some v => pure (ix u v) | _, _ => throwError "{n}"
/-- the box without bounds -/
def full (N : Nat) : Nat := (List.range (N * (N - 1) / 2)).foldl (fun s _ => s <<< 24 ||| 12582912) 0
def dense (e : Array Nat) (X : Nat) : Nat := e.foldr (fun j s => s <<< 24 ||| fld X j) 0
def box (M : Name) (E y : Nat) : Expr := mkAppN (mkConst ``Tammes.CertK.Flat.bx) #[mkConst (M ++ `B0), mkApp (mkConst ``Tammes.CertK.Row.Mr.PZ) (mkConst (M ++ `P)), nat E, nat y]

elab "row_base " N:num : command => do
  let ns ← getCurrNamespace; let e ← places (ns ++ `EL); let N := N.getNat
  declare (mkConst ``Nat) "B0" (nat (e.foldl (fun X j => put X j 0) (full N)))

elab "row_parts " N:num M:ident T:term:max m:num t:str r:str : command => do
  let ns ← getCurrNamespace; let N := N.getNat; let n := 2 * N - 4; let M := ns ++ M.getId
  let c (s : String) : Expr := mkConst (M ++ .mkSimple s)
  let T ← liftTermElabM do Term.elabTermEnsuringType T (mkConst ``Tammes.CertK.Row.T8) >>= instantiateMVars
  let F ← Tammes.CertText.numeral (M ++ `F); let e ← places (M ++ `EL); let E := e.size; let As ← perms (M ++ `Aut)
  let R ← rows (Tammes.CertK.Blk.Text.raw r.getString)
  let mut R := (List.range R.size).map fun i => R[i]!
  let P2 := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
  let A := mkApp4 (mkConst ``List.map [0, 0]) (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) P2) (mkConst ``Nat) (mkApp2 (mkConst ``Prod.fst [0, 0]) (mkConst ``Nat) P2) (c "Aut")
  let f := mkAppN (mkConst ``Tammes.CertK.Flat.part) #[T, c "P", nat N, nat n, nat E, c "F", A]
  let tr := mkConst ``Bool.true; let bo := mkConst ``Bool; let eq := mkApp (mkConst ``Eq [1]) bo; let rf := mkApp2 (mkConst ``Eq.refl [1]) bo tr
  let mut path : Array (Sp × Nat × Nat) := #[]  -- steps, branch, box after the step
  let mut i := 0
  for l in t.getString.splitOn "\n" do
    if l.isEmpty then continue
    let [p, t] := l.splitOn "|" | throwError "{l}"
    let [k, p] := p.splitOn ":" | throwError "{l}"
    path := path.extract 0 k.toNat!
    for x in p.splitOn " " do
      if x.isEmpty then continue
      let y := x.splitOn "."; let s ← readSp (y.take 4); let b := y[4]!.toNat!
      let q := two n F As s (if path.isEmpty then full N else path.back!.2.2)
      path := path.push (s, b, if b == 0 then q.1 else q.2)
    let X := if path.isEmpty then full N else path.back!.2.2
    let (t, z) ← readTr ((t.splitOn " ").filter (!·.isEmpty))
    unless z.isEmpty do throwError "too long: {l}"
    let (D, _, L, d, R') ← number n F As X t R
    R := R'
    let ty := mkApp2 eq (mkApp4 f (nat (d + 1)) (nat D) (box M E (dense e X)) (listE (mkConst ``Nat) (L.map fun x => box M E (dense e x)))) tr
    liftCoreM <| addDecl <| .thmDecl { name := ns ++ .mkSimple s!"h{m.getNat}_{i}", levelParams := [], type := ty, value := rf }
    i := i + 1
  unless R.isEmpty do throwError "{R.length} certificates are left over"

elab "row_parts_into " N:num M:ident k:num nm:str Xs:term:max : command => do
  let ns ← getCurrNamespace; let env ← getEnv; let M := ns ++ M.getId; let N := N.getNat
  let e ← places (M ++ `EL); let E := e.size
  let pt := mkConst (M ++ `pt)
  let some z0 := env.find? (M ++ `pt) | throwError "pt is missing"
  let Xs ← liftTermElabM do Term.elabTermEnsuringType Xs (mkApp (mkConst ``List [0]) (mkConst ``Nat)) >>= instantiateMVars
  let mut body := z0.type
  while body.isForall do body := body.bindingBody!
  let a := body.getAppArgs  -- Into (N) c0 t X L
  let c := a.extract 0 3
  -- the parts by their first box
  let mut H : Std.HashMap Nat (Name × Array Expr) := {}
  for m in [0:k.getNat] do
    let mut i := 0
    while true do
      let nm := ns ++ .mkSimple s!"h{m}_{i}"
      let some z := env.find? nm | break
      let b := z.type.getAppArgs[1]!.getAppArgs
      let some y := b[9]!.getAppArgs[3]!.rawNatLit? | throwError "{nm}"
      H := H.insert y (nm, b); i := i + 1
    if i == 0 then throwError "module {m} has no parts"
  let mut D : Std.HashMap Nat Expr := {}
  let mut i := 0
  while true do
    let nm := ns ++ .mkSimple s!"x{i}"
    let some z := env.find? nm | break
    let X := z.type.getAppArgs.back!
    let some y := X.getAppArgs[3]!.rawNatLit? | throwError "{nm}"
    D := D.insert y (mkAppN (mkConst `Tammes.CertK.Flat.into_dead) (c ++ #[X, Xs, mkConst nm])); i := i + 1
  let natE := mkConst ``Nat; let nil := mkApp (mkConst ``List.nil [0]) natE
  let rec go (fuel y : Nat) : CommandElabM Expr := do
    match fuel with
    | 0 => throwError "the tree is too deep"
    | fuel + 1 =>
      if let some d := D[y]? then return d
      let some (h, b) := H[y]? | throwError "no part begins with the box {y}"
      let some (_, L) := b[10]!.listLit? | throwError "{h}"
      let mut p := mkAppN (mkConst `Tammes.CertK.Flat.all_nil) (c ++ #[Xs]); let mut l := nil
      for x in L.reverse do
        let some y := x.getAppArgs[3]!.rawNatLit? | throwError "{h}"
        p := mkAppN (mkConst `Tammes.CertK.Flat.all_cons) (c ++ #[x, l, Xs, ← go fuel y, p]); l := mkApp3 (mkConst ``List.cons [0]) natE x l
      return mkAppN (mkConst `Tammes.CertK.Flat.into_all) (c ++ #[b[9]!, l, Xs, mkAppN pt #[b[7]!, b[8]!, b[9]!, l, mkConst h], p])
  let y := dense e (full N)
  let p ← go 100000 y
  liftCoreM <| addDecl <| .thmDecl { name := ns ++ nm.getString.toName, levelParams := [], type := mkAppN (mkConst `Tammes.CertK.Into) (c ++ #[box M E y, Xs]), value := p }
end Tammes.CertK.Flat.Text
