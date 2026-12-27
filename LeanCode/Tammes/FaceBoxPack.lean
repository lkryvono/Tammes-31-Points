import Lean
import Tammes.FaceBoxK

/-! # Tables and box trees for the bounds of the stars, computed at compile time (worker B)

`box_table n s rows drows` (`n = m + 1` nodes per row, blocks of `s` levels, `drows` the rows with the extreme values of the neighbours) declares `L : List BoxK.Bb` and its numerals.
`box_tree t "..."` declares a tree from text: `S n`, `P n k` or `R d w1 .. wd`, then the tree in prefix order, `0 p c` a node with the edge `p` and the threshold `c`, `1` a leaf with the
numbers in the order of the fields. Nothing here is trusted: the kernel checks tables and trees. The code follows `Tammes/StarPack.lean` (worker E). -/

namespace Tammes.BoxK
open StarK (Sb Bk)
open Lean Meta Elab Command

private partial def natVal (e : Expr) : MetaM Nat := do
  match (← whnf e) with
  | .lit (.natVal n) => return n
  | e => match (← Meta.evalNat e) with
    | some n => return n
    | none => throwError "not a numeral {e}"
private partial def readL (e : Expr) (a : Array Nat) : MetaM (Array Nat) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.cons, #[_, x, l]) => readL l (a.push (← natVal x))
  | _ => return a
private def decl (nm : Name) (t v : Expr) : CommandElabM Unit := do
  let nm := (← getCurrNamespace) ++ nm
  liftCoreM <| addDecl (.defnDecl { name := nm, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe })
  modifyEnv fun env => addNoncomputable env nm
private partial def join (a : Array Nat) (i j : Nat) : Nat :=
  if j ≤ i then 0 else if j = i + 1 then a[i]! else let k := (i + j) / 2; join a i k + (join a k j) <<< (42 * (k - i))
private def ent (n r : Nat) : Array Int := ((List.range (1 + 21 * n)).map fun j => (((r >>> (40 * j)) % 1099511627776 : Nat) : Int) - 274877906944).toArray

elab "box_table " n:num s:num rows:term:max drows:term : command => do
  let n := n.getNat; let s := s.getNat
  let nat := mkConst ``Nat
  let R ← liftTermElabM do readL (← Term.elabTerm rows (some (mkApp (mkConst ``List [.zero]) nat))) #[]
  let D ← liftTermElabM do readL (← Term.elabTerm drows (some (mkApp (mkConst ``List [.zero]) nat))) #[]
  let ns ← getCurrNamespace
  let off : Int := 262144
  let R := R.map (ent n); let D := D.map (ent n)
  let U (d : Array Int) (i : Nat) : Int := min 4095 (max 0 (d[1 + 21 * i + 7]! / 64))
  let Lo (d : Array Int) (i : Nat) : Int := min 3072 (max 0 (-((-d[1 + 21 * i + 8]!) / 64)))
  -- the functions of (level, place): A X Y N Q and the interval test
  let f (c k i : Nat) : Nat := (match c with
    | 0 => off - R[k]![1 + 21 * i + 6]! | 1 => off + R[k]![1 + 21 * i + 7]! | 2 => off - R[k]![1 + 21 * i + 8]!
    | 3 => off + R[k]![1 + 21 * i + 9]! | 4 => off + R[k]![1 + 21 * i + 11]! | _ => U D[k]! i + 262144 * (4095 - Lo D[k]! i)).toNat
  let F : Array (Array (Array Nat)) := ((List.range 6).map fun c => ((List.range R.size).map fun k => ((List.range n).map fun i => f c k i).toArray).toArray).toArray
  let mut cs : Array Name := #[]
  let mut tot := 0
  for k0 in [0:(R.size + s - 1) / s] do
    let mut node : Array (Nat × Nat × Nat) := #[]
    for k in [s * k0:min R.size (s * k0 + s)] do
      for i in [0:n] do
        for j in [0:n - i] do node := node.push (k, i, j)
    let id := cs.size
    let num (c v : Nat) : Nat := join (node.map fun (k, i, j) => F[c]![k]![if v = 0 then i else if v = 1 then j else n - 1 - i - j]!) 0 node.size
    let mut sd : Array Expr := #[]
    let mut rs : Array Expr := #[]
    for v in [0, 1, 2] do
      let mut es : Array Expr := #[]
      for c in [0:5] do
        let nm := .mkSimple s!"t{id}_{v}_{c}"
        decl nm nat (mkRawNatLit (num c v)); es := es.push (mkConst (ns ++ nm))
      let nm := .mkSimple s!"s{id}_{v}"; decl nm (mkConst ``Sb) (mkAppN (mkConst ``Sb.mk) es); sd := sd.push (mkConst (ns ++ nm))
      let nm := .mkSimple s!"r{id}_{v}"; decl nm nat (mkRawNatLit (num 5 v)); rs := rs.push (mkConst (ns ++ nm))
    let o := join (node.map fun _ => 1) 0 node.size
    for (a, v) in [("o", 1), ("h", 2199023255552), ("g", 34359738368), ("f", 34359869440)] do decl (.mkSimple s!"{a}{id}") nat (mkRawNatLit (v * o))
    let c (a : String) : Expr := mkConst (ns ++ .mkSimple s!"{a}{id}")
    decl (.mkSimple s!"k{id}") (mkConst ``Bk) (mkAppN (mkConst ``Bk.mk) (sd ++ #[c "o", c "h"]))
    decl (.mkSimple s!"b{id}") (mkConst ``Bb) (mkAppN (mkConst ``Bb.mk) (#[c "k"] ++ rs ++ #[c "g", c "f"]))
    cs := cs.push (ns ++ .mkSimple s!"b{id}"); tot := tot + node.size
  let ty := mkConst ``Bb
  decl `L (mkApp (mkConst ``List [.zero]) ty) (cs.toList.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) ty (mkConst a) l) (mkApp (mkConst ``List.nil [.zero]) ty))
  logInfo m!"{cs.size} blocks, {tot} lanes"

private def lst (t : Expr) (l : List Expr) : Expr := l.foldr (fun a l => mkApp3 (mkConst ``List.cons [.zero]) t a l) (mkApp (mkConst ``List.nil [.zero]) t)
/-- a reader of numbers -/
private structure Rd where
  (a : Array Nat) (i : Nat)
private abbrev RM := StateM Rd
private def nx : RM Nat := modifyGet fun s => (s.a[s.i]!, { s with i := s.i + 1 })
private def nxs (n : Nat) : RM (List Nat) := (List.range n).mapM fun _ => nx
private def nat := mkConst ``Nat
private def one : RM Expr := return mkRawNatLit (← nx)
private def many (n : Nat) : RM Expr := return lst nat ((← nxs n).map mkRawNatLit)
private def lsR (d : Nat) : RM Expr := do return mkAppN (mkConst ``Ls.mk) #[← one, ← many d, ← many d]
private def lpR (n k : Nat) : RM Expr := do
  return mkAppN (mkConst ``Lp.mk) #[← one, ← one, ← one, ← many (n + 3), ← many (k + 3), ← one, ← one, ← many (n + 2), ← many (k + 2)]
private def lrR (d : Nat) (w : List Nat) : RM Expr := do
  let ls := mkApp (mkConst ``List [.zero]) nat
  let m0 ← one; let m ← many d; let W ← many d; let Z ← many d
  let U ← w.mapM fun n => many (n + 1)
  let MC ← many d; let MO ← many d
  let MF ← w.mapM many
  return mkAppN (mkConst ``Lr.mk) #[m0, m, W, Z, lst ls U, MC, MO, lst ls MF]
private partial def treeR (ty : Expr) (lf : RM Expr) : RM Expr := do
  if (← nx) = 1 then return mkApp2 (mkConst ``Tr.lf) ty (← lf)
  let p ← one; let c ← one; let a ← treeR ty lf; let b ← treeR ty lf
  return mkApp5 (mkConst ``Tr.nd) ty p c a b

elab "box_tree " nm:ident s:str : command => do
  let t := (s.getString.splitOn " ").filter (· ≠ "")
  let a := (t.drop 1).toArray.map String.toNat!
  let (f, y) : RM Expr × Expr := match t.head! with
    | "S" => (do let n ← nx; treeR (mkConst ``Ls) (lsR (n + 4)), mkConst ``Ls)
    | "P" => (do let n ← nx; let k ← nx; treeR (mkConst ``Lp) (lpR n k), mkConst ``Lp)
    | _ => (do let d ← nx; let w ← nxs d; treeR (mkConst ``Lr) (lrR d w), mkConst ``Lr)
  let (e, s) := f.run ⟨a, 0⟩
  unless s.i = a.size do throwError "tree {nm.getId}: {s.i} of {a.size} numbers"
  decl nm.getId (mkApp (mkConst ``Tr) y) e

/-! The same trees as packed text. Digits: the characters from `#` to `~` without the backslash, 0 to 90; a number has the digits to the base 45, the first ones plus 45 as long as more follow; signed numbers
`z` as `2 z` or `-2 z - 1`. A multiplier is stored as the difference to `2^20`; the bounds of the faces as an exponent `k` and multiples of `2^k` (rounded up by the generator); an edge as
one digit `n' + 2 q' + 6 p'` (`n' = 0`: `n = 0`; `q' = 0`: 0, `q' = 1`: `Q`, `q' = 2`: any; `p'`: the sign of the transfer) and the numbers that are not known by it. -/
private structure Rp where
  (b : ByteArray) (i Q : Nat)
private abbrev PM := StateM Rp
private def dg : PM Nat := modifyGet fun s => let x := (s.b.get! s.i).toNat; (if x > 92 then x - 36 else x - 35, { s with i := s.i + 1 })
private partial def va : PM Nat := do let x ← dg; if x < 45 then return x else return x - 45 + 45 * (← va)
private def sg : PM Int := do let z ← va; return if z % 2 = 0 then (z / 2 : Nat) else -((z / 2 : Nat) + 1 : Int)
private def lits (n : Nat) (f : PM Nat) : PM Expr := return lst nat ((← (List.range n).mapM fun _ => f).map mkRawNatLit)
private def lit1 (f : PM Nat) : PM Expr := return mkRawNatLit (← f)
private def mu : PM Nat := return (1048576 + (← sg)).toNat
private def eg : PM Nat := do
  let f ← dg
  let n ← if f % 2 = 0 then pure 0 else va
  let q ← match f / 2 % 3 with | 0 => pure 0 | 1 => return (← tr f n (← get).Q) | _ => va
  tr f n q
where tr (f n q : Nat) : PM Nat := do
  match f / 6 with
  | 0 => return n + q * 65536
  | 1 => return n + q * 65536 + (← va) * 4294967296
  | _ => return n + q * 65536 + (← va) * 281474976710656
private def bd (k : Nat) : PM Nat := return (1099511627776 + (← sg) * (2 ^ k : Nat)).toNat
private def lsP (d : Nat) : PM Expr := do
  let m ← lit1 mu; let W ← lits d eg; let k ← dg; return mkAppN (mkConst ``Ls.mk) #[m, W, ← lits d (bd k)]
private def lpP (n k : Nat) : PM Expr := do
  let m0 ← lit1 mu; let m1 ← lit1 mu; let E ← lit1 eg; let V ← lits (n + 3) eg; let U ← lits (k + 3) eg; let e ← dg
  return mkAppN (mkConst ``Lp.mk) #[m0, m1, E, V, U, ← lit1 (bd e), ← lit1 (bd e), ← lits (n + 2) (bd e), ← lits (k + 2) (bd e)]
private def lrP (d : Nat) (w : List Nat) : PM Expr := do
  let ls := mkApp (mkConst ``List [.zero]) nat
  let m0 ← lit1 mu; let m ← lits d mu; let W ← lits d eg; let Z ← lits d eg
  let U ← w.mapM fun n => lits (n + 1) eg
  let e ← dg
  let MC ← lits d (bd e); let MO ← lits d (bd e)
  let MF ← w.mapM fun n => lits n (bd e)
  return mkAppN (mkConst ``Lr.mk) #[m0, m, W, Z, lst ls U, MC, MO, lst ls MF]
private partial def treeP (ty : Expr) (lf : PM Expr) : PM Expr := do
  if (← dg) = 1 then return mkApp2 (mkConst ``Tr.lf) ty (← lf)
  let p ← lit1 va; let c ← lit1 va; let a ← treeP ty lf; let b ← treeP ty lf
  return mkApp5 (mkConst ``Tr.nd) ty p c a b
/-- `box_pack t Q "..."`: a tree from packed text: the kind (0 star, 1 pair, 2 star with second ring), the numbers of the degrees, the tree in prefix order (0 a node, 1 a leaf) -/
elab "box_pack " nm:ident q:num s:str : command => do
  let b := s.getString.toUTF8
  let g : PM (Expr × Expr) := do
    match (← dg) with
    | 0 => let n ← va; return (← treeP (mkConst ``Ls) (lsP (n + 4)), mkConst ``Ls)
    | 1 => let n ← va; let k ← va; return (← treeP (mkConst ``Lp) (lpP n k), mkConst ``Lp)
    | _ => let d ← va; let w ← (List.range d).mapM fun _ => va; return (← treeP (mkConst ``Lr) (lrP d w), mkConst ``Lr)
  let ((e, y), s) := g.run ⟨b, 0, q.getNat⟩
  unless s.i = b.size do throwError "tree {nm.getId}: {s.i} of {b.size} characters"
  decl nm.getId (mkApp (mkConst ``Tr) y) e
end Tammes.BoxK
