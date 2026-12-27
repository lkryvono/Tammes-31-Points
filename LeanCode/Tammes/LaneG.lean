import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Meta.WHNF
import Lean.Meta.Reduce
import Lean.Compiler.NoncomputableAttr
import Tammes.ColBulkText

/-! # Compact data of the side-by-side search

`lane_block R "…"` reads one block of paths (deflate, letters as in Tammes/GenText.lean) and defines `ds`, `E0`, `B`, `fs`, `ls` in the current namespace; `R` is the namespace with the data of the root.
`lane_dict C "…"` defines the list of pairs `dd` and its length `nd1` from the class `C`: the string holds the numbers of the stars, the prices are read from the tables of the class.
The text holds the paths in the order of a tree walk; the heads of the levels, the letters of the stars, the permutation and the places in the list of pairs are computed here.
A finished map with colours gets the form `[C, F]` of Tammes/ColBulkText.lean.
Not trusted: every theorem about the numbers is checked by the kernel. Written by work/C/rep/lanes/exp5.inc. -/

set_option maxRecDepth 100000
set_option linter.all false
open Lean Elab Command Meta
namespace Tammes.LaneG
open Tammes.Text Tammes.BigText

@[inline] def bit (x : UInt32) : UInt32 := (1 : UInt32) <<< x
def pop (x : UInt32) : UInt32 :=
  let a : UInt32 := 0x55555555
  let b : UInt32 := 0x33333333
  let c : UInt32 := 0x0f0f0f0f
  let d : UInt32 := 0x01010101
  let x := x - ((x >>> 1) &&& a)
  let x := (x &&& b) + ((x >>> 2) &&& b)
  let x := (x + (x >>> 4)) &&& c
  (x * d) >>> 24
partial def low1 (x : UInt32) : Nat := if x &&& 1 == 1 || x == 0 then 0 else low1 (x >>> 1) + 1
def lg2 (n : Nat) : Nat := Id.run do
  let mut m := 0
  while 1 <<< m < n do m := m + 1
  return m

/-- a state: `q x`, `t x` the neighbours of `x` over which the triangle to one side is known, `nx` at `32 v + x` the neighbour of `v` after `x`, `g k` the labels with at least `k` neighbours,
`l d`, `n d` the labels of degree `d` and their number, `u` the labels in use -/
structure P where
  q : Array UInt32
  t : Array UInt32
  nx : ByteArray
  g : Array UInt32
  l : Array UInt32
  n : Array UInt32
  u : UInt32
instance : Inhabited P := ⟨⟨#[], #[], .empty, #[], #[], #[], 0⟩⟩

/-- the case: numbers of the vertices of degree 4 .. 7, degree of the root, state of the root -/
structure Ro where
  nd : Array UInt32
  rh : Nat
  z : P
  dic : Array UInt32

/-- labels with only one possible degree get it -/
def clos (nd : Array UInt32) (z : P) : P := Id.run do
  let U := z.u &&& ~~~(z.l[4]! ||| z.l[5]! ||| z.l[6]! ||| z.l[7]!)
  if U == 0 then return z
  let a := if z.n[4]! < nd[4]! then U &&& ~~~z.g[5]! else 0
  let b := if z.n[5]! < nd[5]! then U &&& ~~~z.g[6]! else 0
  let c := if z.n[6]! < nd[6]! then U &&& ~~~z.g[7]! else 0
  let d := if z.n[7]! < nd[7]! then U &&& ~~~z.g[8]! else 0
  let two := (a &&& b) ||| ((a ||| b) &&& (c ||| d)) ||| (c &&& d)
  if (a ||| b ||| c ||| d) &&& ~~~two == 0 then return z
  let f := fun (l n : Array UInt32) (i : Nat) (x : UInt32) => let y := x &&& ~~~two; if y == 0 then (l, n) else let w := l[i]! ||| y; (l.set! i w, n.set! i (pop w))
  let (l, n) := f z.l z.n 4 a
  let (l, n) := f l n 5 b
  let (l, n) := f l n 6 c
  let (l, n) := f l n 7 d
  return { z with l := l, n := n }

def tri (z : P) (x y c : Nat) : P := Id.run do
  let X := bit x.toUInt32
  let Y := bit y.toUInt32
  let K := bit c.toUInt32
  let qx := z.q[x]!
  let tx := z.t[x]!
  let qy := z.q[y]!
  let ty := z.t[y]!
  let qc := z.q[c]!
  let tc := z.t[c]!
  let kx := (qx ||| tx) &&& K != 0
  let ky := (qy ||| ty) &&& K != 0
  let e1 := (if kx then 0 else X) ||| (if ky then 0 else Y) ||| (if kx != ky then K else 0)
  let e2 := if kx || ky then 0 else K
  let mut g := z.g
  if e1 ||| e2 != 0 then
    let o := z.g
    g := g.set! 1 (o[1]! ||| e1 ||| e2)
    g := g.set! 2 (o[2]! ||| (e1 &&& o[1]!) ||| e2)
    for k in [3:9] do g := g.set! k (o[k]! ||| (e1 &&& o[k - 1]!) ||| (e2 &&& o[k - 2]!))
  let q := ((z.q.set! x (qx ||| Y)).set! y (qy ||| K)).set! c (qc ||| X)
  let t := ((z.t.set! y (ty ||| X)).set! c (tc ||| Y)).set! x (tx ||| K)
  let nx := ((z.nx.set! (32 * y + x) c.toUInt8).set! (32 * c + y) x.toUInt8).set! (32 * x + c) y.toUInt8
  let n3 := (if qx ||| Y == tx ||| K then X else 0) ||| (if qy ||| K == ty ||| X then Y else 0) ||| (if qc ||| X == tc ||| Y then K else 0)
  let mut l := z.l
  let mut n := z.n
  let new := n3 &&& ~~~(l[4]! ||| l[5]! ||| l[6]! ||| l[7]!)
  if new != 0 then
    for d in [4:8] do
      let a := new &&& g[d]! &&& ~~~g[d + 1]!
      if a != 0 then
        l := l.set! d (l[d]! ||| a)
        n := n.set! d (pop l[d]!)
  return { q := q, t := t, nx := nx, g := g, l := l, n := n, u := z.u ||| K }

/-- one slot: the event `e`, the triangle `x`, `y`, `c` (`c = 0`: none) -/
def step (R : Ro) (z : P) (s : UInt64) : P :=
  let e := (s >>> 32).toUInt32
  let t := s.toUInt32
  let z := clos R.nd z
  let z := if e &&& 1 == 1 then
      let v := (e >>> 1) &&& 31
      let d := ((e >>> 8) &&& 7).toNat
      clos R.nd { z with l := z.l.set! d (z.l[d]! ||| bit v), n := z.n.set! d (z.n[d]! + 1) }
    else clos R.nd z
  let c := (t >>> 10).toNat
  if c == 0 then z else tri z (t &&& 31).toNat ((t >>> 5) &&& 31).toNat c

def deg (z : P) (X : UInt32) : UInt32 := if z.l[5]! &&& X != 0 then 5 else if z.l[6]! &&& X != 0 then 6 else if z.l[4]! &&& X != 0 then 4 else if z.l[7]! &&& X != 0 then 7 else 0

/-- The number of the star of `v` in the state, and its first neighbour. An open star starts at the neighbour without a triangle before it, a closed one at the neighbour with the smallest word
(the first one from the smallest neighbour on). `st`: are vertices of degree 4 and 7 left, `m`: letters that are not used. -/
def star (R : Ro) (z : P) (v : Nat) (st : UInt32) (m : UInt8) : UInt32 × Nat := Id.run do
  let h := (deg z (bit v.toUInt32)).toNat
  let D := z.t[v]! &&& ~~~z.q[v]!
  let mut x := low1 (if D == 0 then z.t[v]! else D)
  let mut u := x
  let mut k : UInt32 := 0
  let H := (3 * h).toUInt32
  for i in [0:h] do
    if (m >>> i.toUInt8) &&& 1 == 0 then k := k ||| deg z (bit x.toUInt32) <<< (3 * i).toUInt32
    x := (z.nx.get! (32 * v + x)).toNat
  if D == 0 then
    let F : UInt32 := 0x1fffff
    let c := fun (k : UInt32) => (k ||| k <<< H) &&& F
    let mut b := c k
    x := u
    for _ in [1:h] do
      x := (z.nx.get! (32 * v + x)).toNat
      k := (k >>> 3) ||| (k &&& 7) <<< (H - 3)
      let e := c k
      if e < b then
        b := e
        u := x
    k := b
  let ty : UInt32 := if v == 1 then 0 else if v ≤ R.rh + 1 then 1 else 2
  return (k ||| (h - 4).toUInt32 <<< 21 ||| ty <<< 23 ||| st <<< 25, u)

/-! ## Streams of bits -/
def push16 (b : ByteArray) (x : UInt32) : ByteArray := (b.push x.toUInt8).push (x >>> 8).toUInt8
def push32 (b : ByteArray) (x : UInt32) : ByteArray := push16 (push16 b x) (x >>> 16)
/-- `w` bits for each number -/
def pack (w : Nat) (a : Array UInt32) : Nat := Id.run do
  let mut b := ByteArray.emptyWithCapacity (a.size * w / 8 + 16)
  let mut A : UInt64 := 0
  let mut n : UInt64 := 0
  let W := w.toUInt64
  for x in a do
    A := A ||| x.toUInt64 <<< n
    n := n + W
    if n ≥ 32 then
      b := push32 b A.toUInt32
      A := A >>> 32
      n := n - 32
  b := push32 b A.toUInt32
  return num b 0 b.size
def nat8 (b : ByteArray) : Nat := num b 0 b.size

/-- the control of a permutation of `2 ^ b` places from the place `o` on: the element `i` goes to `dest i`; the bit `j` of `ctl` belongs to the distance `2 ^ j` -/
partial def benes (dest : Array Nat) (b o : Nat) (ctl : Array UInt32) : Array UInt32 := Id.run do
  let mut ctl := ctl
  if b == 1 then
    if dest[0]! == 1 then ctl := ctl.set! o (ctl[o]! ||| 1)
    return ctl
  let n := 1 <<< b
  let h := n / 2
  let B := (h : Nat).toUInt32
  let mut inv := Array.replicate n 0
  for i in [0:n] do inv := inv.set! dest[i]! i
  let mut sub := ByteArray.mk (Array.replicate n 2)
  for st in [0:n] do
    let mut i := st
    while sub.get! i == 2 do
      sub := sub.set! i 0
      let j := i ^^^ h
      sub := sub.set! j 1
      i := inv[dest[j]! ^^^ h]!
  let mut d0 := Array.emptyWithCapacity h
  let mut d1 := Array.emptyWithCapacity h
  for i in [0:h] do
    if sub.get! i == 1 then
      ctl := ctl.set! (o + i) (ctl[o + i]! ||| B)
      d0 := d0.push (dest[i + h]! % h)
      d1 := d1.push (dest[i]! % h)
    else
      d0 := d0.push (dest[i]! % h)
      d1 := d1.push (dest[i + h]! % h)
  for i in [0:h] do
    if sub.get! inv[i]! == 1 then ctl := ctl.set! (o + i + h) (ctl[o + i + h]! ||| B)
  return benes d1 (b - 1) (o + h) (benes d0 (b - 1) o ctl)

/-! ## Data of the root -/
partial def splitW (v : Nat) (n : Nat) (acc : Array UInt32) : Array UInt32 :=
  if n ≤ 1 then acc.push v.toUInt32 else
    let h := n / 2
    splitW (v >>> (32 * h)) (n - h) (splitW (v % (1 <<< (32 * h))) h acc)
def natK (e : Expr) : CommandElabM Nat := do
  match (← liftCoreM (ofExceptKernelException (Kernel.whnf (← getEnv) {} e))) with
  | .lit (.natVal n) => return n
  | .const ``Nat.zero _ => return 0
  | e => throwError "no number: {e}"
partial def natsK (e : Expr) (a : Array Nat := #[]) : CommandElabM (Array Nat) := do
  let e ← liftCoreM (ofExceptKernelException (Kernel.whnf (← getEnv) {} e))
  if e.isAppOfArity ``List.cons 3 then natsK e.appArg! (a.push (← natK e.appFn!.appArg!)) else return a
def rootOf (ns : Name) : CommandElabM Ro := do
  let g := fun (s : String) => natsK (mkConst (ns ++ Name.mkSimple s))
  let q ← g "q0"
  let t ← g "t0"
  let p ← #["p00", "p01", "p02", "p03", "p04"].mapM g
  let l ← g "l0"
  let n ← g "n0"
  let x ← g "x0"
  let nd ← g "nd0"
  let mut nx := ByteArray.mk (Array.replicate 1024 0)
  for v in [0:32] do
    for x in [0:32] do
      let mut c := 0
      for b in [0:5] do if p[b]![v]!.testBit x then c := c + 2 ^ b
      if v != 0 then nx := nx.set! (32 * v + x) c.toUInt8
  let u (a : Array Nat) := a.map Nat.toUInt32
  let k ← natK (mkConst (ns ++ `nd1))
  let dd ← natK (mkApp2 (mkConst `Tammes.Lane.nth) (mkConst (ns ++ `dd)) (mkRawNatLit 0))
  return ⟨u (#[0, 0, 0, 0] ++ nd), lg2 ((← natK (mkConst (ns ++ `rs0))) + 4) - 2, ⟨u q, u t, nx, u ((← g "g0") ++ #[0]), u (#[0, 0, 0, 0] ++ l), u (#[0, 0, 0, 0] ++ n), (x[0]!).toUInt32⟩, splitW dd k #[]⟩
initialize cache : IO.Ref (Option (Name × Ro)) ← IO.mkRef none
def rootC (ns : Name) : CommandElabM Ro := do
  if let some (n, r) ← cache.get then if n == ns then return r
  let r ← rootOf ns
  cache.set (some (ns, r))
  return r

/-! ## A block -/
def u16 (b : ByteArray) (p : Nat) : Nat := (b.get! p).toNat + 256 * (b.get! (p + 1)).toNat
def u32 (b : ByteArray) (p : Nat) : UInt32 := (b.get! p).toUInt32 ||| (b.get! (p + 1)).toUInt32 <<< 8 ||| (b.get! (p + 2)).toUInt32 <<< 16 ||| (b.get! (p + 3)).toUInt32 <<< 24
def sections (b : ByteArray) : Array ByteArray := Id.run do
  let mut r := #[]
  let mut p := 0
  while p < b.size do
    let k := (u32 b p).toNat
    r := r.push (b.extract (p + 4) (p + 4 + k))
    p := p + 4 + k
  return r

/-- the word of a path, 48 bits a slot -/
def word (sl : Array UInt64) : Nat := Id.run do
  let mut b := ByteArray.empty
  for s in sl do
    let e := (s >>> 32).toUInt32
    b := push32 (push16 b (s.toUInt32 <<< 1 ||| (if e == 0 then 0 else 1))) e
  return nat8 b

structure Out where
  ds : Array Nat
  /-- lengths of the levels, first and last slot, number of labels -/
  lv : Array (Nat × Nat × Nat × Nat)
  /-- `S dm bb mu m` and the number of the single lanes -/
  sz : Array Nat
  first : Nat
  last : Nat
  fs : Nat
  ls : Nat
  /-- places of the ends in the sections 13 and 14 that are not in the stream -/
  E : Array (Nat × Nat)

def block (R : Ro) (S : Array ByteArray) : Except String Out := do
  let H := S[0]!
  let n := (u32 H 0).toNat
  let cu := (Array.range (H.get! 5).toNat).map fun i => (H.get! (6 + i)).toNat
  let ns := cu.back!
  let FL := S[4]!
  let XX := S[5]!
  let YY := S[6]!
  let CC := S[7]!
  let EV := S[8]!
  let SV := S[11]!
  let mut sl : Array UInt64 := #[]
  let mut zs : Array P := #[R.z]
  let mut tb : Array (Array UInt32) := Array.replicate ns #[0]
  let mut eb : Array (Array UInt32) := Array.replicate ns #[]
  let mut us : Array UInt32 := Array.replicate ns 0
  let mut top := Array.replicate ns 0
  let mut hsh : Array (Nat × Nat) := Array.emptyWithCapacity n
  let mut stk : Array (Array UInt32) := #[]
  let mut skw : Array (Array UInt32) := #[]
  let mut hs : Array UInt32 := Array.emptyWithCapacity n
  let mut ns1 := 0
  let mut pf := 0
  let mut i1 := 0
  let mut i2 := 0
  let mut i3 := 0
  let mut i4 := 0
  let mut i5 := 0
  let mut nst := 0
  for i in [0:n] do
    let old := sl
    let e := sl.size - (S[1]!.get! i).toNat
    let w := (S[2]!.get! i).toNat
    if e != sl.size then
      sl := sl.shrink e
      if zs.size > e + 1 then zs := zs.shrink (e + 1)
    for s in [e:e + w] do
      let f := FL.get! i1
      i1 := i1 + 1
      let k := f &&& 7
      let mut ev : UInt32 := 0
      if f &&& 8 != 0 then
        ev := u32 EV i4
        i4 := i4 + 4
      let mut t : UInt32 := 0
      if k == 1 then
        let o := old[s]!
        t := (o.toUInt32 &&& (1023 : UInt32)) ||| ((CC.get! i3).toUInt32 <<< (10 : UInt32))
        i3 := i3 + 1
        ev := (o >>> 32).toUInt32
      else if k == 0 then
        t := (XX.get! i2).toUInt32 ||| (YY.get! i2).toUInt32 <<< 5 ||| (CC.get! i3).toUInt32 <<< 10
        i2 := i2 + 1
        i3 := i3 + 1
      else if k != 2 then
        let mut j := s
        let mut p : UInt32 := 0
        while j > 0 && p >>> 10 == 0 do
          j := j - 1
          p := sl[j]!.toUInt32
        let a := p &&& 31
        let b := (p >>> 5) &&& 31
        let d := p >>> 10
        t := (if k == 3 then d ||| b <<< 5 else if k == 4 then a ||| d <<< 5 else b ||| a <<< 5) ||| (CC.get! i3).toUInt32 <<< 10
        i3 := i3 + 1
      sl := sl.push (t.toUInt64 ||| ev.toUInt64 <<< 32)
      tb := tb.modify s (·.push (t <<< 1 ||| (if ev == 0 then 0 else 1)))
      if ev != 0 then eb := eb.modify s (·.push ev)
      us := us.modify s (· ||| bit (t &&& 31) ||| bit ((t >>> 5) &&& 31) ||| bit (t >>> 10))
      top := top.modify s (max (t >>> 10).toNat)
    if i == 0 then pf := word sl
    hsh := hsh.push (e, sl.size)
    -- the stars
    let nb := nst - (S[9]!.get! i).toNat
    let m := (S[10]!.get! i).toNat
    if m != 0 then
      for s in [zs.size - 1:sl.size] do zs := zs.push (step R zs[s]! sl[s]!)
      let z := zs[sl.size]!
      for k in [nb:nb + m] do
        let b := SV.get! i5
        let v := (b &&& 31).toNat
        let (K, u) := star R z v (b >>> 5).toUInt32 (S[15]!.get! i5)
        i5 := i5 + 1
        if stk.size ≤ k then
          stk := stk.push #[0]
          skw := skw.push #[0]
        stk := stk.modify k (·.push (v ||| u <<< 5).toUInt32)
        skw := skw.modify k (·.push K)
    nst := nb + m
    let kd := (S[3]!.get! i).toUInt32
    if kd &&& 4 != 0 then ns1 := ns1 + 1
    hs := hs.push (nb.toUInt32 ||| nst.toUInt32 <<< 5 ||| (kd &&& 3) <<< 10 ||| (kd >>> 2) <<< 12)
  -- the levels
  let mut ds := #[]
  let mut lv := #[]
  let mut s0 := 0
  let mut mxl := R.rh + 1
  for s1 in cu do
    let mut hd := Array.emptyWithCapacity n
    let mut i := 0
    for (e, l) in hsh do
      if i == 0 || e < s1 then hd := hd.push (e ||| min s1 l <<< 6).toUInt32
      i := 1
    for s in [s0:s1] do mxl := max mxl top[s]!
    ds := ds.push (pack 12 hd)
    lv := lv.push (hd.size, s0, s1, mxl + 1)
    s0 := s1
  -- triangles and events
  let mut tr := ByteArray.empty
  for a in tb do
    for x in a do tr := push16 tr x
    if a.size % 2 == 1 then tr := push16 tr 0
  let mut ev := ByteArray.empty
  for a in eb do for x in a do ev := push32 ev x
  -- the stars: places in the stream, sorted by their numbers
  let mut vu : Array UInt32 := #[]
  let mut en : Array UInt64 := #[]
  for k in [0:stk.size] do
    let a := stk[k]!
    let w := skw[k]!
    let o := vu.size
    vu := vu ++ a
    for j in [1:a.size] do en := en.push (w[j]!.toUInt64 <<< 32 ||| (o + j).toUInt64)
    if a.size % 2 == 1 then vu := vu.push 0
  en := en.qsort (· < ·)
  let bb := max 1 (lg2 (max vu.size en.size))
  if bb > 15 then throw "too many stars"
  let N2 := 1 <<< bb
  let mut ctl : Array UInt32 := Array.replicate N2 0
  let mut dest := Array.replicate N2 0
  let mut used := ByteArray.mk (Array.replicate N2 0)
  let mut mk : Array UInt32 := Array.replicate ((R.dic.size + 31) / 32) 0
  let mut d := 0
  let mut pr : UInt32 := 0xffffffff
  for j in [0:en.size] do
    let x := en[j]!
    let p := (x &&& 0xffffffff).toNat
    let K := (x >>> 32).toUInt32
    dest := dest.set! j p
    used := used.set! p 1
    if K != pr then
      pr := K
      ctl := ctl.set! j 0x8000
      while d < R.dic.size && R.dic[d]! < K do d := d + 1
      if R.dic[d]! != K then throw s!"a star is not in the list: {K}"
      mk := mk.modify (d / 32) (· ||| bit (d % 32).toUInt32)
  let mut q := 0
  for j in [en.size:N2] do
    while used.get! q != 0 do q := q + 1
    dest := dest.set! j q
    q := q + 1
  if en.size != 0 then ctl := benes dest bb 0 ctl
  -- the single lanes
  let EL := S[13]!
  let ED := S[14]!
  let mut E := #[]
  let mut eh := #[]
  let mut ed := ByteArray.empty
  let mut p := 0
  let mut o := 0
  for _ in [0:ns1] do
    let k := (EL.get! p).toNat
    let l := u16 EL (p + 1)
    if k == 1 && l < 8000 then
      eh := eh.push (8 * l).toUInt32
      ed := ed ++ ED.extract o (o + l)
      p := p + 3
      o := o + l
    else
      eh := eh.push 0
      E := E.push (p, o)
      let r := if k == 200 then 2 else if k == 201 then 1 else k
      for j in [0:r] do o := o + u16 EL (p + 1 + 2 * j)
      p := p + 1 + 2 * r
  let js := S[12]!
  let ls := word sl
  ds := ds ++ #[nat8 tr, nat8 ev, pack 13 hs, pack 32 mk, pack 16 ctl, pack 10 vu, pack 16 eh, nat8 ed, pack 32 (us.map (· &&& ~~~1)), pf, ls, nat8 js]
  return ⟨ds, lv, #[stk.size, max 1 (lg2 R.dic.size), bb, lg2 vu.size, lg2 n, ns1, lg2 (max 1 ns1)], ((H.get! 4) >>> 1).toNat, ((H.get! 4) &&& 1).toNat, pf, ls, E⟩

/-- the end at the place `p`, `o` -/
def endE (EL ED : ByteArray) (p o : Nat) : Expr := Id.run do
  let k := (EL.get! p).toNat
  if k == 201 then
    let v := u16 EL (p + 1) - 3
    return newFin (finishedC ED v o #[]).2.1
  if k == 200 then
    let l := u16 EL (p + 1)
    let l2 := u16 EL (p + 3)
    let mut F := 0
    let mut y := 2
    let mut i := 0
    while i < 8 * l2 && y ≤ l - 2 do
      for x in [1:y] do
        if (ED.get! (o + l + i / 8)).toNat.testBit (i % 8) then F := F <<< 10 ||| (32 * y + (x - 1))
        i := i + 1
      y := y + 1
    let e := F % 18446744073709551557
    let c := num ED o (o + l) ||| e % 251 ||| (e % 61) <<< 10 ||| (e % 59) <<< 18
    return newFin <| mkApp (mkConst (endB ++ `fin)) (listE natE #[mkRawNatLit c, mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit (F <<< 64 ||| e)) (mkRawNatLit 64)])
  let mut d := #[]
  let mut o := o
  for j in [0:k] do
    let l := u16 EL (p + 1 + 2 * j)
    d := d.push (num ED o (o + l))
    o := o + l
  return mkApp (mkConst (endB ++ `cut)) (natsE d)

elab "lane_block " r:ident s:str : command => do
  let ns ← getCurrNamespace
  let R ← rootC r.getId
  let S := sections (inflate s.getString.toUTF8 {} ByteArray.empty)
  let o ← match block R S with
    | .ok o => pure o
    | .error e => throwError "lane_block: {e}"
  store (mkApp (mkConst ``List [0]) natE) "ds" (natsE o.ds)
  store (mkApp (mkConst ``List [0]) (mkConst endB)) "E0" (listE (mkConst endB) (o.E.map fun (p, q) => endE S[13]! S[14]! p q))
  store natE "fs" (mkRawNatLit o.fs)
  store natE "ls" (mkRawNatLit o.ls)
  let L := `Tammes.Lane
  let n := mkRawNatLit
  let dsC := mkConst (ns ++ `ds)
  let lv := o.lv.mapIdx fun j (k, s0, s1, m) => mkAppN (mkConst (L ++ `Lv.mk)) #[n k, n (lg2 k), mkApp2 (mkConst (L ++ `nth)) dsC (n j), n s0, n s1, n m]
  store (mkConst (L ++ `Blk)) "B" (mkAppN (mkConst (L ++ `Blk.mk)) (#[dsC, mkConst (ns ++ `E0), n o.last, n o.first] ++ o.sz.map n ++ #[listE (mkConst (L ++ `Lv)) lv]))

/-- the numbers of the stars: differences, 7 bits a byte, lowest first -/
def keys (b : ByteArray) : Array UInt32 := Id.run do
  let mut r := #[]
  let mut x : UInt32 := 0
  let mut d : UInt32 := 0
  let mut s : UInt32 := 0
  for c in b do
    d := d ||| (c &&& 127).toUInt32 <<< s
    s := s + 7
    if c < 128 then
      x := x + d
      r := r.push x
      d := 0
      s := 0
  return r
elab "lane_dict " c:ident s:str : command => do
  let K := keys (inflate s.getString.toUTF8 {} ByteArray.empty)
  let mut A := ByteArray.empty
  let mut B := ByteArray.empty
  let C ← liftCoreM (realizeGlobalConstNoOverload c)
  let mut rows : Std.HashMap UInt32 Nat := {}
  for k in K do
    let h := ((k >>> 21) &&& 3).toNat
    let mut i := 0
    for j in [0:h + 4] do i := 5 * i + (((k >>> (3 * j).toUInt32) &&& 7).toNat - 3)
    let r : UInt32 := ((k >>> 21) &&& 63) <<< 8 ||| (i / 3125).toUInt32
    let w ← match rows[r]? with
      | some w => pure w
      | none =>
        let w ← natK (mkApp2 (mkConst `Tammes.Wide.Tr.get) (mkApp2 (mkConst `Tammes.Lane.tb) (mkConst C) (mkRawNatLit ((k >>> 23) &&& 3).toNat)) (mkRawNatLit (h + 4 * ((k >>> 25) &&& 3).toNat + 16 * (i / 3125))))
        rows := rows.insert r w
        pure w
    let e := (w >>> (64 * (i % 3125))) &&& 0x7fff7fff7fff7fff
    A := push32 A e.toUInt32
    B := push32 B (e >>> 32).toUInt32
  store (mkApp (mkConst ``List [0]) natE) "dd" (natsE #[pack 32 K, nat8 A, nat8 B])
  store natE "nd1" (mkRawNatLit K.size)
end Tammes.LaneG
