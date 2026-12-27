import Tammes.LaneBase
import Tammes.RepText
import Tammes.RepUnitK
set_option linter.all false
noncomputable section
set_option autoImplicit false
namespace Tammes.Lane
/-! # Paths of the search side by side: kernel functions

The meaning is proved in Tammes/Lane*.lean; `work/C/rep/lanes/PLAN.md` says how.

A lane has 32 bits. A set of labels 1..31 is a lane with the bits of the labels, the bit 0 is free. `O`: 1 in every lane. -/
local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
/-- lanes with a set that is not empty -/
local notation:max "nz " O:max X:max => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW O)) 31) O)
local notation:max "oh1' " O:max Z:max i:max S:max => Nat.land S (Nat.xor (Nat.mul (pat i) O) Z)
/-- the row `i` is not used in this slot -/
local notation:max "off " U:max i:max => Nat.beq (Nat.land (Nat.shiftRight U i) 1) 0
noncomputable def nth (l : List Nat) (i : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i

structure St where
  q : Nat → Nat
  t : Nat → Nat
  p : Nat → Nat → Nat
  g : Nat → Nat
  l : Nat → Nat
  n : Nat → Nat
  u : Nat
  /-- sets of labels: a hole is part of such a set or has at most one label in it -/
  h : Nat → Nat
  c : Nat

structure Rs where
  s : St
  v : Nat
  w : Nat
  e1 : Nat
  e2 : Nat
  k : Nat
  /-- places in the streams of the triangles and of the events -/
  a : Nat
  b : Nat
  /-- the words of the first and of the last lane, 48 bits a slot -/
  pf : Nat
  pl : Nat

structure Dat where
  hd : Nat
  tr : Nat
  ev : Nat
  /-- the labels in the triangles of a slot, 32 bits for each slot -/
  us : Nat

/-- the case: number of labels + 1, all labels, numbers of the vertices of degree 4 .. 7 -/
structure Cas where
  n : Nat
  all : Nat
  nd : Nat → Nat

/-! ## Known degrees -/
def lab (l : Nat → Nat) : Nat := Nat.lor (Nat.lor (l 0) (l 1)) (Nat.lor (l 2) (l 3))
def av (O : Nat) (K : Cas) (n : Nat → Nat) (d : Nat) : Nat := no O (sp O 31 (Nat.add (n d) (Nat.mul (Nat.sub 0x80000000 (K.nd d)) O)))
/-- the labels without a known degree for which the degree `d + 4` is possible -/
def op (O : Nat) (K : Cas) (s : St) (n : Nat → Nat) (d : Nat) : Nat := Nat.land (Nat.land (Nat.land s.u (no O (lab s.l))) (av O K n d)) (no O (s.g (Nat.add d 5)))
def oth (f : Nat → Nat) (d : Nat) : Nat := Nat.rec (Nat.lor (f 1) (Nat.lor (f 2) (f 3))) (fun d _ => Nat.rec (Nat.lor (f 0) (Nat.lor (f 2) (f 3))) (fun d _ => Nat.rec (Nat.lor (f 0) (Nat.lor (f 1) (f 3))) (fun _ _ => Nat.lor (f 0) (Nat.lor (f 1) (f 2))) d) d) d
/-- the forced degrees are entered; `n`: the numbers of known degrees -/
def pass (O : Nat) (K : Cas) (s : St) (n : Nat → Nat) : St :=
  let o := op O K s n
  { s with l := fun d => Nat.lor (s.l d) (Nat.land (o d) (no O (oth o d))) }
def cnt (O : Nat) (s : St) : St := { s with n := fun d => pop O (s.l d) }

/-! ## The third vertex -/
def JH : Nat := 5
/-- lanes in which the set `j` contains the set `P` -/
def con (O : Nat) (s : St) (P j : Nat) : Nat := no O (nz O (Nat.land P (no O (s.h j))))
/-- the labels that are in every set that contains `P` -/
def hset (O : Nat) (s : St) (P : Nat) : Nat := Nat.rec s.u (fun j r => Nat.land r (Nat.lor (s.h j) (no O (con O s P j)))) JH
structure Fl where
  h : Nat
  qx : Nat
  tx : Nat
  qy : Nat
  ty : Nat
  a : Nat

def filt (U O : Nat) (K : Cas) (s : St) (X Y : Nat) : Fl :=
  let qx := selU U O s.q X K.n
  let tx := selU U O s.t X K.n
  let qy := selU U O s.q Y K.n
  let ty := selU U O s.t Y K.n
  let H := hset O s (Nat.lor X Y)
  let nx := Nat.lor qx tx
  let ny := Nat.lor qy ty
  let M := fun d => Nat.lor (s.l d) (op O K s s.n d)
  let r1 := orN (fun d => Nat.land (M d) (no O (s.g (Nat.add d 4)))) 4
  let r2 := orN (fun d => Nat.land (M d) (no O (s.g (Nat.add d 3)))) 4
  let ok := orN (fun d => Nat.land (M d) (Nat.land (s.g (Nat.add d 4)) (no O (s.g (Nat.add d 5))))) 4
  let rx := nz O (Nat.land r1 X)
  let ry := nz O (Nat.land r1 Y)
  let old := Nat.land (Nat.land s.u H) (no O (Nat.lor (Nat.lor s.c (Nat.lor X Y)) (Nat.lor qy tx)))
  let c1 := Nat.lor (Nat.land nx (Nat.lor ny (Nat.land r1 ry))) (Nat.land (no O nx) (Nat.lor (Nat.land ny (Nat.land r1 rx)) (Nat.land (no O ny) (Nat.land r2 (Nat.land rx ry)))))
  let y1 := Nat.land (Nat.xor qy ty) (no O X)
  let x1 := Nat.land (Nat.xor qx tx) (no O Y)
  let xy := Nat.lor (Nat.land y1 (no O (Nat.lor (two O y1) (nz O (Nat.land ok Y))))) (Nat.land x1 (no O (Nat.lor (two O x1) (nz O (Nat.land ok X)))))
  let t3 := Nat.land (Nat.land (Nat.land ty qx) H) (no O (Nat.lor qy tx))
  let z3 := nz O t3
  let new := Nat.land (Nat.land (Nat.land (Nat.shiftLeft s.u 1) (Nat.mul K.all O)) (no O s.u)) (Nat.land rx ry)
  ⟨H, qx, tx, qy, ty, Nat.lor (Nat.land (Nat.land (Nat.land old c1) (no O xy)) (Nat.lor t3 (no O z3))) (Nat.land new (no O z3))⟩

/-- the triangle `X Y C`; `T`: the numbers of the three labels from the bits 1, 6, 11 on -/
def tri (U O n : Nat) (s : St) (f : Fl) (X Y C T : Nat) : St :=
  let qc := selU U O s.q C n
  let tc := selU U O s.t C n
  let a := nz O C
  let kx := Nat.land C (Nat.lor f.qx f.tx)
  let ky := Nat.land C (Nat.lor f.qy f.ty)
  let zx := nz O kx
  let zy := nz O ky
  let e1 := Nat.land a (Nat.lor (Nat.lor (Nat.land X (no O zx)) (Nat.land Y (no O zy))) (Nat.xor kx ky))
  let e2 := Nat.land C (no O (Nat.lor zx zy))
  let xa := Nat.land X a
  let ya := Nat.land Y a
  let c3 := Nat.lor (Nat.lor (Nat.land xa (no O (nz O (Nat.xor (Nat.lor f.qx Y) (Nat.lor f.tx C))))) (Nat.land ya (no O (nz O (Nat.xor (Nat.lor f.qy C) (Nat.lor f.ty X))))))
    (Nat.land C (no O (nz O (Nat.xor (Nat.lor qc X) (Nat.lor tc Y)))))
  let g := fun k => Nat.rec (Nat.mul 0xfffffffe O) (fun j _ => Nat.lor (s.g (Nat.succ j)) (Nat.lor (Nat.land e1 (s.g j)) (Nat.land e2 (s.g (Nat.pred j))))) k
  let nl := Nat.land c3 (no O (lab s.l))
  let new := fun i (a b : Nat) => Bool.rec (motive := fun _ => Nat) b a (off U i)
  { q := fun i => new i (s.q i) <| Nat.lor (s.q i) (Nat.lor (Nat.land (sp O i xa) Y) (Nat.lor (Nat.land (sp O i ya) C) (Nat.land (sp O i C) X)))
    t := fun i => new i (s.t i) <| Nat.lor (s.t i) (Nat.lor (Nat.land (sp O i ya) X) (Nat.lor (Nat.land (sp O i C) Y) (Nat.land (sp O i xa) C)))
    p := fun b i => new i (s.p b i) <| Nat.lor (s.p b i) (Nat.lor (Nat.land (sp O i ya) (Nat.land X (sp O (Nat.land (Nat.add 11 b) 31) T))) (Nat.lor (Nat.land (sp O i C) (Nat.land Y (sp O (Nat.land (Nat.add 1 b) 31) T))) (Nat.land (sp O i xa) (Nat.land C (sp O (Nat.land (Nat.add 6 b) 31) T)))))
    g := g
    l := fun d => Nat.lor (s.l d) (Nat.land nl (Nat.land (g (Nat.add d 4)) (no O (g (Nat.add d 5)))))
    n := s.n
    u := Nat.lor s.u C
    h := fun j => Nat.lor (s.h j) (Nat.land C (con O s (Nat.lor X Y) j))
    c := Nat.lor s.c c3 }

/-! ## One slot -/
/-- the labels `V` get the degrees `d + 4` in the lanes `m d` -/
def degS (O : Nat) (s : St) (V : Nat) (m : Nat → Nat) : St := { s with l := fun d => Nat.lor (s.l d) (Nat.land V (m d)), n := fun d => Nat.add (s.n d) (Nat.land (m d) O) }
/-- choice of a degree: `V` the label, `E` the event without the bit 0 (label from bit 1, degree from bit 8 on), `f` the lanes with such an event -/
def evF (O : Nat) (K : Cas) (r : Rs) (E f : Nat) : Rs :=
  let V := Nat.land (oh O E 1) f
  let o := op O K r.s r.s.n
  let z := fun d => nz O (Nat.land (o d) V)
  let b0 := sp O 8 E
  let b1 := sp O 9 E
  let m := fun d => Nat.land f (Nat.rec (no O (Nat.lor b0 b1)) (fun d _ => Nat.rec (Nat.land b0 (no O b1)) (fun d _ => Nat.rec (Nat.land b1 (no O b0)) (fun _ _ => Nat.land b0 b1) d) d) d)
  let nx := fun d => Nat.shiftRight (m d) 32
  let lo := Nat.lor (Nat.land (m 1) (z 0)) (Nat.lor (Nat.land (m 2) (Nat.lor (z 0) (z 1))) (Nat.land (m 3) (Nat.lor (z 0) (Nat.lor (z 1) (z 2)))))
  let hi := Nat.lor (Nat.land (m 2) (z 3)) (Nat.lor (Nat.land (m 1) (Nat.lor (z 2) (z 3))) (Nat.land (m 0) (Nat.lor (z 3) (Nat.lor (z 1) (z 2)))))
  let ok := orN (fun d => Nat.land (m d) (z d)) 4
  let df := Nat.xor E (Nat.shiftRight E 32)
  let now := Nat.land (nz O df) (no O r.v)
  let good := Nat.lor (Nat.land (m 0) (Nat.lor (nx 1) (Nat.land (no O (z 1)) (Nat.lor (nx 2) (Nat.land (no O (z 2)) (nx 3))))))
    (Nat.lor (Nat.land (m 1) (Nat.lor (nx 2) (Nat.land (no O (z 2)) (nx 3)))) (Nat.land (m 2) (nx 3)))
  { r with
    s := degS O r.s V m
    v := Nat.lor r.v now
    w := Nat.lor r.w (Nat.shiftLeft now 32)
    e1 := Nat.lor r.e1 (Nat.lor (Nat.land f (no O ok)) (Nat.land r.w lo))
    e2 := Nat.lor r.e2 (Nat.lor (Nat.land r.v hi) (Nat.land now (Nat.lor (no O good) (Nat.land df (Nat.mul 62 O))))) }
/-- the labels of the set that contains `P` outside `P`, and the labels of `P` with an open edge to them -/
def rstS (O : Nat) (s : St) (P f : Nat) : Nat := Nat.land (Nat.land (hset O s P) f) (no O P)
def wayS (O n : Nat) (s : St) (P f : Nat) : Nat := Nat.land (orN (fun i => Nat.land (Nat.xor (s.q i) (s.t i)) (sp O i (rstS O s P f))) n) P
def splS (O n : Nat) (s : St) (P f : Nat) : St := { s with h := fun j => Nat.rec (Nat.lor (Nat.lor (rstS O s P f) (wayS O n s P f)) (Nat.land (s.h 0) (no O f))) (fun j _ => Nat.lor (Nat.land f (Nat.lor (Nat.land (Nat.land P s.u) (con O s P j)) (Nat.land (s.h j) (no O (con O s P j))))) (Nat.land (s.h (Nat.succ j)) (no O f))) j }
/-- the set that contains `P` is divided into `P` and the rest; at most one label of `P` has a neighbour in the rest over an open edge -/
def evH (O n : Nat) (r : Rs) (E f : Nat) : Rs :=
  let P := Nat.land E f
  let f := nz O P
  { r with
    s := splS O n r.s P f
    e1 := Nat.lor r.e1 (two O (wayS O n r.s P f))
    e2 := Nat.lor r.e2 (Nat.land (no O r.v) (nz O (Nat.xor P (Nat.shiftRight P 32)))) }
/-- triangles -/
def evT (U O : Nat) (K : Cas) (r : Rs) (T : Nat) : Rs :=
  let X := oh O T 1
  let Y := oh O T 6
  let C := oh O T 11
  let f := filt U O K r.s X Y
  let b := blw O C
  let hi := Nat.land f.a (no O (Nat.lor b C))
  let df := Nat.xor T (Nat.shiftRight T 32)
  let now := Nat.land (nz O df) (no O r.v)
  let ac := nz O C
  let kf := Nat.land (nz O X) (no O ac)
  { r with
    s := tri U O K.n r.s f X Y C T
    v := Nat.lor r.v now
    w := Nat.lor r.w (Nat.shiftLeft now 32)
    e1 := Nat.lor r.e1 (Nat.lor (Nat.lor (Nat.lor (Nat.land Y f.qx) (Nat.land (Nat.lor X (Nat.lor Y C)) (Nat.mul (Nat.xor F U) O))) (Nat.lor (Nat.lor (Nat.land Y (no O f.tx)) (Nat.land X (no O f.qy))) (Nat.land (Nat.lor X Y) (no O f.h))))
      (Nat.lor (Nat.land C (no O f.a)) (Nat.lor (Nat.land kf f.a) (Nat.land (Nat.land r.w ac) (Nat.land b f.a)))))
    e2 := Nat.lor r.e2 (Nat.lor (Nat.land (Nat.land r.v ac) hi) (Nat.land now (Nat.lor (Nat.lor (no O ac) (Nat.land hi (Nat.shiftRight b 32)))
      (Nat.lor (Nat.land (Nat.shiftRight C 32) (Nat.lor b C)) (Nat.land df (Nat.mul 0x7fe O))))))
    k := Nat.lor r.k kf }

noncomputable def ite0 (z : Nat) (a b : Rs) : Rs := Bool.rec (motive := fun _ => Rs) b a (Nat.beq z 0)
noncomputable def slot (O I L m : Nat) (K : Cas) (D : Dat) (i : Nat) (r : Rs) : Rs :=
  let act := gt O (Nat.land (Nat.shiftRight D.hd 6) (Nat.mul 63 O)) i
  let ch := Nat.land act (no O (gt O (Nat.land D.hd (Nat.mul 63 O)) i))
  let ra := pre O m (Nat.land ch O)
  let Y := net O (Nat.sub I (Nat.land (Nat.shiftRight ra 1) (Nat.mul LOW O))) m (Nat.land (Nat.shiftRight D.tr (Nat.mul 16 r.a)) (Nat.mul F O))
  let od := sp O 0 ra
  let T0 := Nat.land (Nat.lor (Nat.land Y (no O od)) (Nat.land (Nat.shiftRight Y 16) od)) (Nat.land act (Nat.mul 0xffff O))
  let ev := sp O 0 T0
  let T := Nat.land T0 (Nat.mul 0xfffe O)
  let na := Nat.add (Nat.add r.a 1) (top L ra)
  let r1 := { r with s := cnt O (pass O K r.s r.s.n), a := Nat.add na (Nat.land na 1), pf := Nat.lor r.pf (Nat.shiftLeft (Nat.land T0 F) (Nat.mul 48 i)), pl := Nat.lor r.pl (Nat.shiftLeft (top L T0) (Nat.mul 48 i)) }
  let r2 := ite0 ev r1 (
    let rb := pre O m (Nat.land (Nat.land ch ev) O)
    let E := Nat.land (net O (Nat.sub (Nat.add I O) rb) m (Nat.land (Nat.shiftRight D.ev (Nat.mul 32 r.b)) (Nat.mul F O))) ev
    let f := sp O 0 E
    let r3 := { r1 with b := Nat.add r.b (top L rb), pf := Nat.lor r1.pf (Nat.shiftLeft (Nat.land E F) (Nat.add 16 (Nat.mul 48 i))), pl := Nat.lor r1.pl (Nat.shiftLeft (top L E) (Nat.add 16 (Nat.mul 48 i))) }
    let r4 := ite0 f r3 (evF O K r3 (Nat.land (Nat.land E f) (Nat.mul 0xfffffffe O)) f)
    let g := Nat.land ev (no O f)
    ite0 g r4 (evH O K.n r4 E g))
  let r5 := evT (Nat.land (Nat.shiftRight D.us (Nat.mul 32 i)) F) O K { r2 with s := pass O K r2.s r2.s.n } T
  { r5 with s := cnt O r5.s }

/-- the same for `b < 2 a` -/
def spreadD (a b m X : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun k ih X => ih ((fun E => Nat.lor (Nat.land X E) (Nat.land (Nat.shiftLeft X (Nat.shiftLeft (Nat.sub b a) k)) (Nat.shiftLeft E (Nat.shiftLeft b k)))) (msk a (Nat.shiftLeft b 1) (Nat.pred m) k))) m X

/-! ## Levels: the beginnings of the paths are computed once, then their states are brought to all lanes with this beginning -/
structure Lv where
  L : Nat
  m : Nat
  hd : Nat
  s0 : Nat
  s1 : Nat
  /-- all labels at the end of the level are below `n` -/
  n : Nat
noncomputable def run (O I L m : Nat) (K : Cas) (D : Dat) (s0 n : Nat) (r : Rs) : Rs := Nat.rec r (fun i r => slot O I L m K D (Nat.add s0 i) r) n
def mapS (n : Nat) (G : Nat → Nat) (s : St) : St :=
  let H := fun (f : Nat → Nat) i => Bool.rec (motive := fun _ => Nat) 0 (G (f i)) (Nat.blt i n)
  ⟨H s.q, H s.t, fun b => H (s.p b), fun i => G (s.g i), fun i => G (s.l i), fun i => G (s.n i), G s.u, fun i => G (s.h i), G s.c⟩
def low (O n : Nat) (s : St) : Bool := Nat.beq (Nat.land s.u (Nat.mul (Nat.land F (Nat.shiftLeft F n)) O)) 0
/-- all own lanes without an error; `v`: 1 if the last lane belongs to this part -/
def fine (L v : Nat) (r : Rs) : Bool := Nat.beq (Nat.lor r.e1 (Nat.land (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub L (Nat.sub 1 v)))) 1) r.e2)) 0
noncomputable def levs (K : Cas) (tr ev us v : Nat) (k : Rs → Nat → Nat → Bool) (l : List Lv) : Rs → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Rs → Nat → Nat → Nat → Bool) (fun r L n0 _ => k { r with s := mapS n0 (fun X => X) r.s } (ones L) L) (fun a _ ih r L0 n0 sl =>
    let O := ones a.L
    let I := ids O a.m
    let sm := gt O (Nat.land (spread 12 32 a.m a.hd) (Nat.mul 63 O)) (Nat.pred a.s0)
    let np := no O sm
    let G := net O (Nat.sub (Nat.add I O) (pre O a.m (Nat.land np O))) a.m
    let J := G (pre (ones L0) a.m (ones L0))
    let r1 := run O I a.L a.m ⟨a.n, K.all, K.nd⟩ ⟨spread 12 32 a.m a.hd, tr, ev, us⟩ a.s0 (Nat.sub a.s1 a.s0)
      ⟨mapS n0 G r.s, Nat.land (G r.v) (no O (Nat.shiftRight sm 32)), Nat.land (G r.w) np, 0, 0, G r.k, r.a, r.b, r.pf, r.pl⟩
    and (and (and (Nat.blt a.m 32) (Nat.ble a.n 32)) (and (Nat.beq J (Nat.add (Nat.land (Nat.shiftLeft J 32) (Nat.mul F O)) (Nat.land np O))) (Nat.beq (top a.L J) L0)))
      (and (and (and (Nat.beq a.s0 sl) (Nat.ble a.s0 a.s1)) (and (and (Nat.blt 0 a.L) (Nat.ble L0 (Nat.shiftLeft 1 a.m))) (Nat.beq (Nat.land J F) 1))) (and (fine a.L v r1) (and (low O a.n r1.s) (ih r1 a.L a.n a.s1))))) l
/-- the first level starts at the root -/
noncomputable def levs1 (K : Cas) (tr ev us v w : Nat) (root : St) (k : Rs → Nat → Nat → Bool) (a : Lv) (l : List Lv) : Bool :=
  let O := ones a.L
  let r := run O (ids O a.m) a.L a.m ⟨a.n, K.all, K.nd⟩ ⟨spread 12 32 a.m a.hd, tr, ev, us⟩ 0 a.s1 ⟨mapS 32 (Nat.mul O) root, Nat.mul v (Nat.shiftLeft F (Nat.mul 32 (Nat.pred a.L))), Nat.mul w F, 0, 0, 0, 0, 0, 0, 0⟩
  and (and (Nat.blt 0 a.L) (Nat.ble a.n 32)) <| and (fine a.L v r) (and (low O a.n r.s) (levs K tr ev us v k l r a.L a.n a.s1))

/-! ## Ends -/
/-- a contradiction in the known degrees -/

def dead (O : Nat) (K : Cas) (s : St) : Nat :=
  let o := op O K s s.n
  let U := Nat.land s.u (no O (lab s.l))
  let bad := Nat.lor (Nat.lor (Nat.land s.c (no O (lab s.l))) (Nat.land U (no O (Nat.lor (Nat.lor (o 0) (o 1)) (Nat.lor (o 2) (o 3))))))
    (orN (fun d => Nat.land (s.l d) (Nat.lor (s.g (Nat.add d 5)) (Nat.land s.c (no O (s.g (Nat.add d 4)))))) 4)
  let many := orN (fun d => gt O (s.n d) (K.nd d)) 4
  Nat.lor (Nat.lor (nz O bad) many) (Nat.land (no O (nz O (Nat.xor s.c s.u))) (nz O (Nat.xor s.u (Nat.mul K.all O))))
/-! ## Stars: prices from a list of pairs (word, price) -/
structure Tr where
  a : Nat
  b : Nat
  c : Nat
def mapT (G : Nat → Nat) (x : Tr) : Tr := ⟨G x.a, G x.b, G x.c⟩
/-- the fields of `sl` move down together -/
def comp (O m C : Nat) (x : Tr) : Tr := (Nat.rec (motive := fun _ => Nat → Tr → Tr) (fun _ x => x) (fun j ih C x =>
  let k := Nat.sub (Nat.pred m) j
  let d := Nat.shiftLeft 32 k
  let a := sp O k C
  let b := Nat.shiftRight a d
  ih (Nat.lor (Nat.land C (no O (Nat.lor a b))) (Nat.shiftRight (Nat.land C a) d)) (mapT (fun X => Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X d)) b)) x)) m) C x
/-- a permutation: distances `2 ^ (b - 1), .., 1, .., 2 ^ (b - 1)`; the lower lane of a pair has the control of the first half, the upper lane that of the second half -/
def ben (O B : Nat) (b : Nat) (x : Tr) : Tr := Nat.rec (motive := fun _ => Tr → Tr) (fun x => x) (fun k ih x =>
  let y := ih (mapT (swp k (Nat.land (sp O k B) (msk 32 64 (Nat.pred b) k))) x)
  Nat.rec (motive := fun _ => Tr) y (fun _ _ => mapT (swp k (Nat.land (Nat.shiftRight (sp O k B) (Nat.shiftLeft 32 k)) (msk 32 64 (Nat.pred b) k))) y) k) b x

/-- `hs`: for a lane the number of the stars shared with the lane before (bits 0-4), the number of its stars (5-9), the condition (10, 11).
`dn dm`: size of the list of pairs; `mk`: which of them are used here; `bb bn`: size of the permutation; `bc`: its control and the changes of the pair (bit 15);
`vu`: centres and first neighbours -/
structure Sd where
  hs : Nat
  n : Nat
  dm : Nat
  mq : Nat
  bb : Nat
  bc : Nat
  vu : Nat
noncomputable def pairs (d : Tr) (S : Sd) : Tr :=
  let N := Nat.shiftLeft 1 S.dm
  let O := ones N
  let sl := spread 1 32 S.dm S.mq
  let x := comp O S.dm (Nat.land (Nat.sub (Nat.add (ids O S.dm) O) (pre O S.dm sl)) (Nat.mul F sl)) d
  let N2 := Nat.shiftLeft 1 S.bb
  let O2 := ones N2
  let B := spread 16 32 S.bb S.bc
  let C := Nat.sub (Nat.add (ids O2 S.bb) O2) (pre O2 S.bb (Nat.land (Nat.shiftRight B 15) O2))
  ben O2 B S.bb (mapT (fun X => net O2 C S.bb (Nat.land X (Nat.mul F O2))) x)

structure Ss where
  a : Nat
  e : Nat
  seen : Nat
  sum : Nat
/-- the star with the centre and the first neighbour in `W`, with the pair `Q`, `V` of the table; `z`: errors, centres until now, sum; `a`: next place in the stream -/
def starC (O : Nat) (K : Cas) (rs : Nat) (s : St) (act c0 W Q V : Nat) (z : Ss) (a : Nat) : Ss :=
  let v := oh O W 1
  let u := oh O W 6
  let R := fun b => sel O (s.p b) v K.n
  let nx := fun X => oh1' O (nz O (Nat.land (R 0) X)) 0 (oh1' O (nz O (Nat.land (R 1) X)) 1 (oh1' O (nz O (Nat.land (R 2) X)) 2 (oh1' O (nz O (Nat.land (R 3) X)) 3 (oh1' O (nz O (Nat.land (R 4) X)) 4 (Nat.mul 0xfffffffe O)))))
  let l57 := Nat.lor (s.l 1) (s.l 3)
  let l67 := Nat.lor (s.l 2) (s.l 3)
  let la := lab s.l
  let h0 := nz O (Nat.land v l57)
  let h1 := nz O (Nat.land v l67)
  let cd := fun X k => Nat.lor (Nat.land (nz O (Nat.land X l57)) (Nat.shiftLeft O k)) (Nat.lor (Nat.land (nz O (Nat.land X l67)) (Nat.shiftLeft O (Nat.add k 1))) (Nat.land (nz O (Nat.land X la)) (Nat.shiftLeft O (Nat.add k 2))))
  let x := fun k => Nat.rec u (fun _ X => nx X) k
  let full := orN (fun d => Nat.land (s.l d) (s.g (Nat.add d 4))) 4
  let kn := Nat.land Q (Nat.mul 0x124924 O)
  let q0 := no O (nz O (Nat.land v full))
  let wd := Nat.lor (orN (fun k => cd (x k) (Nat.mul 3 k)) 7)
    (Nat.lor (Nat.lor (Nat.land h0 (Nat.shiftLeft O 21)) (Nat.land h1 (Nat.shiftLeft O 22)))
      (Nat.lor (Nat.land (nz O (Nat.land v (s.q 1))) (Nat.shiftLeft O 23)) (Nat.land (nz O (Nat.land v (no O (Nat.lor (s.q 1) (Nat.mul 2 O))))) (Nat.shiftLeft O 24))))
  let s4 := no O (sp O 25 Q)
  let s7 := no O (sp O 26 Q)
  let fg := Nat.land (Nat.land wd (Nat.mul 0x124924 O)) (no O Q)
  let w1 := Nat.shiftLeft wd 1
  let w2 := Nat.shiftLeft wd 2
  let q1 := Nat.lor (Nat.land (Nat.xor wd Q) (Nat.lor (Nat.mul 7 (Nat.shiftRight kn 2)) (Nat.mul 0x1e00000 O)))
    (Nat.lor (Nat.land (Nat.land fg (no O (Nat.lor w1 w2))) s4) (Nat.land (Nat.land fg (Nat.land w1 w2)) s7))
  let ends := Nat.lor (Nat.land (no O (nz O (x 3))) (no O (Nat.lor h0 h1))) (Nat.lor (Nat.land (no O (nz O (x 4))) (Nat.land h0 (no O h1))) (Nat.lor (Nat.land (no O (nz O (x 5))) (Nat.land h1 (no O h0))) (Nat.land (no O (nz O (x 6))) (Nat.land h0 h1))))
  let sts := Nat.lor (Nat.land (av O K s.n 0) s4) (Nat.land (av O K s.n 3) s7)
  let p := Nat.land (Nat.lor (Nat.land V (no O c0)) (Nat.land (Nat.shiftRight V 16) c0)) (Nat.land act (Nat.mul 0x7fff O))
  ⟨a, Nat.lor z.e (Nat.land act (Nat.lor (Nat.lor q0 (nz O (Nat.shiftLeft q1 1))) (Nat.lor (Nat.lor ends sts) (nz O (Nat.land z.seen v))))), Nat.lor z.seen v, Nat.add z.sum p⟩
/-- the next star of every lane -/
def star (O : Nat) (K : Cas) (rs : Nat) (s : St) (S : Sd) (I L m : Nat) (c0 c1 : Nat) (P : Tr) (k : Nat) (z : Ss) : Ss :=
  let act := gt O (Nat.land (Nat.shiftRight S.hs 5) (Nat.mul 31 O)) k
  let ch := Nat.land act (no O (gt O (Nat.land S.hs (Nat.mul 31 O)) k))
  let r := pre O m (Nat.land ch O)
  let Y := net O (Nat.sub I (Nat.land (Nat.shiftRight r 1) (Nat.mul LOW O))) m (Nat.land (Nat.shiftRight S.vu (Nat.mul 16 z.a)) (Nat.mul F O))
  let od := sp O 0 r
  let W := Nat.land (Nat.lor (Nat.land Y (no O od)) (Nat.land (Nat.shiftRight Y 16) od)) (Nat.land act (Nat.mul 0xffff O))
  let G := fun X => net O (Nat.sub (Nat.add I O) r) m (Nat.land (Nat.shiftRight X (Nat.mul 32 (Nat.succ z.a))) (Nat.mul F O))
  let na := Nat.add (Nat.add z.a 1) (top L r)
  starC O K rs s act c0 W (G P.a) (Nat.lor (Nat.land (G P.b) (no O c1)) (Nat.land (G P.c) c1)) z (Nat.add na (Nat.land na 1))
/-- the lanes whose sum of prices is above the budget; first the errors -/
def price (O : Nat) (K : Cas) (rs : Nat) (B : Nat → Nat) (d : Tr) (s : St) (S : Sd) (I L m : Nat) : Tr :=
  let c0 := sp O 10 S.hs
  let c1 := sp O 11 S.hs
  let P := pairs d S
  let z := Nat.rec (motive := fun _ => Ss) ⟨0, 0, 0, 0⟩ (fun k z => star O K rs s S I L m c0 c1 P k z) S.n
  let g := fun i => gt O z.sum (B i)
  ⟨z.e, Nat.lor (Nat.land (no O c1) (Nat.lor (Nat.land (no O c0) (g 0)) (Nat.land c0 (g 1)))) (Nat.land c1 (Nat.lor (Nat.land (no O c0) (g 2)) (Nat.land c0 (g 3)))), z.sum⟩
/-! ## The lanes that are closed one by one -/
/-- the lane `j` of a number, of a state -/
def ln (j X : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul 32 j)) F
def St.ln (j : Nat) (s : St) : St := ⟨fun i => Lane.ln j (s.q i), fun i => Lane.ln j (s.t i), fun b i => Lane.ln j (s.p b i), fun i => Lane.ln j (s.g i), fun i => Lane.ln j (s.l i), fun i => Lane.ln j (s.n i), Lane.ln j s.u, fun i => Lane.ln j (s.h i), Lane.ln j s.c⟩
/-- the bits of a set in every lane become the lowest bits of 32 bytes; `2 ^ e` lanes -/
def spr (e X : Nat) : Nat := spread 1 8 (Nat.add e 5) X
/-- the numbers of the lanes (32 bits) become numbers in blocks of 32 bytes -/
def wid (e X : Nat) : Nat := spread 32 256 e X
/-- the bit `3 + b` of the bytes `x` in the row `y` of the record: row 0 the degrees, rows 1 .. 31 the third vertices, row 32 the numbers of known neighbours -/
def rowS (O : Nat) (s : St) (b y : Nat) : Nat :=
  let o := fun k => Nat.land (s.g k) (no O (s.g (Nat.succ k)))
  Nat.rec (Nat.rec (Nat.lor (s.l 1) (s.l 3)) (fun b _ => Nat.rec (Nat.lor (s.l 2) (s.l 3)) (fun b _ => Nat.rec (Nat.lor O (lab s.l)) (fun _ _ => lab s.l) b) b) b)
    (fun y' _ => Bool.rec (s.p b y)
      (Nat.rec (Nat.lor (Nat.lor (o 1) (o 3)) (Nat.lor (o 5) (s.g 7))) (fun b _ => Nat.rec (Nat.lor (Nat.lor (o 2) (o 3)) (s.g 6)) (fun b _ => Nat.rec (s.g 4) (fun _ _ => s.u) b) b) b) (Nat.beq y 32)) y
def rowA (O e : Nat) (s : St) (y : Nat) : Nat := orN (fun b => Nat.shiftLeft (spr e (rowS O s b y)) (Nat.add 3 b)) 5
/-- the bytes `255 - 8 m`: `m` further neighbours are possible -/
def rowM (O e : Nat) (s : St) : Nat :=
  let k := Nat.mul 56 (spr e (lab s.l))
  Nat.lor (Nat.mul 199 (spr e s.u)) (Nat.sub (Nat.add k (Nat.land (rowA O e s 32) k)) (Nat.land (rowA O e s 0) k))
/-- **The rows of the records of the states of `2 ^ e` lanes**, 32 bytes for each lane, as in Tammes/BigKernel.lean; rows 33 .. 36: further neighbours, marks (all labels), numbers of holes, numbers of the vertices that are still to be found -/
def rowR (O e : Nat) (K : Cas) (s : St) (y : Nat) : Nat :=
  Bool.rec (Nat.rec (rowM O e s) (fun y _ => Nat.rec (Nat.lor (wid e O) (spr e s.u)) (fun y _ => Nat.rec (orN (fun x => Nat.shiftLeft (wid e (pop O (Nat.land (s.t x) (no O (s.q x))))) (Nat.mul 8 x)) 32)
      (fun _ _ => orN (fun d => Nat.shiftLeft (wid e (Nat.add (s.n d) (Nat.mul (Nat.sub 255 (K.nd d)) O))) (Nat.mul 8 d)) 4) y) y) (Nat.sub y 33))
    (Nat.lor (rowA O e s y) (Bool.rec 0 (Nat.shiftLeft (wid e (pop O s.u)) 3) (Nat.beq y 32))) (Nat.blt y 33)
/-- the record of the lane `i` from the rows -/
def asm (R : Nat → Nat) (i : Nat) : Nat := orN (fun y => Nat.shiftLeft (Nat.land (Nat.shiftRight (R y) (Nat.mul 256 i)) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (Nat.mul 256 y)) 37
/-- the record of one lane -/
def recS (K : Cas) (s : St) : Nat := asm (rowR 1 0 K s) 0
/-- the degrees of the labels in `b` are forgotten -/
def hidS (O b : Nat) (s : St) : St := { s with l := fun d => Nat.land (s.l d) (no O b), n := fun d => pop O (Nat.land (s.l d) (no O b)) }
/-- The marked lanes `sg` are brought together (at most `2 ^ e`, `n` of them) and closed one by one by the test `T end record state`.
`Hs`: labels whose degrees are forgotten; `H`: for each lane 16 bits, the length of the number of its cut in `X`, or 0 if the end is the next one in the list `E`. -/
noncomputable def sing (O sg n e hm m : Nat) (K : Cas) (s : St) (T : Tammes.Big.End → Nat → St → Bool) (Hs H X : Nat) (E : List Tammes.Big.End) : Bool :=
  let sl := Nat.land sg O
  let P := Nat.shiftLeft 1 e
  let O1 := ones P
  let Q := ctl O m (Nat.land (Nat.sub (Nat.add (ids O m) O) (pre O m sl)) sg)
  let G := fun X => Nat.land (down Q X) (Nat.mul F O1)
  let J := G (Nat.add (ids O m) O)
  let s1 := hidS O1 (Nat.land Hs (Nat.mul hm O1)) (mapS 32 G s)
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Tammes.Big.End → Bool) (fun _ _ M _ => Nat.beq M (Nat.shiftLeft sl 32)) (fun _ ih i o M E =>
    let h := Nat.land (Nat.shiftRight H (Nat.shiftLeft i 4)) 0xffff
    let M1 := Nat.lor M (Nat.shiftLeft 1 (Nat.mul 32 (ln i J)))
    Nat.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun a E _ => and (T a (asm (rowR O1 e K s1) i) (St.ln i s1)) (ih (Nat.succ i) o M1 E)) E)
      (fun _ _ => and (T (.cut [Nat.land (Nat.shiftRight X o) (Nat.sub (Nat.shiftLeft 1 h) 1)]) (asm (rowR O1 e K s1) i) (St.ln i s1)) (ih (Nat.succ i) (Nat.add o h) M1 E)) h) n 0 0 0 E
/-- all own lanes are closed -/
def shut (O L v : Nat) (K : Cas) (r : Rs) (p sg : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.shiftLeft 1 (Nat.mul 32 (Nat.sub L (Nat.sub 1 v)))) 1) (no O (Nat.lor (Nat.lor r.k (dead O K r.s)) (Nat.lor p sg)))) 0

/-! ## A block -/
/-- the case, the state of the root, root and neighbours, labels whose degree may be forgotten, budgets, pairs, tests of the ends -/
structure Rt where
  K : Cas
  root : St
  rs : Nat
  hm : Nat
  bs : Nat → Nat
  dic : Tr
  T : Tammes.Big.End → Nat → St → Bool
/-- `d`: heads of the levels, triangles, events, `hs`, `mq`, `bc`, `vu`, lengths of the numbers of the cuts, these numbers, `us`, words of the first and last lane, labels with forgotten degrees for the single lanes;
`v`: 1 for the last block, `w`: 1 for the first block; `S dm bb mu`: sizes for the stars; `m`: `2 ^ m` lanes are enough; `n`: number of the single lanes, at most `2 ^ e` -/
structure Blk where
  d : List Nat
  E : List Tammes.Big.End
  v : Nat
  w : Nat
  S : Nat
  dm : Nat
  bb : Nat
  mu : Nat
  m : Nat
  n : Nat
  e : Nat
  l : List Lv
noncomputable def get (l : List Nat) (i : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i
noncomputable def len (l : List Lv) : Nat := List.rec 0 (fun _ _ n => Nat.succ n) l
noncomputable def atEnd (R : Rt) (B : Blk) (J : Nat) (T : Tammes.Big.End → Nat → St → Bool) (r : Rs) (O L : Nat) : Bool :=
  let D := fun i => get B.d (Nat.add J i)
  let hs := spread 13 32 B.m (D 2)
  let sg := Nat.mul F (Nat.land (Nat.shiftRight hs 12) O)
  let p := price O R.K R.rs R.bs R.dic r.s ⟨hs, B.S, B.dm, D 3, B.bb, D 4, Nat.shiftLeft (spreadD 10 16 B.mu (D 5)) 1⟩ (ids O B.m) L B.m
  and (and (Nat.blt B.m 32) (Nat.ble L (Nat.shiftLeft 1 B.m))) <| and (and (Nat.beq r.pf (D 9)) (Nat.beq r.pl (D 10))) (and (and (Nat.beq (Nat.land p.a (no O (dead O R.K r.s))) 0) (shut O L B.v R.K r p.b sg))
    (sing O sg B.n B.e R.hm B.m R.K r.s T (D 11) (D 6) (D 7) B.E))
noncomputable def frame (R : Rt) (B : Blk) (J : Nat) (k : Rs → Nat → Nat → Bool) : Bool :=
  let D := fun i => get B.d (Nat.add J i)
  List.rec (motive := fun _ => Bool) false (fun a l _ => levs1 R.K (D 0) (D 1) (D 8) B.v B.w R.root k a l) B.l
noncomputable def chk (R : Rt) (B : Blk) : Bool := let J := len B.l; frame R B J (atEnd R B J R.T)

/-! ## The list of pairs is taken from the table -/
/-- number of the word with the letters `k` (3 bits a letter) to the base 5 -/
def w5 (k h : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _ ih k a => ih (Nat.shiftRight k 3) (Nat.add (Nat.mul 5 a) (Nat.sub (Nat.land k 7) 3))) h k 0
def tb (C : Tammes.Big.Cls) (t : Nat) : Tammes.Wide.Tr := Nat.rec C.t0 (fun t _ => Nat.rec C.t1 (fun _ _ => C.t2) t) t
noncomputable def pairOk (C : Tammes.Big.Cls) (k a b : Nat) : Bool :=
  let h := Nat.land (Nat.shiftRight k 21) 3
  Nat.beq (Tammes.Big.ent (tb C (Nat.land (Nat.shiftRight k 23) 3)) (Nat.shiftLeft (Nat.land (Nat.shiftRight k 25) 3) 2) (Nat.add 224 (Nat.mul 8 h)) (Nat.mul 8 (w5 k (Nat.add h 4)))) (Nat.lor a (Nat.shiftLeft b 32))
noncomputable def dictOk (C : Tammes.Big.Cls) (d : Tr) (i0 n : Nat) : Bool := Nat.rec true (fun i r => and (pairOk C (Nat.land (Nat.shiftRight d.a (Nat.mul 32 (Nat.add i0 i))) F) (Nat.land (Nat.shiftRight d.b (Nat.mul 32 (Nat.add i0 i))) F) (Nat.land (Nat.shiftRight d.c (Nat.mul 32 (Nat.add i0 i))) F)) r) n
/-- the byte 0 of a record is made 1 (the test JOINT wants its upper bits empty) -/
def clr (w : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.shiftRight w 8) 8) 1
end Tammes.Lane

