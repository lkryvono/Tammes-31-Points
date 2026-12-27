import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Meta.WHNF
import Lean.Meta.Reduce
import Lean.Compiler.NoncomputableAttr
import Tammes.LaneK
set_option linter.all false
noncomputable section
/-! The functions of Tammes/LaneK.lean with raw numerals, written by work/C/rep/lanes/lean/raw.py: the kernel computes with this copy. -/
set_option autoImplicit false
namespace Tammes.Lane.Raw
local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
local notation:max "nz " O:max X:max => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X (nat_lit 1)) (Nat.mul LOW O)) (nat_lit 31)) O)
local notation:max "oh1' " O:max Z:max i:max S:max => Nat.land S (Nat.xor (Nat.mul (pat i) O) Z)
local notation:max "off " U:max i:max => Nat.beq (Nat.land (Nat.shiftRight U i) (nat_lit 1)) (nat_lit 0)
noncomputable def nth (l : List Nat) (i : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i





def lab (l : Nat → Nat) : Nat := Nat.lor (Nat.lor (l (nat_lit 0)) (l (nat_lit 1))) (Nat.lor (l (nat_lit 2)) (l (nat_lit 3)))
def av (O : Nat) (K : Cas) (n : Nat → Nat) (d : Nat) : Nat := no O (sp O (nat_lit 31) (Nat.add (n d) (Nat.mul (Nat.sub (nat_lit 0x80000000) (K.nd d)) O)))
def op (O : Nat) (K : Cas) (s : St) (n : Nat → Nat) (d : Nat) : Nat := Nat.land (Nat.land (Nat.land s.u (no O (lab s.l))) (av O K n d)) (no O (s.g (Nat.add d (nat_lit 5))))
def oth (f : Nat → Nat) (d : Nat) : Nat := Nat.rec (Nat.lor (f (nat_lit 1)) (Nat.lor (f (nat_lit 2)) (f (nat_lit 3)))) (fun d _ => Nat.rec (Nat.lor (f (nat_lit 0)) (Nat.lor (f (nat_lit 2)) (f (nat_lit 3)))) (fun d _ => Nat.rec (Nat.lor (f (nat_lit 0)) (Nat.lor (f (nat_lit 1)) (f (nat_lit 3)))) (fun _ _ => Nat.lor (f (nat_lit 0)) (Nat.lor (f (nat_lit 1)) (f (nat_lit 2)))) d) d) d
def pass (O : Nat) (K : Cas) (s : St) (n : Nat → Nat) : St :=
  let o := op O K s n
  { s with l := fun d => Nat.lor (s.l d) (Nat.land (o d) (no O (oth o d))) }
def cnt (O : Nat) (s : St) : St := { s with n := fun d => pop O (s.l d) }

def JH : Nat := (nat_lit 5)
def con (O : Nat) (s : St) (P j : Nat) : Nat := no O (nz O (Nat.land P (no O (s.h j))))
def hset (O : Nat) (s : St) (P : Nat) : Nat := Nat.rec s.u (fun j r => Nat.land r (Nat.lor (s.h j) (no O (con O s P j)))) JH

def filt (U O : Nat) (K : Cas) (s : St) (X Y : Nat) : Fl :=
  let qx := selU U O s.q X K.n
  let tx := selU U O s.t X K.n
  let qy := selU U O s.q Y K.n
  let ty := selU U O s.t Y K.n
  let H := hset O s (Nat.lor X Y)
  let nx := Nat.lor qx tx
  let ny := Nat.lor qy ty
  let M := fun d => Nat.lor (s.l d) (op O K s s.n d)
  let r1 := orN (fun d => Nat.land (M d) (no O (s.g (Nat.add d (nat_lit 4))))) (nat_lit 4)
  let r2 := orN (fun d => Nat.land (M d) (no O (s.g (Nat.add d (nat_lit 3))))) (nat_lit 4)
  let ok := orN (fun d => Nat.land (M d) (Nat.land (s.g (Nat.add d (nat_lit 4))) (no O (s.g (Nat.add d (nat_lit 5)))))) (nat_lit 4)
  let rx := nz O (Nat.land r1 X)
  let ry := nz O (Nat.land r1 Y)
  let old := Nat.land (Nat.land s.u H) (no O (Nat.lor (Nat.lor s.c (Nat.lor X Y)) (Nat.lor qy tx)))
  let c1 := Nat.lor (Nat.land nx (Nat.lor ny (Nat.land r1 ry))) (Nat.land (no O nx) (Nat.lor (Nat.land ny (Nat.land r1 rx)) (Nat.land (no O ny) (Nat.land r2 (Nat.land rx ry)))))
  let y1 := Nat.land (Nat.xor qy ty) (no O X)
  let x1 := Nat.land (Nat.xor qx tx) (no O Y)
  let xy := Nat.lor (Nat.land y1 (no O (Nat.lor (two O y1) (nz O (Nat.land ok Y))))) (Nat.land x1 (no O (Nat.lor (two O x1) (nz O (Nat.land ok X)))))
  let t3 := Nat.land (Nat.land (Nat.land ty qx) H) (no O (Nat.lor qy tx))
  let z3 := nz O t3
  let new := Nat.land (Nat.land (Nat.land (Nat.shiftLeft s.u (nat_lit 1)) (Nat.mul K.all O)) (no O s.u)) (Nat.land rx ry)
  ⟨H, qx, tx, qy, ty, Nat.lor (Nat.land (Nat.land (Nat.land old c1) (no O xy)) (Nat.lor t3 (no O z3))) (Nat.land new (no O z3))⟩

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
  let g := fun k => Nat.rec (Nat.mul (nat_lit 0xfffffffe) O) (fun j _ => Nat.lor (s.g (Nat.succ j)) (Nat.lor (Nat.land e1 (s.g j)) (Nat.land e2 (s.g (Nat.pred j))))) k
  let nl := Nat.land c3 (no O (lab s.l))
  let new := fun i (a b : Nat) => Bool.rec (motive := fun _ => Nat) b a (off U i)
  { q := fun i => new i (s.q i) <| Nat.lor (s.q i) (Nat.lor (Nat.land (sp O i xa) Y) (Nat.lor (Nat.land (sp O i ya) C) (Nat.land (sp O i C) X)))
    t := fun i => new i (s.t i) <| Nat.lor (s.t i) (Nat.lor (Nat.land (sp O i ya) X) (Nat.lor (Nat.land (sp O i C) Y) (Nat.land (sp O i xa) C)))
    p := fun b i => new i (s.p b i) <| Nat.lor (s.p b i) (Nat.lor (Nat.land (sp O i ya) (Nat.land X (sp O (Nat.land (Nat.add (nat_lit 11) b) (nat_lit 31)) T))) (Nat.lor (Nat.land (sp O i C) (Nat.land Y (sp O (Nat.land (Nat.add (nat_lit 1) b) (nat_lit 31)) T))) (Nat.land (sp O i xa) (Nat.land C (sp O (Nat.land (Nat.add (nat_lit 6) b) (nat_lit 31)) T)))))
    g := g
    l := fun d => Nat.lor (s.l d) (Nat.land nl (Nat.land (g (Nat.add d (nat_lit 4))) (no O (g (Nat.add d (nat_lit 5))))))
    n := s.n
    u := Nat.lor s.u C
    h := fun j => Nat.lor (s.h j) (Nat.land C (con O s (Nat.lor X Y) j))
    c := Nat.lor s.c c3 }

def degS (O : Nat) (s : St) (V : Nat) (m : Nat → Nat) : St := { s with l := fun d => Nat.lor (s.l d) (Nat.land V (m d)), n := fun d => Nat.add (s.n d) (Nat.land (m d) O) }
def evF (O : Nat) (K : Cas) (r : Rs) (E f : Nat) : Rs :=
  let V := Nat.land (oh O E (nat_lit 1)) f
  let o := op O K r.s r.s.n
  let z := fun d => nz O (Nat.land (o d) V)
  let b0 := sp O (nat_lit 8) E
  let b1 := sp O (nat_lit 9) E
  let m := fun d => Nat.land f (Nat.rec (no O (Nat.lor b0 b1)) (fun d _ => Nat.rec (Nat.land b0 (no O b1)) (fun d _ => Nat.rec (Nat.land b1 (no O b0)) (fun _ _ => Nat.land b0 b1) d) d) d)
  let nx := fun d => Nat.shiftRight (m d) (nat_lit 32)
  let lo := Nat.lor (Nat.land (m (nat_lit 1)) (z (nat_lit 0))) (Nat.lor (Nat.land (m (nat_lit 2)) (Nat.lor (z (nat_lit 0)) (z (nat_lit 1)))) (Nat.land (m (nat_lit 3)) (Nat.lor (z (nat_lit 0)) (Nat.lor (z (nat_lit 1)) (z (nat_lit 2))))))
  let hi := Nat.lor (Nat.land (m (nat_lit 2)) (z (nat_lit 3))) (Nat.lor (Nat.land (m (nat_lit 1)) (Nat.lor (z (nat_lit 2)) (z (nat_lit 3)))) (Nat.land (m (nat_lit 0)) (Nat.lor (z (nat_lit 3)) (Nat.lor (z (nat_lit 1)) (z (nat_lit 2))))))
  let ok := orN (fun d => Nat.land (m d) (z d)) (nat_lit 4)
  let df := Nat.xor E (Nat.shiftRight E (nat_lit 32))
  let now := Nat.land (nz O df) (no O r.v)
  let good := Nat.lor (Nat.land (m (nat_lit 0)) (Nat.lor (nx (nat_lit 1)) (Nat.land (no O (z (nat_lit 1))) (Nat.lor (nx (nat_lit 2)) (Nat.land (no O (z (nat_lit 2))) (nx (nat_lit 3)))))))
    (Nat.lor (Nat.land (m (nat_lit 1)) (Nat.lor (nx (nat_lit 2)) (Nat.land (no O (z (nat_lit 2))) (nx (nat_lit 3))))) (Nat.land (m (nat_lit 2)) (nx (nat_lit 3))))
  { r with
    s := degS O r.s V m
    v := Nat.lor r.v now
    w := Nat.lor r.w (Nat.shiftLeft now (nat_lit 32))
    e1 := Nat.lor r.e1 (Nat.lor (Nat.land f (no O ok)) (Nat.land r.w lo))
    e2 := Nat.lor r.e2 (Nat.lor (Nat.land r.v hi) (Nat.land now (Nat.lor (no O good) (Nat.land df (Nat.mul (nat_lit 62) O))))) }
def rstS (O : Nat) (s : St) (P f : Nat) : Nat := Nat.land (Nat.land (hset O s P) f) (no O P)
def wayS (O n : Nat) (s : St) (P f : Nat) : Nat := Nat.land (orN (fun i => Nat.land (Nat.xor (s.q i) (s.t i)) (sp O i (rstS O s P f))) n) P
def splS (O n : Nat) (s : St) (P f : Nat) : St := { s with h := fun j => Nat.rec (Nat.lor (Nat.lor (rstS O s P f) (wayS O n s P f)) (Nat.land (s.h (nat_lit 0)) (no O f))) (fun j _ => Nat.lor (Nat.land f (Nat.lor (Nat.land (Nat.land P s.u) (con O s P j)) (Nat.land (s.h j) (no O (con O s P j))))) (Nat.land (s.h (Nat.succ j)) (no O f))) j }
def evH (O n : Nat) (r : Rs) (E f : Nat) : Rs :=
  let P := Nat.land E f
  let f := nz O P
  { r with
    s := splS O n r.s P f
    e1 := Nat.lor r.e1 (two O (wayS O n r.s P f))
    e2 := Nat.lor r.e2 (Nat.land (no O r.v) (nz O (Nat.xor P (Nat.shiftRight P (nat_lit 32))))) }
def evT (U O : Nat) (K : Cas) (r : Rs) (T : Nat) : Rs :=
  let X := oh O T (nat_lit 1)
  let Y := oh O T (nat_lit 6)
  let C := oh O T (nat_lit 11)
  let f := filt U O K r.s X Y
  let b := blw O C
  let hi := Nat.land f.a (no O (Nat.lor b C))
  let df := Nat.xor T (Nat.shiftRight T (nat_lit 32))
  let now := Nat.land (nz O df) (no O r.v)
  let ac := nz O C
  let kf := Nat.land (nz O X) (no O ac)
  { r with
    s := tri U O K.n r.s f X Y C T
    v := Nat.lor r.v now
    w := Nat.lor r.w (Nat.shiftLeft now (nat_lit 32))
    e1 := Nat.lor r.e1 (Nat.lor (Nat.lor (Nat.lor (Nat.land Y f.qx) (Nat.land (Nat.lor X (Nat.lor Y C)) (Nat.mul (Nat.xor F U) O))) (Nat.lor (Nat.lor (Nat.land Y (no O f.tx)) (Nat.land X (no O f.qy))) (Nat.land (Nat.lor X Y) (no O f.h))))
      (Nat.lor (Nat.land C (no O f.a)) (Nat.lor (Nat.land kf f.a) (Nat.land (Nat.land r.w ac) (Nat.land b f.a)))))
    e2 := Nat.lor r.e2 (Nat.lor (Nat.land (Nat.land r.v ac) hi) (Nat.land now (Nat.lor (Nat.lor (no O ac) (Nat.land hi (Nat.shiftRight b (nat_lit 32))))
      (Nat.lor (Nat.land (Nat.shiftRight C (nat_lit 32)) (Nat.lor b C)) (Nat.land df (Nat.mul (nat_lit 0x7fe) O))))))
    k := Nat.lor r.k kf }

noncomputable def ite0 (z : Nat) (a b : Rs) : Rs := Bool.rec (motive := fun _ => Rs) b a (Nat.beq z (nat_lit 0))
noncomputable def slot (O I L m : Nat) (K : Cas) (D : Dat) (i : Nat) (r : Rs) : Rs :=
  let act := gt O (Nat.land (Nat.shiftRight D.hd (nat_lit 6)) (Nat.mul (nat_lit 63) O)) i
  let ch := Nat.land act (no O (gt O (Nat.land D.hd (Nat.mul (nat_lit 63) O)) i))
  let ra := pre O m (Nat.land ch O)
  let Y := net O (Nat.sub I (Nat.land (Nat.shiftRight ra (nat_lit 1)) (Nat.mul LOW O))) m (Nat.land (Nat.shiftRight D.tr (Nat.mul (nat_lit 16) r.a)) (Nat.mul F O))
  let od := sp O (nat_lit 0) ra
  let T0 := Nat.land (Nat.lor (Nat.land Y (no O od)) (Nat.land (Nat.shiftRight Y (nat_lit 16)) od)) (Nat.land act (Nat.mul (nat_lit 0xffff) O))
  let ev := sp O (nat_lit 0) T0
  let T := Nat.land T0 (Nat.mul (nat_lit 0xfffe) O)
  let na := Nat.add (Nat.add r.a (nat_lit 1)) (top L ra)
  let r1 := { r with s := cnt O (pass O K r.s r.s.n), a := Nat.add na (Nat.land na (nat_lit 1)), pf := Nat.lor r.pf (Nat.shiftLeft (Nat.land T0 F) (Nat.mul (nat_lit 48) i)), pl := Nat.lor r.pl (Nat.shiftLeft (top L T0) (Nat.mul (nat_lit 48) i)) }
  let r2 := ite0 ev r1 (
    let rb := pre O m (Nat.land (Nat.land ch ev) O)
    let E := Nat.land (net O (Nat.sub (Nat.add I O) rb) m (Nat.land (Nat.shiftRight D.ev (Nat.mul (nat_lit 32) r.b)) (Nat.mul F O))) ev
    let f := sp O (nat_lit 0) E
    let r3 := { r1 with b := Nat.add r.b (top L rb), pf := Nat.lor r1.pf (Nat.shiftLeft (Nat.land E F) (Nat.add (nat_lit 16) (Nat.mul (nat_lit 48) i))), pl := Nat.lor r1.pl (Nat.shiftLeft (top L E) (Nat.add (nat_lit 16) (Nat.mul (nat_lit 48) i))) }
    let r4 := ite0 f r3 (evF O K r3 (Nat.land (Nat.land E f) (Nat.mul (nat_lit 0xfffffffe) O)) f)
    let g := Nat.land ev (no O f)
    ite0 g r4 (evH O K.n r4 E g))
  let r5 := evT (Nat.land (Nat.shiftRight D.us (Nat.mul (nat_lit 32) i)) F) O K { r2 with s := pass O K r2.s r2.s.n } T
  { r5 with s := cnt O r5.s }

def spreadD (a b m X : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun k ih X => ih ((fun E => Nat.lor (Nat.land X E) (Nat.land (Nat.shiftLeft X (Nat.shiftLeft (Nat.sub b a) k)) (Nat.shiftLeft E (Nat.shiftLeft b k)))) (msk a (Nat.shiftLeft b (nat_lit 1)) (Nat.pred m) k))) m X

noncomputable def run (O I L m : Nat) (K : Cas) (D : Dat) (s0 n : Nat) (r : Rs) : Rs := Nat.rec r (fun i r => slot O I L m K D (Nat.add s0 i) r) n
def mapS (n : Nat) (G : Nat → Nat) (s : St) : St :=
  let H := fun (f : Nat → Nat) i => Bool.rec (motive := fun _ => Nat) (nat_lit 0) (G (f i)) (Nat.blt i n)
  ⟨H s.q, H s.t, fun b => H (s.p b), fun i => G (s.g i), fun i => G (s.l i), fun i => G (s.n i), G s.u, fun i => G (s.h i), G s.c⟩
def low (O n : Nat) (s : St) : Bool := Nat.beq (Nat.land s.u (Nat.mul (Nat.land F (Nat.shiftLeft F n)) O)) (nat_lit 0)
def fine (L v : Nat) (r : Rs) : Bool := Nat.beq (Nat.lor r.e1 (Nat.land (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 32) (Nat.sub L (Nat.sub (nat_lit 1) v)))) (nat_lit 1)) r.e2)) (nat_lit 0)
noncomputable def levs (K : Cas) (tr ev us v : Nat) (k : Rs → Nat → Nat → Bool) (l : List Lv) : Rs → Nat → Nat → Nat → Bool :=
  List.rec (motive := fun _ => Rs → Nat → Nat → Nat → Bool) (fun r L n0 _ => k { r with s := mapS n0 (fun X => X) r.s } (ones L) L) (fun a _ ih r L0 n0 sl =>
    let O := ones a.L
    let I := ids O a.m
    let sm := gt O (Nat.land (spread (nat_lit 12) (nat_lit 32) a.m a.hd) (Nat.mul (nat_lit 63) O)) (Nat.pred a.s0)
    let np := no O sm
    let G := net O (Nat.sub (Nat.add I O) (pre O a.m (Nat.land np O))) a.m
    let J := G (pre (ones L0) a.m (ones L0))
    let r1 := run O I a.L a.m ⟨a.n, K.all, K.nd⟩ ⟨spread (nat_lit 12) (nat_lit 32) a.m a.hd, tr, ev, us⟩ a.s0 (Nat.sub a.s1 a.s0)
      ⟨mapS n0 G r.s, Nat.land (G r.v) (no O (Nat.shiftRight sm (nat_lit 32))), Nat.land (G r.w) np, (nat_lit 0), (nat_lit 0), G r.k, r.a, r.b, r.pf, r.pl⟩
    and (and (and (Nat.blt a.m (nat_lit 32)) (Nat.ble a.n (nat_lit 32))) (and (Nat.beq J (Nat.add (Nat.land (Nat.shiftLeft J (nat_lit 32)) (Nat.mul F O)) (Nat.land np O))) (Nat.beq (top a.L J) L0)))
      (and (and (and (Nat.beq a.s0 sl) (Nat.ble a.s0 a.s1)) (and (and (Nat.blt (nat_lit 0) a.L) (Nat.ble L0 (Nat.shiftLeft (nat_lit 1) a.m))) (Nat.beq (Nat.land J F) (nat_lit 1)))) (and (fine a.L v r1) (and (low O a.n r1.s) (ih r1 a.L a.n a.s1))))) l
noncomputable def levs1 (K : Cas) (tr ev us v w : Nat) (root : St) (k : Rs → Nat → Nat → Bool) (a : Lv) (l : List Lv) : Bool :=
  let O := ones a.L
  let r := run O (ids O a.m) a.L a.m ⟨a.n, K.all, K.nd⟩ ⟨spread (nat_lit 12) (nat_lit 32) a.m a.hd, tr, ev, us⟩ (nat_lit 0) a.s1 ⟨mapS (nat_lit 32) (Nat.mul O) root, Nat.mul v (Nat.shiftLeft F (Nat.mul (nat_lit 32) (Nat.pred a.L))), Nat.mul w F, (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)⟩
  and (and (Nat.blt (nat_lit 0) a.L) (Nat.ble a.n (nat_lit 32))) <| and (fine a.L v r) (and (low O a.n r.s) (levs K tr ev us v k l r a.L a.n a.s1))


def dead (O : Nat) (K : Cas) (s : St) : Nat :=
  let o := op O K s s.n
  let U := Nat.land s.u (no O (lab s.l))
  let bad := Nat.lor (Nat.lor (Nat.land s.c (no O (lab s.l))) (Nat.land U (no O (Nat.lor (Nat.lor (o (nat_lit 0)) (o (nat_lit 1))) (Nat.lor (o (nat_lit 2)) (o (nat_lit 3)))))))
    (orN (fun d => Nat.land (s.l d) (Nat.lor (s.g (Nat.add d (nat_lit 5))) (Nat.land s.c (no O (s.g (Nat.add d (nat_lit 4))))))) (nat_lit 4))
  let many := orN (fun d => gt O (s.n d) (K.nd d)) (nat_lit 4)
  Nat.lor (Nat.lor (nz O bad) many) (Nat.land (no O (nz O (Nat.xor s.c s.u))) (nz O (Nat.xor s.u (Nat.mul K.all O))))
def mapT (G : Nat → Nat) (x : Tr) : Tr := ⟨G x.a, G x.b, G x.c⟩
def comp (O m C : Nat) (x : Tr) : Tr := (Nat.rec (motive := fun _ => Nat → Tr → Tr) (fun _ x => x) (fun j ih C x =>
  let k := Nat.sub (Nat.pred m) j
  let d := Nat.shiftLeft (nat_lit 32) k
  let a := sp O k C
  let b := Nat.shiftRight a d
  ih (Nat.lor (Nat.land C (no O (Nat.lor a b))) (Nat.shiftRight (Nat.land C a) d)) (mapT (fun X => Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X d)) b)) x)) m) C x
def ben (O B : Nat) (b : Nat) (x : Tr) : Tr := Nat.rec (motive := fun _ => Tr → Tr) (fun x => x) (fun k ih x =>
  let y := ih (mapT (swp k (Nat.land (sp O k B) (msk (nat_lit 32) (nat_lit 64) (Nat.pred b) k))) x)
  Nat.rec (motive := fun _ => Tr) y (fun _ _ => mapT (swp k (Nat.land (Nat.shiftRight (sp O k B) (Nat.shiftLeft (nat_lit 32) k)) (msk (nat_lit 32) (nat_lit 64) (Nat.pred b) k))) y) k) b x

noncomputable def pairs (d : Tr) (S : Sd) : Tr :=
  let N := Nat.shiftLeft (nat_lit 1) S.dm
  let O := ones N
  let sl := spread (nat_lit 1) (nat_lit 32) S.dm S.mq
  let x := comp O S.dm (Nat.land (Nat.sub (Nat.add (ids O S.dm) O) (pre O S.dm sl)) (Nat.mul F sl)) d
  let N2 := Nat.shiftLeft (nat_lit 1) S.bb
  let O2 := ones N2
  let B := spread (nat_lit 16) (nat_lit 32) S.bb S.bc
  let C := Nat.sub (Nat.add (ids O2 S.bb) O2) (pre O2 S.bb (Nat.land (Nat.shiftRight B (nat_lit 15)) O2))
  ben O2 B S.bb (mapT (fun X => net O2 C S.bb (Nat.land X (Nat.mul F O2))) x)

def starC (O : Nat) (K : Cas) (rs : Nat) (s : St) (act c0 W Q V : Nat) (z : Ss) (a : Nat) : Ss :=
  let v := oh O W (nat_lit 1)
  let u := oh O W (nat_lit 6)
  let R := fun b => sel O (s.p b) v K.n
  let nx := fun X => oh1' O (nz O (Nat.land (R (nat_lit 0)) X)) (nat_lit 0) (oh1' O (nz O (Nat.land (R (nat_lit 1)) X)) (nat_lit 1) (oh1' O (nz O (Nat.land (R (nat_lit 2)) X)) (nat_lit 2) (oh1' O (nz O (Nat.land (R (nat_lit 3)) X)) (nat_lit 3) (oh1' O (nz O (Nat.land (R (nat_lit 4)) X)) (nat_lit 4) (Nat.mul (nat_lit 0xfffffffe) O)))))
  let l57 := Nat.lor (s.l (nat_lit 1)) (s.l (nat_lit 3))
  let l67 := Nat.lor (s.l (nat_lit 2)) (s.l (nat_lit 3))
  let la := lab s.l
  let h0 := nz O (Nat.land v l57)
  let h1 := nz O (Nat.land v l67)
  let cd := fun X k => Nat.lor (Nat.land (nz O (Nat.land X l57)) (Nat.shiftLeft O k)) (Nat.lor (Nat.land (nz O (Nat.land X l67)) (Nat.shiftLeft O (Nat.add k (nat_lit 1)))) (Nat.land (nz O (Nat.land X la)) (Nat.shiftLeft O (Nat.add k (nat_lit 2)))))
  let x := fun k => Nat.rec u (fun _ X => nx X) k
  let full := orN (fun d => Nat.land (s.l d) (s.g (Nat.add d (nat_lit 4)))) (nat_lit 4)
  let kn := Nat.land Q (Nat.mul (nat_lit 0x124924) O)
  let q0 := no O (nz O (Nat.land v full))
  let wd := Nat.lor (orN (fun k => cd (x k) (Nat.mul (nat_lit 3) k)) (nat_lit 7))
    (Nat.lor (Nat.lor (Nat.land h0 (Nat.shiftLeft O (nat_lit 21))) (Nat.land h1 (Nat.shiftLeft O (nat_lit 22))))
      (Nat.lor (Nat.land (nz O (Nat.land v (s.q (nat_lit 1)))) (Nat.shiftLeft O (nat_lit 23))) (Nat.land (nz O (Nat.land v (no O (Nat.lor (s.q (nat_lit 1)) (Nat.mul (nat_lit 2) O))))) (Nat.shiftLeft O (nat_lit 24)))))
  let s4 := no O (sp O (nat_lit 25) Q)
  let s7 := no O (sp O (nat_lit 26) Q)
  let fg := Nat.land (Nat.land wd (Nat.mul (nat_lit 0x124924) O)) (no O Q)
  let w1 := Nat.shiftLeft wd (nat_lit 1)
  let w2 := Nat.shiftLeft wd (nat_lit 2)
  let q1 := Nat.lor (Nat.land (Nat.xor wd Q) (Nat.lor (Nat.mul (nat_lit 7) (Nat.shiftRight kn (nat_lit 2))) (Nat.mul (nat_lit 0x1e00000) O)))
    (Nat.lor (Nat.land (Nat.land fg (no O (Nat.lor w1 w2))) s4) (Nat.land (Nat.land fg (Nat.land w1 w2)) s7))
  let ends := Nat.lor (Nat.land (no O (nz O (x (nat_lit 3)))) (no O (Nat.lor h0 h1))) (Nat.lor (Nat.land (no O (nz O (x (nat_lit 4)))) (Nat.land h0 (no O h1))) (Nat.lor (Nat.land (no O (nz O (x (nat_lit 5)))) (Nat.land h1 (no O h0))) (Nat.land (no O (nz O (x (nat_lit 6)))) (Nat.land h0 h1))))
  let sts := Nat.lor (Nat.land (av O K s.n (nat_lit 0)) s4) (Nat.land (av O K s.n (nat_lit 3)) s7)
  let p := Nat.land (Nat.lor (Nat.land V (no O c0)) (Nat.land (Nat.shiftRight V (nat_lit 16)) c0)) (Nat.land act (Nat.mul (nat_lit 0x7fff) O))
  ⟨a, Nat.lor z.e (Nat.land act (Nat.lor (Nat.lor q0 (nz O (Nat.shiftLeft q1 (nat_lit 1)))) (Nat.lor (Nat.lor ends sts) (nz O (Nat.land z.seen v))))), Nat.lor z.seen v, Nat.add z.sum p⟩
def star (O : Nat) (K : Cas) (rs : Nat) (s : St) (S : Sd) (I L m : Nat) (c0 c1 : Nat) (P : Tr) (k : Nat) (z : Ss) : Ss :=
  let act := gt O (Nat.land (Nat.shiftRight S.hs (nat_lit 5)) (Nat.mul (nat_lit 31) O)) k
  let ch := Nat.land act (no O (gt O (Nat.land S.hs (Nat.mul (nat_lit 31) O)) k))
  let r := pre O m (Nat.land ch O)
  let Y := net O (Nat.sub I (Nat.land (Nat.shiftRight r (nat_lit 1)) (Nat.mul LOW O))) m (Nat.land (Nat.shiftRight S.vu (Nat.mul (nat_lit 16) z.a)) (Nat.mul F O))
  let od := sp O (nat_lit 0) r
  let W := Nat.land (Nat.lor (Nat.land Y (no O od)) (Nat.land (Nat.shiftRight Y (nat_lit 16)) od)) (Nat.land act (Nat.mul (nat_lit 0xffff) O))
  let G := fun X => net O (Nat.sub (Nat.add I O) r) m (Nat.land (Nat.shiftRight X (Nat.mul (nat_lit 32) (Nat.succ z.a))) (Nat.mul F O))
  let na := Nat.add (Nat.add z.a (nat_lit 1)) (top L r)
  starC O K rs s act c0 W (G P.a) (Nat.lor (Nat.land (G P.b) (no O c1)) (Nat.land (G P.c) c1)) z (Nat.add na (Nat.land na (nat_lit 1)))
def price (O : Nat) (K : Cas) (rs : Nat) (B : Nat → Nat) (d : Tr) (s : St) (S : Sd) (I L m : Nat) : Tr :=
  let c0 := sp O (nat_lit 10) S.hs
  let c1 := sp O (nat_lit 11) S.hs
  let P := pairs d S
  let z := Nat.rec (motive := fun _ => Ss) ⟨(nat_lit 0), (nat_lit 0), (nat_lit 0), (nat_lit 0)⟩ (fun k z => star O K rs s S I L m c0 c1 P k z) S.n
  let g := fun i => gt O z.sum (B i)
  ⟨z.e, Nat.lor (Nat.land (no O c1) (Nat.lor (Nat.land (no O c0) (g (nat_lit 0))) (Nat.land c0 (g (nat_lit 1))))) (Nat.land c1 (Nat.lor (Nat.land (no O c0) (g (nat_lit 2))) (Nat.land c0 (g (nat_lit 3))))), z.sum⟩
def ln (j X : Nat) : Nat := Nat.land (Nat.shiftRight X (Nat.mul (nat_lit 32) j)) F
def St.ln (j : Nat) (s : St) : St := ⟨fun i => Lane.ln j (s.q i), fun i => Lane.ln j (s.t i), fun b i => Lane.ln j (s.p b i), fun i => Lane.ln j (s.g i), fun i => Lane.ln j (s.l i), fun i => Lane.ln j (s.n i), Lane.ln j s.u, fun i => Lane.ln j (s.h i), Lane.ln j s.c⟩
def spr (e X : Nat) : Nat := spread (nat_lit 1) (nat_lit 8) (Nat.add e (nat_lit 5)) X
def wid (e X : Nat) : Nat := spread (nat_lit 32) (nat_lit 256) e X
def rowS (O : Nat) (s : St) (b y : Nat) : Nat :=
  let o := fun k => Nat.land (s.g k) (no O (s.g (Nat.succ k)))
  Nat.rec (Nat.rec (Nat.lor (s.l (nat_lit 1)) (s.l (nat_lit 3))) (fun b _ => Nat.rec (Nat.lor (s.l (nat_lit 2)) (s.l (nat_lit 3))) (fun b _ => Nat.rec (Nat.lor O (lab s.l)) (fun _ _ => lab s.l) b) b) b)
    (fun y' _ => Bool.rec (s.p b y)
      (Nat.rec (Nat.lor (Nat.lor (o (nat_lit 1)) (o (nat_lit 3))) (Nat.lor (o (nat_lit 5)) (s.g (nat_lit 7)))) (fun b _ => Nat.rec (Nat.lor (Nat.lor (o (nat_lit 2)) (o (nat_lit 3))) (s.g (nat_lit 6))) (fun b _ => Nat.rec (s.g (nat_lit 4)) (fun _ _ => s.u) b) b) b) (Nat.beq y (nat_lit 32))) y
def rowA (O e : Nat) (s : St) (y : Nat) : Nat := orN (fun b => Nat.shiftLeft (spr e (rowS O s b y)) (Nat.add (nat_lit 3) b)) (nat_lit 5)
def rowM (O e : Nat) (s : St) : Nat :=
  let k := Nat.mul (nat_lit 56) (spr e (lab s.l))
  Nat.lor (Nat.mul (nat_lit 199) (spr e s.u)) (Nat.sub (Nat.add k (Nat.land (rowA O e s (nat_lit 32)) k)) (Nat.land (rowA O e s (nat_lit 0)) k))
def rowR (O e : Nat) (K : Cas) (s : St) (y : Nat) : Nat :=
  Bool.rec (Nat.rec (rowM O e s) (fun y _ => Nat.rec (Nat.lor (wid e O) (spr e s.u)) (fun y _ => Nat.rec (orN (fun x => Nat.shiftLeft (wid e (pop O (Nat.land (s.t x) (no O (s.q x))))) (Nat.mul (nat_lit 8) x)) (nat_lit 32))
      (fun _ _ => orN (fun d => Nat.shiftLeft (wid e (Nat.add (s.n d) (Nat.mul (Nat.sub (nat_lit 255) (K.nd d)) O))) (Nat.mul (nat_lit 8) d)) (nat_lit 4)) y) y) (Nat.sub y (nat_lit 33)))
    (Nat.lor (rowA O e s y) (Bool.rec (nat_lit 0) (Nat.shiftLeft (wid e (pop O s.u)) (nat_lit 3)) (Nat.beq y (nat_lit 32)))) (Nat.blt y (nat_lit 33))
def asm (R : Nat → Nat) (i : Nat) : Nat := orN (fun y => Nat.shiftLeft (Nat.land (Nat.shiftRight (R y) (Nat.mul (nat_lit 256) i)) (nat_lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) (Nat.mul (nat_lit 256) y)) (nat_lit 37)
def recS (K : Cas) (s : St) : Nat := asm (rowR (nat_lit 1) (nat_lit 0) K s) (nat_lit 0)
def hidS (O b : Nat) (s : St) : St := { s with l := fun d => Nat.land (s.l d) (no O b), n := fun d => pop O (Nat.land (s.l d) (no O b)) }
noncomputable def sing (O sg n e hm m : Nat) (K : Cas) (s : St) (T : Tammes.Big.End → Nat → St → Bool) (Hs H X : Nat) (E : List Tammes.Big.End) : Bool :=
  let sl := Nat.land sg O
  let P := Nat.shiftLeft (nat_lit 1) e
  let O1 := ones P
  let Q := ctl O m (Nat.land (Nat.sub (Nat.add (ids O m) O) (pre O m sl)) sg)
  let G := fun X => Nat.land (down Q X) (Nat.mul F O1)
  let J := G (Nat.add (ids O m) O)
  let s1 := hidS O1 (Nat.land Hs (Nat.mul hm O1)) (mapS (nat_lit 32) G s)
  Nat.rec (motive := fun _ => Nat → Nat → Nat → List Tammes.Big.End → Bool) (fun _ _ M _ => Nat.beq M (Nat.shiftLeft sl (nat_lit 32))) (fun _ ih i o M E =>
    let h := Nat.land (Nat.shiftRight H (Nat.shiftLeft i (nat_lit 4))) (nat_lit 0xffff)
    let M1 := Nat.lor M (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 32) (ln i J)))
    Nat.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun a E _ => and (T a (asm (rowR O1 e K s1) i) (St.ln i s1)) (ih (Nat.succ i) o M1 E)) E)
      (fun _ _ => and (T (.cut [Nat.land (Nat.shiftRight X o) (Nat.sub (Nat.shiftLeft (nat_lit 1) h) (nat_lit 1))]) (asm (rowR O1 e K s1) i) (St.ln i s1)) (ih (Nat.succ i) (Nat.add o h) M1 E)) h) n (nat_lit 0) (nat_lit 0) (nat_lit 0) E
def shut (O L v : Nat) (K : Cas) (r : Rs) (p sg : Nat) : Bool :=
  Nat.beq (Nat.land (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 32) (Nat.sub L (Nat.sub (nat_lit 1) v)))) (nat_lit 1)) (no O (Nat.lor (Nat.lor r.k (dead O K r.s)) (Nat.lor p sg)))) (nat_lit 0)

noncomputable def get (l : List Nat) (i : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun _ => (nat_lit 0)) (fun a _ ih i => Nat.rec a (fun j _ => ih j) i) l i
noncomputable def len (l : List Lv) : Nat := List.rec (nat_lit 0) (fun _ _ n => Nat.succ n) l
noncomputable def atEnd (R : Rt) (B : Blk) (J : Nat) (T : Tammes.Big.End → Nat → St → Bool) (r : Rs) (O L : Nat) : Bool :=
  let D := fun i => get B.d (Nat.add J i)
  let hs := spread (nat_lit 13) (nat_lit 32) B.m (D (nat_lit 2))
  let sg := Nat.mul F (Nat.land (Nat.shiftRight hs (nat_lit 12)) O)
  let p := price O R.K R.rs R.bs R.dic r.s ⟨hs, B.S, B.dm, D (nat_lit 3), B.bb, D (nat_lit 4), Nat.shiftLeft (spreadD (nat_lit 10) (nat_lit 16) B.mu (D (nat_lit 5))) (nat_lit 1)⟩ (ids O B.m) L B.m
  and (and (Nat.blt B.m (nat_lit 32)) (Nat.ble L (Nat.shiftLeft (nat_lit 1) B.m))) <| and (and (Nat.beq r.pf (D (nat_lit 9))) (Nat.beq r.pl (D (nat_lit 10)))) (and (and (Nat.beq (Nat.land p.a (no O (dead O R.K r.s))) (nat_lit 0)) (shut O L B.v R.K r p.b sg))
    (sing O sg B.n B.e R.hm B.m R.K r.s T (D (nat_lit 11)) (D (nat_lit 6)) (D (nat_lit 7)) B.E))
noncomputable def frame (R : Rt) (B : Blk) (J : Nat) (k : Rs → Nat → Nat → Bool) : Bool :=
  let D := fun i => get B.d (Nat.add J i)
  List.rec (motive := fun _ => Bool) false (fun a l _ => levs1 R.K (D (nat_lit 0)) (D (nat_lit 1)) (D (nat_lit 8)) B.v B.w R.root k a l) B.l
noncomputable def chk (R : Rt) (B : Blk) : Bool := let J := len B.l; frame R B J (atEnd R B J R.T)

def w5 (k h : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ a => a) (fun _ ih k a => ih (Nat.shiftRight k (nat_lit 3)) (Nat.add (Nat.mul (nat_lit 5) a) (Nat.sub (Nat.land k (nat_lit 7)) (nat_lit 3)))) h k (nat_lit 0)
def tb (C : Tammes.Big.Cls) (t : Nat) : Tammes.Wide.Tr := Nat.rec C.t0 (fun t _ => Nat.rec C.t1 (fun _ _ => C.t2) t) t
noncomputable def pairOk (C : Tammes.Big.Cls) (k a b : Nat) : Bool :=
  let h := Nat.land (Nat.shiftRight k (nat_lit 21)) (nat_lit 3)
  Nat.beq (Tammes.Big.ent (tb C (Nat.land (Nat.shiftRight k (nat_lit 23)) (nat_lit 3))) (Nat.shiftLeft (Nat.land (Nat.shiftRight k (nat_lit 25)) (nat_lit 3)) (nat_lit 2)) (Nat.add (nat_lit 224) (Nat.mul (nat_lit 8) h)) (Nat.mul (nat_lit 8) (w5 k (Nat.add h (nat_lit 4))))) (Nat.lor a (Nat.shiftLeft b (nat_lit 32)))
noncomputable def dictOk (C : Tammes.Big.Cls) (d : Tr) (i0 n : Nat) : Bool := Nat.rec true (fun i r => and (pairOk C (Nat.land (Nat.shiftRight d.a (Nat.mul (nat_lit 32) (Nat.add i0 i))) F) (Nat.land (Nat.shiftRight d.b (Nat.mul (nat_lit 32) (Nat.add i0 i))) F) (Nat.land (Nat.shiftRight d.c (Nat.mul (nat_lit 32) (Nat.add i0 i))) F)) r) n
def clr (w : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.shiftRight w (nat_lit 8)) (nat_lit 8)) (nat_lit 1)
end Tammes.Lane.Raw


namespace Tammes.Lane
open Lean Elab Tactic Meta in
/-- the two sides are compared by the kernel only -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let some (_, _, b) := (← instantiateMVars (← g.getType)).eq? | throwError "no equation"
  g.assign (← mkEqRefl b)
/-- the copy is the same function -/
theorem raw_chk : @Raw.chk = @chk := by kernel_rfl
theorem raw_dict : @Raw.dictOk = @dictOk := by kernel_rfl
end Tammes.Lane
