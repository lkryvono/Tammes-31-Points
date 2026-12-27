module

public import Tammes.StarHubK

/-! # A vertex of high degree, its neighbours and the labels outside, the kernel part (worker D), Init only

`Ow`: the word `w` of the hub (codes, degree minus 4), weights `m0`, `m` of the hub and of its neighbours, `me` of the three classes outside (degree at most 5, 6 and 7, the other vertex of degree 8),
the edges as in `Rw` (`W` from the hub, `Z` between the neighbours, `U` from the neighbours to the outside, all with transfers) and `X` between the classes outside (9 entries), the bounds `MC`,
`MO`, `MF` of the tiles with the hub or a neighbour (plus `2^40`, without the prices of the corners outside), the prices `q` of the corners of the three classes, and a list `C` of numbers of the
vertices outside of degree 4, 5, 6, 7, 8. `k` is the number of the classes (2 if there is no other vertex of degree 8). `outOK`: all tiles satisfy their bounds and the sum over all tiles is
impossible for each entry of `C`. Data of X4 (cert/work/x4/aux, outer8). -/

@[expose] public noncomputable section
namespace Tammes.StarK
open FaceK (force and2 all)
set_option linter.unusedVariables false

structure Ow where
  (k : Nat) (w : List Nat) (m0 : Nat) (m me W Z : List Nat) (U : List (List Nat)) (X MC MO : List Nat) (MF : List (List Nat)) (q : List Nat) (C : List (List Nat))
/-- three sides: at most `M - 2^40 - q` -/
def fq (L : List Bk) (a0 E0 a1 E1 a2 E2 M q : Nat) : Bool := and2 (Nat.ble q M) (force (Nat.sub M q) fun M => fc L a0 E0 a1 E1 a2 E2 M)
def Ow.x (r : Ow) (a b : Nat) : Nat := nth r.X (Nat.add (Nat.mul 3 a) b)
/-- the tiles at the hub and at its neighbour number `i` -/
def outFace (L : List Bk) (r : Ow) (d i : Nat) : Bool :=
  force (Nat.mod (Nat.add i 1) d) fun j => force (nth r.w i) fun n => force (nth r.m i) fun x => force (nth r.m j) fun y =>
  force (nth r.W i) fun A => force (nth r.Z i) fun B => force (rv (nth r.W j)) fun C =>
  and2 (fq L (Nat.add r.m0 x) A (Nat.add x y) B (Nat.add y r.m0) C (nth r.MC i) 0)
  (and2 (force (rv B) fun B => force (nth (nthL r.U i) n) fun A => force (rv (nth (nthL r.U j) 0)) fun C => force (nth r.MO i) fun M =>
      all r.k fun c => force (nth r.me c) fun z => fq L (Nat.add y x) B (Nat.add x z) A (Nat.add z y) C M (nth r.q c))
    (all n fun t => force (nth (nthL r.U i) t) fun A => force (rv (nth (nthL r.U i) (Nat.add t 1))) fun B => force (nth (nthL r.MF i) t) fun M =>
      all r.k fun a => all r.k fun b => or2 (Nat.ble 4 (Nat.add a b)) (force (nth r.me a) fun z => force (nth r.me b) fun z' => force (Nat.add (nth r.q a) (nth r.q b)) fun q =>
        fq L (Nat.add x z) A (Nat.add z z') (r.x a b) (Nat.add z' x) B M q)))
/-- the tiles outside, classes in the order of their numbers -/
def outExt (L : List Bk) (r : Ow) : Bool :=
  all r.k fun a => all r.k fun b => all r.k fun c => or2 (or2 (Nat.blt b a) (Nat.blt c b)) (or2 (Nat.ble 4 (Nat.add b c))
    (force (nth r.me a) fun x => force (nth r.me b) fun y => force (nth r.me c) fun z =>
      fq L (Nat.add x y) (r.x a b) (Nat.add y z) (r.x b c) (Nat.add z x) (r.x c a) 1099511627776 (Nat.add (nth r.q a) (Nat.add (nth r.q b) (nth r.q c)))))
def outSym (r : Ow) : Bool := all 3 fun a => all 3 fun b => and2 (Nat.beq (r.x a b) (r.x b a)) (Nat.blt (r.x a b) 4294967296)
/-- the sum for the numbers `c` of the vertices outside -/
def outSum (r : Ow) (d : Nat) (c : List Nat) : Bool :=
  force (nth c 0) fun a => force (nth c 1) fun b => force (nth c 2) fun e => force (nth c 3) fun f => force (nth c 4) fun g =>
  and2 (and2 (Nat.ble g 1) (or2 (Nat.beq g 0) (Nat.beq r.k 3)))
  (Nat.blt (Nat.add (Nat.mul 411774832291321479168 (Nat.add (Nat.add r.m0 (sumL r.m)) (Nat.add (Nat.mul (Nat.add a b) (nth r.me 0)) (Nat.add (Nat.mul (Nat.add e f) (nth r.me 1)) (Nat.mul g (nth r.me 2))))))
      (Nat.mul 1000000000000000 (Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF))))
    (Nat.mul 1000000000000000 (Nat.add (Nat.mul 1099511627776 (Nat.add (Nat.mul 2 d) (sumL r.w)))
      (Nat.add (Nat.mul (Nat.add (Nat.mul 4 a) (Nat.mul 5 b)) (nth r.q 0)) (Nat.add (Nat.mul (Nat.add (Nat.mul 6 e) (Nat.mul 7 f)) (nth r.q 1)) (Nat.mul (Nat.mul 8 g) (nth r.q 2)))))))
def ln (l : List (List Nat)) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l
def outOK (L : List Bk) (r : Ow) : Bool :=
  force (lng r.w) fun d =>
  and2 (and2 (Nat.ble 4 d) (and2 (and2 (Nat.beq (lng r.m) d) (and2 (Nat.ble 2 r.k) (Nat.ble r.k 3))) (and2 (Nat.beq (lng r.MC) d) (and2 (Nat.beq (lng r.MO) d) (Nat.beq (ln r.MF) d)))))
  (and2 (and2 (outSym r) (all d fun i => Nat.beq (lng (nthL r.MF i)) (nth r.w i)))
  (and2 (all d fun i => outFace L r d i) (and2 (outExt L r) (allL (outSum r d) r.C))))

end Tammes.StarK
