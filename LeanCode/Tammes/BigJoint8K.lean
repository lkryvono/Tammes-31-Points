import Tammes.JointCutK
import Tammes.BigCut8K

/-! # Kernel check of the cuts ANGLE and JOINT for a triangulation with one vertex of degree 8 (worker C)

The search starts at the vertex of degree 8: it has the label 1, its degree is stored as 7, and all its eight faces are known (as in Tammes/BigCut8K.lean). `joint8` is `joint` of
Tammes/JointK.lean, but the label 1 has eight known faces, its star has the amount 0, and it lies in no ring. `cutJ8`: the kinds 1, 2 (ANGLE, as in `cutK8`) and 3, 4 (JOINT) of `cutJ`. -/

noncomputable section
namespace Tammes.Big.C.Jn
open Tammes.StarK (Vl f64 f40)

/-- no entry is 0 or 1 -/
def no1 (L : List Nat) : Bool := List.rec (motive := fun _ => Bool) true (fun y _ r => an (Nat.blt 1 y) r) L
/-- as `joint`; the label 1 has eight known faces, no amount, and lies in no ring -/
def joint8 (V : Vl) (J : Jc) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H m YS r RR : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble r 8) <| an (all r fun i => an (rngOK S n RR i) (rng S RR i fun _ x L => no1 (List.cons x L))) <| pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (rlm S RR r) fun RL => force (Nat.mul 3 m) fun K =>
  force (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => jface J G hi D EM CC WL YS RL K (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (an (Nat.blt 0 n) (an (Nat.blt 0 (dg S 1)) (an (Nat.beq (bt c 1) 8) (Nat.beq (ya YS 1) 0)))) <|
  an (all n fun i => oor (Nat.beq i 0) (an (vok G S c WL LN s (Nat.add i 1)) (jok S c YS RL m (Nat.add i 1)))) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u => force (Nat.mul J.o J.S) fun S0 =>
  Nat.blt
    (Nat.add (Nat.mul J.o (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.mul nf (Nat.mul J.b K)))) (Nat.add (Nat.mul K J.B)
      (Nat.add (Nat.mul S0 (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655)) (tp (sm n fun i => wt WL (Nat.add i 1))))))
        (Nat.add (sm n fun i => jvb V S0 S c WL ET YS (Nat.add i 1)) (Nat.mul u (jub V S0 S UL ET m))))))
    (Nat.add (Nat.mul J.o (Nat.mul 70368744177664 nf)) (Nat.add
      (Nat.mul S0 (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u))))) (rpr V S RR r)))
end Tammes.Big.C.Jn

namespace Tammes.Big.C
open StarK (Vl)
open Jn (Jc)
/-- a JOINT cut without its kind; `k = 0`: grid `G`, otherwise `G'` -/
def cutJj8 (V : Vl) (J : Jc) (N : Nat) (G G' : Gr) (k : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun nf d => pop d fun FL d => pop d fun R d => pop d fun EN d => pop d fun WL d => pop d fun UL d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H d =>
  pop d fun m d => pop d fun YS d => pop d fun r d => pop d fun RR _ =>
  Nat.rec (motive := fun _ => Bool) (Jn.joint8 V J G N S nf FL R EN WL UL ET s LN CC H m YS r RR) (fun _ _ => Jn.joint8 V J G' N S nf FL R EN WL UL ET s LN CC H m YS r RR) k
/-- **the test of a cut in the search from a vertex of degree 8**: kinds 1, 2 of `cutK8`, and JOINT (3: grid `G`, 4: grid `G'`) -/
def cutJ8 (V : Vl) (J : Jc) (N : Nat) (G G' : Gr) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.blt k 3) (cutK8 N G G' d S) (cutJj8 V J N G G' (Nat.sub k 3) e S)
end Tammes.Big.C
