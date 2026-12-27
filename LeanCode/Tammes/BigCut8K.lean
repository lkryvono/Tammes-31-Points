import Tammes.BigCutK

/-! # Kernel check of the cut ANGLE for a triangulation with one vertex of degree 8 (up to 31 labels)

The search starts at the vertex of degree 8: it has the label 1, its degree is stored as 7, and all its eight faces are known. `angle8` is `angle` of Tammes/BigCutK.lean, but for the label 1 the
test asks for eight known faces, so this vertex is closed. All other vertices have degrees 4 to 7. -/

noncomputable section
namespace Tammes.Big.C

/-- as `angle`; the label 1 has eight known faces -/
def angle8 (G : Gr) (N S nf FL R EN WL UL ET s LN CC H : Nat) : Bool :=
  force (nn S) fun n => pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add G.a.AL G.b.AL) fun K0 => force (Nat.add G.b.AL G.c.AL) fun K1 => force (Nat.add G.c.AL G.a.AL) fun K2 =>
  force (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => face G hi K0 K1 K2 D EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi K0 K1 K2 LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (an (Nat.blt 0 n) (an (Nat.blt 0 (dg S 1)) (Nat.beq (bt c 1) 8))) <|
  an (all n fun i => oor (Nat.beq i 0) (vok G S c WL LN s (Nat.add i 1))) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u =>
  Nat.blt
    (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655))
      (Nat.add (sm n fun i => vb S c WL ET (Nat.add i 1)) (Nat.add (Nat.mul u (ub S UL ET)) (tp (sm n fun i => wt WL (Nat.add i 1))))))))
    (Nat.add (Nat.mul 70368744177664 nf) (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u)))))

/-- a cut of a root of degree 8: `d` = 1 (grid `G`) or another number (grid `G'`), then as in `cutK`; no PACK -/
def cutK8 (N : Nat) (G G' : Gr) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k d => pop d fun nf d => pop d fun FL d => pop d fun r d => pop d fun e d => pop d fun a d => pop d fun b d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H _ =>
  Nat.rec (motive := fun _ => Bool) false (fun k _ => Nat.rec (motive := fun _ => Bool) (angle8 G N S nf FL r e a b ET s LN CC H) (fun _ _ => angle8 G' N S nf FL r e a b ET s LN CC H) k) k
end Tammes.Big.C
