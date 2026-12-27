import Tammes.BiggCutK

/-! # Kernel check of the cut ANGLE for the states of a search with degrees 4 to 8 and a hub of degree 8 or 9 (`Tammes.Bigg.Oct`)

The same check and the same formats as `Tammes.Big.C.L32.angle` (up to 32 labels), with a fifth slot for the degree 8: the quota `j + 4` for `j < 5`, `UL` with five entries of 66 bits, `ET` with
five of 48 bits. `t = 8`: all degrees are at most 8. `t = 9`: the label 1 has degree 9 (its code is that of the degree 8), and the test asks for its nine known faces.
Kernel file: definitions only. Soundness: Tammes/OctCuts.lean. Written by work/e/octcut/mk.py. -/

noncomputable section
namespace Tammes.Big.C.L32.O

def five (p : Nat → Bool) : Bool := an (p 0) (an (p 1) (an (p 2) (an (p 3) (p 4))))
def mx5 (f : Nat → Nat) : Nat := mx (f 0) (mx (f 1) (mx (f 2) (mx (f 3) (f 4))))
def sm5 (f : Nat → Nat) : Nat := Nat.add (f 0) (Nat.add (f 1) (Nat.add (f 2) (Nat.add (f 3) (f 4))))
/-- the degree of the vertex `x`, 0 if it is not assigned; `t` for the label 1 if `t` is not 8 -/
def dh (t S x : Nat) : Nat := ite (an (Nat.beq x 1) (Nat.blt 8 t)) t (dg S x)

/-- the quota `j + 4` counts for a vertex with `k` known neighbours -/
def al (S k j : Nat) : Bool := an (Nat.blt 0 (qu S j)) (Nat.ble k (Nat.add j 4))
/-- an open vertex: its slot; its number of faces is at most its degree -/
def vok (t : Nat) (G : Gr) (S c WL LN s x : Nat) : Bool :=
  force (dh t S x) fun d => force (bt c x) fun f => oor (an (Nat.blt 0 d) (Nat.beq f d))
    (an (slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463)) (ite (Nat.blt 0 d) (Nat.ble f d) (force (kn S x) fun k => five fun j => oor (ite (al S k j) false true) (Nat.ble f (Nat.add j 4)))))
/-- the term of a vertex plus `2^48`; `ET`: the prices of the quotas plus `2^47`, 48 bits each -/
def vb (t S c WL ET x : Nat) : Nat :=
  force (dh t S x) fun d => force (bt c x) fun f => force (lm WL x) fun L => ite (Nat.blt 0 d) (tl (Nat.sub d f) L 64)
    (force (kn S x) fun k => mx5 fun j => ite (al S k j) (Nat.sub (tl (Nat.sub (Nat.add j 4) f) L 96) (fd ET (Nat.mul 48 j) 281474976710655)) 0)
/-- the term of an unseen vertex plus `2^48` -/
def ub (S UL ET : Nat) : Nat :=
  mx5 fun j => ite (Nat.blt 0 (qu S j)) (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655)) 0
/-- `N` vertices; `nf` faces `FL` (10 bits code, 48 bits bound); `R` records `EN` of 107 bits with the code in 10 bits; weights and prices `WL`, unseen `UL` (five entries of 66 bits); `ET` (five of 48 bits); lines `0 … s`; `CC`, `H` -/
def angle (t : Nat) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H : Nat) : Bool :=
  force (nn S) fun n => pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (Nat.add G.a.AL G.b.AL) fun K0 => force (Nat.add G.b.AL G.c.AL) fun K1 => force (Nat.add G.c.AL G.a.AL) fun K2 =>
  force (Nat.shiftLeft (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) 3531) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => face G hi K0 K1 K2 D EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi K0 K1 K2 LN s CC H) <|
  an (oor (Nat.ble N n) (five fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (oor (Nat.beq t 8) (an (Nat.blt 0 n) (an (Nat.blt 0 (dg S 1)) (Nat.beq (bt c 1) 9)))) <|
  an (all n fun i => vok t G S c WL LN s (Nat.add i 1)) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u =>
  Nat.blt
    (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.add (Nat.mul H Rr) (Nat.add (sm5 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655))
      (Nat.add (sm n fun i => vb t S c WL ET (Nat.add i 1)) (Nat.add (Nat.mul u (ub S UL ET)) (tp (sm n fun i => wt WL (Nat.add i 1))))))))
    (Nat.add (Nat.mul 70368744177664 nf) (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm5 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u)))))

/-- a cut: the first number 1: ANGLE with the grid `G`, 2: with the grid `G'`; the other numbers as in `cutK` -/
def cutO (t N : Nat) (G G' : Gr) (d : List Nat) (w : Nat) : Bool :=
  force (Nat.shiftRight w 3) fun S =>
  pop d fun k d => pop d fun nf d => pop d fun FL d => pop d fun r d => pop d fun e d => pop d fun a d => pop d fun b d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H _ =>
  Nat.rec (motive := fun _ => Bool) false (fun k _ => Nat.rec (motive := fun _ => Bool) (angle t G N S nf FL r e a b ET s LN CC H) (fun _ _ => angle t G' N S nf FL r e a b ET s LN CC H) k) k
end Tammes.Big.C.L32.O
