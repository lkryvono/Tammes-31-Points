import Tammes.BigCutK

/-! # Kernel check of the cut JOINT for a state of the search (worker E; method of X1, cert/work/x1/turbo/cuts/JOINT.md)

PACK and ANGLE together (`Tammes.Cut.joint`). State and record of ANGLE as in Tammes/BigCutK.lean; in addition `YS`: 16 bits for each vertex, the amount of its star; `RR`: `r ≤ 8` rings of
32 bits: centre 5, first neighbour 5, amount 16; `m`: the amount of the star of an unseen vertex, `K = 3 m` the largest load of an unknown face. The coefficients of the sides of the known
faces are at the scale `S`, the terms of the vertices at the scale `o S`, the scale of the prices. The stored bound of a known face: lane maximum - `b f` + `2^46`, `f` its load. -/

noncomputable section
namespace Tammes.Big.C.Jn
open Tammes.StarK (Vl f64 f40)

/-- `o S`, `o q`, `o b`: the parameters of the prices; `B`: the budget -/
structure Jc where
  (o S q b B : Nat)

/-! ## The loads -/
/-- the amount of the star of `x` -/
def ya (YS x : Nat) : Nat := fd YS (Nat.mul 16 x) 65535
/-- the ring `i` -/
def rng {α : Type} (S RR i : Nat) (k : Nat → Nat → List Nat → α) : α :=
  force (fd RR (Nat.mul 32 i) 4294967295) fun e => force (Nat.land e 31) fun x => force (fd e 5 31) fun y => force (fd e 10 65535) fun a => k a x (ring S x (dg S x) y)
def rngOK (S n RR i : Nat) : Bool := rng S RR i fun _ x L => an (an (idk n x) (Nat.blt 0 (dg S x))) (rngK S n x L)
/-- lane `x` of 192 bits: the amounts of the rings with the vertex `x`, 24 bits for each ring -/
def rlm (S RR r : Nat) : Nat := sm r fun i => rng S RR i fun a x L => Nat.shiftLeft (Nat.mul a (ms 192 (List.cons x L))) (Nat.mul 24 i)
def rl (RL x : Nat) : Nat := fd RL (Nat.mul 192 x) 6277101735386680763835789423207666416102355444464034512895
/-- the sum of the fields of a lane -/
def su (A : Nat) : Nat := Nat.mod A 16777215
/-- the load of the edge `u v`: `p q` the stars, `P Q` the rings of its ends; `K` if one of its faces is not known -/
def ld (D u v p q P Q K : Nat) : Nat :=
  ite (an (bit D (Nat.add (Nat.mul 32 u) v)) (bit D (Nat.add (Nat.mul 32 v) u))) (Nat.add (Nat.add p q) (su (Nat.lor P Q))) K

/-! ## The known faces -/
/-- `g + (p - n) T`, by the sign with the table `U` or `L` -/
def ad (p n U L g : Nat) : Nat := ite (Nat.ble n p) (Nat.add g (Nat.mul (Nat.sub p n) U)) (Nat.add g (Nat.mul (Nat.sub n p) L))
def df (p n : Nat) : Nat := Nat.add (Nat.sub p n) (Nat.sub n p)
/-- one side: `u v` the weights of its ends, `f` the load of the face, `e` of the edge -/
def jside (S q K : Nat) (T : Sd) (o : Bool) (E u v f e g s : Nat) (k : Nat → Nat → Bool) : Bool :=
  rec4 E fun a b c t => an (oor (ite o false true) (nneg a b c)) <|
  force (Nat.mul S (Nat.add a (Nat.mul 2 f))) fun pa => force (Nat.mul S (Nat.add (Nat.add u v) (Nat.mul 2 K))) fun na =>
  force (Nat.mul S (pos b)) fun pb => force (Nat.mul S (neg b)) fun nb =>
  force (Nat.add (Nat.mul S (pos c)) (Nat.mul q e)) fun pc => force (Nat.add (Nat.mul S (neg c)) (Nat.mul q f)) fun nc =>
  force (Nat.mul S (pos t)) fun pt => force (Nat.mul S (neg t)) fun nt =>
  k (ad pt nt (ite o T.XU T.XL) (ite o T.XL T.XU) (ad pc nc T.QU T.QL (ad pb nb T.NU T.NL (ad pa na T.AU T.AL g))))
    (Nat.add s (Nat.add (df pa na) (Nat.add (df pb nb) (Nat.add (df pc nc) (df pt nt)))))
/-- a known face with the stored bound `M` -/
def jface (J : Jc) (G : Gr) (hi D EM CC WL YS RL K M x y z : Nat) : Bool :=
  force (wt WL x) fun u => force (wt WL y) fun v => force (wt WL z) fun w =>
  force (ya YS x) fun p => force (ya YS y) fun q => force (ya YS z) fun r =>
  force (rl RL x) fun P => force (rl RL y) fun Q => force (rl RL z) fun R =>
  force (Nat.add (Nat.add p (Nat.add q r)) (su (Nat.lor P (Nat.lor Q R)))) fun f =>
  force (ld D x y p q P Q K) fun e1 => force (ld D y z q r Q R K) fun e2 => force (ld D z x r p R P K) fun e3 =>
  force (er D EM CC x y) fun E1 => force (er D EM CC y z) fun E2 => force (er D EM CC z x) fun E3 =>
  jside J.S J.q K G.a true E1 u v f e1 0 0 fun g s => jside J.S J.q K G.b (Nat.blt y z) E2 v w f e2 g s fun g s => jside J.S J.q K G.c false E3 w u f e3 g s fun g s =>
  force s fun s => le G.one hi g (Nat.add M (Nat.mul J.b f)) s

/-! ## The vertices -/
/-- the load of an open vertex -/
def jok (S c YS RL m x : Nat) : Bool := oor (cl S c x) (Nat.ble (Nat.add (ya YS x) (su (rl RL x))) m)
/-- the term of a vertex plus `2^48 S0`; `vb` with the price of its star -/
def jvb (V : Vl) (S0 S c WL ET YS x : Nat) : Nat :=
  force (dg S x) fun d => force (bt c x) fun f => force (lm WL x) fun L => force (ya YS x) fun y =>
    ite (Nat.blt 0 d) (Nat.sub (Nat.mul S0 (tl (Nat.sub d f) L 64)) (Nat.mul y (f64 V.L (Nat.sub d 4))))
      (force (kn S x) fun k => mx4 fun j => ite (al S k j)
        (Nat.sub (Nat.mul S0 (Nat.sub (tl (Nat.sub (Nat.add j 4) f) L 96) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul y (f64 V.L j))) 0)
/-- the term of an unseen vertex plus `2^48 S0` -/
def jub (V : Vl) (S0 S UL ET m : Nat) : Nat :=
  mx4 fun j => ite (Nat.blt 0 (qu S j))
    (Nat.sub (Nat.mul S0 (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul m (f64 V.L j))) 0
/-- the prices of the rings -/
def rpr (V : Vl) (S RR r : Nat) : Nat := sm r fun i => rng S RR i fun a x L => Nat.mul a (f40 (V.R (Nat.sub (dg S x) 4)) (codL S L))

/-- **The check JOINT**: the arguments of `angle`, then the amounts -/
def joint (V : Vl) (J : Jc) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H m YS r RR : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble r 8) <| an (all r fun i => rngOK S n RR i) <| pas S FL 58 nf fun D c =>
  force (Nat.shiftLeft G.one 47) fun hi => force (rlm S RR r) fun RL => force (Nat.mul 3 m) fun K =>
  force (sm R fun i => force (fd EN (Nat.mul 117 i) 166153499473114484112975882535043071) fun e => Nat.shiftLeft (Nat.land e 162259276829213363391578010288127) (Nat.mul 107 (Nat.shiftRight e 107))) fun EM =>
  an (all nf fun i => fa S FL 58 i fun x y z => jface J G hi D EM CC WL YS RL K (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) x y z) <|
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (all n fun i => vok G S c WL LN s (Nat.add i 1)) <|
  an (all n fun i => jok S c YS RL m (Nat.add i 1)) <|
  an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u => force (Nat.mul J.o J.S) fun S0 =>
  Nat.blt
    (Nat.add (Nat.mul J.o (Nat.add (sm nf fun i => fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (Nat.mul nf (Nat.mul J.b K)))) (Nat.add (Nat.mul K J.B)
      (Nat.add (Nat.mul S0 (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655)) (tp (sm n fun i => wt WL (Nat.add i 1))))))
        (Nat.add (sm n fun i => jvb V S0 S c WL ET YS (Nat.add i 1)) (Nat.mul u (jub V S0 S UL ET m))))))
    (Nat.add (Nat.mul J.o (Nat.mul 70368744177664 nf)) (Nat.add
      (Nat.mul S0 (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u))))) (rpr V S RR r)))
end Tammes.Big.C.Jn
