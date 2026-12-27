import Tammes.JointK

/-! # The test of a cut with three kinds: PACK, ANGLE, JOINT (worker E)

A cut is a list of numbers whose head is its kind: 0 PACK, 1 and 2 ANGLE with the first and the second grid (these are the lists of `cutK`, unchanged), 3 and 4 JOINT with the first and the
second grid. Fields of JOINT after the kind: `nf FL R EN WL UL ET s LN CC H` as in ANGLE, then `m YS r RR` (`D = 3m`, the amounts at the known vertices, the number of rings, the rings).
The numbers belonging to the table (`o S q b B`) are in `J`; `V` is the full table of the stars, the same for PACK and JOINT. Kernel file: definitions only. Soundness: Tammes/JointCuts.lean. -/

noncomputable section
namespace Tammes.Big.C
open StarK (Vl)
open Jn (Jc joint)

/-- a JOINT cut without its kind; `k = 0`: grid `G`, otherwise `G'` -/
def cutJj (V : Vl) (J : Jc) (N : Nat) (G G' : Gr) (k : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun nf d => pop d fun FL d => pop d fun R d => pop d fun EN d => pop d fun WL d => pop d fun UL d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H d =>
  pop d fun m d => pop d fun YS d => pop d fun r d => pop d fun RR _ =>
  Nat.rec (motive := fun _ => Bool) (joint V J G N S nf FL R EN WL UL ET s LN CC H m YS r RR) (fun _ _ => joint V J G' N S nf FL R EN WL UL ET s LN CC H m YS r RR) k
/-- **the test of a cut**: kinds 0, 1, 2 of `cutK`, and JOINT (3: grid `G`, 4: grid `G'`) -/
def cutJ (V : Vl) (J : Jc) (N : Nat) (G G' : Gr) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.blt k 3) (cutK V N J.B G G' d S) (cutJj V J N G G' (Nat.sub k 3) e S)
end Tammes.Big.C
