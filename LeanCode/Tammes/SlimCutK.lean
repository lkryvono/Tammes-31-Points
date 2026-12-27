import Tammes.SlimK

/-! # The test of a cut with a free choice of the two JOINT checks (worker A)

`cutSl` is `cutJ` of Tammes/JointCutK.lean with the checks for the kinds 3 and 4 as arguments (the fields and their order are the same, so the certificates stay as they are): in use they are the
written-out forms of `Sl.jointS` for the two grids. Kernel file: definitions only. Soundness: Tammes/SlimCuts.lean. -/

noncomputable section
namespace Tammes.Big.C
open StarK (Vl)
open Jn (Jc)

/-- a JOINT check with its tables: number of points, state, then the fields `nf FL R EN WL UL ET s LN CC H m YS r RR` -/
abbrev JChk := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
/-- a JOINT cut without its kind; `k = 0`: check `P`, otherwise `P'` -/
def cutSlj (P P' : JChk) (N k : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun nf d => pop d fun FL d => pop d fun R d => pop d fun EN d => pop d fun WL d => pop d fun UL d =>
  pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H d =>
  pop d fun m d => pop d fun YS d => pop d fun r d => pop d fun RR _ =>
  Nat.rec (motive := fun _ => Bool) (P N S nf FL R EN WL UL ET s LN CC H m YS r RR) (fun _ _ => P' N S nf FL R EN WL UL ET s LN CC H m YS r RR) k
/-- **the test of a cut**: kinds 0, 1, 2 of `cutK`, and JOINT (3: `P`, 4: `P'`) -/
def cutSl (P P' : JChk) (V : Vl) (N B : Nat) (G G' : Gr) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.blt k 3) (cutK V N B G G' d S) (cutSlj P P' N (Nat.sub k 3) e S)
end Tammes.Big.C
