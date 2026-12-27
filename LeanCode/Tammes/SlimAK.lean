import Tammes.SlimCutK

/-! # ANGLE with all known faces at once, and the test of a cut with free choice of its checks (worker A), Init only

`angleS` is `angle` of Tammes/BigCutK.lean with the known faces checked by `faces` of Tammes/SlimK.lean without any amounts; the fields and their order are the same, so the certificates stay as they are.
`cutSk`: the test of a cut with the checks for ANGLE (kinds 1 and 2) and JOINT (kinds 3 and 4) as arguments. Soundness: Tammes/SlimAng.lean, Tammes/SlimAcuts.lean. -/

noncomputable section
namespace Tammes.Big.C.Sl
open Jn (Jc)
/-- the constants of JOINT without prices -/
def Ja : Jc := ⟨1, 1, 0, 0, 0⟩
/-- **The check ANGLE**, the arguments of `angle`, all known faces at once -/
def angleS (g : Nat) (C : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) (Q : Ct) (G : Gr) (N S nf FL R EN WL UL ET s LN CC H : Nat) : Bool :=
  force (nn S) fun n => an (Nat.ble (Nat.add nf 4) (Nat.mul 2 N)) <|
  faces g ⟨1, 1, 0, 0, 0⟩ C Q S FL nf EN CC WL 0 0 0 0 fun c sM =>
  force (Nat.shiftLeft G.one 47) fun hi =>
  an (out G hi (Nat.add G.a.AL G.b.AL) (Nat.add G.b.AL G.c.AL) (Nat.add G.c.AL G.a.AL) LN s CC H) <|
  an (oor (Nat.ble N n) (four fun j => oor (Nat.beq (qu S j) 0) (slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463)))) <|
  an (all n fun i => vok G S c WL LN s (Nat.add i 1)) <|
  force (Nat.sub (Nat.mul 2 N) (Nat.add nf 4)) fun Rr => force (Nat.sub N n) fun u =>
  Nat.blt
    (Nat.add sM (Nat.add (Nat.mul H Rr) (Nat.add (sm4 fun j => Nat.mul (qu S j) (fd ET (Nat.mul 48 j) 281474976710655))
      (Nat.add (sm n fun i => vb S c WL ET (Nat.add i 1)) (Nat.add (Nat.mul u (ub S UL ET)) (tp (sm n fun i => wt WL (Nat.add i 1))))))))
    (Nat.add (Nat.mul 70368744177664 nf) (Nat.add (Nat.mul 13194139533312 Rr) (Nat.add (Nat.mul 140737488355328 (sm4 fun j => qu S j)) (Nat.mul 281474976710656 (Nat.add n u)))))
end Tammes.Big.C.Sl

namespace Tammes.Big.C
open StarK (Vl)
/-- an ANGLE check with its tables: number of points, state, then the fields `nf FL R EN WL UL ET s LN CC H` -/
abbrev AChk := Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
/-- `cutK` with two checks for ANGLE -/
def cutSa (A A' : AChk) (V : Vl) (N B : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k d => pop d fun nf d => pop d fun FL d => pop d fun r d => pop d fun e d => pop d fun a d => pop d fun b d =>
  Nat.rec (motive := fun _ => Bool) (pack V B S nf FL r e a b)
    (fun k _ => pop d fun ET d => pop d fun s d => pop d fun LN d => pop d fun CC d => pop d fun H _ =>
      Nat.rec (motive := fun _ => Bool) (A N S nf FL r e a b ET s LN CC H) (fun _ _ => A' N S nf FL r e a b ET s LN CC H) k) k
/-- **the test of a cut**: 0: PACK, 1: `A`, 2: `A'`, 3: `P`, 4: `P'` -/
def cutSk (A A' : AChk) (P P' : JChk) (V : Vl) (N B : Nat) (d : List Nat) (S : Nat) : Bool :=
  pop d fun k e => force k fun k => ite (Nat.blt k 3) (cutSa A A' V N B d S) (cutSlj P P' N (Nat.sub k 3) e S)
end Tammes.Big.C
