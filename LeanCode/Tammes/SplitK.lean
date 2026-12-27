module

public import Tammes.CertBoxK

/-! # The case distinction in chains of boxes, Init only (worker B)

`splitBK` is word for word the test `splitB` of `Tammes/CertSplit.lean` (worker F). That file imports Mathlib, so a module with kernel checks of `splitB` holds 30,000 open
files and only four of them run on a node; with this copy the kernel checks of a tree need no Mathlib. `Tammes/SplitL.lean` proves that both are the same. -/

@[expose] public section
namespace Tammes.CertK
open FaceK (force and2)
noncomputable def splitBK (N n F : Nat) (A : List Nat) (X u v s cut Xa Xo : Nat) : Bool :=
  and2 (and2 (labOK N n F) (and2 (Nat.blt cut 4096) (and2 (Nat.blt u N) (and2 (Nat.blt v N) (dartF u v n F)))))
    (force (fld X (ix u v)) fun f =>
     force (Bool.rec (motive := fun _ => Nat) (high f cut) (low f cut) (Nat.beq s 1)) fun r =>
     force (Bool.rec (motive := fun _ => Nat) (low f cut) (high f cut) (Nat.beq s 1)) fun e =>
     and2 (Nat.beq (putO X n F u v r A) Xa) (Nat.beq (put X (ix u v) e) Xo))
end Tammes.CertK
end
