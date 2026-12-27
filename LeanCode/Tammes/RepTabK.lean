module
public import Tammes.RepKernel

/-! # The table of the rule of the representative: the test in five parts

`tabRs T X d b p`: the words with 7 letters whose first letter is `p`; `tabRb`: the words with 4 to 6 letters and the bounds. Each part is one evaluation of the kernel. -/

@[expose] public noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.WideW
set_option linter.unusedVariables false

/-- the test of one word, as in `tabRn` -/
def tabRw (T : Tr) (X : Wide.Cls) (d b n q q' h : Nat) (l : List Nat) (a i : Nat) : Bool :=
  force (rget T (Nat.add q a)) fun e => and (Nat.beq e (rget T (Nat.add q (rot4 q' a)))) (and (Nat.beq e (rget T (Nat.add q (nm4 l))))
    (force (ent3 X.t h (Nat.mul 8 i)) fun x => over X.B x (force (cntd d l) fun k => Nat.beq e (enc3 (Nat.mul b x) k))))
def tabRs (T : Tr) (X : Wide.Cls) (d b p : Nat) : Bool := allw (tabRw T X d b 7 16384 4096 248) 6 [p] (Nat.sub p 4) (Nat.sub p 3)
def tabRb (T : Tr) (X : Wide.Cls) (d b : Nat) : Bool :=
  and (Nat.beq (rget T 1) 0) (and (Nat.ble (Nat.mul b X.B) 0xffffff) (and (tabRn T X d b 4) (and (tabRn T X d b 5) (tabRn T X d b 6))))

end Tammes.Big.Rep
