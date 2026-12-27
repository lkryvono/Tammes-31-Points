import Tammes.SlimK
import Tammes.CertKernel

/-! # The tables of the check JOINT with all known faces at once (definitions)

`tabs m B`: the numbers of the parts `0 … m`; `B`: the levels of the grid in blocks of at most `g`. -/

noncomputable section
namespace Tammes.Big.C.Sl
open CertK (up lw)

/-- the numbers `f r` of the levels `r` in `L`, 50 bits each, first level lowest -/
def pkL (f : Nat → Nat) (L : List Nat) : Nat := L.foldr (fun r a => f r + 1125899906842624 * a) 0
def tb (L : List Nat) (i : Nat) : T8 :=
  ⟨pkL (fun r => up 0 r i) L, pkL (fun r => lw 1 r i) L, pkL (fun r => up 4 r i) L, pkL (fun r => lw 5 r i) L, pkL (fun r => up 6 r i) L, pkL (fun r => lw 7 r i) L,
    pkL (fun r => up 2 r i) L, pkL (fun r => lw 3 r i) L⟩
def tabs (m : Nat) (B : List (List Nat)) : List (List T8) := (List.range (m + 1)).map fun i => B.map fun L => tb L i
/-- the constants -/
def Q0 : Ct where
  m0 := sm 1024 fun p => Nat.mul (ite (an (bit p 0) (Nat.beq (Nat.land (Nat.shiftRight p 5) 1) 0)) 255 0) (pw (Nat.mul 8 p))
  m1 := sm 1024 fun p => Nat.mul (ite (an (bit p 1) (Nat.beq (Nat.land (Nat.shiftRight p 6) 1) 0)) 255 0) (pw (Nat.mul 8 p))
  m2 := sm 1024 fun p => Nat.mul (ite (an (bit p 2) (Nat.beq (Nat.land (Nat.shiftRight p 7) 1) 0)) 255 0) (pw (Nat.mul 8 p))
  m3 := sm 1024 fun p => Nat.mul (ite (an (bit p 3) (Nat.beq (Nat.land (Nat.shiftRight p 8) 1) 0)) 255 0) (pw (Nat.mul 8 p))
  m4 := sm 1024 fun p => Nat.mul (ite (an (bit p 4) (Nat.beq (Nat.land (Nat.shiftRight p 9) 1) 0)) 255 0) (pw (Nat.mul 8 p))
  ob := on 8 1024
  ut := sm 1024 fun p => Nat.mul (ite (Nat.blt (Nat.land p 31) (Nat.shiftRight p 5)) 1 0) (pw (Nat.mul 8 p))
  r107 := Nat.mul (on 117 127) (Nat.sub (pw 107) 1)
  r1 := Nat.shiftLeft (on 117 127) 107
  num := sm 32 fun x => Nat.mul x (pw (Nat.add (Nat.mul 64 x) 56))
end Tammes.Big.C.Sl
