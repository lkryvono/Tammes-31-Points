module
public import Tammes.BigCheck
public import Tammes.BiggKernel

/-! # The search checker for degrees 4 to 8 (one more vertex, closed from the start, may have degree 9)

As `Tammes/BiggKernel.lean` (32 labels, the same places and tokens), without slack conditions and tables. The code of the final degree 8 is `192 + 8 * 8 = 256`; the counter of the
vertices of degree 8 that are still to be found is the field of `w` at the bit 9512. A new vertex has room for 8 neighbours if a vertex of degree 8 is left, else for 7 if a vertex of
degree 7 is left, else for 6. Tokens: `0 + 8 hole + 512 corner`: third vertex; `1 + 8 (x - 1)`: all final degrees of `x`; `3 + 8 i`: the state is closed by the end `i`.
The meaning is proved in `Tammes/OctStep.lean`. -/

@[expose] public noncomputable section
namespace Tammes.Bigg.Oct
open Tammes.Wide
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local infixl:75 " <<' " => Nat.shiftLeft
/-- the field of `w` at bit `p` -/
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 2040
local notation "sel(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Ag) e t b
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b

/-! ## Final degrees -/

def split7 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := Bigg.opt w x d 248 9504 b hs (Bigg.opt w x d 256 9512 b hs r)
def split6 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := Bigg.opt w x d 240 9496 b hs (split7 w x d b hs r)
def split5 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := Bigg.opt w x d 232 9488 b hs (split6 w x d b hs r)
def split4 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag := Bigg.opt w x d 224 9480 b hs (split5 w x d b hs r)
def split0 (w x d b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.ble d 231, split4 w x d b hs r, sel(Nat.ble d 239, split5 w x d b hs r, sel(Nat.ble d 247, split6 w x d b hs r,
    sel(Nat.ble d 255, split7 w x d b hs r, Bigg.opt w x d 256 9512 b hs r))))
/-- All final degrees of `x`; no change if `x` is not a label or has its final degree. -/
def split (x w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, x) 0, sel(Nat.beq by(w, 8448 +' x) 0, Ag.cons w b hs r, split0 w x by(w, 8448 +' x) b hs r),
    Ag.cons w b hs r)

/-! ## The third vertex at a dart `a b` of a hole -/

/-- a new vertex with at most 6, 5 or 4 further neighbours -/
def E6 : Nat := 208 <<' 8448 +' 200 <<' 8704 +' 8 <<' 9216
def E5 : Nat := 208 <<' 8448 +' 208 <<' 8704 +' 8 <<' 9216
def E4 : Nat := 208 <<' 8448 +' 216 <<' 8704 +' 8 <<' 9216
def newE (w : Nat) : Nat := seln(Nat.beq by(w, 9512) 504, seln(Nat.beq by(w, 9504) 504, E4, E5), E6)
def kidN (M a b c R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.ble c M, Ag.cons (Wide.face w a b c +' Bigg.E1 <<' a +' Bigg.E1 <<' b +' newE w <<' c +' Bigg.E0) s
    (((R >>' 16) <<' 48 +' c <<' 32 +' a <<' 16 +' (l +' 16)) :: os) r, r)
/-- neither `a` nor `b` is full -/
def thrA (M a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  kidN M a b (Nat.land w 2040 +' 8) R l os w s (Bigg.kidF a b (Nat.land (R >>' 32) 65535) R l os w s
    (Bigg.mids a b R l os w s (Bigg.kidL a b (R >>' (l -' 16)) R l os w s r) ((l >>' 4) -' 4) 48))
def thr3 (M a b R l : Nat) (os : List Nat) (w s : Nat) (r : Ag) : Ag :=
  sel(Nat.beq by(w, 8704 +' b) 248,
    sel(Nat.beq by(w, 8704 +' a) 248, r, Bigg.kidF a b (Nat.land (R >>' 32) 65535) R l os w s r),
    sel(Nat.beq by(w, 8704 +' a) 248, Bigg.kidL a b (R >>' (l -' 16)) R l os w s r, thrA M a b R l os w s r))
/-- `e` is returned if the step does not apply -/
def thr2 (M R l : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  sel(Nat.ble 64 l, thr3 M (Nat.land R 65535) (Nat.land (R >>' 16) 65535) R l os w s r,
    sel(Nat.beq l 48, Bigg.fill (Nat.land R 65535) (Nat.land (R >>' 16) 65535) (R >>' 32) os w s r e, e))
def thr (M H p : Nat) (os : List Nat) (w s : Nat) (r e : Ag) : Ag :=
  thr2 M (rot p (H >>' 16) (Nat.land H 65535)) (Nat.land H 65535) os w s r e

/-! ## The loop: `M` is 8 times the number of vertices -/

def step (M : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (S w b : Nat) (hs : List Nat) (r : Ag) : Ag :=
  sel(Nat.beq (Nat.land S 7) 0,
    (fun i => thr M (nth i hs) (Nat.land (S >>' 4) 496) (del i hs) w b r (Ag.cons w b hs r)) (Nat.land (S >>' 3) 31),
    sel(Nat.beq (Nat.land S 7) 1, split (Nat.land S 248 +' 8) w b hs r, Bigg.fin M ok (Nat.land (S >>' 3) 1023) w b hs r))
def go (M : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (f : Nat) : Nat → Ag → Ag :=
  Nat.rec (motive := fun _ => Nat → Ag → Ag) (fun _ A => A) (fun _ ih S A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (S >>' 13) (step M ok S w b hs r)) A) f
def runs (M : Nat) (ok : Nat → Nat → Nat → List Nat → Bool) (L : List Nat) : Ag → Ag :=
  List.rec (motive := fun _ => Ag → Ag) (fun A => A) (fun S _ ih A =>
    Ag.rec (motive := fun _ => Ag) Ag.nil (fun w b hs r _ => ih (go M ok 200 S (Ag.cons w b hs r))) A) L

end Tammes.Bigg.Oct
