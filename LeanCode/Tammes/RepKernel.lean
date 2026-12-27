module
public import Tammes.BigTabK

/-! # The rule of the representative, kernel functions

The search starts at a chosen vertex, the root (label 1), and at a chosen neighbour (label 2). The same triangulation is found from other roots, other first neighbours and in the
other orientation. Among all these oriented stars one is the first in a fixed order (more neighbours with the degree of the root; smaller word of degrees; smaller
degrees opposite the edges of the star). A state is closed when another oriented star comes earlier. `rep` tests this with a witness `z`:

* bits 0-2: 7; bits 3-7: the centre `y`; bits 8-12: its first neighbour `u`; bit 13: orientation (0: as at the root); from bit 16 on: bytes `8 q` of neighbours `q` of the
  root that are not neighbours of `y`, in rising order, 0 at the end.

State numbers and addresses as in Tammes/BigKernel.lean. `T`: table with one entry for each word of degrees; `a = 4 ^ h +` number of the word with 4 letters; the entry has
the bits 0-23 `b p / k`, 24-47 `b p`, from 48 on `256 + k`, where `p` is the price of the star in the first plain table, `b` the number of vertices with the degree of the root,
`k` the number of neighbours with this degree; 0 for impossible words. `D = 192 + 8 d`, `d`: degree of the root. The meaning is proved in Tammes/RepRead.lean and Tammes/RepSound.lean. -/

@[expose] public noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.WideW
set_option linter.unusedVariables false

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:75 " >>' " => Nat.shiftRight
local notation "by(" w ", " p ")" => Nat.land (Nat.shiftRight w p) 255
local notation "seln(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Nat) e t b
local notation "selb(" b ", " t ", " e ")" => Bool.rec (motive := fun _ => Bool) e t b

/-! ## Stars -/

/-- the bytes 1 to 31: the final degrees -/
def low0 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00
def rget (T : Tr) (a : Nat) : Nat := Nat.land (T.get (a >>' 10) >>' (64 *' Nat.mod a 1024)) 0xffffffffffffffff

/-- the neighbour of `y` after `x`, in the orientation `g` -/
def nxt (w y g x : Nat) : Nat := seln(Nat.beq g 0, by(w, 32 *' y +' x), by(w, 32 *' x +' y))
/-- the word of the star `y` with `n` letters, read from `x` in the orientation `g`, as a number; the last step has to end at `e` -/
def num (w L y g e : Nat) (K : Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun x a => selb(Nat.beq x e, K a, false))
    (fun _ ih x a => selb(Nat.beq by(L, x) 0, false, ih (nxt w y g x) (4 *' a +' (by(L, x) >>' 3) -' 28))) n
/-- the same from the row `R` of the centre, without the last test -/
def wr (L R : Nat) (K : Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ a => K a)
    (fun _ ih x a => selb(Nat.beq by(L, x) 0, false, ih by(R, x) (4 *' a +' (by(L, x) >>' 3) -' 28))) n
/-- hands on `s` plus the weight of the star `v`, read from its neighbour `u` -/
def addL (T : Tr) (w L v u s : Nat) (K : Nat → Bool) : Bool :=
  wr L (Nat.land (w >>' (32 *' v)) low) (fun a => selb(Nat.beq (rget T a) 0, false, K (s +' Nat.land (rget T a) 0xffffff))) ((by(L, v) >>' 3) -' 24) u 1

/-! ## Two sums -/

/-- `s` plus the weights of `n` successive neighbours of `y` that have not the degree of the root and are not known as neighbours of the root; `R`: row of `y` -/
def left (T : Tr) (w L D y R : Nat) (K : Nat → Bool) (n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ s => K s)
    (fun _ ih x s => selb(Nat.beq by(L, x) D, ih by(R, x) s, selb(Nat.beq by(w, 256 +' x) 0, addL T w L x y s (ih by(R, x)), ih by(R, x) s))) n
/-- `s` plus the weights of the listed neighbours of the root that have another degree and are not neighbours of `y` -/
def right (T : Tr) (w L D y : Nat) (K : Nat → Bool) (n : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun _ _ s => K s)
    (fun _ ih Q p s => selb(Nat.beq (Nat.land Q 248) 0, K s, selb(Nat.ble (Nat.land Q 248) p, false, selb(Nat.beq by(L, Nat.land Q 248) D, false,
      selb(Nat.beq by(w, 256 +' Nat.land Q 248) 0, false, selb(Nat.beq by(w, 32 *' y +' Nat.land Q 248) 0, addL T w L (Nat.land Q 248) 8 s (ih (Q >>' 8) (Nat.land Q 248)), false)))))) n

/-! ## The order -/

/-- degree opposite the edge `x`, `t` of the star, `t` after `x` in the orientation `g` -/
def opp (w L g x t : Nat) : Nat := by(L, seln(Nat.beq g 0, by(w, 32 *' t +' x), by(w, 32 *' x +' t)))
/-- the first of `n` opposite degrees that differs is smaller at `y` than at the root -/
def ahead (w L y g n : Nat) : Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => false)
    (fun _ ih x z => selb(Nat.beq (nxt w y g x) 0, false, selb(Nat.beq (nxt w 8 0 z) 0, false, selb(Nat.beq (opp w L g x (nxt w y g x)) 0, false,
      selb(Nat.beq (opp w L g x (nxt w y g x)) (opp w L 0 z (nxt w 8 0 z)), ih (nxt w y g x) (nxt w 8 0 z),
        Nat.blt (opp w L g x (nxt w y g x)) (opp w L 0 z (nxt w 8 0 z))))))) n
/-- `a`, `r`: words of `y` and of the root -/
def words (w L y g u n a r : Nat) : Bool := selb(Nat.blt a r, true, selb(Nat.beq a r, ahead w L y g n u 16, false))
/-- another centre; `e`, `f`: entries of `y` and of the root -/
def other (T : Tr) (w L D n y g u Q a r e f : Nat) : Bool :=
  selb(Nat.beq e 0, false, selb(Nat.beq f 0, false,
    selb(selb(Nat.blt (f >>' 48) (e >>' 48), true, selb(Nat.beq (f >>' 48) (e >>' 48), words w L y g u n a r, false)),
      left T w L D y (Nat.land (w >>' (32 *' y)) low) (fun s => right T w L D y (Nat.ble s) 7 Q 0 (Nat.land (f >>' 24) 0xffffff)) n u (Nat.land (e >>' 24) 0xffffff), false)))
def rep1 (T : Tr) (D n w L y u g Q : Nat) : Bool :=
  selb(Nat.beq by(L, y) D, num w L y g u (fun a => num w L 8 0 16 (fun r =>
    selb(Nat.beq y 8, words w L y g u n a r, other T w L D n y g u Q a r (rget T a) (rget T r))) n 16 1) n u 1, false)
/-- **The test of a witness**: a representative of the triangulation that comes earlier -/
def rep (T : Tr) (D n : Nat) (d : List Nat) (w : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun z _ _ =>
    rep1 T D n w (Nat.land w low0) (Nat.land z 248) (Nat.land (z >>' 5) 248) (Nat.land (z >>' 13) 1) (z >>' 16)) d

/-! ## The table from the first plain table `X` -/

def cntd (d : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun p _ ih => seln(Nat.beq p d, ih +' 1, ih)) l
def enc3 (P k : Nat) : Nat := Nat.div P k +' (P *' 0x1000000 +' (256 +' k) *' 0x1000000000000)
/-- the words with `n` letters: the entry does not change when the word starts one letter later or is reversed, and it has the values of `X` if `X` does not exclude the word -/
def tabRn (T : Tr) (X : Wide.Cls) (d b n : Nat) : Bool :=
  force (Nat.pow 4 n) fun q => force (Nat.pow 4 (n -' 1)) fun q' => force (192 +' 8 *' n) fun h =>
    allw (fun l a i => force (rget T (q +' a)) fun e => and (Nat.beq e (rget T (q +' rot4 q' a))) (and (Nat.beq e (rget T (q +' nm4 l)))
      (force (ent3 X.t h (8 *' i)) fun x => over X.B x (force (cntd d l) fun k => Nat.beq e (enc3 (b *' x) k))))) n [] 0 0
def tabR (T : Tr) (X : Wide.Cls) (d b : Nat) : Bool :=
  and (Nat.beq (rget T 1) 0) (and (Nat.ble (b *' X.B) 0xffffff) (and (tabRn T X d b 4) (and (tabRn T X d b 5) (and (tabRn T X d b 6) (tabRn T X d b 7)))))
/-- every word of the list is the first of its images -/
def minR (L : List (List Nat)) : Bool := L.all fun r => force (nm4 r) fun a => (imgs r).all fun x => Nat.ble a (nm4 x)

end Tammes.Big.Rep
