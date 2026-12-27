module

public import Tammes.CertRowK

/-! # A part of a tree of boxes as ONE number (worker F), Init only

`Row.one` (`Tammes/CertRowK.lean`) reads a certificate as a structure of six long numbers, and every box of a tree is a number of its own. In compiled form this took about 8.5 KB for each certificate: two
boxes of 1.4 KB, the numbers with their unused bits, names and terms. Here a part of the tree with some dozen certificates is one number `D`, read from below, in the order "node, first branch, second branch":
* `0 u v s cut` (2, 5, 5, 1, 12 bits): the box is divided at the edge `u v`; the new boxes are computed, not stored;
* `1` and a certificate: widths of the fields (5, 4, 4, 4, 6 bits), number of the edges that are tested one by one (6 bits), weights (15 bits), then `|W|`, `|b|`, `n`, `|q|` for all edges and the bounds for all faces
  without gaps, then the edges that are tested one by one;
* `2`: this box is the next one of the list `L` (it is excluded by another part);
* `3`: as `0`, but the images of the edge under the symmetries that leave the box unchanged are divided as well.

Nothing has to be proved about the way in which a certificate is read: `Row.one` accepts it or not. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Flat
open FaceK (force and2)
open Row (Rw Mr T8 salt)
set_option linter.unusedVariables false

/-- `w` bits of `D` from the place `o` -/
def gt (D o w : Nat) : Nat := Nat.land (Nat.shiftRight D o) (Nat.pred (Nat.pow 2 w))
/-- ones at the places `w 2^t i`, `128 / 2^t` of them -/
def ones (w t : Nat) : Nat := Nat.div (Nat.pred (Nat.pow 2 (Nat.mul w 128))) (Nat.pred (Nat.pow 2 (Nat.mul w (Nat.pow 2 t))))
def msk (w k s : Nat) : Nat := Nat.mul (ones w (Nat.succ s)) (Nat.pred (Nat.pow 2 (Nat.mul k (Nat.pow 2 s))))
def move (w k p M x : Nat) : Nat := Nat.lor (Nat.land x M) (Nat.shiftLeft (Nat.land (Nat.shiftRight x (Nat.mul k p)) M) (Nat.mul w p))
/-- fields of `k` bits without gaps become lanes of `w` bits: first the upper 64 fields move, then in each half the upper 32, and so on -/
def spr (w k : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x) (fun s ih x => force (move w k (Nat.pow 2 s) (msk w k s) x) ih) 7
/-- the highest bit of the `k` bits of a lane goes to bit 19 -/
def sgl (k x : Nat) : Nat := Nat.lor (Nat.land x (Nat.mul (ones 20 0) (Nat.pred (Nat.pow 2 (Nat.pred k))))) (Nat.shiftLeft (Nat.land x (Nat.mul (ones 20 0) (Nat.pow 2 (Nat.pred k)))) (Nat.sub 20 k))
/-- bounds of `k` bits become bounds of 35 bits, the numbers of the tables go to the bits 40 to 42 -/
def bnd (k x : Nat) : Nat := Nat.lor (Nat.shiftLeft (Nat.land x (Nat.mul (ones 48 0) (Nat.pred (Nat.pow 2 k)))) (Nat.sub 35 k)) (Nat.shiftLeft (Nat.land x (Nat.mul (ones 48 0) (Nat.mul 7 (Nat.pow 2 k)))) (Nat.sub 40 k))
/-- the list of the edges that are tested one by one -/
def lst (c : Nat) : Nat → List Nat → (List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → List Nat → (List Nat → Bool) → Bool) (fun _ l k => k l)
    (fun _ ih x l k => force (Nat.mul 20 (Nat.land x 127)) fun a => force (Nat.shiftRight x 7) fun y => ih y (List.cons a l) k) c
/-- `k` fields of `w` bits at the place `o`, as lanes of 20 bits -/
def col (D o w E : Nat) (f : Nat → Bool) : Bool := force (gt D o (Nat.mul w E)) fun x => force (spr 20 w x) f
/-- a certificate, and the rest of `D` -/
def row (N E H D : Nat) (f : Rw → Nat → Bool) : Bool :=
  force (gt D 2 5) fun kW => force (gt D 7 4) fun kb => force (gt D 11 4) fun kn => force (gt D 15 4) fun kq => force (gt D 19 6) fun km => force (gt D 25 6) fun cX =>
  force (Nat.add 31 (Nat.mul 15 N)) fun oW => force (Nat.add oW (Nat.mul kW E)) fun ob => force (Nat.add ob (Nat.mul kb E)) fun on => force (Nat.add on (Nat.mul kn E)) fun oq =>
  force (Nat.add oq (Nat.mul kq E)) fun oM => force (Nat.add oM (Nat.mul (Nat.add km 3) H)) fun oX =>
  col D 31 15 N fun w => col D oW kW E fun W => col D ob kb E fun b => col D on kn E fun n => col D oq kq E fun q =>
  force (gt D oM (Nat.mul (Nat.add km 3) H)) fun m => force (spr 48 (Nat.add km 3) m) fun m =>
  force (sgl kW W) fun W => force (sgl kb b) fun b => force (sgl kq q) fun q => force (bnd km m) fun m =>
  lst cX (gt D oX (Nat.mul 7 cX)) List.nil fun X => f (Rw.mk w W b n q m X) (Nat.shiftRight D (Nat.add oX (Nat.mul 7 cX)))

/-- bit `32 u + v` for every side `u v` of the triangles -/
def dm (n : Nat) : Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun _ ih F =>
    force (Nat.mod F 32) fun a => force (Nat.mod (Nat.shiftRight F 5) 32) fun b => force (Nat.mod (Nat.shiftRight F 10) 32) fun c =>
    Nat.lor (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 a) b)) (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 b) c))) (Nat.lor (Nat.shiftLeft 1 (Nat.add (Nat.mul 32 c) a)) (ih (Nat.shiftRight F 15)))) n

/-- the box whose intervals at the edges of the triangulation are the fields of 24 bits of `y`; `B` has the intervals of all other pairs, `Z` the places of the edges (`Mr.PZ`, 20 bits each, plus 64) -/
def bx (B Z E y : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat) (fun _ _ s => s)
    (fun _ ih Z y s => ih (Nat.shiftRight Z 20) (Nat.shiftRight y 24) (Nat.add s (Nat.shiftLeft (Nat.land y 16777215) (Nat.sub (Nat.land Z 1048575) 64)))) E Z y B

/-- a division: `pa` makes the box with the images of the edge -/
def cut (N G D X : Nat) (pa : Nat → Nat → Nat → Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  force (gt D 2 5) fun u => force (gt D 7 5) fun v => force (gt D 12 1) fun s => force (gt D 13 12) fun c => force (fld X (ix u v)) fun f0 =>
  force (Bool.rec (motive := fun _ => Nat) (high f0 c) (low f0 c) (Nat.beq s 1)) fun r =>
  force (Bool.rec (motive := fun _ => Nat) (low f0 c) (high f0 c) (Nat.beq s 1)) fun e =>
  and2 (and2 (and2 (Nat.blt u N) (Nat.blt v N)) (and2 (Nat.blt c 4096) (Nat.beq (gt G (Nat.add (Nat.mul 32 u) v) 1) 1)))
    (force (Nat.shiftRight D 25) fun D => force (pa u v r) fun Xa => force (put X (ix u v) e) fun Xo => f D Xa Xo)

/-- the tree below the box `X`; `D` the number, `L` the boxes that other parts exclude, `c` what follows. `G = dm n F`, `A` the symmetries -/
def walk (T : T8) (P : Mr) (N n E F G : Nat) (A : List Nat) (k : Nat) : Nat → Nat → List Nat → (Nat → List Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → List Nat → (Nat → List Nat → Bool) → Bool) (fun _ _ _ _ => false) (fun _ ih D X L c =>
    force (Nat.land D 3) fun g =>
    Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (cut N G D X (fun u v r => putO X n F u v r A) fun D Xa Xo => ih D Xa L fun D L => ih D Xo L c)
          (List.rec (motive := fun _ => Bool) false (fun Z l _ => and2 (Nat.beq X Z) (force (Nat.shiftRight D 2) fun D => c D l)) L)
          (Nat.beq g 2))
        (cut N G D X (fun u v r => put X (ix u v) r) fun D Xa Xo => ih D Xa L fun D L => ih D Xo L c)
        (Nat.beq g 0))
      (row N E n D fun C R => and2 (force (salt X (Nat.add C.W C.M)) fun Y => Row.one T P C Y) (force R fun D => c D L))
      (Nat.beq g 1)) k

/-- **the number `D` leads from the box `X` to the boxes `L`**: every configuration in `X` is in one of them; no box in `L`: `X` is excluded -/
def part (T : T8) (P : Mr) (N n E F : Nat) (A : List Nat) (k D X : Nat) (L : List Nat) : Bool :=
  force (dm n F) fun G => force X fun X => walk T P N n E F G A k D X L fun D l => and2 (Nat.beq D 0) (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)
end Tammes.CertK.Flat
