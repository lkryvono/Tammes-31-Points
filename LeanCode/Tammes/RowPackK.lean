module

public import Tammes.RowFlatK

/-! # A part of a tree of boxes as ONE number, shorter form (worker F), Init only

As `Flat.part` (`Tammes/RowFlatK.lean`), with two changes.
* The numbers `W` of the edges (`w u + w v + n0`) are not stored but computed from the weights and the few edges with `n0 ≠ 0`; this saves about 150 of 800 bytes for a certificate and costs less than one per cent of the time.
* Every box is given by the number `y` of its edge fields (`Flat.bx`), so a statement about a part contains only names of boxes.

The number `D` is read from below: `0 u v s cut` division, `1` and a certificate, `2` next box of the list, `3` division with symmetries. A certificate: widths (4 bits for `b`, `n`, `q`, 5 for `n0`, 6 for the
bounds), numbers of the edges with `n0 ≠ 0` and of the edges that are tested one by one (7 bits each), weights (15 bits), `|b|`, `n`, `|q|`, bounds of the faces, edges with `n0 ≠ 0` (7 bits, sign, value), edges that are
tested one by one (7 bits). Nothing has to be proved about the way in which a certificate is read: `Row.one` accepts it or not. -/

@[expose] public noncomputable section
namespace Tammes.CertK.Pack
open FaceK (force and2)
open Row (Rw Mr T8 salt sumV)
open Flat (gt spr sgl bnd lst col dm bx cut)
set_option linter.unusedVariables false

/-- adds the values `n0` of `c` edges to the lanes `V`; `k` bits for a value -/
def nz (k c : Nat) : Nat → Nat → (Nat → Bool) → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ V f => f V)
    (fun _ ih x V f => force (Nat.shiftLeft (Nat.land (Nat.shiftRight x 8) (Nat.pred (Nat.pow 2 k))) (Nat.mul 20 (Nat.land x 127))) fun y =>
      force (Bool.rec (motive := fun _ => Nat) (Nat.sub V y) (Nat.add V y) (Nat.beq (Nat.land (Nat.shiftRight x 7) 1) 1)) fun V =>
      force (Nat.shiftRight x (Nat.add 8 k)) fun x => ih x V f) c
/-- lanes `2^17 + W` become `|W|` and the sign in bit 19 (1 for `≥ 0`); `s` has a 1 in the lanes with `W ≥ 0` -/
def wgt (J V s : Nat) : Nat :=
  Nat.add (Nat.add (Nat.land V (Nat.mul 131071 s)) (Nat.land (Nat.sub (Nat.mul 262144 J) V) (Nat.mul 131071 (Nat.sub J s)))) (Nat.shiftLeft s 19)
/-- a certificate, and the rest of `D` -/
def row (P : Mr) (N E H D : Nat) (f : Rw → Nat → Bool) : Bool :=
  force (gt D 2 4) fun kb => force (gt D 6 4) fun kn => force (gt D 10 4) fun kq => force (gt D 14 5) fun kz => force (gt D 19 6) fun km => force (gt D 25 7) fun cZ => force (gt D 32 7) fun cX =>
  force (Nat.add 39 (Nat.mul 15 N)) fun ob => force (Nat.add ob (Nat.mul kb E)) fun on => force (Nat.add on (Nat.mul kn E)) fun oq =>
  force (Nat.add oq (Nat.mul kq E)) fun oM => force (Nat.add oM (Nat.mul (Nat.add km 3) H)) fun oZ => force (Nat.add oZ (Nat.mul (Nat.add 8 kz) cZ)) fun oX =>
  col D 39 15 N fun w => col D ob kb E fun b => col D on kn E fun n => col D oq kq E fun q =>
  force (gt D oM (Nat.mul (Nat.add km 3) H)) fun m => force (spr 48 (Nat.add km 3) m) fun m =>
  force (sgl kb b) fun b => force (sgl kq q) fun q => force (bnd km m) fun m =>
  force (gt D oZ (Nat.mul (Nat.add 8 kz) cZ)) fun z => force (Nat.add (sumV P.MU w) (Nat.mul 98304 P.J)) fun V => nz kz cZ z V fun V =>
  force (Nat.land (Nat.shiftRight V 17) P.J) fun s => force (wgt P.J V s) fun W =>
  lst cX (gt D oX (Nat.mul 7 cX)) List.nil fun X => f (Rw.mk w W b n q m X) (Nat.shiftRight D (Nat.add oX (Nat.mul 7 cX)))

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
      (row P N E n D fun C R => and2 (force (salt X (Nat.add C.W C.M)) fun Y => Row.one T P C Y) (force R fun D => c D L))
      (Nat.beq g 1)) k

/-- **the number `D` leads from the box `X` to the boxes `L`**: every configuration in `X` is in one of them; no box in `L`: `X` is excluded -/
def part (T : T8) (P : Mr) (N n E F : Nat) (A : List Nat) (k D X : Nat) (L : List Nat) : Bool :=
  force (dm n F) fun G => force X fun X => walk T P N n E F G A k D X L fun D l => and2 (Nat.beq D 0) (List.rec (motive := fun _ => Bool) true (fun _ _ _ => false) l)

/-- the boxes with the edge fields `L` -/
def bxs (B Z E : Nat) (L : List Nat) : List Nat := List.rec (motive := fun _ => List Nat) List.nil (fun y _ ih => List.cons (bx B Z E y) ih) L
end Tammes.CertK.Pack
