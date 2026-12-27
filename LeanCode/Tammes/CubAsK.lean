import Tammes.CubK
/-! Kernel part of the cubic rows (Init only): from the columns of the single chunks to the tables of the vertices.
A column has 16 pieces of 4 fields (384 bits). Sixteen columns form a tile, a 16 x 16 matrix of pieces, which is transposed in four steps; then the blocks of the tiles are sorted. -/
noncomputable section
namespace Tammes.Cub
/-- numbers one after another, `w` bits each -/
def cat (w : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add a (Nat.shiftLeft ih w)) l
/-- factor of a pattern: index bit of weight `d` (in pieces) free / one -/
def fr (d : Nat) : Nat := Nat.add 1 (Nat.pow 2 (Nat.mul 384 d))
def oz (d : Nat) : Nat := Nat.pow 2 (Nat.mul 384 d)
def pc : Nat := Nat.sub (Nat.pow 2 384) 1
/-- the pieces `16 c + g` of a tile, where `g` and `c` have the same bit of weight 1, 2, 4, 8 / only `g` has it / only `c` has it -/
def f6 (a b c d e f : Nat) : Nat := Nat.mul (Nat.mul (Nat.mul (fr a) (fr b)) (Nat.mul (fr c) (fr d))) (Nat.mul (Nat.mul (fr e) (fr f)) pc)
def rst : Nat → Nat
  | 0 => f6 2 4 8 32 64 128
  | 1 => f6 1 4 8 16 64 128
  | 2 => f6 1 2 8 16 32 128
  | _ => f6 1 2 4 16 32 64
def mE (j d : Nat) : Nat := Nat.mul (rst j) (Nat.add 1 (oz (Nat.mul 17 d)))
def mG (j d : Nat) : Nat := Nat.mul (rst j) (oz d)
def mC (j d : Nat) : Nat := Nat.mul (rst j) (oz (Nat.mul 16 d))
/-- one step of the transposition: `d` the weight of the bit -/
def stp (j d x : Nat) : Nat := Nat.add (Nat.add (Nat.land x (mE j d)) (Nat.shiftRight (Nat.land x (mC j d)) (Nat.mul 5760 d))) (Nat.shiftLeft (Nat.land x (mG j d)) (Nat.mul 5760 d))
def trs (x : Nat) : Nat := stp 3 8 (stp 2 4 (stp 1 2 (stp 0 1 x)))
/-- block `g` of a tile, of all tiles -/
def bk (g y : Nat) : Nat := lo 64 (dr (Nat.mul 64 g) y)
def blk (ts : List Nat) (g : Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun y _ ih => Nat.add (bk g y) (Nat.shiftLeft ih 6144)) ts
def r16 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
/-- all tiles, block by block; `w` = bits of a block -/
def srt (w : Nat) (ts : List Nat) : Nat := cat w (List.rec (motive := fun _ => List Nat) [] (fun g _ ih => List.cons (blk ts g) ih) r16)
/-- from the columns, in lists of sixteen -/
def zz (w : Nat) (cs : List (List Nat)) : Nat := srt w (List.rec (motive := fun _ => List Nat) [] (fun c _ ih => List.cons (trs (cat 6144 c)) ih) cs)
/-- the table of a vertex: the fields of the three corners, and the bias -/
def tbv (z0 z1 z2 : Nat) (m : Nat × Nat × Nat × Nat) : Nat :=
  Prod.rec (motive := fun _ => Nat) (fun m0 p => Prod.rec (motive := fun _ => Nat) (fun m1 p => Prod.rec (motive := fun _ => Nat) (fun m2 b =>
    Nat.add (Nat.add (Nat.land z0 m0) (Nat.land z1 m1)) (Nat.add (Nat.land z2 m2) b)) p) p) m
end Tammes.Cub
