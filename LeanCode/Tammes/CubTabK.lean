import Tammes.CubAsK
/-! Kernel part of the cubic rows (Init only): masks of the vertices, weighted sum, and the two uses of a row (trim, exclusion).
Constants: weights `W + 2^30` with 31 bits, tables `T + 2^49`. -/
noncomputable section
namespace Tammes.Cub
/-- the chunks `c` with `l[c] = x`, each as a 1 at the bit `384 c` -/
def pat (x : Nat) (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.beq a x)) (Nat.shiftLeft ih 384)) l
/-- the chunks with an entry -/
def rpat (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun a _ ih => Nat.add (Bool.rec (motive := fun _ => Nat) 0 1 (Nat.ble 1 a)) (Nat.shiftLeft ih 384)) l
/-- four fields with the entry `x` -/
def q4 (x : Nat) : Nat := Nat.mul x 497323236409786642155382248153097941835842831561183506863750871471776116794590953996289
/-- `n` = fields of a block; `2^(96 n)` to the powers 0..15 -/
def rp (n : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 96 (Nat.mul 16 n))) 1) (Nat.sub (Nat.pow 2 (Nat.mul 96 n)) 1)
def mk1 (n x : Nat) (l : List Nat) : Nat := Nat.mul (Nat.mul (pat x l) (q4 79228162514264337593543950335)) (rp n)
def bs (n x : Nat) (l0 l1 l2 : List Nat) : Nat := Nat.shiftLeft (Nat.mul (Nat.add (pat x l0) (Nat.add (pat x l1) (pat x l2))) (q4 562949953421312)) (Nat.mul 96 (Nat.mul 16 n))
/-- the masks of the vertex `x`, and its bias -/
def mk4 (n : Nat) (l0 l1 l2 : List Nat) (x : Nat) : Nat × Nat × Nat × Nat := (mk1 n x l0, mk1 n x l1, mk1 n x l2, bs n x l0 l1 l2)
/-- `6 * 2^79` in the blocks 0..15, `3 * 2^79` in the block 16 -/
def kst (n : Nat) (l0 : List Nat) : Nat := Nat.mul (Nat.mul (rpat l0) (q4 1813388729421943762059264)) (Nat.add (Nat.mul 2 (rp n)) (Nat.shiftLeft 1 (Nat.mul 96 (Nat.mul 16 n))))
def k0 (ks z0 z1 z2 : Nat) : Nat := Nat.sub ks (Nat.mul 1073741824 (Nat.add z0 (Nat.add z1 z2)))
/-- all vertex tables -/
def tbs (z0 z1 z2 : Nat) (ms : List (Nat × Nat × Nat × Nat)) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun m _ ih => List.cons (tbv z0 z1 z2 m) ih) ms

/-- new lower end: `w` = width of the target in ticks, `t` = exponent (`T = 2^t`); target edge `e`. The gain in ticks, rounded down. `ch` = the charge for rounding -/
def og (t w e : Nat) : Nat := Nat.shiftLeft (Nat.mul w 1491969709229359926466146744453016723772141813919714731167886491674197466264121739575296) (Nat.add t (Nat.mul 384 e))
def oh (t w e : Nat) : Nat := Nat.shiftLeft (Nat.mul w 6277101735386680763835789423366122741130884119651122413571) (Nat.add t (Nat.mul 384 e))
def gn (S h ch ob t U : Nat) : Nat := Nat.div (Nat.shiftRight (Nat.sub (rowS S h ob U) (Nat.add (Nat.mul 24 (rowB S U)) ch)) t) 3
/-- exclusion -/
def ex (S h ch U : Nat) : Bool := Nat.blt (Nat.add (Nat.mul 24 (rowB S U)) ch) (rowS S h 0 U)
end Tammes.Cub
