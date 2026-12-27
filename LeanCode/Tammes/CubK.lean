/-! Kernel part of the cubic rows (Init only): many bounds of one box in one number.
Fields of 96 bits. A table of a vertex has 17 blocks; a block has `4 S` fields: field `4 c + s` belongs to the chunk `c < S` (an edge with one of its two faces; `c` and `c + S/2` are the two
faces of the same edge) and to the Bernstein control `s < 4` of this edge. Blocks 0..8: the nine controls of the other two edges, 9..15: the seven forms of the remainder, 16: the bias. -/
noncomputable section
namespace Tammes.Cub
def nd (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
/-- `n` fields, each 1 -/
def on (n : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 96 n)) 1) 79228162514264337593543950335
/-- the highest bit of `n` fields -/
def hi (n : Nat) : Nat := Nat.mul 39614081257132168796771975168 (on n)
/-- the first `n` fields -/
def lo (n x : Nat) : Nat := Nat.land x (Nat.sub (Nat.pow 2 (Nat.mul 96 n)) 1)
/-- without the first `n` fields -/
def dr (n x : Nat) : Nat := Nat.shiftRight x (Nat.mul 96 n)
def up (n x : Nat) : Nat := Nat.shiftLeft x (Nat.mul 96 n)
def keep (d m : Nat) : Nat := Nat.land d (Nat.sub m (Nat.shiftRight m 95))
def keep' (H d : Nat) : Nat := keep d (Nat.land d H)
/-- `x - y`, or 0 -/
def rl (n x y : Nat) : Nat := keep' (hi n) (Nat.sub (Nat.add x (hi n)) y)
def mn (n x y : Nat) : Nat := Nat.sub x (rl n x y)
def mx (n x y : Nat) : Nat := Nat.add y (rl n x y)
/-- minimum of the two halves -/
def hm (n x : Nat) : Nat := mn n (lo n x) (dr n x)
/-- sum of the two halves -/
def fo (n x : Nat) : Nat := Nat.add (lo n x) (dr n x)
def db (n x : Nat) : Nat := Nat.add x (up n x)
/-- seven copies of `C` -/
def c7' (n x : Nat) : Nat := Nat.add x (up (Nat.mul 4 n) (lo (Nat.mul 3 n) x))
def c7 (n C : Nat) : Nat := c7' n (db (Nat.mul 2 n) (db n C))
/-- the smallest of nine blocks -/
def ctl (n U : Nat) : Nat := mn n (hm n (hm (Nat.mul 2 n) (hm (Nat.mul 4 n) (lo (Nat.mul 8 n) U)))) (lo n (dr (Nat.mul 8 n) U))
/-- the sum of the seven larger numbers of `t` and `2 C - t` -/
def abt (n C t : Nat) : Nat := fo n (fo (Nat.mul 2 n) (fo (Nat.mul 4 n) (mx (Nat.mul 7 n) t (Nat.sub (Nat.mul 2 (c7 n C)) t))))
def low' (n U C : Nat) : Nat := Nat.sub (Nat.add (ctl n U) (Nat.mul 14 C)) (abt n C (lo (Nat.mul 7 n) (dr (Nat.mul 9 n) U)))
/-- 8 times the bias + lower bound, for every chunk and control -/
def low (n U : Nat) : Nat := low' n U (dr (Nat.mul 16 n) U)
/-- the minimum of four neighbouring fields -/
def m4 (n x : Nat) : Nat := (fun y => mn n y (dr 2 y)) (mn n x (dr 1 x))
/-- the sum of every fourth field; `J` marks these fields -/
def s4 (J x : Nat) : Nat := Nat.mod (Nat.land x J) 79228162514264337593543950335
def J4 (S : Nat) : Nat := Nat.mul 79228162514264337593543950335 (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 384 S)) 1) 39402006196394479212279040100143613805079739270465446667948293404245721771497210611414266254884915640806627990306815)
/-- value of a row: the sum over the edges; `ob` the term of the bound that is improved -/
def rowS (S h ob U : Nat) : Nat := s4 (J4 h) (m4 (Nat.mul 4 h) (Nat.add (Nat.mul 3 (fo (Nat.mul 4 h) (low (Nat.mul 4 S) U))) ob))
/-- sum of the biases -/
def rowB (S U : Nat) : Nat := s4 (J4 S) (dr (Nat.mul 64 S) U)
/-- the tables with their weights -/
def dot (K : Nat) (l : List Nat) (W : Nat) : Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => K) (fun M _ ih W => Nat.add (Nat.mul (Nat.land W 2147483647) M) (ih (Nat.shiftRight W 31))) l W
def gain (S h ob U : Nat) : Nat := Nat.sub (rowS S h ob U) (Nat.mul 24 (rowB S U))
end Tammes.Cub
