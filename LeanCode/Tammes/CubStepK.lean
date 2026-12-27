import Tammes.CubTabK
/-! Kernel part of the cubic rows (Init only): all rows of a pass and the new box.
A box is given by two numbers with fields of 48 bits, the lower and the upper ends of all edges in units 2^-42. The place of a row: `q < h` raises the lower end of the edge `q`, `h <= q < 2 h` lowers the upper end
of the edge `q - h`; the places of the rows increase, so each end is changed at most once.
A row is one number: 8 bits `d` (places that are skipped), 6 bits `t` (exponent of the target), 48 bits `g` (the gain in units 2^-42), then the weights. The kernel tests that the row proves the gain `g`. -/
noncomputable section
namespace Tammes.Cub
def fe (x e : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 48 e)) 281474976710655
def rD (r : Nat) : Nat := Nat.land r 255
def rT (r : Nat) : Nat := Nat.land (Nat.shiftRight r 8) 63
def rG (r : Nat) : Nat := Nat.land (Nat.shiftRight r 14) 281474976710655
def rW (r : Nat) : Nat := Nat.shiftRight r 62
/-- width of the edge `e` -/
def wd (Lo Hi e : Nat) : Nat := Nat.sub (fe Hi e) (fe Lo e)
/-- the row proves the gain `g`; `w` = width of the target -/
def gk (S h ch ob t g U w : Nat) : Bool :=
  nd (Nat.ble (Nat.shiftLeft w t) 2475880078570760549798248448) (Nat.ble (Nat.add (Nat.shiftLeft (Nat.mul 3 g) t) (Nat.add (Nat.mul 24 (rowB S U)) ch)) (rowS S h ob U))
def rk (S h ch Lo Hi t g U q : Nat) : Bool :=
  Bool.rec (motive := fun _ => Bool) (nd (Nat.blt q S) (gk S h ch (oh t (wd Lo Hi (Nat.sub q h)) (Nat.sub q h)) t g U (wd Lo Hi (Nat.sub q h))))
    (gk S h ch (og t (wd Lo Hi q) q) t g U (wd Lo Hi q)) (Nat.blt q h)
/-- all rows; `q` = the first free place -/
def chk (K : Nat) (l : List Nat) (S h ch Lo Hi : Nat) (rs : List Nat) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true) (fun r _ ih q => nd (rk S h ch Lo Hi (rT r) (rG r) (dot K l (rW r)) (Nat.add q (rD r))) (ih (Nat.add (Nat.add q (rD r)) 1))) rs
/-- all gains, 48 bits for each place -/
def acc (rs : List Nat) : Nat → Nat :=
  List.rec (motive := fun _ => Nat → Nat) (fun _ => 0) (fun r _ ih q => Nat.add (Nat.shiftLeft (rG r) (Nat.mul 48 (Nat.add q (rD r)))) (ih (Nat.add (Nat.add q (rD r)) 1))) rs
def lo8 (n x : Nat) : Nat := Nat.land x (Nat.sub (Nat.pow 2 (Nat.mul 48 n)) 1)
def nLo (h Lo G : Nat) : Nat := Nat.add Lo (lo8 h G)
def nHi (h Hi G : Nat) : Nat := Nat.sub Hi (Nat.shiftRight G (Nat.mul 48 h))
end Tammes.Cub
