import Tammes.CubPass
import Tammes.CubColK
import Tammes.TayAngle
import Tammes.TayPack

/-! # What the tables of a pass say about one face

`FaceLine` is the interface between the tables (worker B: `Tammes/Tay*.lean`) and the rows (worker D: `Tammes/Cub*.lean`). The face has the corners `v0, v1, v2`; `a, b, c` are the places of the edges opposite to
`v0, v1, v2`; `x 0, x 1, x 2` the products of these edges, `A 0, A 1, A 2` the exact products of the anchor. The three chunks of the face are `mk 0 a b c`, `mk 1 b c a`, `mk 2 c a b`. -/

noncomputable section
namespace Tammes.Cub
open Finset

/-- the chunk of the own edge `o` -/
def chk3 (a b c : ℕ) : ℕ → Ch
  | 0 => .mk 0 a b c
  | 1 => .mk 1 b c a
  | _ => .mk 2 c a b
/-- the place of the edge `o` -/
def ed3 (a b c : ℕ) : ℕ → ℕ
  | 0 => a
  | 1 => b
  | _ => c
/-- the entry of the table: own edge `o`, corner `r`, field `j` -/
def ent (t an pf Lo Hi a b c o r j : ℕ) : ℕ := TayK.dg 96 (cl t an pf Lo Hi r (chk3 a b c o)) j
/-- the value of the field `j` of the own edge `o` for the weights `w` of the corners -/
def va (t an pf Lo Hi a b c : ℕ) (w : ℕ → ℤ) (o j : ℕ) : ℤ := ∑ r ∈ range 3, w r * ((ent t an pf Lo Hi a b c o r j : ℤ) - 2 ^ 49)

/-- the angles of a face for the weights `w` -/
def Om3 (w : ℕ → ℤ) (x : ℕ → ℝ) : ℝ := Tay.Om (w 0) (w 1) (w 2) (x 0) (x 1) (x 2)

/-- **The tables of a face are correct**: sizes, and the lower bound for the change of the angles between the anchor and any point of the box. -/
structure FaceLine (t an pf Lo Hi a b c : ℕ) (A : ℕ → ℝ) : Prop where
  size : ∀ o < 3, ∀ r < 3, cl t an pf Lo Hi r (chk3 a b c o) < 2 ^ (96 * 64) ∧ ∀ j < 64, ent t an pf Lo Hi a b c o r j < 2 ^ 50
  low : ∀ (x la : ℕ → ℝ), (∀ o < 3, 0 ≤ la o ∧ la o ≤ 1 ∧ 2 ^ 42 * x o = fe Lo (ed3 a b c o) + la o * ((fe Hi (ed3 a b c o) : ℝ) - fe Lo (ed3 a b c o))) →
    ∀ w : ℕ → ℤ, (∀ r < 3, |w r| ≤ 2 ^ 30) → ∀ m : ℕ → ℕ → ℤ, (∀ o < 3, ∀ s < 4, ∀ g < 9, m o s ≤ va t an pf Lo Hi a b c w o (4 * g + s)) →
      ∑ o ∈ range 3, ∑ s ∈ range 4, be s (la o) * ((m o s - ∑ r ∈ range 7, |va t an pf Lo Hi a b c w o (4 * (9 + r) + s)| : ℤ) - 24 * 2 ^ 30) ≤ 2 ^ 50 * (Om3 w x - Om3 w A)

/-- the hypotheses for it: the tests of the three chunks (`ckC`), and the anchor -/
def FaceOk (t an pf Lo Hi a b c : ℕ) (A : ℕ → ℝ) : Prop :=
  (∀ o < 3, ck1 t an pf Lo Hi (chk3 a b c o) = true) ∧ ∀ o < 3, |2 ^ 56 * A o - f6e an (ed3 a b c o)| ≤ 1
end Tammes.Cub
