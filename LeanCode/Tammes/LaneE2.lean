import Tammes.LaneP4
import Tammes.LaneE5

/-! # The search side by side: accepted blocks close a root -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane
open Tammes.Big.Rep (ClosedR mix)

theorem price_all : B.PriceOk := fun _ _ _ _ _ _ _ _ _ _ _ hK hj cl he h => B.price_zero hK hj cl he h

/-- **A chain of accepted blocks closes the root**, no further hypothesis. -/
theorem closed {nv : ℕ} {C : Big.Cls} {J K R : List ℕ → ℕ → Bool} {N r : List ℕ} {Q : Rt} (hQ : RtOk nv C J K R N r Q) {Bs : List Blk} (h : Chain Q Bs) :
    ClosedR nv C J K R N r := closed_lanes price_all hQ h
end Tammes.Lane
#print axioms Tammes.Lane.closed
