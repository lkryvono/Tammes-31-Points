import Tammes.RepRoot
import Tammes.BigMore

/-! # Roots closed with the rule of the representative: a larger test for the finished maps -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Big.W
variable {nv : ℕ} {C : Big.Cls} {J J' K R : List ℕ → ℕ → Bool} {N r : List ℕ} {L : List (List ℕ)}

theorem ClosedR.mono (h : ∀ d w, J d w = true → J' d w = true) (c : ClosedR nv C J K R N r) : ClosedR nv C J' K R N r :=
  fun T s v0 X cap S num no nc => c T s v0 X cap S num (Never.mono h no) nc
theorem ShutsR.mono (h : ∀ d w, J d w = true → J' d w = true) (c : ShutsR nv C J K R N L) : ShutsR nv C J' K R N L := fun r hr => (c r hr).mono h

end Tammes.Big.Rep
