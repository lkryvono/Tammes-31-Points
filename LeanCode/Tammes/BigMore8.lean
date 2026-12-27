import Tammes.BigMore
import Tammes.BigEight

/-! # A longer list of maps, for the search from a vertex of degree 8 -/

namespace Tammes.Big.W
open Tammes.Wide hiding Cls ent End hook isEnd Never Shape
open Hull27 Hull27.Atlas
variable {nv : ℕ} {J J' K : List ℕ → ℕ → Bool} {N r : List ℕ}
theorem Closed8.mono (h : ∀ d w, J d w = true → J' d w = true) (c : Closed8 nv J K N r) : Closed8 nv J' K N r :=
  fun T v X lone h8 num no nc => c T v X lone h8 num (Never.mono h no) nc
end Tammes.Big.W
