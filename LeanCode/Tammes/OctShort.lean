import Tammes.ShortCut
import Tammes.OctUnit

/-! # Cuts in the short form for the search from a hub of degree 8 or 9 (worker E; Tammes/ShortCut.lean) -/

namespace Tammes.Bigg.Oct
open Hull27 Hull27.Atlas

/-- if the test `K` never applies to a part of `T`, then neither does the test that writes its list from one number first -/
theorem NoCut.short {nv : ℕ} {T : Atlas nv} {s : Fin nv → ℕ} {K : List ℕ → ℕ → Bool} {ex : ℕ → (List ℕ → Bool) → Bool} (n : NoCut K T s) (h : Tammes.Big.C.Expands ex) :
    NoCut (Tammes.Big.C.cutS ex K) T s :=
  fun _ w V φ Hs H E => (Tammes.Big.C.cutS_ex h H).elim fun e H' => n e w V φ Hs H' E

end Tammes.Bigg.Oct
