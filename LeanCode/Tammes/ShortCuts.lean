import Tammes.ShortCut
import Tammes.BigFound

/-! # The short form does not change what the cuts prove (Tammes/ShortCut.lean) -/

namespace Tammes.Big.W
open Hull27 Hull27.Atlas

theorem Cuts.short {nv : ℕ} {P : Atlas nv → Prop} {K : List ℕ → ℕ → Bool} (c : Cuts K P) {ex : ℕ → (List ℕ → Bool) → Bool} (h : C.Expands ex) : Cuts (C.cutS ex K) P :=
  fun T I reg => ⟨fun _ w V φ Hs H => (C.cutS_ex h H).elim fun d' H' => (c T I reg).1 d' w V φ Hs H', fun _ w V φ Hs H => (C.cutS_ex h H).elim fun d' H' => (c T I reg).2 d' w V φ Hs H'⟩

end Tammes.Big.W
