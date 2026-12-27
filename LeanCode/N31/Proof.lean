import N31.Final
import N31.NearR
import N31.O0.Top
import N31.L.All
import N31.L.Search8
import N31.COutL
import N31.Exc
import N31.Exc3
import N31.Oct.Out
import N31.Oct3.Out

/-! # 31 points: the theorem

All parts of `tammes31_rest` (N31/Final.lean) are proved here or in the imported files:

* `search`, `search8`, `search9`, `search88`, `search3`: the five searches; each says that the triangulation of a configuration with small distances is in a list;
* `near`: the triangulation of the best configuration leads to its neighbourhood;
* `out`, `outLeft8`, `Oct.out`, `Oct3.out`: the other triangulations of the lists do not belong to a configuration. -/

noncomputable section
namespace N31
open Tammes Hull27

/-- **A configuration that has the triangulation of the best one lies near the best one.** The boxes of the possible lengths of the edges are excluded except one (`O0.into`), and in this box
the sums of the angles are enough (`near_of_R`). -/
theorem near : ∀ c : ℝ, c ≤ 791118613298775 / 10 ^ 15 → SNear c0 c edges faces prod (133 / 200000) := near_of_R O0.root_ok O0.into

/-- **The other triangulations with degrees 4 to 7 are excluded** -/
theorem out : ∀ l ∈ left, SOut c0 l := outL

/-- **The triangulations with one vertex of degree 8 are excluded** -/
theorem outLeft8 : ∀ l ∈ left8, SOut c0 l := outEL

/-- **Tammes' problem for 31 points** -/
theorem tammes31 : Tammes31 := tammes31_rest search search8 search9 search88 search3 near out outLeft8 Oct.out Oct.out Oct3.out

end N31
end
#print axioms N31.tammes31
