import N31.Main
import N31.None
import N31.Loc
import N31.Cases

/-! # 31 points: the last step

Open are the five searches (degrees 4 to 7; one vertex of degree 8; one of degree 9; two of degree 8; one of degree 3), the exclusion of the triangulations that they leave, and `near`: the
triangulation of the best configuration leads to its neighbourhood. "No 32 points" (N31/None.lean) and local uniqueness are proved. -/

namespace N31
open Tammes Hull27

theorem tammes31_rest {L L8 L9 L88 L3 : List (List (Triple 31))} (search : SSearchD c0 4 7 (faces :: L)) (search8 : SSearch8 c0 L8)
    (search9 : SSearchP c0 OneNine L9) (search88 : SSearchP c0 TwoEight L88) (search3 : SSearchP c0 (OneThree openTriples) L3)
    (near : ∀ c : ℝ, c ≤ 791118613298775 / 10 ^ 15 → SNear c0 c edges faces prod (133 / 200000)) (out : ∀ l ∈ L, SOut c0 l) (out8 : ∀ l ∈ L8, SOut c0 l)
    (out9 : ∀ l ∈ L9, SOut c0 l) (out88 : ∀ l ∈ L88, SOut c0 l) (out3 : ∀ l ∈ L3, SOut c0 l) : Tammes31 :=
  Rest31.tammes31 (left := L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) (del := 133 / 200000)
    { none := none32
      search := all_searches search search8 search9 search88 search3
      out := fun l hl => by
        rcases List.mem_append.mp hl with h | h
        · exact out l h
        rcases List.mem_append.mp h with h | h
        · exact out8 l h
        rcases List.mem_append.mp h with h | h
        · exact out9 l h
        rcases List.mem_append.mp h with h | h
        · exact out88 l h
        · exact out3 l h
      near := near
      unique := local_unique }

end N31
#print axioms N31.tammes31_rest
