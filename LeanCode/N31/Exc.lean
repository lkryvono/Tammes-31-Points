import N31.Gate88
import N31.Gate9
import N31.GateA
import N31.Oct.Search
import Tammes.StarExc
import Tammes.MainExc

/-! # 31 points: one vertex of degree 9, or two vertices of degree 8 (worker D)

The word around the vertex of degree 9 or 8 is one of a few (N31/Gate9.lean, GateA.lean, Gate88.lean); the search that starts with this word (N31/Oct/Search.lean) finds the maps of
`N31.Oct.left`. -/

namespace N31
open Tammes Hull27

def quad (l : List ℕ) : List ℕ := [l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0]
theorem sub9 : ∀ p ∈ roots9, p.1 = quad p.1 ∧ ∃ q ∈ Oct.roots9, q.1 = quad p.1 ++ [0] ∧ ∀ x ∈ p.2, x ∈ q.2 := by decide +kernel
theorem subA : ∀ p ∈ rootsA, p.1 = quad p.1 ∧ ∃ q ∈ Oct.roots8, q.1 = quad p.1 ++ [1] ∧ ∀ x ∈ p.2, x ∈ q.2 := by decide +kernel
theorem sub88 : ∀ p ∈ roots88, p.1 = quad p.1 ∧ ∃ q ∈ Oct.roots8, q.1 = quad p.1 ++ [1] ∧ ∀ x ∈ p.2, x ∈ q.2 := by decide +kernel

theorem search9 : SSearchP c0 OneNine Oct.left := fun Y T R g s H p => by
  obtain ⟨cl, h, h9, o⟩ := p
  have o' : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v ne => o v (by simpa using ne)
  obtain ⟨n, W, m, cn, u, e, x, hx, w⟩ := words9 H s cl h9 o'
  obtain ⟨q0, q, hq, q1, q2⟩ := sub9 _ m
  rw [show n = quad n from q0] at cn
  exact Oct.search9 Y T R g s H cl h9 (fun v ne => ⟨(o' v ne).1, (o' v ne).2.trans (by norm_num)⟩) (n := q.1) (W := q.2) hq
    (by rw [q1]; exact counts_nine (by omega) (fun v ne => (o' v ne).2) cn) ⟨u, e, x, q2 x hx, w⟩

theorem search88 : SSearchP c0 TwoEight Oct.left := fun Y T R g s H p => by
  obtain ⟨cl, h, z, hz, h8, z8, o⟩ := p
  have o' : ∀ v, v ≠ h → v ≠ z → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v a b => o v (by simp [a, b])
  have o8 : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v ne => by
    by_cases q : v = z
    · rw [q, z8]; norm_num
    · exact ⟨(o' v ne q).1, (o' v ne q).2.trans (by norm_num)⟩
  have key : ∃ (n : List ℕ) (W : List (List ℕ)), (∃ q ∈ Oct.roots8, q.1 = quad n ++ [1] ∧ ∀ x ∈ W, x ∈ q.2) ∧ Wide.Counts T (quad n) ∧ ∃ u, T.edge h u ∧ ∃ x ∈ W, T.word h u ∈ Wide.imgs x := by
    by_cases e : T.edge h z
    · obtain ⟨n, W, m, cn, r⟩ := wordsA H s cl h8 z8 e o'
      obtain ⟨q0, q⟩ := subA _ m
      rw [show n = quad n from q0] at cn
      exact ⟨n, W, q, cn, r⟩
    · obtain ⟨n, W, m, cn, r⟩ := words88 H s cl h8 z8 hz.symm e o'
      obtain ⟨q0, q⟩ := sub88 _ m
      rw [show n = quad n from q0] at cn
      exact ⟨n, W, q, cn, r⟩
  obtain ⟨n, W, ⟨q, hq, q1, q2⟩, cn, u, e, x, hx, w⟩ := key
  exact Oct.search8 Y T R g s H cl h8 o8 (n := q.1) (W := q.2) hq
    (by rw [q1]; exact counts_two h8.ge z8 hz.symm (fun v a b => (o' v a b).2) cn) ⟨u, e, x, q2 x hx, w⟩

end N31
#print axioms N31.search9
#print axioms N31.search88
