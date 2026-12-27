import Tammes.LocLeaf
import N31.Lq
import N31.LqI
import N31.O0.In

/-! # 31 points: the box of the reference leads to its neighbourhood (worker D)

The tree of boxes of map 0 (worker F, `N31.O0.into`) ends in one box, `N31.O0.R`. Every configuration in this box whose inner products are at most the best value lies in the neighbourhood of radius
`133 / 200000` of the reference, by the passes of N31/Lq (worker X4's certificate cap-2500-16). `near_of_R` is the field `near` of `Rest31` once the tree is there. -/

noncomputable section
namespace N31.Lq
open Tammes Hull27 Tammes.CertK Tammes.Loc.K

theorem c0_eq : c0 = ((791119 : ℤ) : ℝ) / ((1000000 : ℤ) : ℝ) := by unfold c0; norm_num
/-- upper bound of the best value -/
def chi : ℝ := 791118613298775 / 1000000000000000
theorem chi_eq : chi = ((791118613298775 : ℤ) : ℝ) / ((1000000000000000 : ℤ) : ℝ) := by unfold chi; norm_num
theorem sub' : (faces.all fun f => fm0.elem f) = true := by decide +kernel
theorem sub : ∀ f ∈ faces, f ∈ fm0 := fun f hf => List.elem_iff.mp (List.all_eq_true.mp sub' f hf)
theorem prod_eq (i j : Fin 31) : prod i j = (gr frame0.T i j : ℝ) / 10 ^ 24 := by
  unfold prod; congr 2; revert i j; decide +kernel
theorem facesR : triples 31 O0.M.F = faces := by decide +kernel
theorem enterR : enter faces fe0 fm0 791119 1000000 791118613298775 1000000000000000 frame0.T ![1, 0, 24, 3, 4, 20, 18, 28, 12, 11, 10, 9, 8, 19, 27, 21, 16, 23, 6, 13, 5, 15, 22, 17, 2, 29, 26, 14, 7, 25, 30] O0.R s0_0 = true := by decide +kernel
theorem goodR (Y : Fin 31 → V) (σ : Equiv.Perm (Fin 31)) (s : Sep chi Y) (r : Rz c0 faces O0.R Y σ) : ∃ τ : Equiv.Perm (Fin 31), Near edges faces prod (133 / 200000) (Y ∘ τ) :=
  is0.near (E' := edges) (M' := faces) (pr := prod) (dd := 133 / 200000) c0_eq chi_eq enterR (by norm_num) goes0 (by decide +kernel) sub prod_eq (by norm_num) Y σ s r

end N31.Lq
namespace N31
open Tammes Tammes.CertK
/-- **`near` from the tree of map 0** -/
theorem near_of_R {B : ℕ} (root : rootOK 31 B = true) (into0 : Into c0 (triples 31 O0.M.F) B [O0.R]) :
    ∀ c : ℝ, c ≤ 791118613298775 / 10 ^ 15 → SNear c0 c edges faces prod (133 / 200000) := fun c hc =>
  have cc : c ≤ Lq.chi := hc.trans (by unfold Lq.chi; norm_num)
  Tammes.Loc.K.near_of_into' c0_lt_one (CertK.Same.refl _) root (Lq.facesR ▸ into0) (c_le_c0 hc) fun B' hB Y σ s r => Lq.goodR Y σ (s.mono cc) (by rw [List.mem_singleton.mp hB] at r; exact r)
end N31
end
#print axioms N31.near_of_R
