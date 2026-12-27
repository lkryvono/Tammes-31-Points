import Tammes.StarDel
import Tammes.StarThreeK
import Tammes.StarHubs

/-! # A neighbour of a vertex of degree 3 and its neighbours: the sum over the tiles (worker D)

`T` has a vertex `Z` of degree 3, `T' = del T Z`. `out_sum3`: the inequality of Tammes/StarOut.lean for `T'`, with the three tiles at `Z`. `out_false3`: with the numbers checked by `o3OK`
(Tammes/StarThreeK.lean) the word and the numbers of the vertices outside are impossible. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas Hull27.Del StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

section
variable {nv : ℕ} {T : Atlas nv}
/-- a sum over vertices of degree 4 to 8 as a sum over the degrees -/
theorem fib5 {S : Finset (Fin nv)} (reg : ∀ v ∈ S, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) {c : List ℕ} (cnt : ∀ j < 5, (S.filter fun v => (T.nbr v).card = j + 4).card = nth c j) (F : ℕ → ℤ) :
    ∑ v ∈ S, F (T.nbr v).card = (nth c 0 : ℤ) * F 4 + nth c 1 * F 5 + nth c 2 * F 6 + nth c 3 * F 7 + nth c 4 * F 8 := by
  have m : ∀ v ∈ S, (T.nbr v).card - 4 ∈ range 5 := fun v hv => by have := reg v hv; exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to m]
  have k (j : ℕ) (hj : j < 5) : ∑ v ∈ S.filter (fun v => (T.nbr v).card - 4 = j), F (T.nbr v).card = (nth c j : ℤ) * F (j + 4) := by
    have q : (S.filter fun v => (T.nbr v).card - 4 = j) = S.filter fun v => (T.nbr v).card = j + 4 :=
      filter_congr fun v hv => by have := reg v hv; omega
    rw [q, ← cnt j hj, sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2] : ∀ v ∈ S.filter (fun v => (T.nbr v).card = j + 4), F (T.nbr v).card = F (j + 4)), sum_const, nsmul_eq_mul]
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, k 0 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 3 (by norm_num), k 4 (by norm_num)]
end

variable {n : ℕ} {T : Atlas (n + 1)} {Z : Fin (n + 1)} {R g : Fin (n + 1) → Fin (n + 1) → ℝ} {Y : Fin (n + 1) → V} {c0 : ℝ}

/-- **The sum over all tiles** -/
theorem out_sum3 {A : OutP} {D k : ℕ} {nn : ℕ → ℕ} (K : OutOK c0 A D k nn) (D3 : Del.Hyp T Z)
    (cl : ∀ x u y, (del T Z).edge x u → (del T Z).edge u y → (del T Z).edge y x → (del T Z).Tri x u y ∨ (del T Z).Tri y u x) {h u l : Fin n}
    (e : (del T Z).edge h u) (hD : ((del T Z).nbr h).card = D) (D4 : 4 ≤ D) (hn : ∀ i < D, ((del T Z).nbr (lk (del T Z) h u i)).card = nn i + 4)
    (ck : ∀ v, v ≠ h → ¬ (del T Z).edge h v → ocl (del T Z) v < k)
    (one : ∀ v w, v ≠ h → w ≠ h → ¬ (del T Z).edge h v → ¬ (del T Z).edge h w → v ≠ w → ocl (del T Z) v + ocl (del T Z) w < 4)
    (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (hl : lk (del T Z) h u (D - 1) = l) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u)) {z Fh Fa Fb : ℕ} {Ma Mb Mc : ℤ}
    (ta : TB3 c0 (A.m0 + A.m (D - 1)) (A.W (D - 1)) (A.m (D - 1) + z) (rv Fa) (z + A.m0) Fh Ma) (tb : TB3 c0 (A.m (D - 1) + A.m 0) (A.Z (D - 1)) (A.m 0 + z) (rv Fb) (z + A.m (D - 1)) Fa Mb)
    (tc : TB3 c0 (A.m 0 + A.m0) (rv (A.W 0)) (A.m0 + z) (rv Fh) (z + A.m 0) Fb Mc) :
    2 * Real.pi * 2 ^ 16 * ((-((A.m0 + z + (∑ i ∈ range D, A.m i + ∑ v ∈ Ou (del T Z) h, A.me (ocl (del T Z) v)) : ℕ) : ℤ) : ℤ) : ℝ) ≤
      ((∑ i ∈ range D, (A.MC i + A.MO i + ∑ t ∈ range (nn i), A.MF i t) - A.MC (D - 1) + (Ma + Mb + Mc) - ∑ v ∈ Ou (del T Z) h, (((del T Z).nbr v).card : ℤ) * A.q (ocl (del T Z) v) : ℤ) : ℝ) := by
  have r := D3.regular
  set T' := del T Z with hT'
  obtain ⟨hl', lu, uh⟩ := D3.ne_rim Rm
  have dl : D - 1 < (T'.nbr h).card := by omega
  have d0 : 0 < (T'.nbr h).card := by omega
  have el : T'.edge h l := hl ▸ lk_edge r e (D - 1)
  have il : idx T' h u l = D - 1 := by rw [← hl]; exact idx_lk r e dl
  have iu : idx T' h u u = 0 := idx_lk r e (i := 0) d0
  have nl : T'.turn h l = u := by
    have := lk_mod r e D
    rw [hD, Nat.mod_self, lk_zero, show D = (D - 1) + 1 by omega, lk_succ, hl] at this
    exact this
  have wh : oW T' A h u h = A.m0 := if_pos rfl
  have wl : oW T' A h u l = A.m (D - 1) := by unfold oW; rw [if_neg hl'.symm, if_pos el, il]
  have wu : oW T' A h u u = A.m 0 := by unfold oW; rw [if_neg uh, if_pos e, iu]
  have e1 : oE T' A h u h l = ed (A.W (D - 1)) := by unfold oE; rw [if_pos rfl, il]
  have e2 : oE T' A h u l u = ed (A.Z (D - 1)) := by unfold oE; rw [if_neg hl'.symm, if_neg uh, if_pos el, if_pos e, if_pos nl, il]
  have e3 : oE T' A h u u h = ed (rv (A.W 0)) := by unfold oE; rw [if_neg uh, if_pos rfl, iu, ed_rv]
  have k1 : oK T' A h u h l = A.MC (D - 1) := by unfold oK; rw [if_pos rfl, il]
  have k2 : oK T' A h u l u = 0 := by
    have q : idx T' l h u = (T'.nbr l).card - 1 := by
      rw [← nl, ← rim_last r el]
      exact idx_lk r (r.rev el) (by have := r.degree l; omega)
    unfold oK; rw [if_neg hl'.symm, if_pos el, if_pos (Or.inr q)]
  have k3 : oK T' A h u u h = 0 := by
    have q : idx T' u h h = 0 := idx_lk r (r.rev e) (i := 0) (by have := r.degree u; omega)
    unfold oK; rw [if_neg uh, if_pos e, if_pos (Or.inl (by rw [q]; norm_num))]
  have e0 (x y) : 0 ≤ (oE T' A h u x y).1 ∧ 0 ≤ (oE T' A h u x y).2.1 := by unfold oE; split_ifs <;> exact ed0 _
  let F : Fin n → Ed := fun x => if x = h then ed Fh else if x = l then ed Fa else ed Fb
  have f1 : F h = ed Fh := if_pos rfl
  have f2 : F l = ed Fa := (if_neg hl'.symm).trans (if_pos rfl)
  have f3 : F u = ed Fb := (if_neg uh).trans (if_neg lu.symm)
  have cv {a a' : ℕ} : -(a : ℤ) + -(a' : ℤ) = -((a + a' : ℕ) : ℤ) := by push_cast; ring
  have key := sum_corners_del D3 M s h1 Rm (fun v => -(oW T' A h u v : ℤ)) (oE T' A h u) (oK T' A h u) e0 (fun x y q => oE_rev K r cl e hD D4 q)
    (fun x v y t => oT_all K r cl e hD D4 hn ck one (tri_of t)) (-(z : ℤ)) F (fun x => by show 0 ≤ (ite _ _ _ : Ed).1 ∧ 0 ≤ (ite _ _ _ : Ed).2.1; split_ifs <;> exact ed0 _) Ma Mb Mc
    (by rw [wh, wl, e1, f1, f2, ← ed_rv, cv, cv, cv]; exact ta) (by rw [wl, wu, e2, f2, f3, ← ed_rv, cv, cv, cv]; exact tb) (by rw [wu, wh, e3, f1, f3, ← ed_rv, cv, cv, cv]; exact tc)
  have ld (F : Fin n → ℤ) : ∑ v ∈ T'.nbr h, F v = ∑ i ∈ range D, F (lk T' h u i) := by rw [sum_lkZ r e, hD]
  have w1 : ∑ v, -(oW T' A h u v : ℤ) + -(z : ℤ) = -((A.m0 + z + (∑ i ∈ range D, A.m i + ∑ v ∈ Ou T' h, A.me (ocl T' v)) : ℕ) : ℤ) := by
    have a : ∑ v, (oW T' A h u v : ℤ) = A.m0 + ((∑ i ∈ range D, (A.m i : ℤ)) + ∑ v ∈ Ou T' h, (A.me (ocl T' v) : ℤ)) := by
      rw [split3 r (h := h), ld, wh]
      congr 2
      · refine sum_congr rfl fun i hi => ?_
        have ex := lk_edge r e i
        unfold oW; rw [if_neg (r.ne ex).symm, if_pos ex, idx_lk r e (by have := mem_range.mp hi; omega)]
      · refine sum_congr rfl fun v hv => ?_
        obtain ⟨-, a, b⟩ := mem_filter.mp hv
        unfold oW; rw [if_neg a, if_neg b]
    rw [sum_neg_distrib, a]
    push_cast
    ring
  have w2 : ∑ x, ∑ y ∈ T'.nbr x, oK T' A h u x y = ∑ i ∈ range D, (A.MC i + A.MO i + ∑ t ∈ range (nn i), A.MF i t) - ∑ v ∈ Ou T' h, ((T'.nbr v).card : ℤ) * A.q (ocl T' v) := by
    rw [split3 r (h := h) fun x => ∑ y ∈ T'.nbr x, oK T' A h u x y, ld, ld]
    have a : ∀ i ∈ range D, oK T' A h u h (lk T' h u i) = A.MC i := fun i hi => by unfold oK; rw [if_pos rfl, idx_lk r e (by have := mem_range.mp hi; omega)]
    have b : ∀ i ∈ range D, ∑ y ∈ T'.nbr (lk T' h u i), oK T' A h u (lk T' h u i) y = A.MO i + ∑ t ∈ range (nn i), A.MF i t := fun i hi => sum_rim r e hD (mem_range.mp hi) (hn i (mem_range.mp hi))
    have c : ∀ v ∈ Ou T' h, ∑ y ∈ T'.nbr v, oK T' A h u v y = -(((T'.nbr v).card : ℤ) * A.q (ocl T' v)) := fun v hv => by
      obtain ⟨-, a, b⟩ := mem_filter.mp hv
      have : ∀ y ∈ T'.nbr v, oK T' A h u v y = -A.q (ocl T' v) := fun y _ => by unfold oK; rw [if_neg a, if_neg b]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    rw [sum_congr rfl a, sum_congr rfl b, sum_congr rfl c, sum_neg_distrib, ← sub_eq_add_neg, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [w1, w2, k1, k2, k3] at key
  refine key.trans (le_of_eq ?_)
  congr 1
  ring

theorem num_le {B : ℕ} {X : ℤ} (key : 2 * Real.pi * 2 ^ 16 * ((-(B : ℤ) : ℤ) : ℝ) ≤ (X : ℝ)) : 0 ≤ 411774832291321479168 * (B : ℤ) + 1000000000000000 * X := by
  have p2 := Real.pi_lt_d20
  have k := mul_le_mul_of_nonneg_right (show 1000000000000000 * (2 * Real.pi * 2 ^ 16) ≤ (411774832291321479168 : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) B)
  have fin : (0 : ℝ) ≤ 411774832291321479168 * (B : ℝ) + 1000000000000000 * (X : ℝ) := by
    push_cast at key
    linarith
  exact_mod_cast fin

/-- **The word and the numbers of the vertices outside are impossible.** -/
theorem out_false3 {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) (h1 : c0 < 1) {o : O3} (ok : o3OK L o = true) (D3 : Del.Hyp T Z) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, (del T Z).edge x u → (del T Z).edge u y → (del T Z).edge y x → (del T Z).Tri x u y ∨ (del T Z).Tri y u x) {h u v : Fin n}
    (e : (del T Z).edge h u) (wd : Word (del T Z) h u o.r.w) (hl : lk (del T Z) h u (lng o.r.w - 1) = v) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove v) (Z.succAbove u))
    {c : List ℕ} (su : outSum o.s (lng o.r.w) c = true) (reg : ∀ v ∈ Ou (del T Z) h, 4 ≤ ((del T Z).nbr v).card ∧ ((del T Z).nbr v).card ≤ 7)
    (cnt : ∀ j < 5, ((Ou (del T Z) h).filter fun v => ((del T Z).nbr v).card = j + 4).card = nth c j) : False := by
  set T' := del T Z with hT'
  unfold o3OK at ok
  simp only [fast_force, and2_iff] at ok
  obtain ⟨⟨k2, ok⟩, le, ta, tb, tc⟩ := ok
  have k2 : o.r.k = 2 := Nat.eq_of_beq_eq_true k2
  have le : nth o.r.MC (lng o.r.w - 1) + 2199023255552 ≤ sumL o.r.MC + (o.Ma + (o.Mb + o.Mc)) := Nat.le_of_ble_eq_true le
  have K := ow_ok G ok
  unfold outOK at ok
  simp only [fast_force, and2_iff] at ok
  obtain ⟨⟨D4, ⟨lm, -, -⟩, lC, lO, lF⟩, ⟨-, lf⟩, -, -, -⟩ := ok
  have D4 : 4 ≤ lng o.r.w := Nat.le_of_ble_eq_true D4
  have lm : lng o.r.m = lng o.r.w := Nat.eq_of_beq_eq_true lm
  have lC : lng o.r.MC = lng o.r.w := Nat.eq_of_beq_eq_true lC
  have lO : lng o.r.MO = lng o.r.w := Nat.eq_of_beq_eq_true lO
  have lF : o.r.MF.length = lng o.r.w := by rw [← lenLL]; exact Nat.eq_of_beq_eq_true lF
  have lf : ∀ i < lng o.r.w, lng (nthL o.r.MF i) = nth o.r.w i := fun i hi => Nat.eq_of_beq_eq_true (all_iff.mp lf i hi)
  simp only [outSum, fast_force, and2_iff] at su
  obtain ⟨-, su⟩ := su
  have hD : (T'.nbr h).card = lng o.r.w := by rw [wd.1, len_eq]
  have hn : ∀ i < lng o.r.w, (T'.nbr (lk T' h u i)).card = nth o.r.w i + 4 := fun i hi => by rw [nth_eq]; exact wd.2 i (by rwa [← len_eq])
  have o2 : ∀ v, v ≠ h → ¬ T'.edge h v → ocl T' v < 2 := fun v a b => by
    have := reg v (mem_filter.mpr ⟨mem_univ _, a, b⟩)
    unfold ocl; split_ifs <;> omega
  have key := out_sum3 K D3 cl e hD D4 hn (fun v a b => by rw [k2]; exact o2 v a b) (fun v w a b a' b' _ => Nat.add_lt_add (o2 v a a') (o2 w b b')) M s h1 hl Rm
    (z := o.z) (Fh := o.Fh) (Fa := o.Fa) (Fb := o.Fb) (fc_ok G ta) (fc_ok G tb) (fc_ok G tc)
  have fib := fib5 (T := T') (S := Ou T' h) (fun v hv => ⟨(reg v hv).1, (reg v hv).2.trans (by norm_num)⟩) cnt
  have c4 : nth c 4 = 0 := by
    rw [← cnt 4 (by norm_num)]
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv q => ?_)
    have := reg v hv; omega
  have s1 : ((∑ v ∈ Ou T' h, (owP o.r).me (ocl T' v) : ℕ) : ℤ) = (((nth c 0 + nth c 1) * nth o.r.me 0 + (nth c 2 + nth c 3) * nth o.r.me 1 : ℕ) : ℤ) := by
    have := fib fun d => ((owP o.r).me (if d ≤ 5 then 0 else if d ≤ 7 then 1 else 2) : ℤ)
    rw [Nat.cast_sum]
    refine this.trans ?_
    rw [c4]
    show (nth c 0 : ℤ) * nth o.r.me 0 + nth c 1 * nth o.r.me 0 + nth c 2 * nth o.r.me 1 + nth c 3 * nth o.r.me 1 + ((0 : ℕ) : ℤ) * nth o.r.me 2 = _
    push_cast
    ring
  have s1 := Nat.cast_injective (R := ℤ) s1
  have s2 : ∑ v ∈ Ou T' h, ((T'.nbr v).card : ℤ) * (owP o.r).q (ocl T' v) = (4 * nth c 0 + 5 * nth c 1 : ℕ) * (nth o.r.q 0 : ℤ) + (6 * nth c 2 + 7 * nth c 3 : ℕ) * (nth o.r.q 1 : ℤ) := by
    have := fib fun d => (d : ℤ) * (owP o.r).q (if d ≤ 5 then 0 else if d ≤ 7 then 1 else 2)
    refine this.trans ?_
    rw [c4]
    show (nth c 0 : ℤ) * (((4 : ℕ) : ℤ) * (nth o.r.q 0 : ℤ)) + nth c 1 * (((5 : ℕ) : ℤ) * (nth o.r.q 0 : ℤ)) + nth c 2 * (((6 : ℕ) : ℤ) * (nth o.r.q 1 : ℤ)) + nth c 3 * (((7 : ℕ) : ℤ) * (nth o.r.q 1 : ℤ)) +
      ((0 : ℕ) : ℤ) * (((8 : ℕ) : ℤ) * (nth o.r.q 2 : ℤ)) = _
    push_cast
    ring
  have s3 : ∑ i ∈ range (lng o.r.w), (owP o.r).m i = sumL o.r.m := by rw [sumL_eq, lm]; rfl
  have s4 : ∑ i ∈ range (lng o.r.w), ((owP o.r).MC i + (owP o.r).MO i + ∑ t ∈ range (nth o.r.w i), (owP o.r).MF i t) =
      ((sumL o.r.MC + sumL o.r.MO + sumLL o.r.MF : ℕ) : ℤ) - ((1099511627776 * (2 * lng o.r.w + sumL o.r.w) : ℕ) : ℤ) := by
    have a : ∀ i ∈ range (lng o.r.w), (owP o.r).MC i + (owP o.r).MO i + ∑ t ∈ range (nth o.r.w i), (owP o.r).MF i t =
        ((nth o.r.MC i : ℤ) + nth o.r.MO i + sumL (nthL o.r.MF i)) - (1099511627776 * 2 + 1099511627776 * (nth o.r.w i : ℤ)) := fun i hi => by
      have b : ∑ t ∈ range (nth o.r.w i), (owP o.r).MF i t = (sumL (nthL o.r.MF i) : ℤ) - 1099511627776 * (nth o.r.w i : ℤ) := by
        show ∑ t ∈ range (nth o.r.w i), ((nth (nthL o.r.MF i) t : ℤ) - 1099511627776) = _
        rw [sum_sub_distrib, sum_const, card_range, sumL_eq, lf i (mem_range.mp hi), nsmul_eq_mul]
        push_cast; ring
      rw [b]
      show (nth o.r.MC i : ℤ) - 1099511627776 + ((nth o.r.MO i : ℤ) - 1099511627776) + _ = _
      ring
    rw [sum_congr rfl a, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range, ← mul_sum]
    rw [show sumL o.r.MC = ∑ i ∈ range (lng o.r.w), nth o.r.MC i by rw [sumL_eq, lC], show sumL o.r.MO = ∑ i ∈ range (lng o.r.w), nth o.r.MO i by rw [sumL_eq, lO],
      show sumLL o.r.MF = ∑ i ∈ range (lng o.r.w), sumL (nthL o.r.MF i) by rw [sumLL_eq, lF], show sumL o.r.w = ∑ i ∈ range (lng o.r.w), nth o.r.w i from sumL_eq _, nsmul_eq_mul]
    push_cast; ring
  rw [s1, s2, s3, s4] at key
  have mc : (owP o.r).MC (lng o.r.w - 1) = (nth o.r.MC (lng o.r.w - 1) : ℤ) - 1099511627776 := rfl
  have m0 : (owP o.r).m0 = o.r.m0 := rfl
  rw [mc, m0] at key
  have su : 411774832291321479168 * (o.r.m0 + o.z + sumL o.r.m + ((nth c 0 + nth c 1) * nth o.r.me 0 + ((nth c 2 + nth c 3) * nth o.r.me 1 + nth c 4 * nth o.r.me 2))) +
      1000000000000000 * (sumL [sumL o.r.MC + (o.Ma + (o.Mb + o.Mc)) - (nth o.r.MC (lng o.r.w - 1) + 2199023255552)] + sumL o.r.MO + sumLL o.r.MF) <
      1000000000000000 * (1099511627776 * (2 * lng o.r.w + sumL o.r.w) + ((4 * nth c 0 + 5 * nth c 1) * nth o.r.q 0 + ((6 * nth c 2 + 7 * nth c 3) * nth o.r.q 1 + 8 * nth c 4 * nth o.r.q 2))) := Nat.le_of_ble_eq_true su
  have sg (a : ℕ) : sumL [a] = a := by rw [sumL_eq]; simp [lng, nth]
  rw [sg, c4] at su
  obtain ⟨S, hS⟩ : ∃ S, S = sumL o.r.MC + (o.Ma + (o.Mb + o.Mc)) - (nth o.r.MC (lng o.r.w - 1) + 2199023255552) := ⟨_, rfl⟩
  rw [← hS] at su
  have hS : ((S + (nth o.r.MC (lng o.r.w - 1) + 2199023255552) : ℕ) : ℤ) = ((sumL o.r.MC + (o.Ma + (o.Mb + o.Mc)) : ℕ) : ℤ) := by congr 1; omega
  have fin := num_le key
  have su := (Nat.cast_lt (α := ℤ)).mpr su
  push_cast at su fin hS
  linarith
end Tammes.Star
#print axioms Tammes.Star.out_false3
