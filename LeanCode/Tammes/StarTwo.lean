import Tammes.StarHub

/-! # Two vertices of degree 8 that do not touch: the words of one of them (worker D)

`hub_words2`: as `hub_words` (Tammes/StarHub.lean), with one more vertex `z` of degree 8 that is not a neighbour of `h`. The rows are the same; the second vertex pays nothing. The two sets of
numbers `S.less` and `S.more` are for the kernel checks `hubL` and `clsAll` of the case with one vertex of degree 8. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.StarK
def HSet.less (S : HSet) : HSet := ⟨Nat.sub S.N 1, S.D, S.s0, S.s1, S.s2, S.s3⟩
def HSet.more (S : HSet) : HSet := ⟨Nat.sub S.N 1, Nat.add S.D 2, S.s0, S.s1, S.s2, S.s3⟩
end Tammes.StarK

namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {p : Fin nv → Fin nv → ℝ} {h : Fin nv}

/-- a sum over the vertices of degree at most 7 -/
theorem sum_set {A : Finset (Fin nv)} (h8 : ∀ v ∉ A, 7 < (T.nbr v).card) (reg : ∀ v ∈ A, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {l : List ℕ} (n : Wide.Counts T l) (f : ℕ → ℕ) :
    ∑ v ∈ A, f (cd T v) = tot f (l.getD 0 0) (l.getD 1 0) (l.getD 2 0) (l.getD 3 0) := by
  have m : ∀ v ∈ A, cd T v ∈ range 4 := fun v hv => by have := reg v hv; unfold cd; exact mem_range.mpr (by omega)
  rw [← sum_fiberwise_of_maps_to m]
  have k (j : ℕ) (hj : j < 4) : ∑ v ∈ A.filter (fun v => cd T v = j), f (cd T v) = l.getD j 0 * f j := by
    have a := n (j + 4) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at a
    rw [← a, sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2] : ∀ v ∈ A.filter (fun v => cd T v = j), f (cd T v) = f j), sum_const, smul_eq_mul]
    congr 2
    ext v
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨ne, e⟩; have := reg v ne; unfold cd at e; omega
    · intro e
      refine ⟨?_, by unfold cd; omega⟩
      by_contra q
      have := h8 v q; omega
  rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, k 0 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 3 (by norm_num)]
  show _ = l.getD 0 0 * f 0 + l.getD 1 0 * f 1 + (l.getD 2 0 * f 2 + l.getD 3 0 * f 3)
  ring

/-- the budget with some vertices of high degree -/
theorem set_bud (H : Hyp T c0 Y R g P.q P.e (mark T)) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) {A : Finset (Fin nv)} (h8 : ∀ v ∉ A, 7 < (T.nbr v).card)
    (reg : ∀ v ∈ A, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {n0 n1 n2 n3 : ℕ} (n : Wide.Counts T [n0, n1, n2, n3]) {B : ℕ}
    (k : bud P nv n0 n1 B = true) : ds T (pc T c0 R g P) ≤ 3 * B := by
  unfold bud at k
  simp only [fast_force, and2_iff] at k
  obtain ⟨h1, h2⟩ := k
  have h1 : P.e * (n0 + n1) ≤ P.S * nv := Nat.le_of_ble_eq_true h1
  have h2 : 411774832291321479168 * (P.S * nv - P.e * (n0 + n1)) + 1000000000000000 * (P.e * P.an * (4 * n0 + 5 * n1)) ≤ 1000000000000000 * (B + P.b * (2 * nv - 4)) := Nat.le_of_ble_eq_true h2
  have h2 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast [Nat.cast_sub h1, Nat.cast_sub (show 4 ≤ 2 * nv by omega)] at h2
  have h1 : ((P.e * (n0 + n1) : ℕ) : ℝ) ≤ ((P.S * nv : ℕ) : ℝ) := Nat.cast_le.mpr h1
  push_cast at h1
  have dg : (∑ v, ((T.nbr v).card : ℝ)) + 12 = 6 * nv := by exact_mod_cast dg
  have cv (v) (ne : v ∈ A) : (T.nbr v).card = cd T v + 4 := by have := reg v ne; unfold cd; omega
  have mh (v) (q : v ∉ A) : mark T v = 0 := by have := h8 v q; unfold mark; rw [if_neg (by omega)]
  have spl (F : Fin nv → ℝ) (hF : ∀ v ∉ A, F v = 0) : ∑ v, F v = ∑ v ∈ A, F v := (sum_subset (subset_univ _) fun v _ q => hF v q).symm
  have a1 : ∑ v, mark T v = n0 + n1 := by
    have := sum_set h8 reg n fun c => if c ≤ 1 then 1 else 0
    have t : tot (fun c => if c ≤ 1 then 1 else 0) n0 n1 n2 n3 = n0 + n1 := by
      show n0 * 1 + n1 * 1 + (n2 * 0 + n3 * 0) = _; ring
    have this : _ = tot (fun c => if c ≤ 1 then 1 else 0) n0 n1 n2 n3 := this
    rw [t] at this
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    rw [spl _ mh, ← this]; refine sum_congr rfl fun v hv => ?_
    unfold mark; rw [cv v hv]
    by_cases z : cd T v ≤ 1
    · rw [if_pos z, if_pos (by omega)]
    · rw [if_neg z, if_neg (by omega)]
  have a2 : ∑ v, mark T v * (T.nbr v).card = 4 * n0 + 5 * n1 := by
    have := sum_set h8 reg n fun c => if c ≤ 1 then c + 4 else 0
    have t : tot (fun c => if c ≤ 1 then c + 4 else 0) n0 n1 n2 n3 = 4 * n0 + 5 * n1 := by
      show n0 * 4 + n1 * 5 + (n2 * 0 + n3 * 0) = _; ring
    have this : _ = tot (fun c => if c ≤ 1 then c + 4 else 0) n0 n1 n2 n3 := this
    rw [t] at this
    have := congrArg (Nat.cast (R := ℝ)) this
    push_cast at this
    rw [spl _ (fun v q => by rw [mh v q, zero_mul]), ← this]; refine sum_congr rfl fun v hv => ?_
    unfold mark; rw [cv v hv]
    by_cases z : cd T v ≤ 1
    · rw [if_pos z, if_pos (by omega)]; push_cast; ring
    · rw [if_neg z, if_neg (by omega)]; ring
  have s := H.sum (S := P.S) (b := P.b) (an := P.an)
  have s : ds T (pc T c0 R g P) = _ := s
  have a3 : ∑ v, mark T v * (2 * (2 ^ 16 * Real.pi) - ((P.an : ℤ) : ℝ) * (T.nbr v).card) = (n0 + n1) * (2 * (2 ^ 16 * Real.pi)) - P.an * (4 * n0 + 5 * n1) := by
    rw [← a1, ← a2, sum_mul, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    push_cast; ring
  rw [a3] at s
  rw [s]
  have p2 := Real.pi_lt_d20
  have k := mul_le_mul_of_nonneg_left (show 1000000000000000 * (2 * (2 ^ 16 * Real.pi)) ≤ (411774832291321479168 : ℝ) by linarith) (sub_nonneg.mpr h1)
  push_cast
  have dg' : (∑ v, ((T.nbr v).card : ℝ)) = 6 * nv - 12 := by linarith
  rw [dg']
  linarith

/-- **The words around a vertex of degree 8 that does not touch the other one** -/
theorem hub_words2 {m : ℕ} {l : List ℕ} {S : HSet} {cls : List HCls} {S4 : List Sg} {W : List (List Rw)} {X : List Rw} (G : Good c0 m l P.L) (B : base P = true)
    (H : Hyp T c0 Y R g P.q P.e (mark T)) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (link : Linked (relation T) (support (relation T))) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (hN : S.N = nv) (hD : (T.nbr h).card = S.D) (D8 : 7 < S.D) (big : S.D + 2 < S.N)
    {z : Fin nv} (hz : (T.nbr z).card = 8) (zh : z ≠ h) (hn : ¬ T.edge h z)
    (reg : ∀ v, v ≠ h → v ≠ z → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (hS : allL (sgOK P) S4 = true) (cS : covH S S4 = true) (hW : ∀ l ∈ W, allL (ringOK P) l = true)
    (hL : ∀ l ∈ W, hubL S.less cls l = true) (hX : allL (few S.D) X = true) (kC : allL (clsOK P S) cls = true) (kA : clsAll S.more cls = true) (kW : covW (4 ^ (S.D - 1)) S.D (X :: W) = true) :
    ∃ c ∈ cls, Wide.Counts T [c.n0, c.n1, c.n2, c.n3] ∧ ∃ u, T.edge h u ∧ ∃ x ∈ c.W, Turn (wd T h u) x := by
  have r := H.r
  have h8 : 7 < (T.nbr h).card := by rw [hD]; exact D8
  have d4 (v) : 4 ≤ (T.nbr v).card := by
    by_cases q : v = h
    · rw [q]; omega
    by_cases q' : v = z
    · rw [q', hz]; norm_num
    · exact (reg v q q').1
  have nz {x : Fin nv} (e : T.edge h x) : x ≠ z := fun q => hn (q ▸ e)
  set A : Finset (Fin nv) := (univ.erase h).erase z with hA
  have mA {v : Fin nv} : v ∈ A ↔ v ≠ h ∧ v ≠ z := by simp only [hA, mem_erase, mem_univ, and_true]; tauto
  have rA : ∀ v ∈ A, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v hv => reg v (mA.mp hv).1 (mA.mp hv).2
  have hi : ∀ v ∉ A, 7 < (T.nbr v).card := fun v hv => by
    by_cases q : v = h
    · rw [q]; exact h8
    by_cases q' : v = z
    · rw [q', hz]; norm_num
    · exact absurd (mA.mpr ⟨q, q'⟩) hv
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := d4 v; unfold cd; omega
  have C := pos_ok G B H
  -- a neighbour and the word
  obtain ⟨u0, hu0⟩ := card_pos.mp (show 0 < (T.nbr h).card by omega)
  have e0 := mem_nbr.mp hu0
  have z4 : ∀ a ∈ wd T h u0, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := reg _ (r.ne (lk_edge r e0 i)).symm (nz (lk_edge r e0 i))
    unfold cd; omega
  have mix : Mixed T := mixed_low r d4 link fun v => by
    by_cases q : v = h
    · rw [q]; omega
    by_cases q' : v = z
    · rw [q', hz]; omega
    · have := reg v q q'; omega
  obtain ⟨l', hl, w, hw, tn⟩ := covW_ok (by omega) kW (by rw [wd_len, hD]) z4
  have cw (f : ℕ → ℕ) : cnt f w.w = ∑ x ∈ T.nbr h, f (cd T x) := by
    rw [← tn.cnt]; have := cnt_wd r e0 f; exact_mod_cast this
  have w4 : ∀ a ∈ w.w, a < 4 := fun a ha => z4 a (tn.perm.mem_iff.mpr ha)
  have cw4 : cnt (one4 0) w.w = ((T.nbr h).filter fun x => (T.nbr x).card = 4).card := by
    rw [cw, card_filter]
    refine sum_congr rfl fun x _ => ?_
    unfold one4
    cases q : Nat.beq (cd T x) 0 with
    | true => rw [if_pos (by rw [ca, Nat.eq_of_beq_eq_true q])]
    | false => rw [if_neg (fun k => by have := ca x; rw [show cd T x = 0 by omega] at q; exact absurd q (by decide))]
  have mh := mix h
  rcases List.mem_cons.mp hl with rfl | hl
  · have a := allL_iff.mp hX w hw
    have a : S.D ≤ cnt (one4 0) w.w + 1 := Nat.le_of_ble_eq_true a
    omega
  -- the bound of the star with the second ring
  have hR : (w.s : ℝ) ≤ Rs T (pc T c0 R g P) h := by
    obtain ⟨k, hk⟩ := tn
    exact ring_turn H d4 C (fun T' R' g' H' v' u' e' q => ring_ok G B H' (allL_iff.mp (hW l' hl) w hw) e' q) e0 hk
  -- the class
  let num : ℕ → ℕ := fun j => (univ.filter fun v => (T.nbr v).card = j + 4).card
  have n : Wide.Counts T [num 0, num 1, num 2, num 3] := by
    intro k h1 h2
    obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals rfl
  have so (f : ℕ → ℕ) : ∑ v ∈ A, f (cd T v) = tot f (num 0) (num 1) (num 2) (num 3) := sum_set hi rA n f
  have zm : z ∈ (univ : Finset (Fin nv)).erase h := mem_erase.mpr ⟨zh, mem_univ _⟩
  have n1 : num 0 + num 1 + num 2 + num 3 = nv - 2 := by
    have a := so fun _ => 1
    rw [sum_const, hA, card_erase_of_mem zm, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at a
    have b : tot (fun _ => 1) (num 0) (num 1) (num 2) (num 3) = num 0 * 1 + num 1 * 1 + (num 2 * 1 + num 3 * 1) := rfl
    omega
  have n2 : 4 * num 0 + 5 * num 1 + 6 * num 2 + 7 * num 3 + S.D + 20 = 6 * nv := by
    have a : ∑ v ∈ (univ.erase h).erase z, (cd T v + 4) = _ := so fun c => c + 4
    have b : tot (fun c => c + 4) (num 0) (num 1) (num 2) (num 3) = num 0 * 4 + num 1 * 5 + (num 2 * 6 + num 3 * 7) := rfl
    rw [← add_sum_erase _ _ (mem_univ h), ← add_sum_erase _ _ zm, sum_congr rfl fun v _ => ca v] at dg
    omega
  obtain ⟨c, hc, c0', c1', c2', c3'⟩ : ∃ c ∈ cls, c.n0 = num 0 ∧ c.n1 = num 1 ∧ c.n2 = num 2 ∧ c.n3 = num 3 := by
    have sN : S.more.N = nv - 1 := by show S.N - 1 = _; rw [hN]
    have k := all_iff.mp (all_iff.mp kA (num 0) (by rw [sN]; omega)) (num 3) (by rw [sN]; omega)
    simp only [fast_force] at k
    have x1 : Nat.sub (Nat.add (Nat.add S.more.D 6) (num 3)) (Nat.mul 2 (num 0)) = num 1 := by show S.D + 2 + 6 + num 3 - 2 * num 0 = _; omega
    rw [x1] at k
    rcases or2_iff.mp k with k | k
    · have k : S.D + 2 + 6 + num 3 < 2 * num 0 := Nat.le_of_ble_eq_true k
      omega
    rcases or2_iff.mp k with k | k
    · have k : S.N - 1 ≤ num 0 + num 1 + num 3 := Nat.le_of_ble_eq_true k
      omega
    obtain ⟨c, hc, k⟩ := exL_iff k
    simp only [and2_iff] at k
    obtain ⟨⟨k0, k1⟩, k2, k3⟩ := k
    have k2 : c.n2 = S.N - 1 - 1 - (num 0 + num 1 + num 3) := Nat.eq_of_beq_eq_true k2
    exact ⟨c, hc, Nat.eq_of_beq_eq_true k0, Nat.eq_of_beq_eq_true k1, by omega, Nat.eq_of_beq_eq_true k3⟩
  rw [← c0', ← c1', ← c2', ← c3'] at n so
  refine ⟨c, hc, n, ?_⟩
  -- the budget
  have k := allL_iff.mp kC c hc
  unfold clsOK at k
  simp only [and2_iff] at k
  obtain ⟨b1, b2, ⟨t0, t1⟩, t2, t3⟩ := k
  rw [hN] at b1
  have b1 := set_bud H dg hi rA n b1
  have b2 : 3 * c.B ≤ c.B3 := Nat.le_of_ble_eq_true b2
  have b3 : ds T (pc T c0 R g P) ≤ c.B3 := b1.trans (by exact_mod_cast b2)
  have fs := far_sum (h := h) r C cl
  -- the vertices that do not touch the star
  have far : S.N - 1 - (1 + S.D + sumL w.w) ≤ ((univ \ Near T h).erase z).card := by
    have a0 := pred_card_le_card_erase (s := univ \ Near T h) (a := z)
    have a := near_card r d4 (h := h) (by
      by_contra q
      push_neg at q
      rw [filter_true_of_mem q] at mh
      omega)
    have b : sumL w.w = ∑ x ∈ T.nbr h, ((T.nbr x).card - 4) := cw fun x => x
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at a0
    rw [b, hN, ← hD]
    omega
  have single (v) (hv : v ≠ h) (hv' : v ≠ z) : (S.s (cd T v) : ℝ) ≤ st T (pc T c0 R g P) v := by
    obtain ⟨q, hq, a⟩ := exL_iff (all_iff.mp cS _ (show cd T v < 4 by have := reg v hv hv'; unfold cd; omega))
    obtain ⟨a1, a2⟩ := and2_iff.mp a
    have a2 : S.s (cd T v) ≤ q.s := Nat.le_of_ble_eq_true a2
    exact (Nat.cast_le.mpr a2).trans (sg_ok G B H (allL_iff.mp hS q hq) (by rw [ca, Nat.eq_of_beq_eq_true a1]))
  have key (l : ℕ) : gK S.less (3 * w.s) (S.N - 1 - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l
      ≤ c.B3 + tot (fun i => l - S.s i) c.n0 c.n1 c.n2 c.n3 := by
    have g1 : gK S.less (3 * w.s) (S.N - 1 - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l
        = 3 * w.s + l * (S.N - 1 - (1 + S.D + sumL w.w)) + tot (fun i => l - S.s i) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) := rfl
    rw [g1, tot_cnt _ w4, cw, ← so]
    have dj : Disjoint ((univ \ Near T h).erase z) (T.nbr h) := disjoint_left.mpr fun v a b => (mem_sdiff.mp (mem_of_mem_erase a)).2 (near_1 (mem_nbr.mp b))
    have s1 : ∑ v ∈ (univ \ Near T h).erase z, (l - S.s (cd T v)) + ∑ v ∈ T.nbr h, (l - S.s (cd T v)) ≤ ∑ v ∈ A, (l - S.s (cd T v)) := by
      rw [← sum_union dj]
      refine sum_le_sum_of_subset fun v hv => mA.mpr ?_
      rcases mem_union.mp hv with a | a
      · exact ⟨fun q => (mem_sdiff.mp (mem_of_mem_erase a)).2 (by rw [q]; exact near_h), ne_of_mem_erase a⟩
      · exact ⟨(r.ne (mem_nbr.mp a)).symm, nz (mem_nbr.mp a)⟩
    have s2 : (l * ((univ \ Near T h).erase z).card : ℝ) ≤ ∑ v ∈ (univ \ Near T h).erase z, st T (pc T c0 R g P) v + ((∑ v ∈ (univ \ Near T h).erase z, (l - S.s (cd T v)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have a := single v (fun q => (mem_sdiff.mp (mem_of_mem_erase hv)).2 (by rw [q]; exact near_h)) (ne_of_mem_erase hv)
      have b : (l : ℝ) ≤ S.s (cd T v) + ((l - S.s (cd T v) : ℕ) : ℝ) := by exact_mod_cast (show l ≤ S.s (cd T v) + (l - S.s (cd T v)) by omega)
      linarith
    have s3 : l * (S.N - 1 - (1 + S.D + sumL w.w)) ≤ l * ((univ \ Near T h).erase z).card := Nat.mul_le_mul_left l far
    have s3 := (Nat.cast_le (α := ℝ)).mpr s3
    have s1 := (Nat.cast_le (α := ℝ)).mpr s1
    have s4 : ∑ v ∈ (univ \ Near T h).erase z, st T (pc T c0 R g P) v ≤ ∑ v ∈ univ \ Near T h, st T (pc T c0 R g P) v := sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun v _ _ => st_nonneg C v
    have fin : ((3 * w.s + l * (S.N - 1 - (1 + S.D + sumL w.w)) + ∑ v ∈ T.nbr h, (l - S.s (cd T v)) : ℕ) : ℝ) ≤ ((c.B3 + ∑ v ∈ A, (l - S.s (cd T v)) : ℕ) : ℝ) := by
      rw [Nat.cast_add] at s1
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul 3 w.s]
      rw [Nat.cast_mul l ((univ \ Near T h).erase z).card] at s3
      push_cast at s1 s2 s3 ⊢
      linarith
    exact_mod_cast fin
  have three : 3 * w.s ≤ c.B3 := by
    have a : 0 ≤ ∑ v ∈ univ \ Near T h, st T (pc T c0 R g P) v := sum_nonneg fun v _ => st_nonneg C v
    have : ((3 * w.s : ℕ) : ℝ) ≤ c.B3 := by push_cast; linarith
    exact_mod_cast this
  have cnt_le (j : ℕ) (hj : j < 4) : cnt (one4 j) w.w ≤ num j := by
    rw [cw]
    have : ∑ x ∈ T.nbr h, one4 j (cd T x) = ((T.nbr h).filter fun x => cd T x = j).card := by
      rw [card_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold one4
      cases q : Nat.beq (cd T x) j with
      | true => rw [if_pos (Nat.eq_of_beq_eq_true q)]
      | false => rw [if_neg (Nat.ne_of_beq_eq_false q)]
    rw [this]
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [ca, (mem_filter.mp hx).2]
  have k := allL_iff.mp (hL l' hl) w hw
  unfold hubW at k
  simp only [fast_force] at k
  have k := allL_iff.mp k c hc
  simp only [or2_iff] at k
  have th {l x : ℕ} (a : tK S c l x = true) (b : Nat.blt x (gK S.less (3 * w.s) (S.N - 1 - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l) = true) : False := by
    have a : c.B3 + tot (fun i => l - S.s i) c.n0 c.n1 c.n2 c.n3 ≤ x := Nat.le_of_ble_eq_true a
    exact absurd (key l) (not_le.mpr (lt_of_le_of_lt a (Nat.le_of_ble_eq_true b)))
  rcases k with k | ((k | k) | (k | k)) | (((k | k) | (k | k)) | k)
  · exact absurd three (not_le.mpr (Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 0 (by norm_num)) (not_le.mpr (c0' ▸ Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 1 (by norm_num)) (not_le.mpr (c1' ▸ Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 2 (by norm_num)) (not_le.mpr (c2' ▸ Nat.le_of_ble_eq_true k))
  · exact absurd (cnt_le 3 (by norm_num)) (not_le.mpr (c3' ▸ Nat.le_of_ble_eq_true k))
  · exact (th t0 k).elim
  · exact (th t1 k).elim
  · exact (th t2 k).elim
  · exact (th t3 k).elim
  · obtain ⟨x, hx, k⟩ := exL_iff k
    unfold eqW at k
    simp only [and2_iff] at k
    obtain ⟨a1, a2, a3⟩ := k
    have a1 : x.length = S.D := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true a1
    have wl : w.w.length = S.D := by rw [← tn.perm.length_eq, wd_len, hD]
    obtain rfl : x = w.w := cod_inj (by rw [a1, wl]) (small4_iff a2) w4 (Nat.eq_of_beq_eq_true a3)
    exact ⟨u0, e0, _, hx, tn⟩
end Tammes.Star
#print axioms Tammes.Star.hub_words2
