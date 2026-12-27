import Tammes.StarGate

/-! # One vertex of degree 8: the rows with the vertices outside after the star with its second ring (worker D)

`hub_turn`: as `hub_words` (Tammes/StarHub.lean), but the word is given as a turn, so that `gate` (Tammes/StarGate.lean) can follow. `out_none`: the degrees outside, no vertex of degree 8 there. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {h : Fin nv}

/-- **The words around the vertex of high degree**, as turns of the words of the class (proof as `hub_words`). `W`: the rows, `X`: the words with at most one neighbour of degree above 4 -/
theorem hub_turn {m : ℕ} {l : List ℕ} {S : HSet} {cls : List HCls} {S4 : List Sg} {W : List (List Rw)} {X : List Rw} (G : Good c0 m l P.L) (B : base P = true)
    (H : Hyp T c0 Y R g P.q P.e (mark T)) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (link : Linked (relation T) (support (relation T))) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (hN : S.N = nv) (hD : (T.nbr h).card = S.D) (D8 : 7 < S.D) (big : S.D + 2 < S.N)
    (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (hS : allL (sgOK P) S4 = true) (cS : covH S S4 = true) (hW : ∀ l ∈ W, allL (ringOK P) l = true)
    (hL : ∀ l ∈ W, hubL S cls l = true) (hX : allL (few S.D) X = true) (kC : allL (clsOK P S) cls = true) (kA : clsAll S cls = true) (kW : covW (4 ^ (S.D - 1)) S.D (X :: W) = true) :
    ∃ c ∈ cls, Wide.Counts T [c.n0, c.n1, c.n2, c.n3] ∧ ∃ u, T.edge h u ∧ ∃ x ∈ c.W, Turn (wd T h u) x := by
  have r := H.r
  have h8 : 7 < (T.nbr h).card := by rw [hD]; exact D8
  have d4 (v) : 4 ≤ (T.nbr v).card := by
    by_cases q : v = h
    · rw [q]; omega
    · exact (reg v q).1
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := d4 v; unfold cd; omega
  have C := pos_ok G B H
  -- a neighbour and the word
  obtain ⟨u0, hu0⟩ := card_pos.mp (show 0 < (T.nbr h).card by omega)
  have e0 := mem_nbr.mp hu0
  have z4 : ∀ a ∈ wd T h u0, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := reg _ (r.ne (lk_edge r e0 i)).symm
    unfold cd; omega
  have mix : Mixed T := mixed_low r d4 link fun v => by
    by_cases q : v = h
    · rw [q]; omega
    · have := reg v q; omega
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
  have so (f : ℕ → ℕ) : ∑ v ∈ univ.erase h, f (cd T v) = tot f (num 0) (num 1) (num 2) (num 3) := sum_other h8 reg n f
  have n1 : num 0 + num 1 + num 2 + num 3 = nv - 1 := by
    have a := so fun _ => 1
    rw [sum_const, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at a
    have b : tot (fun _ => 1) (num 0) (num 1) (num 2) (num 3) = num 0 * 1 + num 1 * 1 + (num 2 * 1 + num 3 * 1) := rfl
    omega
  have n2 : 4 * num 0 + 5 * num 1 + 6 * num 2 + 7 * num 3 + S.D + 12 = 6 * nv := by
    have a := so fun c => c + 4
    have b : tot (fun c => c + 4) (num 0) (num 1) (num 2) (num 3) = num 0 * 4 + num 1 * 5 + (num 2 * 6 + num 3 * 7) := rfl
    rw [← add_sum_erase _ _ (mem_univ h), sum_congr rfl fun v _ => ca v] at dg
    omega
  obtain ⟨c, hc, c0', c1', c2', c3'⟩ : ∃ c ∈ cls, c.n0 = num 0 ∧ c.n1 = num 1 ∧ c.n2 = num 2 ∧ c.n3 = num 3 := by
    have k := all_iff.mp (all_iff.mp kA (num 0) (by omega)) (num 3) (by omega)
    simp only [fast_force] at k
    have x1 : Nat.sub (Nat.add (Nat.add S.D 6) (num 3)) (Nat.mul 2 (num 0)) = num 1 := by show S.D + 6 + num 3 - 2 * num 0 = _; omega
    rw [x1] at k
    rcases or2_iff.mp k with k | k
    · have k : S.D + 6 + num 3 < 2 * num 0 := Nat.le_of_ble_eq_true k
      omega
    rcases or2_iff.mp k with k | k
    · have k : S.N ≤ num 0 + num 1 + num 3 := Nat.le_of_ble_eq_true k
      omega
    obtain ⟨c, hc, k⟩ := exL_iff k
    simp only [and2_iff] at k
    obtain ⟨⟨k0, k1⟩, k2, k3⟩ := k
    have k2 : c.n2 = S.N - 1 - (num 0 + num 1 + num 3) := Nat.eq_of_beq_eq_true k2
    exact ⟨c, hc, Nat.eq_of_beq_eq_true k0, Nat.eq_of_beq_eq_true k1, by omega, Nat.eq_of_beq_eq_true k3⟩
  rw [← c0', ← c1', ← c2', ← c3'] at n so
  refine ⟨c, hc, n, ?_⟩
  -- the budget
  have k := allL_iff.mp kC c hc
  unfold clsOK at k
  simp only [and2_iff] at k
  obtain ⟨b1, b2, ⟨t0, t1⟩, t2, t3⟩ := k
  rw [hN] at b1
  have b1 := hub_bud H dg h8 reg n b1
  have b2 : 3 * c.B ≤ c.B3 := Nat.le_of_ble_eq_true b2
  have b3 : ds T (pc T c0 R g P) ≤ c.B3 := b1.trans (by exact_mod_cast b2)
  have fs := far_sum (h := h) r C cl
  -- the vertices that do not touch the star
  have far : S.N - (1 + S.D + sumL w.w) ≤ (univ \ Near T h).card := by
    have a := near_card r d4 (h := h) (by
      by_contra q
      push_neg at q
      rw [filter_true_of_mem q] at mh
      omega)
    have b : sumL w.w = ∑ x ∈ T.nbr h, ((T.nbr x).card - 4) := cw fun x => x
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, b, hN, ← hD]
    omega
  have single (v) (hv : v ≠ h) : (S.s (cd T v) : ℝ) ≤ st T (pc T c0 R g P) v := by
    obtain ⟨q, hq, a⟩ := exL_iff (all_iff.mp cS _ (show cd T v < 4 by have := reg v hv; unfold cd; omega))
    obtain ⟨a1, a2⟩ := and2_iff.mp a
    have a2 : S.s (cd T v) ≤ q.s := Nat.le_of_ble_eq_true a2
    exact (Nat.cast_le.mpr a2).trans (sg_ok G B H (allL_iff.mp hS q hq) (by rw [ca, Nat.eq_of_beq_eq_true a1]))
  have key (l : ℕ) : gK S (3 * w.s) (S.N - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l
      ≤ c.B3 + tot (fun i => l - S.s i) c.n0 c.n1 c.n2 c.n3 := by
    have g1 : gK S (3 * w.s) (S.N - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l
        = 3 * w.s + l * (S.N - (1 + S.D + sumL w.w)) + tot (fun i => l - S.s i) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) := rfl
    rw [g1, tot_cnt _ w4, cw, ← so]
    have dj : Disjoint (univ \ Near T h) (T.nbr h) := disjoint_left.mpr fun v a b => (mem_sdiff.mp a).2 (near_1 (mem_nbr.mp b))
    have s1 : ∑ v ∈ univ \ Near T h, (l - S.s (cd T v)) + ∑ v ∈ T.nbr h, (l - S.s (cd T v)) ≤ ∑ v ∈ univ.erase h, (l - S.s (cd T v)) := by
      rw [← sum_union dj]
      refine sum_le_sum_of_subset fun v hv => mem_erase.mpr ⟨fun q => ?_, mem_univ _⟩
      rcases mem_union.mp hv with a | a
      · exact (mem_sdiff.mp a).2 (by rw [q]; exact near_h)
      · exact r.ne (mem_nbr.mp a) q.symm
    have s2 : (l * (univ \ Near T h).card : ℝ) ≤ ∑ v ∈ univ \ Near T h, st T (pc T c0 R g P) v + ((∑ v ∈ univ \ Near T h, (l - S.s (cd T v)) : ℕ) : ℝ) := by
      rw [Nat.cast_sum, ← sum_add_distrib, mul_comm, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun v hv => ?_
      have a := single v fun q => (mem_sdiff.mp hv).2 (by rw [q]; exact near_h)
      have b : (l : ℝ) ≤ S.s (cd T v) + ((l - S.s (cd T v) : ℕ) : ℝ) := by exact_mod_cast (show l ≤ S.s (cd T v) + (l - S.s (cd T v)) by omega)
      linarith
    have s3 : l * (S.N - (1 + S.D + sumL w.w)) ≤ l * (univ \ Near T h).card := Nat.mul_le_mul_left l far
    have s3 := (Nat.cast_le (α := ℝ)).mpr s3
    have s1 := (Nat.cast_le (α := ℝ)).mpr s1
    have fin : ((3 * w.s + l * (S.N - (1 + S.D + sumL w.w)) + ∑ v ∈ T.nbr h, (l - S.s (cd T v)) : ℕ) : ℝ) ≤ ((c.B3 + ∑ v ∈ univ.erase h, (l - S.s (cd T v)) : ℕ) : ℝ) := by
      rw [Nat.cast_add] at s1
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul 3 w.s]
      rw [Nat.cast_mul l (univ \ Near T h).card] at s3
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
  have th {l x : ℕ} (a : tK S c l x = true) (b : Nat.blt x (gK S (3 * w.s) (S.N - (1 + S.D + sumL w.w)) (cnt (one4 0) w.w) (cnt (one4 1) w.w) (cnt (one4 2) w.w) (cnt (one4 3) w.w) l) = true) : False := by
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

/-- the degrees outside: no vertex of degree 8 -/
theorem out_none {D : ℕ} (hD : (T.nbr h).card = D) (D8 : 7 < D) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    (∀ v, 4 ≤ (T.nbr v).card) ∧ (∀ v ∈ T.nbr h, v ≠ h → (T.nbr v).card ≤ 7) ∧ (∀ v ∈ Ou T h, (T.nbr v).card ≤ 8) ∧ ((Ou T h).filter fun v => (T.nbr v).card = 8).card = 0 := by
  have ou : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7 := fun v hv => (reg v (mem_filter.mp hv).2.1).2
  refine ⟨fun v => ?_, fun v _ ne => (reg v ne).2, fun v hv => (ou v hv).trans (by norm_num), card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv q => ?_)⟩
  · by_cases a : v = h
    · rw [a, hD]; omega
    exact (reg v a).1
  · have := ou v hv
    omega
end Tammes.Star
#print axioms Tammes.Star.hub_turn
#print axioms Tammes.Star.out_none
