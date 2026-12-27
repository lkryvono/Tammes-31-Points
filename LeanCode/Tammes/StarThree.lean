import Tammes.StarThreeSum

/-! # The words around the greatest neighbour of a vertex of degree 3 (worker D)

`hub_three`: `Z` is the only vertex of degree 3, `H` a neighbour of `Z`; all other vertices have degrees from 4 to 7, every 3-cycle is a tile or the link of `Z`. Then the numbers of the vertices of
each degree and the word around `H` are in a list. All hypotheses except those about the triangulation are kernel checks (Tammes/StarThreeK.lean). -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas Hull27.Del StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {n : ℕ} {T : Atlas (n + 1)} {Z : Fin (n + 1)} {R g : Fin (n + 1) → Fin (n + 1) → ℝ} {Y : Fin (n + 1) → V} {c0 : ℝ} {h u l : Fin n}

/-! ### The mirror image -/
theorem dflip (D : Del.Hyp T Z) : Del.Hyp (Wide.flip T) Z := ⟨Wide.flip_regular D.r D.r.pure, D.d3, D.d4⟩
theorem rflip (D : Del.Hyp T Z) {x u y : Fin (n + 1)} (R : Rim T Z x u y) : Rim (Wide.flip T) Z x y u := ⟨Wide.tri_flip D.r R.c, Wide.tri_flip D.r R.b, Wide.tri_flip D.r R.a⟩
theorem tflip (D : Del.Hyp T Z) {i j k : Fin n} (t : (del T Z).Tri i j k) : (del (Wide.flip T) Z).Tri j i k := by
  rcases D.tri.mp t with t | t
  · exact tri_of (Wide.tri_flip D.r t)
  · exact tri_rim (rflip D t).rot.rot
/-- the last neighbour is the first one of the mirror image -/
theorem lk_flip (D : Del.Hyp T Z) (e : (del T Z).edge h u) (hl : lk (del T Z) h u (((del T Z).nbr h).card - 1) = l) : ∀ i, i ≤ ((del T Z).nbr h).card - 1 →
    lk (del (Wide.flip T) Z) h l i = lk (del T Z) h u (((del T Z).nbr h).card - 1 - i)
  | 0, _ => by rw [lk_zero, Nat.sub_zero, hl]
  | i + 1, hi => by
    rw [lk_succ, lk_flip D e hl i (by omega), show ((del T Z).nbr h).card - 1 - i = ((del T Z).nbr h).card - 1 - (i + 1) + 1 by omega, lk_succ]
    exact (tflip D (D.regular.corner (lk_edge D.regular e _))).rot.a.next
theorem wd_flip3 (D : Del.Hyp T Z) (e : (del T Z).edge h u) (hl : lk (del T Z) h u (((del T Z).nbr h).card - 1) = l) : wd (del (Wide.flip T) Z) h l = (wd (del T Z) h u).reverse := by
  have c (v : Fin n) : ((del (Wide.flip T) Z).nbr v).card = ((del T Z).nbr v).card := rfl
  refine List.ext_getElem (by simp [c]) fun i h1 h2 => ?_
  have h1 : i < ((del T Z).nbr h).card := by simpa [c] using h1
  rw [List.getElem_reverse]
  simp only [wd, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
  unfold cd
  rw [c, lk_flip D e hl i (by omega)]
theorem clflip (D : Del.Hyp T Z) (cl : ∀ x u y, (del T Z).edge x u → (del T Z).edge u y → (del T Z).edge y x → (del T Z).Tri x u y ∨ (del T Z).Tri y u x) :
    ∀ x u y, (del (Wide.flip T) Z).edge x u → (del (Wide.flip T) Z).edge u y → (del (Wide.flip T) Z).edge y x → (del (Wide.flip T) Z).Tri x u y ∨ (del (Wide.flip T) Z).Tri y u x := fun x u y a b c => by
  rcases cl x u y a b c with t | t
  · exact Or.inr (tflip D t).rot.rot
  · exact Or.inl (tflip D t).rot.rot

/-! ### The place of `Z` -/
theorem rim_end (D : Del.Hyp T Z) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u)) : (del T Z).edge h u ∧ lk (del T Z) h u (((del T Z).nbr h).card - 1) = l := by
  have r := D.regular
  have t := tri_rim Rm
  have e : (del T Z).edge h u := r.rev t.c.edge
  refine ⟨e, ?_⟩
  obtain ⟨i, hi, q⟩ := lk_ex r e t.a.edge
  have s : lk (del T Z) h u (i + 1) = lk (del T Z) h u 0 := by rw [lk_succ, q]; exact t.a.next
  by_cases j : i + 1 < ((del T Z).nbr h).card
  · have := lk_inj r e j (by omega) s
    omega
  · rw [show ((del T Z).nbr h).card - 1 = i by omega]; exact q

/-- the numbers of the other vertices of degree 4 to 8 -/
def CntO {nv : ℕ} (T : Atlas nv) (h : Fin nv) (N : List ℕ) : Prop := ∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = k).card = N.getD (k - 4) 0

theorem out_cnt3 {nv : ℕ} {T : Atlas nv} {h u : Fin nv} (r : T.Regular) (e : T.edge h u) (d4 : ∀ v, 4 ≤ (T.nbr v).card) {w : List ℕ} (wd' : Word T h u w) {n0 n1 n2 n3 : ℕ} (n : CntO T h [n0, n1, n2, n3])
    (out7 : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7) :
    (cnt (one4 0) w ≤ n0 ∧ cnt (one4 1) w ≤ n1 ∧ cnt (one4 2) w ≤ n2 ∧ cnt (one4 3) w ≤ n3) ∧
    ∀ j < 5, ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card = nth [n0 - cnt (one4 0) w, n1 - cnt (one4 1) w, n2 - cnt (one4 2) w, n3 - cnt (one4 3) w, 0] j := by
  have cw (j : ℕ) : cnt (one4 j) w = ((T.nbr h).filter fun x => (T.nbr x).card = j + 4).card := by
    rw [wd_of wd', card_filter]
    have := cnt_wd r e (one4 j)
    have : cnt (one4 j) (wd T h u) = ∑ x ∈ T.nbr h, one4 j (cd T x) := by exact_mod_cast this
    rw [this]
    refine sum_congr rfl fun x _ => ?_
    have ca : (T.nbr x).card = cd T x + 4 := by have := d4 x; unfold cd; omega
    unfold one4
    cases q : Nat.beq (cd T x) j with
    | true => rw [if_pos (by rw [ca, Nat.eq_of_beq_eq_true q])]
    | false => rw [if_neg (fun k => by rw [show cd T x = j by omega, Nat.beq_refl] at q; exact absurd q (by decide))]
  have sp (j : ℕ) : ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card + ((T.nbr h).filter fun x => (T.nbr x).card = j + 4).card = (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = j + 4).card := by
    have := split3 r (h := h) fun v => if v ≠ h ∧ (T.nbr v).card = j + 4 then 1 else 0
    rw [if_neg (fun q => q.1 rfl), zero_add, sum_congr rfl (fun v hv => by simp [(r.ne (mem_nbr.mp hv)).symm] : ∀ v ∈ T.nbr h, (if v ≠ h ∧ (T.nbr v).card = j + 4 then (1 : ℤ) else 0) = if (T.nbr v).card = j + 4 then 1 else 0),
      sum_congr rfl (fun v hv => by simp [(mem_filter.mp hv).2.1] : ∀ v ∈ Ou T h, (if v ≠ h ∧ (T.nbr v).card = j + 4 then (1 : ℤ) else 0) = if (T.nbr v).card = j + 4 then 1 else 0)] at this
    simp only [card_filter]
    refine (Nat.add_comm _ _).trans ?_
    exact_mod_cast this.symm
  have a0 := sp 0; have a1 := sp 1; have a2 := sp 2; have a3 := sp 3
  have b0 : (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = 0 + 4).card = n0 := n 4 (by omega) (by omega)
  have b1 : (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = 1 + 4).card = n1 := n 5 (by omega) (by omega)
  have b2 : (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = 2 + 4).card = n2 := n 6 (by omega) (by omega)
  have b3 : (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = 3 + 4).card = n3 := n 7 (by omega) (by omega)
  have c0' := cw 0; have c1' := cw 1; have c2' := cw 2; have c3' := cw 3
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun j hj => ?_⟩
  have h5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · show _ = n0 - _; omega
  · show _ = n1 - _; omega
  · show _ = n2 - _; omega
  · show _ = n3 - _; omega
  · show _ = 0
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv q => ?_)
    have := out7 v hv; omega

/-- **One word**: the class has the word in its list. -/
theorem one3 {m : ℕ} {b : List ℕ} {L : List Bk} (G : Good c0 m b L) (h1 : c0 < 1) {cls : List HCls} {en : E3} (ok : e3OK L cls en = true) (D : Del.Hyp T Z) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, (del T Z).edge x u → (del T Z).edge u y → (del T Z).edge y x → (del T Z).Tri x u y ∨ (del T Z).Tri y u x) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u))
    (d4 : ∀ v, 4 ≤ ((del T Z).nbr v).card) (d7 : ∀ v, v ≠ h → ((del T Z).nbr v).card ≤ 7) {c : HCls} (hc : c ∈ cls) (nn : CntO (del T Z) h [c.n0, c.n1, c.n2, c.n3]) (wd' : Word (del T Z) h u en.w) :
    en.w ∈ c.W := by
  obtain ⟨e, hl⟩ := rim_end D Rm
  have out7 : ∀ v ∈ Ou (del T Z) h, ((del T Z).nbr v).card ≤ 7 := fun v hv => d7 v (mem_filter.mp hv).2.1
  obtain ⟨⟨f0, f1, f2, f3⟩, cn⟩ := out_cnt3 D.regular e d4 wd' nn out7
  unfold e3OK at ok
  simp only [fast_force] at ok
  obtain ⟨k1, k2⟩ := and2_iff.mp ok
  rcases or2_iff.mp (allL_iff.mp k2 c hc) with k | k
  · exfalso
    rcases or2_iff.mp k with k | k <;> rcases or2_iff.mp k with k | k
    · have k : c.n0 < _ := Nat.le_of_ble_eq_true k
      omega
    · have k : c.n1 < _ := Nat.le_of_ble_eq_true k
      omega
    · have k : c.n2 < _ := Nat.le_of_ble_eq_true k
      omega
    · have k : c.n3 < _ := Nat.le_of_ble_eq_true k
      omega
  rcases or2_iff.mp k with k | k
  · exfalso
    obtain ⟨o, ho, k⟩ := exL_iff k
    obtain ⟨a, b⟩ := and2_iff.mp (allL_iff.mp k1 o ho)
    have a := eqL_iff a
    have ln : lng o.r.w = ((del T Z).nbr h).card := by rw [← a, len_eq, wd'.1]
    refine out_false3 G h1 b D M s cl e (by rw [← a]; exact wd') (by rw [ln]; exact hl) Rm (by rw [← a]; exact k) (fun v hv => ⟨d4 v, out7 v hv⟩) cn
  · obtain ⟨x, hx, k⟩ := exL_iff k
    rw [eqL_iff k]; exact hx
end Tammes.Star
