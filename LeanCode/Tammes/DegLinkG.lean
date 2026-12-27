import Tammes.DegLink

/-! # One vertex of degree 3, the geometric part (worker D): `link_out` and `no_three` (see Tammes/DegLink.lean) -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

namespace LinkData
variable {D : LinkData}

/-- a vertex of degree 3 and its three neighbours, as a function of the number of the centre -/
structure Link (T : Atlas N) (c : ℕ → Fin N) : Prop where
  inj : ∀ i < 4, ∀ j < 4, c i = c j → i = j
  nb : ∀ v, T.edge (c 0) v ↔ v = c 1 ∨ v = c 2 ∨ v = c 3
  tri : ∀ i < 4, ∀ j < 4, 1 ≤ i → 1 ≤ j → i ≠ j → T.edge (c i) (c j)
  no : ∀ x u y, T.Tri x u y → ¬ (T.edge (c 0) x ∧ T.edge (c 0) u ∧ T.edge (c 0) y)

/-- outside the four centres -/
def Out (c : ℕ → Fin N) (v : Fin N) : Prop := ∀ i < 4, v ≠ c i

/-- what follows from the property of the 3-cycles -/
structure Full (T : Atlas N) (c : ℕ → Fin N) : Prop where
  opp : ∀ i < 4, 1 ≤ i → ∀ x u, T.edge (c i) x → T.edge (c i) u → T.edge x u → ¬ (T.edge (c 0) x ∧ T.edge (c 0) u) → T.turn x u = c i ∨ T.turn u x = c i
  no3 : ∀ i < 4, 1 ≤ i → ∀ x u y, T.Tri x u y → Out c x → ¬ (T.edge (c i) x ∧ T.edge (c i) u ∧ T.edge (c i) y)
  tip : ∀ i < 4, ∀ j < 4, 1 ≤ i → i < j → ∀ x y, Out c x → Out c y → x ≠ y → ¬ (T.edge (c i) x ∧ T.edge (c i) y ∧ T.edge (c j) x ∧ T.edge (c j) y)
  all : ∀ x, Out c x → ¬ (T.edge (c 1) x ∧ T.edge (c 2) x ∧ T.edge (c 3) x)

open Classical in
/-- the label of a vertex -/
def lb (T : Atlas N) (c : ℕ → Fin N) (v : Fin N) : ℕ :=
  if v = c 0 then 0 else if v = c 1 then 1 else if v = c 2 then 2 else if v = c 3 then 3 else
    (if (T.nbr v).card < 6 then 4 else 5) + 2 * ((if T.edge (c 1) v then 1 else 0) + 2 * (if T.edge (c 2) v then 1 else 0) + 4 * if T.edge (c 3) v then 1 else 0)

variable {c : ℕ → Fin N}
theorem lb_lt (v : Fin N) : lb T c v < 20 := by
  unfold lb; split_ifs <;> decide
theorem lb_c (K : Link T c) {i : ℕ} (hi : i < 4) : lb T c (c i) = i := by
  have h (i j : ℕ) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) : c i ≠ c j := fun e => ne (K.inj i hi j hj e)
  unfold lb
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · simp
  · simp [h 1 0]
  · simp [h 2 0, h 2 1]
  · simp [h 3 0, h 3 1, h 3 2]
theorem out_of {v : Fin N} (h0 : v ≠ c 0) (h1 : v ≠ c 1) (h2 : v ≠ c 2) (h3 : v ≠ c 3) : Out c v := fun i hi => by
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals assumption
theorem lb_out {v : Fin N} (h : Out c v) : lb T c v = (if (T.nbr v).card < 6 then 4 else 5) +
    2 * ((open Classical in if T.edge (c 1) v then 1 else 0) + 2 * (open Classical in if T.edge (c 2) v then 1 else 0) + 4 * open Classical in if T.edge (c 3) v then 1 else 0) := by
  unfold lb; rw [if_neg (h 0 (by omega)), if_neg (h 1 (by omega)), if_neg (h 2 (by omega)), if_neg (h 3 (by omega))]
theorem lb_out4 {v : Fin N} (h : Out c v) : 4 ≤ lb T c v := by rw [lb_out h]; split_ifs <;> omega
theorem lb_i (K : Link T c) {i : ℕ} (hi : i < 4) {v : Fin N} : lb T c v = i ↔ v = c i := by
  refine ⟨fun h => ?_, fun h => by rw [h, lb_c K hi]⟩
  by_contra ne
  by_cases o : Out c v
  · have := lb_out4 (T := T) o; omega
  · unfold Out at o; push Not at o
    obtain ⟨j, hj, e⟩ := o
    rw [e, lb_c K hj] at h; subst h; exact ne e
theorem lb_out_iff (K : Link T c) {v : Fin N} : 4 ≤ lb T c v ↔ Out c v :=
  ⟨fun h i hi e => by rw [e, lb_c K hi] at h; omega, lb_out4⟩

theorem lb_nc (r : T.Regular) (K : Link T c) {i : ℕ} (hi : i < 4) (v : Fin N) : nc i (lb T c v) = true ↔ T.edge (c i) v := by
  by_cases o : Out c v
  · have o4 := lb_out4 (T := T) o
    by_cases i0 : i = 0
    · subst i0
      have : ¬ T.edge (c 0) v := fun e => by
        rcases (K.nb v).mp e with h | h | h
        · exact o 1 (by omega) h
        · exact o 2 (by omega) h
        · exact o 3 (by omega) h
      simp only [nc, if_true, this, iff_false, decide_eq_true_eq]; omega
    · have a : ¬ lb T c v < 4 := by omega
      simp only [nc, if_neg i0, if_neg a, decide_eq_true_eq]
      rw [lb_out o]
      by_cases d : (T.nbr v).card < 6 <;> by_cases e1 : T.edge (c 1) v <;> by_cases e2 : T.edge (c 2) v <;> by_cases e3 : T.edge (c 3) v <;>
        (obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega) <;> simp [d, e1, e2, e3]
  · unfold Out at o; push Not at o
    obtain ⟨j, hj, rfl⟩ := o
    rw [lb_c K hj]
    have nb0 (k : ℕ) (hk : k < 4) (h1 : 1 ≤ k) : T.edge (c 0) (c k) := (K.nb _).mpr (by
      obtain rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
    by_cases i0 : i = 0
    · subst i0
      simp only [nc, if_true, decide_eq_true_eq]
      constructor
      · intro h; exact nb0 j hj h.1
      · intro e
        have : j ≠ 0 := fun h => by subst h; exact r.ne e rfl
        omega
    · simp only [nc, if_neg i0, if_pos hj, decide_eq_true_eq]
      constructor
      · intro h
        by_cases j0 : j = 0
        · subst j0; exact r.rev (nb0 i hi (by omega))
        · exact K.tri i hi j hj (by omega) (by omega) (Ne.symm h)
      · intro e h; subst h; exact r.ne e rfl

theorem opp_eq' (r : T.Regular) {C : Fin N} {x u y : Fin N} (t : T.Tri x u y) (h : T.edge C x → T.edge C u → T.turn x u = C ∨ T.turn u x = C)
    [Decidable (T.edge C x ∧ T.edge C u)] : opp T C x u = if y = C then 1 else if T.edge C x ∧ T.edge C u then -1 else 0 := by
  unfold opp
  have s := r.sides t.xu
  rw [t.a.next] at s
  rw [t.a.next]
  by_cases hy : y = C
  · rw [if_pos hy, if_pos hy, if_neg fun k => s (hy.trans k.symm)]; rfl
  · rw [if_neg hy, if_neg hy]
    by_cases k : T.turn u x = C
    · have q := r.corner (r.rev t.xu)
      rw [k] at q
      rw [if_pos k, if_pos ⟨r.rev q.uy, q.yx⟩]; rfl
    · rw [if_neg k, if_neg]
      · rfl
      rintro ⟨e1, e2⟩
      rcases h e1 e2 with a | a
      · exact hy (t.a.next.symm.trans a)
      · exact k a

theorem lk_iff (r : T.Regular) (K : Link T c) (v : Fin N) : lk (lb T c v) = true ↔ T.edge (c 0) v := by
  rw [← lb_nc r K (show 0 < 4 by omega) v]; simp [lk, nc]

theorem ad_tile (r : T.Regular) (K : Link T c) (F : D.full = true → Full T c) {x u y : Fin N} (t : T.Tri x u y) : D.ad (lb T c x) (lb T c u) (lb T c y) = true := by
  have a0 (x u y : Fin N) (t : T.Tri x u y) : ad0 (lb T c x) (lb T c u) (lb T c y) = true := by
    unfold ad0
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.and_eq_true]
    by_cases h : lb T c x < 4
    · right
      have e := (lb_i K h).mp rfl
      rw [lb_nc r K h, lb_nc r K h, ← e]; exact ⟨t.xu, r.rev t.yx⟩
    · exact Or.inl h
  have a1 (x u y : Fin N) (t : T.Tri x u y) (f : D.full = true) : ad1 (lb T c x) (lb T c u) (lb T c y) = true := by
    have F := F f
    rw [ad1_iff]
    refine ⟨?_, fun h => ?_, ?_⟩
    · by_cases o : Out c x
      · have := F.all x o
        rw [lb_out o]
        split_ifs <;> first | omega | exact absurd ⟨‹_›, ‹_›, ‹_›⟩ this
      · have := mt (lb_out_iff (T := T) K).mp o; omega
    · have o : Out c x := (lb_out_iff (T := T) K).mp (by simpa [out] using h)
      have q (i : ℕ) (hi : i < 4) (h1 : 1 ≤ i) : no3 i (lb T c x) (lb T c u) (lb T c y) = true := by
        have := F.no3 i hi h1 x u y t o
        rw [← lb_nc r K hi, ← lb_nc r K hi, ← lb_nc r K hi] at this
        unfold no3; simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true]; tauto
      exact ⟨q 1 (by omega) le_rfl, q 2 (by omega) (by omega), q 3 (by omega) (by omega)⟩
    · have q (i j : ℕ) (hi : i < 4) (hj : j < 4) (h1 : 1 ≤ i) (ij : i < j) : tip i j (lb T c x) (lb T c u) = true := by
        unfold tip
        simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true, lb_nc r K hi, lb_nc r K hj, out, decide_eq_true_eq, lb_out_iff K]
        rintro ⟨⟨⟨⟨⟨o1, o2⟩, e1⟩, e2⟩, e3⟩, e4⟩
        exact F.tip i hi j hj h1 ij x u o1 o2 (r.ne t.xu) ⟨e1, e2, e3, e4⟩
      exact ⟨q 1 2 (by omega) (by omega) le_rfl (by omega), q 1 3 (by omega) (by omega) le_rfl (by omega), q 2 3 (by omega) (by omega) (by omega) (by omega)⟩
  rw [ad_iff]
  refine ⟨⟨a0 x u y t, a0 u y x t.rot, a0 y x u t.rot.rot⟩, ?_, fun f => ⟨a1 x u y t f, a1 u y x t.rot f, a1 y x u t.rot.rot f⟩⟩
  have := K.no x u y t
  rw [← lb_nc r K (by omega : 0 < 4), ← lb_nc r K (by omega : 0 < 4), ← lb_nc r K (by omega : 0 < 4)] at this
  unfold no3; simp only [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Bool.and_eq_true]; tauto

/-- **The degrees around a vertex of degree 3 are not those of `k`**, if the rows hold and the numbers fit. -/
theorem link_out (D : LinkData) (h1 : c0 < 1) (h : ∀ r ∈ D.rows, Holds c0 r) (pre : D.Pre) {k : ℕ → ℕ} (num : D.Num N k) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (K : Link T c)
    (F : D.full = true → Full T c) (dk : ∀ i < 4, (T.nbr (c i)).card = k i) (d3 : (T.nbr (c 0)).card = 3)
    (deg : ∀ v, Out c v → D.lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ D.hi) : False := by
  classical
  obtain ⟨w0, low⟩ := pre
  have r := H.sphere.toRegular
  have M := H.toMetric
  let l : Fin N → ℕ := lb T c
  let o : ℕ → Fin N → Fin N → ℤ := fun i x u => if D.al i (l x) (l u) then opp T (c i) x u else 0
  have eo {i : ℕ} (hi : i < 4) {x u y : Fin N} (t : T.Tri x u y) : o i x u = D.sg i (l x) (l u) (l y) := by
    simp only [o, sg]
    by_cases a : D.al i (l x) (l u) = true
    · rw [if_pos a, if_pos a, opp_eq' r t fun e1 e2 => ?_]
      · simp only [lb_i K hi, Bool.and_eq_true, l, lb_nc r K hi]
      · unfold al at a
        rcases Nat.eq_zero_or_pos i with i0 | i0
        · subst i0; exact r.rim_three d3 e1 e2 t.xu
        · have a : D.full = true ∧ ¬ (lk (l x) = true ∧ lk (l u) = true) := by
            have ne : i ≠ 0 := by omega
            have a' : D.full = true ∧ (lk (l x) = false ∨ lk (l u) = false) := by simpa [ne] using a
            exact ⟨a'.1, fun ⟨p, q⟩ => by rcases a'.2 with z | z <;> simp_all⟩
          rw [show (lk (l x) = true) = _ from propext (lk_iff r K x), show (lk (l u) = true) = _ from propext (lk_iff r K u)] at a
          exact (F a.1).opp i hi i0 x u e1 e2 t.xu a.2
    · rw [if_neg a, if_neg a]
  have ar (i : ℕ) (x u : Fin N) : o i u x = -o i x u := by simp only [o, al_comm i (l u), opp_rev (c i) x u]; split_ifs <;> simp
  let p : Fin N → Fin N → ℤ := fun x u => D.P (l x) + ∑ i ∈ range 4, ((if u = c i then D.rr i (l x) else 0) + if T.turn x u = c i then D.rr i (l x) else 0)
  have ep {x u y : Fin N} (t : T.Tri x u y) : p x u = D.pr (l x) (l u) (l y) := by
    simp only [p, pr, su_eq, ex, t.a.next]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    simp only [l, lb_i K hi]
  have lk' {x u : Fin N} := look_comm D.es (l x) (l u)
  have key := sum_corners r M s h1 (fun v => D.W (l v)) (fun x u => (D.ed (l x) (l u)).n) (fun x u => (D.ed (l x) (l u)).q)
    (fun x u => ∑ i ∈ range 4, o i x u * (D.ed (l x) (l u)).b.getD i 0) p (fun x u => ∑ i ∈ range 4, o i x u * (D.ed (l x) (l u)).B.getD i 0)
    (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _) (fun x u _ => by rw [show (D.ed (l x) (l u)).n = _ from lk'.1]; rfl)
    (fun x u _ => by rw [show (D.ed (l x) (l u)).q = _ from lk'.2.1]; rfl)
    (fun x u _ => by rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_; rw [ar i x u, show (D.ed (l x) (l u)).b = _ from lk'.2.2.1]; unfold ed; ring)
    (fun x u _ => by rw [← sum_neg_distrib]; refine sum_congr rfl fun i _ => ?_; rw [ar i x u, show (D.ed (l x) (l u)).B = _ from lk'.2.2.2]; unfold ed; ring)
    (fun x u y t => by
      have q := Ok.all h (lb_lt x) (lb_lt u) (lb_lt y) (ad_tile r K F t)
      have eb {x u y : Fin N} (t : T.Tri x u y) (f : List ℤ) : ∑ i ∈ range 4, o i x u * f.getD i 0 = su fun i => D.sg i (l x) (l u) (l y) * f.getD i 0 := by
        rw [su_eq]; exact sum_congr rfl fun i hi => by rw [eo (mem_range.mp hi) t]
      unfold Ok at q
      rw [ep t, ep t.rot, ep t.rot.rot, eb t, eb t.rot, eb t.rot.rot, eb t, eb t.rot, eb t.rot.rot]
      exact q)
  have sp (x : Fin N) : ∑ u ∈ T.nbr x, p x u = (T.nbr x).card * D.P (l x) + ∑ i ∈ range 4, if nc i (l x) then 2 * D.rr i (l x) else 0 := by
    simp only [p, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [← sum_add_distrib]
    simp_rw [← sum_add_distrib]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [TwoData.sum_in r (c i) x]
    simp only [l, lb_nc r K (mem_range.mp hi)]
  simp only [sp] at key
  have dg := H.darts
  let F' : Fin N → ℝ := fun v => 2 * Real.pi * (D.W (l v) : ℝ) - (((T.nbr v).card * D.P (l v) + ∑ i ∈ range 4, if nc i (l v) then 2 * D.rr i (l v) else 0 : ℤ) : ℝ) / 2 ^ 16
    + (D.L : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) + ((∑ i ∈ range 4, if nc i (l v) then D.v.getD i 0 else 0 : ℤ) : ℝ) / 2 ^ 16
  have stl (v : Fin N) {z : ℤ} (hz : z ≤ D.st (l v) (T.nbr v).card) : (z : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ F' v := by
    have a := two_pi_ge (w0 (l v) (lb_lt v))
    have h' : (z : ℝ) ≤ D.st (l v) (T.nbr v).card := by exact_mod_cast hz
    have b : (z : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ (D.st (l v) (T.nbr v).card : ℝ) / 10 ^ 6 / 2 ^ 16 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h' (by norm_num)) (by norm_num)
    refine b.trans (le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (sub_le_sub_right a _) _) _))
    have e : D.st (l v) (T.nbr v).card = D.W (l v) * piHi + (-((T.nbr v).card * D.P (l v)) + D.L * (6 - (T.nbr v).card) +
        ((∑ i ∈ range 4, if nc i (l v) then D.v.getD i 0 else 0) - ∑ i ∈ range 4, if nc i (l v) then 2 * D.rr i (l v) else 0)) * 10 ^ 6 := by
      unfold st; rw [su_eq, ← sum_sub_distrib]
      congr 4
      funext i; split_ifs <;> simp
    rw [e]; push_cast; ring
  let G : Fin N → ℝ := fun v => (D.m : ℝ) / 2 ^ 16 + ∑ i ∈ range 4, if v = c i then (D.st i (k i) : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16 else 0
  have le : ∀ v, G v ≤ F' v := by
    intro v
    by_cases o : Out c v
    · have q := deg v o
      have fin : D.m * 10 ^ 6 ≤ D.st (l v) (T.nbr v).card := by
        let m : ℕ := (if T.edge (c 1) v then 1 else 0) + 2 * (if T.edge (c 2) v then 1 else 0) + 4 * if T.edge (c 3) v then 1 else 0
        have hm : m < 8 := by simp only [m]; split_ifs <;> omega
        have q' := low m hm _ q.2 q.1
        have e : l v = (if (T.nbr v).card < 6 then 4 else 5) + 2 * m := by simp only [l, lb_out o, m]
        by_cases h6 : (T.nbr v).card < 6
        · rw [e, if_pos h6]; exact q'.1 h6
        · rw [e, if_neg h6]; exact q'.2 (not_lt.mp h6)
      have := stl v fin
      have cst : ((D.m * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (D.m : ℝ) / 2 ^ 16 := by push_cast; ring
      rw [cst] at this
      simp only [G]
      rw [sum_eq_zero fun i hi => if_neg (o i (mem_range.mp hi))]; linarith
    · unfold Out at o; push Not at o
      obtain ⟨j, hj, rfl⟩ := o
      have := stl (c j) (z := D.st j (k j)) (by rw [show l (c j) = j from lb_c K hj, dk j hj])
      simp only [G]
      rw [sum_eq_single_of_mem j (mem_range.mpr hj) fun i hi ne => if_neg fun e => ne (K.inj i (mem_range.mp hi) j hj e.symm), if_pos rfl]; linarith
  have q := sum_le_sum fun v (_ : v ∈ univ) => le v
  have b' : ∑ v, (D.L : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((D.L : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have b'' : ∑ v, ((∑ i ∈ range 4, if nc i (l v) then D.v.getD i 0 else 0 : ℤ) : ℝ) / 2 ^ 16 = ((su fun i => k i * D.v.getD i 0 : ℤ) : ℝ) / 2 ^ 16 := by
    rw [← sum_div, ← Int.cast_sum, sum_comm, su_eq]
    congr 2
    refine sum_congr rfl fun i hi => ?_
    have hi := mem_range.mp hi
    rw [← dk i hi, ← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext v; simp only [mem_filter, mem_univ, true_and, l, lb_nc r K hi, Atlas.mem_nbr]
  simp only [F', sum_add_distrib, sum_sub_distrib, b', b'', ← mul_sum, ← sum_div] at q
  have g1 : ∑ v, G v = N * ((D.m : ℝ) / 2 ^ 16) + ∑ i ∈ range 4, ((D.st i (k i) : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16) := by
    simp only [G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq' univ (c i)]; simp
  have g2 : ∑ i ∈ range 4, ((D.st i (k i) : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16) = (D.st 0 (k 0) : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 1 (k 1) : ℝ) / 10 ^ 6 / 2 ^ 16
      + (D.st 2 (k 2) : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 3 (k 3) : ℝ) / 10 ^ 6 / 2 ^ 16 - 4 * ((D.m : ℝ) / 2 ^ 16) := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
  rw [g1, g2] at q
  unfold Num at num
  have t : (((12 * D.L + su fun i => k i * D.v.getD i 0) * 10 ^ 6 : ℤ) : ℝ) < (((su fun i => D.st i (k i)) + (N - 4) * D.m * 10 ^ 6 : ℤ) : ℝ) := by exact_mod_cast num
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have k1 : ∑ v, (D.W (l v) : ℝ) = ((∑ v, D.W (l v) : ℤ) : ℝ) := by push_cast; rfl
  have k2 : ∀ f : Fin N → ℤ, ∑ v, ((f v : ℤ) : ℝ) = ((∑ v, f v : ℤ) : ℝ) := fun f => by push_cast; rfl
  rw [k1, k2 fun v => _] at q
  have key' := div_le_div_of_nonneg_right key (by norm_num : (0 : ℝ) ≤ 2 ^ 16)
  have u1 : 2 * Real.pi * 2 ^ 16 * ((∑ v, D.W (l v) : ℤ) : ℝ) / 2 ^ 16 = 2 * Real.pi * ((∑ v, D.W (l v) : ℤ) : ℝ) := by ring
  rw [u1] at key'
  have u2 : (((12 * D.L + su fun i => k i * D.v.getD i 0) * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = 12 * ((D.L : ℝ) / 2 ^ 16) + ((su fun i => k i * D.v.getD i 0 : ℤ) : ℝ) / 2 ^ 16 := by push_cast; ring
  have u3 : (((su fun i => D.st i (k i)) + (N - 4) * D.m * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (D.st 0 (k 0) : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 1 (k 1) : ℝ) / 10 ^ 6 / 2 ^ 16
      + (D.st 2 (k 2) : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 3 (k 3) : ℝ) / 10 ^ 6 / 2 ^ 16 + (N - 4) * ((D.m : ℝ) / 2 ^ 16) := by unfold su; push_cast; ring
  rw [u2, u3] at t'
  linarith
end LinkData
end Tammes
#print axioms Tammes.LinkData.link_out
