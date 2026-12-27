import Tammes.DegMix
import Tammes.StarSum

/-! # Two exceptional vertices (worker D; certificates of worker X4, cert/work/x4/aux/TWO.md)

`A` and `B` have the degrees `k0` and `k1`, all other vertices have degrees between `lo` and `hi`. Labels: 0 for `A`, 1 for `B`, `2 + 2 m` for another vertex of degree at most 5 and
`3 + 2 m` for one of degree at least 6, where the bits of `m` say whether it is a neighbour of `A` and of `B`. Weights and corner prices depend on the labels; an additional price
`r0` is paid at a corner in a tile that contains `A`, and `r1` in a tile that contains `B`. Around a centre whose neighbours span no other edges (`rim0`, `rim1`) a transfer passes
through the edges opposite the centre. `two_centres`: the numbers exclude such a pair. It is used for 3 and 3, 3 and 8, 8 and 8, 3 and 9 at 25, 26 and 31 points, where the
inequality with labels for the degrees only (`no_pair`) is too weak. -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

/-- the data of an edge between the labels `i ≤ j`: convexity `n x + q x²`, transfers `b x` and `B` for both centres -/
structure TwoEdge where
  (i j n q : ℕ) (b0 b1 B0 B1 : ℤ)
structure TwoData where
  (k0 k1 lo hi : ℕ) (adj rim0 rim1 : Bool) (w p r0 r1 : List ℤ) (es : List TwoEdge) (L V0 V1 m : ℤ)

namespace TwoData
variable (D : TwoData)
def W (a : ℕ) : ℤ := D.w.getD a 0
def P (a : ℕ) : ℤ := D.p.getD a 0
def look (es : List TwoEdge) (a b : ℕ) : TwoEdge :=
  List.rec ⟨a, b, 0, 0, 0, 0, 0, 0⟩ (fun e _ ih => if e.i = min a b ∧ e.j = max a b then e else ih) es
def ed (a b : ℕ) : TwoEdge := look D.es a b
/-- the vertices with this label are neighbours of the first (second) centre -/
def nc0 (a : ℕ) : Bool := (decide (a = 1) && D.adj) || (decide (2 ≤ a) && decide ((a - 2) / 2 % 2 = 1))
def nc1 (a : ℕ) : Bool := (decide (a = 0) && D.adj) || (decide (2 ≤ a) && decide ((a - 2) / 4 % 2 = 1))
def sg0 (a b c : ℕ) : ℤ := if D.rim0 then if c = 0 then 1 else if D.nc0 a && D.nc0 b then -1 else 0 else 0
def sg1 (a b c : ℕ) : ℤ := if D.rim1 then if c = 1 then 1 else if D.nc1 a && D.nc1 b then -1 else 0 else 0
def sd (a b c : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.W a + D.W b, (D.ed a b).n, (D.ed a b).q, D.sg0 a b c * (D.ed a b).b0 + D.sg1 a b c * (D.ed a b).b1)
def cs (a b c : ℕ) : ℤ := D.sg0 a b c * (D.ed a b).B0 + D.sg1 a b c * (D.ed a b).B1
def x0 (a b c : ℕ) : ℤ := (if b = 0 then D.r0.getD a 0 else 0) + if c = 0 then D.r0.getD a 0 else 0
def x1 (a b c : ℕ) : ℤ := (if b = 1 then D.r1.getD a 0 else 0) + if c = 1 then D.r1.getD a 0 else 0
def pr (a b c : ℕ) : ℤ := D.P a + D.x0 a b c + D.x1 a b c
def tot (a b c : ℕ) : ℤ := D.pr a b c + D.pr b c a + D.pr c a b - (D.cs a b c + D.cs b c a + D.cs c a b)
def row (a b c : ℕ) : Row := (D.sd a b c, D.sd b c a, D.sd c a b, D.tot a b c)
/-- the tile exists: no centre twice, the other corners of a tile with a centre are its neighbours, no tile of three neighbours -/
def ad0 (a b c : ℕ) : Bool := (!decide (a = 0) || (D.nc0 b && D.nc0 c)) && (!decide (a = 1) || (D.nc1 b && D.nc1 c))
def ad (a b c : ℕ) : Bool := D.ad0 a b c && D.ad0 b c a && D.ad0 c a b && !(D.rim0 && D.nc0 a && D.nc0 b && D.nc0 c) && !(D.rim1 && D.nc1 a && D.nc1 b && D.nc1 c)
def trips : List (ℕ × ℕ × ℕ) := (List.range 10).flatMap fun a => (List.range 10).flatMap fun b => (List.range 10).filterMap fun c =>
  if a ≤ b ∧ b ≤ c ∧ D.ad a b c = true then some (a, b, c) else none
def rows : List Row := D.trips.map fun t => D.row t.1 t.2.1 t.2.2
/-- a vertex with the label `l` and the degree `d`, times `10 ^ 6` -/
def st (l d : ℕ) : ℤ := D.W l * piHi + (-(d * D.P l) + D.L * (6 - d) + (if D.nc0 l then D.V0 - 2 * D.r0.getD l 0 else 0) + if D.nc1 l then D.V1 - 2 * D.r1.getD l 0 else 0) * 10 ^ 6
def Num (N : ℕ) : Prop := (∀ l < 10, D.W l ≤ 0) ∧ D.P 0 = D.P 0 ∧
  (∀ m < 4, ∀ d ≤ D.hi, D.lo ≤ d → (d < 6 → D.m * 10 ^ 6 ≤ D.st (2 + 2 * m) d) ∧ (6 ≤ d → D.m * 10 ^ 6 ≤ D.st (3 + 2 * m) d)) ∧
    (12 * D.L + D.k0 * D.V0 + D.k1 * D.V1) * 10 ^ 6 < D.st 0 D.k0 + D.st 1 D.k1 + (N - 2) * D.m * 10 ^ 6
instance (N : ℕ) : Decidable (D.Num N) := by unfold Num; infer_instance

variable {D}
theorem look_comm (es : List TwoEdge) (a b : ℕ) : (look es a b).n = (look es b a).n ∧ (look es a b).q = (look es b a).q ∧ (look es a b).b0 = (look es b a).b0 ∧
    (look es a b).b1 = (look es b a).b1 ∧ (look es a b).B0 = (look es b a).B0 ∧ (look es a b).B1 = (look es b a).B1 := by
  induction es with
  | nil => simp [look]
  | cons e l ih =>
    simp only [look, min_comm b a, max_comm b a] at ih ⊢
    split_ifs
    · simp
    · exact ih
theorem sg0_comm (a b c : ℕ) : D.sg0 a b c = D.sg0 b a c := by unfold sg0; rw [Bool.and_comm]
theorem sg1_comm (a b c : ℕ) : D.sg1 a b c = D.sg1 b a c := by unfold sg1; rw [Bool.and_comm]
theorem sd_comm (a b c : ℕ) : D.sd a b c = D.sd b a c := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := look_comm D.es a b
  unfold sd ed; rw [h1, h2, h3, h4, sg0_comm, sg1_comm, add_comm (D.W a)]
theorem cs_comm (a b c : ℕ) : D.cs a b c = D.cs b a c := by
  obtain ⟨-, -, -, -, h5, h6⟩ := look_comm D.es a b
  unfold cs ed; rw [h5, h6, sg0_comm, sg1_comm]
theorem pr_comm (a b c : ℕ) : D.pr a b c = D.pr a c b := by unfold pr x0 x1; ring
theorem tot_swap (a b c : ℕ) : D.tot c b a = D.tot a b c := by
  unfold tot; rw [cs_comm c b a, cs_comm b a c, cs_comm a c b, pr_comm c b a, pr_comm b a c, pr_comm a c b]; ring
theorem tot_rot (a b c : ℕ) : D.tot b c a = D.tot a b c := by unfold tot; ring
theorem ad0_comm (a b c : ℕ) : D.ad0 a b c = D.ad0 a c b := by unfold ad0; rw [Bool.and_comm (D.nc0 b), Bool.and_comm (D.nc1 b)]
theorem ad_rot {a b c : ℕ} (h : D.ad a b c = true) : D.ad b c a = true := by
  simp only [ad, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
  refine ⟨⟨⟨⟨a2, a3⟩, a1⟩, ?_⟩, ?_⟩
  · rw [← a4]; cases D.rim0 <;> cases D.nc0 a <;> cases D.nc0 b <;> cases D.nc0 c <;> rfl
  · rw [← a5]; cases D.rim1 <;> cases D.nc1 a <;> cases D.nc1 b <;> cases D.nc1 c <;> rfl
theorem ad_swap {a b c : ℕ} (h : D.ad a b c = true) : D.ad c b a = true := by
  simp only [ad, Bool.and_eq_true, Bool.not_eq_true'] at h ⊢
  obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := h
  refine ⟨⟨⟨⟨by rw [ad0_comm]; exact a3, by rw [ad0_comm]; exact a2⟩, by rw [ad0_comm]; exact a1⟩, ?_⟩, ?_⟩
  · rw [← a4]; cases D.rim0 <;> cases D.nc0 a <;> cases D.nc0 b <;> cases D.nc0 c <;> rfl
  · rw [← a5]; cases D.rim1 <;> cases D.nc1 a <;> cases D.nc1 b <;> cases D.nc1 c <;> rfl

/-- the bound of a tile with these labels -/
def Ok (D : TwoData) (c0 : ℝ) (a b c : ℕ) : Prop := TileBound c0 (D.sd a b c) (D.sd b c a) (D.sd c a b) (D.tot a b c)
theorem Ok.rot {a b c : ℕ} (h : D.Ok c0 a b c) : D.Ok c0 b c a := by unfold Ok; rw [tot_rot]; exact TileBound.rot' h
theorem Ok.swap {a b c : ℕ} (h : D.Ok c0 a b c) : D.Ok c0 c b a := by
  unfold Ok; rw [tot_swap, sd_comm c b a, sd_comm b a c, sd_comm a c b]; exact TileBound.rot' (TileBound.swap' h)

theorem Ok.all (h : ∀ r ∈ D.rows, Holds c0 r) {a b c : ℕ} (ha : a < 10) (hb : b < 10) (hc : c < 10) (k : D.ad a b c = true) : D.Ok c0 a b c := by
  have s : ∀ a b c, a < 10 → b < 10 → c < 10 → a ≤ b → b ≤ c → D.ad a b c = true → D.Ok c0 a b c := by
    intro a b c ha hb hc ab bc k
    have q : (a, b, c) ∈ D.trips := by
      unfold trips
      simp only [List.mem_flatMap, List.mem_filterMap, List.mem_range]
      exact ⟨a, ha, b, hb, c, hc, by rw [if_pos ⟨ab, bc, k⟩]⟩
    have q' : D.row a b c ∈ D.rows := List.mem_map_of_mem (f := fun t : ℕ × ℕ × ℕ => D.row t.1 t.2.1 t.2.2) q
    have := h (D.row a b c) q'
    unfold Holds row at this
    unfold Ok; exact this
  rcases le_total a b with a1 | a1 <;> rcases le_total b c with a2 | a2 <;> rcases le_total a c with a3 | a3
  · exact s a b c ha hb hc a1 a2 k
  · exact s a b c ha hb hc a1 a2 k
  · exact (s a c b ha hc hb a3 a2 (ad_swap (ad_rot k))).rot.swap
  · exact (s c a b hc ha hb a3 a1 (ad_rot (ad_rot k))).rot
  · exact (s b a c hb ha hc a1 a3 (ad_swap (ad_rot (ad_rot k)))).rot.rot.swap
  · exact (s b c a hb hc ha a2 a3 (ad_rot k)).rot.rot
  · exact (s c b a hc hb ha a2 a1 (ad_swap k)).swap
  · exact (s c b a hc hb ha a2 a1 (ad_swap k)).swap

open Classical in
/-- the label of a vertex -/
def lb (T : Atlas N) (A B v : Fin N) : ℕ :=
  if v = A then 0 else if v = B then 1 else (if (T.nbr v).card < 6 then 2 else 3) + 2 * ((if T.edge A v then 1 else 0) + 2 * if T.edge B v then 1 else 0)

variable {A B : Fin N}
theorem lb_lt (v : Fin N) : lb T A B v < 10 := by unfold lb; split_ifs <;> omega
theorem lb_A : lb T A B A = 0 := by simp [lb]
theorem lb_B (ne : A ≠ B) : lb T A B B = 1 := by simp [lb, ne.symm]
theorem lb_0 {v : Fin N} : lb T A B v = 0 ↔ v = A := by unfold lb; split_ifs <;> simp_all
theorem lb_1 (ne : A ≠ B) {v : Fin N} : lb T A B v = 1 ↔ v = B := by
  unfold lb; split_ifs <;> simp_all <;> omega
theorem lb_nc0 (r : T.Regular) (ne : A ≠ B) (ha : T.edge A B ↔ D.adj = true) (v : Fin N) : D.nc0 (lb T A B v) = true ↔ T.edge A v := by
  unfold nc0
  by_cases a : v = A
  · subst a; rw [lb_A]; simp; exact fun h => r.ne h rfl
  by_cases b : v = B
  · subst b; rw [lb_B ne]; simp [ha]
  unfold lb; rw [if_neg a, if_neg b]
  by_cases c : (T.nbr v).card < 6 <;> by_cases d : T.edge A v <;> by_cases e : T.edge B v <;> simp [c, d, e]
theorem lb_nc1 (r : T.Regular) (ne : A ≠ B) (ha : T.edge A B ↔ D.adj = true) (v : Fin N) : D.nc1 (lb T A B v) = true ↔ T.edge B v := by
  have ha : T.edge B A ↔ D.adj = true := ⟨fun h => ha.mp (r.rev h), fun h => r.rev (ha.mpr h)⟩
  unfold nc1
  by_cases a : v = A
  · subst a; rw [lb_A]; simp [ha]
  by_cases b : v = B
  · subst b; rw [lb_B ne]; simp; exact fun h => r.ne h rfl
  unfold lb; rw [if_neg a, if_neg b]
  by_cases c : (T.nbr v).card < 6 <;> by_cases d : T.edge A v <;> by_cases e : T.edge B v <;> simp [c, d, e]

/-- what a centre `C` needs if a transfer is used at it: an edge between two neighbours spans a tile with `C`, and no tile consists of three neighbours -/
def Rim (T : Atlas N) (C : Fin N) : Prop := (∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C) ∧
  ∀ x u y, T.Tri x u y → ¬ (T.edge C x ∧ T.edge C u ∧ T.edge C y)

theorem opp_eq (r : T.Regular) {C : Fin N} (h : Rim T C) {x u y : Fin N} (t : T.Tri x u y) [Decidable (T.edge C x ∧ T.edge C u)] :
    opp T C x u = if y = C then 1 else if T.edge C x ∧ T.edge C u then -1 else 0 := by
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
      rcases h.1 x u e1 e2 t.xu with a | a
      · exact hy (t.a.next.symm.trans a)
      · exact k a

/-- the sum of a price over the corners of `x` in the tiles that contain `C` -/
theorem sum_in (r : T.Regular) [DecidableEq (Fin N)] (C x : Fin N) (z : ℤ) [Decidable (T.edge C x)] :
    ∑ u ∈ T.nbr x, ((if u = C then z else 0) + if T.turn x u = C then z else 0) = if T.edge C x then 2 * z else 0 := by
  have a : ∑ u ∈ T.nbr x, (if u = C then z else 0) = if T.edge C x then z else 0 := by
    rw [sum_ite_eq']
    by_cases e : T.edge C x
    · rw [if_pos e, if_pos (Atlas.mem_nbr.mpr (r.rev e))]
    · rw [if_neg e, if_neg fun h => e (r.rev (Atlas.mem_nbr.mp h))]
  have b : ∑ u ∈ T.nbr x, (if T.turn x u = C then z else 0) = ∑ u ∈ T.nbr x, (if u = C then z else 0) := by
    have := Star.nbr_next r x fun u => ((if u = C then z else 0 : ℤ) : ℝ)
    exact_mod_cast this
  rw [sum_add_distrib, b, a]
  split_ifs <;> ring

/-- **Two exceptional vertices do not occur**, if the rows hold and the numbers fit. -/
theorem two_centres (D : TwoData) (h1 : c0 < 1) (h : ∀ r ∈ D.rows, Holds c0 r) (num : D.Num N) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (ne : A ≠ B)
    (dA : (T.nbr A).card = D.k0) (dB : (T.nbr B).card = D.k1) (ha : T.edge A B ↔ D.adj = true) (r0 : D.rim0 = true → Rim T A) (r1 : D.rim1 = true → Rim T B)
    (deg : ∀ v, v ≠ A → v ≠ B → D.lo ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ D.hi) : False := by
  classical
  obtain ⟨w0, -, low, tot⟩ := num
  have r := H.sphere.toRegular
  have M := H.toMetric
  let l : Fin N → ℕ := lb T A B
  have n0 := fun v => lb_nc0 (D := D) r ne ha v
  have n1 := fun v => lb_nc1 (D := D) r ne ha v
  have l0 {v : Fin N} : l v = 0 ↔ v = A := lb_0
  have l1 {v : Fin N} : l v = 1 ↔ v = B := lb_1 ne
  let o0 : Fin N → Fin N → ℤ := fun x u => if D.rim0 then opp T A x u else 0
  let o1 : Fin N → Fin N → ℤ := fun x u => if D.rim1 then opp T B x u else 0
  have e0 {x u y : Fin N} (t : T.Tri x u y) : o0 x u = D.sg0 (l x) (l u) (l y) := by
    simp only [o0, sg0]
    by_cases c : D.rim0 = true
    · rw [if_pos c, if_pos c, opp_eq r (r0 c) t]
      simp only [l0, Bool.and_eq_true, l, n0]
    · rw [if_neg c, if_neg c]
  have e1 {x u y : Fin N} (t : T.Tri x u y) : o1 x u = D.sg1 (l x) (l u) (l y) := by
    simp only [o1, sg1]
    by_cases c : D.rim1 = true
    · rw [if_pos c, if_pos c, opp_eq r (r1 c) t]
      simp only [l1, Bool.and_eq_true, l, n1]
    · rw [if_neg c, if_neg c]
  let p : Fin N → Fin N → ℤ := fun x u => D.P (l x) + ((if u = A then D.r0.getD (l x) 0 else 0) + if T.turn x u = A then D.r0.getD (l x) 0 else 0) +
    ((if u = B then D.r1.getD (l x) 0 else 0) + if T.turn x u = B then D.r1.getD (l x) 0 else 0)
  have ep {x u y : Fin N} (t : T.Tri x u y) : p x u = D.pr (l x) (l u) (l y) := by
    simp only [p, pr, x0, x1, l0, l1, t.a.next]
  have lk {x u : Fin N} := look_comm D.es (l x) (l u)
  have key := sum_corners r M s h1 (fun v => D.W (l v)) (fun x u => (D.ed (l x) (l u)).n) (fun x u => (D.ed (l x) (l u)).q)
    (fun x u => o0 x u * (D.ed (l x) (l u)).b0 + o1 x u * (D.ed (l x) (l u)).b1) p (fun x u => o0 x u * (D.ed (l x) (l u)).B0 + o1 x u * (D.ed (l x) (l u)).B1)
    (fun _ _ => Int.natCast_nonneg _) (fun _ _ => Int.natCast_nonneg _) (fun x u _ => by rw [show (D.ed (l x) (l u)).n = _ from lk.1]; rfl)
    (fun x u _ => by rw [show (D.ed (l x) (l u)).q = _ from lk.2.1]; rfl)
    (fun x u _ => by
      have a0 : o0 u x = -o0 x u := by simp only [o0, opp_rev A x u]; split_ifs <;> simp
      have a1 : o1 u x = -o1 x u := by simp only [o1, opp_rev B x u]; split_ifs <;> simp
      rw [a0, a1, show (D.ed (l x) (l u)).b0 = _ from lk.2.2.1, show (D.ed (l x) (l u)).b1 = _ from lk.2.2.2.1]; unfold ed; ring)
    (fun x u _ => by
      have a0 : o0 u x = -o0 x u := by simp only [o0, opp_rev A x u]; split_ifs <;> simp
      have a1 : o1 u x = -o1 x u := by simp only [o1, opp_rev B x u]; split_ifs <;> simp
      rw [a0, a1, show (D.ed (l x) (l u)).B0 = _ from lk.2.2.2.2.1, show (D.ed (l x) (l u)).B1 = _ from lk.2.2.2.2.2]; unfold ed; ring)
    (fun x u y t => by
      have k : D.ad (l x) (l u) (l y) = true := by
        have q (x u y : Fin N) (t : T.Tri x u y) : D.ad0 (l x) (l u) (l y) = true := by
          unfold ad0
          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, l0, l1, l, n0, n1]
          refine ⟨?_, ?_⟩
          · by_cases c : x = A
            · right; subst c; exact ⟨t.xu, r.rev t.yx⟩
            · exact Or.inl c
          · by_cases c : x = B
            · right; subst c; exact ⟨t.xu, r.rev t.yx⟩
            · exact Or.inl c
        unfold ad
        rw [q x u y t, q u y x t.rot, q y x u t.rot.rot]
        simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_and]
        exact ⟨fun ⟨⟨c, a1⟩, a2⟩ a3 => (r0 c).2 x u y t ⟨(n0 _).mp a1, (n0 _).mp a2, (n0 _).mp a3⟩,
          fun ⟨⟨c, a1⟩, a2⟩ a3 => (r1 c).2 x u y t ⟨(n1 _).mp a1, (n1 _).mp a2, (n1 _).mp a3⟩⟩
      have q := Ok.all h (lb_lt x) (lb_lt u) (lb_lt y) k
      unfold Ok at q
      rw [ep t, ep t.rot, ep t.rot.rot, e0 t, e0 t.rot, e0 t.rot.rot, e1 t, e1 t.rot, e1 t.rot.rot]
      exact q)
  have sp (x : Fin N) : ∑ u ∈ T.nbr x, p x u = (T.nbr x).card * D.P (l x) + (if D.nc0 (l x) then 2 * D.r0.getD (l x) 0 else 0) + if D.nc1 (l x) then 2 * D.r1.getD (l x) 0 else 0 := by
    simp only [p, sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [← sum_add_distrib, ← sum_add_distrib, sum_in r A x, sum_in r B x]
    simp only [l, n0, n1]
  simp only [sp] at key
  have dg := H.darts
  let G : Fin N → ℝ := fun v => (D.m : ℝ) / 2 ^ 16 + ((if v = A then (D.st 0 D.k0 : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16 else 0)
    + if v = B then (D.st 1 D.k1 : ℝ) / 10 ^ 6 / 2 ^ 16 - (D.m : ℝ) / 2 ^ 16 else 0)
  have cst (n : ℤ) : ((n * 10 ^ 6 : ℤ) : ℝ) / 10 ^ 6 / 2 ^ 16 = (n : ℝ) / 2 ^ 16 := by push_cast; ring
  let F : Fin N → ℝ := fun v => 2 * Real.pi * (D.W (l v) : ℝ) - (((T.nbr v).card * D.P (l v) + (if D.nc0 (l v) then 2 * D.r0.getD (l v) 0 else 0) + if D.nc1 (l v) then 2 * D.r1.getD (l v) 0 else 0 : ℤ) : ℝ) / 2 ^ 16
    + (D.L : ℝ) / 2 ^ 16 * (6 - (T.nbr v).card) + ((if D.nc0 (l v) then D.V0 else 0) + if D.nc1 (l v) then D.V1 else 0 : ℤ) / 2 ^ 16
  have stl (v : Fin N) {z : ℤ} (hz : z ≤ D.st (l v) (T.nbr v).card) : (z : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ F v := by
    have a := two_pi_ge (w0 (l v) (lb_lt v))
    have h' : (z : ℝ) ≤ D.st (l v) (T.nbr v).card := by exact_mod_cast hz
    have b : (z : ℝ) / 10 ^ 6 / 2 ^ 16 ≤ (D.st (l v) (T.nbr v).card : ℝ) / 10 ^ 6 / 2 ^ 16 := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right h' (by norm_num)) (by norm_num)
    refine b.trans (le_trans (le_of_eq ?_) (add_le_add_left (add_le_add_left (sub_le_sub_right a _) _) _))
    unfold st
    split_ifs <;> push_cast <;> ring
  have le : ∀ v, G v ≤ F v := by
    intro v
    by_cases va : v = A
    · subst va
      have := stl v (z := D.st 0 D.k0) (by rw [show l v = 0 from l0.mpr rfl, dA])
      simp only [G, ne, if_true, if_false]; linarith
    by_cases vb : v = B
    · subst vb
      have := stl v (z := D.st 1 D.k1) (by rw [show l v = 1 from l1.mpr rfl, dB])
      simp only [G, va, if_true, if_false]; linarith
    have q := deg v va vb
    have fin : D.m * 10 ^ 6 ≤ D.st (l v) (T.nbr v).card := by
      let m : ℕ := (if T.edge A v then 1 else 0) + 2 * if T.edge B v then 1 else 0
      have hm : m < 4 := by simp only [m]; split_ifs <;> omega
      have q' := low m hm _ q.2 q.1
      by_cases h6 : (T.nbr v).card < 6
      · have : l v = 2 + 2 * m := by simp only [l, lb, va, vb, if_false, h6, if_true, m]
        rw [this]; exact q'.1 h6
      · have : l v = 3 + 2 * m := by simp only [l, lb, va, vb, if_false, h6, m]
        rw [this]; exact q'.2 (not_lt.mp h6)
    have := stl v fin
    rw [cst] at this
    simp only [G, va, vb, if_false]; linarith
  have q := sum_le_sum fun v (_ : v ∈ univ) => le v
  have b' : ∑ v, (D.L : ℝ) / 2 ^ 16 * (6 - ((T.nbr v).card : ℝ)) = 12 * ((D.L : ℝ) / 2 ^ 16) := by
    rw [← mul_sum, sum_sub_distrib, dg]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have cnt (C : Fin N) (nc : ℕ → Bool) (hn : ∀ v, nc (l v) = true ↔ T.edge C v) (z : ℤ) : ∑ v, (if nc (l v) = true then z else 0) = (T.nbr C).card * z := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext v; simp only [mem_filter, mem_univ, true_and, hn, Atlas.mem_nbr]
  have b'' : ∑ v, (((if D.nc0 (l v) then D.V0 else 0) + if D.nc1 (l v) then D.V1 else 0 : ℤ) : ℝ) / 2 ^ 16 = ((D.k0 * D.V0 + D.k1 * D.V1 : ℤ) : ℝ) / 2 ^ 16 := by
    rw [← sum_div, ← Int.cast_sum, sum_add_distrib, cnt A D.nc0 n0, cnt B D.nc1 n1, dA, dB]
  simp only [F, sum_add_distrib, sum_sub_distrib, b', b'', ← mul_sum, ← sum_div] at q
  simp only [G, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at q
  have t : ((12 * D.L + D.k0 * D.V0 + D.k1 * D.V1 : ℤ) : ℝ) * 10 ^ 6 < D.st 0 D.k0 + D.st 1 D.k1 + (N - 2) * D.m * 10 ^ 6 := by exact_mod_cast tot
  have t' := div_lt_div_of_pos_right (div_lt_div_of_pos_right t (by norm_num : (0 : ℝ) < 10 ^ 6)) (by norm_num : (0 : ℝ) < 2 ^ 16)
  have k1 : ∑ v, (D.W (l v) : ℝ) = ((∑ v, D.W (l v) : ℤ) : ℝ) := by push_cast; rfl
  have k2 : ∀ f : Fin N → ℤ, ∑ v, ((f v : ℤ) : ℝ) = ((∑ v, f v : ℤ) : ℝ) := fun f => by push_cast; rfl
  rw [k1, k2 fun v => _] at q
  have key' := div_le_div_of_nonneg_right key (by norm_num : (0 : ℝ) ≤ 2 ^ 16)
  have u1 : 2 * Real.pi * 2 ^ 16 * ((∑ v, D.W (l v) : ℤ) : ℝ) / 2 ^ 16 = 2 * Real.pi * ((∑ v, D.W (l v) : ℤ) : ℝ) := by ring
  rw [u1] at key'
  have u2 : ((12 * D.L + D.k0 * D.V0 + D.k1 * D.V1 : ℤ) : ℝ) * 10 ^ 6 / 10 ^ 6 / 2 ^ 16 = 12 * ((D.L : ℝ) / 2 ^ 16) + ((D.k0 * D.V0 + D.k1 * D.V1 : ℤ) : ℝ) / 2 ^ 16 := by push_cast; ring
  have u3 : ((D.st 0 D.k0 : ℝ) + D.st 1 D.k1 + (N - 2) * D.m * 10 ^ 6) / 10 ^ 6 / 2 ^ 16 = (D.st 0 D.k0 : ℝ) / 10 ^ 6 / 2 ^ 16 + (D.st 1 D.k1 : ℝ) / 10 ^ 6 / 2 ^ 16 + (N - 2) * ((D.m : ℝ) / 2 ^ 16) := by ring
  rw [u2, u3] at t'
  linarith
end TwoData
end Tammes
#print axioms Tammes.TwoData.two_centres
