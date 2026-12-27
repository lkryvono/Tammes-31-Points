import Tammes.DegTwo
import Tammes.GeoClique3

/-! # One vertex of degree 3 (worker D)

`Z` has the neighbours `A, B, C`. Labels: 0 to 3 for `Z, A, B, C`, `4 + 2 m` for another vertex of degree at most 5, `5 + 2 m` for one of degree at least 6; the bits of `m` say which of
`A, B, C` it touches. Weights and corner prices depend on the labels; the price `r i` is added at a corner in a tile that contains the centre number `i`; transfers pass through the edges
opposite the centres. `link_out`: the numbers exclude the degrees of `A, B, C`. With `full` the property of the 3-cycles is used (`Tammes/GeoClique3.lean`): only then the edges opposite
`A, B, C` carry transfers and some tiles are left out. The same method as `Tammes/DegTwo.lean` (labels of X4's TWO.md) with four centres. -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

structure LinkEdge where
  (i j n q : ℕ) (b B : List ℤ)
structure LinkData where
  (full : Bool) (lo hi : ℕ) (w p : List ℤ) (r : List (List ℤ)) (es : List LinkEdge) (L : ℤ) (v : List ℤ) (m : ℤ)

namespace LinkData
def su (f : ℕ → ℤ) : ℤ := f 0 + (f 1 + (f 2 + f 3))
theorem su_eq (f : ℕ → ℤ) : su f = ∑ i ∈ range 4, f i := by simp only [sum_range_succ, range_zero, sum_empty, su]; ring
/-- the vertices with the label `a` are neighbours of the centre number `i` -/
def nc (i a : ℕ) : Bool := if i = 0 then decide (1 ≤ a ∧ a ≤ 3) else if a < 4 then decide (a ≠ i) else decide ((a - 4) / 2 / 2 ^ (i - 1) % 2 = 1)
/-- a vertex of the link -/
def lk (a : ℕ) : Bool := decide (1 ≤ a ∧ a ≤ 3)
variable (D : LinkData)
def al (i a b : ℕ) : Bool := decide (i = 0) || (D.full && !(lk a && lk b))
def W (a : ℕ) : ℤ := D.w.getD a 0
def P (a : ℕ) : ℤ := D.p.getD a 0
def rr (i a : ℕ) : ℤ := (D.r.getD i []).getD a 0
def look (es : List LinkEdge) (a b : ℕ) : LinkEdge := List.rec ⟨a, b, 0, 0, [], []⟩ (fun e _ ih => if e.i = min a b ∧ e.j = max a b then e else ih) es
def ed (a b : ℕ) : LinkEdge := look D.es a b
def sg (i a b c : ℕ) : ℤ := if D.al i a b then if c = i then 1 else if nc i a && nc i b then -1 else 0 else 0
def sd (a b c : ℕ) : ℤ × ℤ × ℤ × ℤ := (D.W a + D.W b, (D.ed a b).n, (D.ed a b).q, su fun i => D.sg i a b c * (D.ed a b).b.getD i 0)
def cs (a b c : ℕ) : ℤ := su fun i => D.sg i a b c * (D.ed a b).B.getD i 0
def ex (i a b c : ℕ) : ℤ := (if b = i then D.rr i a else 0) + if c = i then D.rr i a else 0
def pr (a b c : ℕ) : ℤ := D.P a + su fun i => D.ex i a b c
def tot (a b c : ℕ) : ℤ := D.pr a b c + D.pr b c a + D.pr c a b - (D.cs a b c + D.cs b c a + D.cs c a b)
def row (a b c : ℕ) : Row := (D.sd a b c, D.sd b c a, D.sd c a b, D.tot a b c)
/-- the other corners of a tile with a centre are its neighbours -/
def ad0 (a b c : ℕ) : Bool := !decide (a < 4) || (nc a b && nc a c)
/-- not three neighbours of the centre `i` -/
def no3 (i a b c : ℕ) : Bool := !(nc i a && nc i b && nc i c)
def out (a : ℕ) : Bool := decide (4 ≤ a)
/-- not two outer neighbours of the centres `i` and `j` -/
def tip (i j a b : ℕ) : Bool := !(out a && out b && nc i a && nc i b && nc j a && nc j b)
def ad1 (a b c : ℕ) : Bool := decide (a < 18) && (!out a || (no3 1 a b c && no3 2 a b c && no3 3 a b c)) && tip 1 2 a b && tip 1 3 a b && tip 2 3 a b
def ad (a b c : ℕ) : Bool := ad0 a b c && ad0 b c a && ad0 c a b && no3 0 a b c && (!D.full || (ad1 a b c && ad1 b c a && ad1 c a b))
def trips : List (ℕ × ℕ × ℕ) := (List.range 20).flatMap fun a => (List.range 20).flatMap fun b => (List.range 20).filterMap fun c =>
  if a ≤ b ∧ b ≤ c ∧ D.ad a b c = true then some (a, b, c) else none
def rows : List Row := D.trips.map fun t => D.row t.1 t.2.1 t.2.2
/-- a vertex with the label `l` and the degree `d`, times `10 ^ 6` -/
def st (l d : ℕ) : ℤ := D.W l * piHi + (-(d * D.P l) + D.L * (6 - d) + su fun i => if nc i l then D.v.getD i 0 - 2 * D.rr i l else 0) * 10 ^ 6
def Pre : Prop := (∀ l < 20, D.W l ≤ 0) ∧ ∀ m < 8, ∀ d ≤ D.hi, D.lo ≤ d → (d < 6 → D.m * 10 ^ 6 ≤ D.st (4 + 2 * m) d) ∧ (6 ≤ d → D.m * 10 ^ 6 ≤ D.st (5 + 2 * m) d)
def Num (N : ℕ) (k : ℕ → ℕ) : Prop :=
  (12 * D.L + su fun i => k i * D.v.getD i 0) * 10 ^ 6 < (su fun i => D.st i (k i)) + (N - 4) * D.m * 10 ^ 6
instance : Decidable D.Pre := by unfold Pre; infer_instance
instance (N : ℕ) (k : ℕ → ℕ) : Decidable (D.Num N k) := by unfold Num; infer_instance

variable {D}
theorem look_comm (es : List LinkEdge) (a b : ℕ) : (look es a b).n = (look es b a).n ∧ (look es a b).q = (look es b a).q ∧ (look es a b).b = (look es b a).b ∧
    (look es a b).B = (look es b a).B := by
  induction es with
  | nil => simp [look]
  | cons e l ih =>
    simp only [look, min_comm b a, max_comm b a] at ih ⊢
    split_ifs
    · simp
    · exact ih
theorem al_comm (i a b : ℕ) : D.al i a b = D.al i b a := by unfold al; rw [Bool.and_comm (lk a)]
theorem sg_comm (i a b c : ℕ) : D.sg i a b c = D.sg i b a c := by unfold sg; rw [al_comm, Bool.and_comm (nc i a)]
theorem sd_comm (a b c : ℕ) : D.sd a b c = D.sd b a c := by
  obtain ⟨h1, h2, h3, -⟩ := look_comm D.es a b
  unfold sd ed; simp only [h1, h2, h3, sg_comm _ a b c, add_comm (D.W a)]
theorem cs_comm (a b c : ℕ) : D.cs a b c = D.cs b a c := by
  obtain ⟨-, -, -, h4⟩ := look_comm D.es a b
  unfold cs ed; simp only [h4, sg_comm _ a b c]
theorem pr_comm (a b c : ℕ) : D.pr a b c = D.pr a c b := by unfold pr ex; simp only [add_comm (if b = _ then _ else (0 : ℤ))]
theorem tot_swap (a b c : ℕ) : D.tot c b a = D.tot a b c := by
  unfold tot; rw [cs_comm c b a, cs_comm b a c, cs_comm a c b, pr_comm c b a, pr_comm b a c, pr_comm a c b]; ring
theorem tot_rot (a b c : ℕ) : D.tot b c a = D.tot a b c := by unfold tot; ring
theorem ad0_comm (a b c : ℕ) : ad0 a b c = ad0 a c b := by unfold ad0; rw [Bool.and_comm (nc a b)]
theorem no3_rot (i a b c : ℕ) : no3 i b c a = no3 i a b c := by unfold no3; cases nc i a <;> cases nc i b <;> cases nc i c <;> rfl
theorem no3_swap (i a b c : ℕ) : no3 i c b a = no3 i a b c := by unfold no3; cases nc i a <;> cases nc i b <;> cases nc i c <;> rfl
theorem tip_comm (i j a b : ℕ) : tip i j a b = tip i j b a := by unfold tip; cases out a <;> cases out b <;> cases nc i a <;> cases nc i b <;> cases nc j a <;> cases nc j b <;> rfl
theorem ad_iff {a b c : ℕ} : D.ad a b c = true ↔ ((ad0 a b c = true ∧ ad0 b c a = true ∧ ad0 c a b = true) ∧ no3 0 a b c = true ∧ (D.full = true → ad1 a b c = true ∧ ad1 b c a = true ∧ ad1 c a b = true)) := by
  unfold ad; cases D.full <;> simp [and_assoc]
theorem ad_rot {a b c : ℕ} (h : D.ad a b c = true) : D.ad b c a = true := by
  rw [ad_iff] at h ⊢
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h
  exact ⟨⟨a2, a3, a1⟩, by rw [no3_rot]; exact a4, fun f => ⟨(a5 f).2.1, (a5 f).2.2, (a5 f).1⟩⟩
theorem ad1_iff {a b c : ℕ} : ad1 a b c = true ↔ (a < 18 ∧ (out a = true → no3 1 a b c = true ∧ no3 2 a b c = true ∧ no3 3 a b c = true) ∧ tip 1 2 a b = true ∧ tip 1 3 a b = true ∧ tip 2 3 a b = true) := by
  unfold ad1; cases out a <;> simp [and_assoc]
theorem ad_swap {a b c : ℕ} (h : D.ad a b c = true) : D.ad c b a = true := by
  rw [ad_iff] at h ⊢
  obtain ⟨⟨a1, a2, a3⟩, a4, a5⟩ := h
  refine ⟨⟨by rw [ad0_comm]; exact a3, by rw [ad0_comm]; exact a2, by rw [ad0_comm]; exact a1⟩, by rw [no3_swap]; exact a4, fun f => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a5 f
  rw [ad1_iff] at b1 b2 b3 ⊢
  rw [ad1_iff, ad1_iff]
  have s (i : ℕ) : no3 i c b a = no3 i a b c ∧ no3 i b a c = no3 i a b c ∧ no3 i a c b = no3 i a b c ∧ no3 i b c a = no3 i a b c ∧ no3 i c a b = no3 i a b c := by
    unfold no3; cases nc i a <;> cases nc i b <;> cases nc i c <;> simp
  simp only [s] at b1 b2 b3 ⊢
  exact ⟨⟨b3.1, b3.2.1, by rw [tip_comm]; exact b2.2.2.1, by rw [tip_comm]; exact b2.2.2.2.1, by rw [tip_comm]; exact b2.2.2.2.2⟩,
    ⟨b2.1, b2.2.1, by rw [tip_comm]; exact b1.2.2.1, by rw [tip_comm]; exact b1.2.2.2.1, by rw [tip_comm]; exact b1.2.2.2.2⟩,
    ⟨b1.1, b1.2.1, by rw [tip_comm]; exact b3.2.2.1, by rw [tip_comm]; exact b3.2.2.2.1, by rw [tip_comm]; exact b3.2.2.2.2⟩⟩

/-- the bound of a tile with these labels -/
def Ok (D : LinkData) (c0 : ℝ) (a b c : ℕ) : Prop := TileBound c0 (D.sd a b c) (D.sd b c a) (D.sd c a b) (D.tot a b c)
theorem Ok.rot {a b c : ℕ} (h : D.Ok c0 a b c) : D.Ok c0 b c a := by unfold Ok; rw [tot_rot]; exact TileBound.rot' h
theorem Ok.swap {a b c : ℕ} (h : D.Ok c0 a b c) : D.Ok c0 c b a := by
  unfold Ok; rw [tot_swap, sd_comm c b a, sd_comm b a c, sd_comm a c b]; exact TileBound.rot' (TileBound.swap' h)

theorem Ok.all (h : ∀ r ∈ D.rows, Holds c0 r) {a b c : ℕ} (ha : a < 20) (hb : b < 20) (hc : c < 20) (k : D.ad a b c = true) : D.Ok c0 a b c := by
  have s : ∀ a b c, a < 20 → b < 20 → c < 20 → a ≤ b → b ≤ c → D.ad a b c = true → D.Ok c0 a b c := by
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
end LinkData
end Tammes
