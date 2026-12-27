import N31.Link444
import N31.Link555f
import N31.Link566f
import N31.Link666f
import N31.Link667f
import N31.Link668f
import N31.Link677f
import N31.Link678f
import N31.Link688f
import N31.Link778f
import N31.Link788f
import N31.Link888f
import N31.Marks
import N31.Two33_0
import N31.Two38_0
import N31.Two39_0
import N31.Two39_1
import Tammes.DegOpen
import Tammes.MainExc

/-! # 31 points: the degrees, five cases

`cases`: all degrees are between 4 and 7; or one vertex has degree 8; or one has degree 9; or two have degree 8 (the others always between 4 and 7); or one vertex has degree 3, its
neighbours have the degrees 777, a vertex of degree 8 is a neighbour of it, and all other degrees are between 4 and 7. Without a vertex of degree 3 every 3-cycle of edges is a
tile; with one there is one more 3-cycle, its link. (worker D; written by work/d/next/two/lean4.py) -/

namespace N31
open Tammes Hull27
variable {T : Atlas 31} {Y : Fin 31 → V} {R g : Fin 31 → Fin 31 → ℝ}

def links : List (LinkData × List (ℕ × ℕ × ℕ)) := [(link555f, words555f), (link566f, words566f), (link666f, words666f), (link667f, words667f), (link668f, words668f), (link677f, words677f), (link678f, words678f), (link688f, words688f), (link778f, words778f), (link788f, words788f), (link888f, words888f)]
theorem links_rows : ∀ d ∈ links, ∀ r ∈ d.1.rows, Holds c0 r := by
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨link555f_rows, link566f_rows, link666f_rows, link667f_rows, link668f_rows, link677f_rows, link678f_rows, link688f_rows, link778f_rows, link788f_rows, link888f_rows⟩
theorem links_num : ∀ d ∈ links, d.1.Pre ∧ d.1.lo = 4 ∧ d.1.hi = 8 ∧ ∀ k ∈ d.2, d.1.Num 31 (LinkData.kf k.1 k.2.1 k.2.2) := by
  simp only [links, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨link555f_num, link566f_num, link666f_num, link667f_num, link668f_num, link677f_num, link678f_num, link688f_num, link778f_num, link788f_num, link888f_num⟩
def openTriples : List (ℕ × ℕ × ℕ) := [(7, 7, 7)]
def triples3 : List (List (ℕ × ℕ × ℕ)) := [words555f, words566f, words666f, words667f, words668f, words677f, words678f, words688f, words778f, words788f, words888f]
theorem cov5b : ((List.range 9).all fun a => (List.range 9).all fun b => (List.range 9).all fun c => (decide (a < 5) || decide (b < a) || decide (c < b)) || openTriples.elem (a, b, c) ||
    triples3.any fun d => d.elem (a, b, c)) = true := by decide +kernel
theorem cov5 (a : ℕ) (a1 : a ≤ 8) (a2 : 5 ≤ a) (b : ℕ) (b1 : b ≤ 8) (b2 : a ≤ b) (c : ℕ) (c1 : c ≤ 8) (c2 : b ≤ c) : (a, b, c) ∈ openTriples ∨ ∃ d ∈ links, (a, b, c) ∈ d.2 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp cov5b a (List.mem_range.mpr (by omega))) b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.elem_eq_mem] at h
  rcases h with (h | h) | ⟨w, hw, h⟩
  · omega
  · exact Or.inl h
  · refine Or.inr ?_
    have e : triples3 = links.map Prod.snd := rfl
    rw [e] at hw
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hw
    exact ⟨x, hx, h⟩
theorem cov4b : ((List.range 9).all fun b => (List.range 9).all fun c => (decide (b < 4) || decide (c < b)) || words444.elem (4, b, c)) = true := by decide +kernel
theorem cov4 (b : ℕ) (b1 : b ≤ 8) (b2 : 4 ≤ b) (c : ℕ) (c1 : c ≤ 8) (c2 : b ≤ c) : (4, b, c) ∈ words444 := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp cov4b b (List.mem_range.mpr (by omega))) c (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.elem_eq_mem] at h
  rcases h with h | h
  · omega
  · exact h

theorem le_nine (H : IsHull T c0 Y R g) (s : Sep c0 Y) (v : Fin 31) : (T.nbr v).card ≤ 9 := Nat.lt_succ_iff.mp (lt_high H s v)

theorem one_three (H : IsHull T c0 Y R g) (s : Sep c0 Y) (a b : Fin 31) (ha : (T.nbr a).card = 3) (hb : (T.nbr b).card = 3) : a = b :=
  two33_0.one_three c0_lt_one (by norm_num) two33_0_rows two33_0_num ⟨rfl, rfl, rfl, rfl⟩ H s (le_nine H s) a b ha hb

theorem three (H : IsHull T c0 Y R g) (s : Sep c0 Y) {Z : Fin 31} (h3 : (T.nbr Z).card = 3) : ∃ A B C, Three openTriples T Z A B C := by
  classical
  have r := H.reg
  have le := le_nine H s
  have one : ∀ v, (T.nbr v).card = 3 → v = Z := fun v h => one_three H s v Z h h3
  have rZ := TwoData.rim_of_three H (by norm_num) h3
  have ge : ∀ v, v ≠ Z → 4 ≤ (T.nbr v).card := fun v ne => by
    have := r.degree v
    have : (T.nbr v).card ≠ 3 := fun h => ne (one v h)
    omega
  have near : ∀ v, T.edge Z v → (T.nbr v).card ≤ 8 := fun v e => by
    by_contra q
    have h9 : (T.nbr v).card = 9 := by have := le v; omega
    exact TwoData.two_centres two39_1 c0_lt_one two39_1_rows two39_1_num H s (r.ne e) h3 h9 ⟨fun _ => rfl, fun _ => e⟩ (fun _ => rZ) (fun h => absurd h (by decide))
      fun w wz _ => ⟨ge w wz, le w⟩
  have far : (∀ v, v ≠ Z → 4 ≤ (T.nbr v).card) → (∀ v, v ≠ Z → ¬ T.edge Z v → TwoData.Rim T v) → ∀ v, (T.nbr v).card ≤ 8 := fun _ rim v => by
    by_contra q
    have h9 : (T.nbr v).card = 9 := by have := le v; omega
    have vz : v ≠ Z := fun e => by rw [e, h3] at h9; omega
    have nv : ¬ T.edge Z v := fun e => by have := near v e; omega
    exact TwoData.two_centres two39_0 c0_lt_one two39_0_rows two39_0_num H s vz.symm h3 h9 ⟨fun e => absurd e nv, fun h => absurd h (by decide)⟩ (fun _ => rZ) (fun _ => rim v vz nv)
      fun w wz _ => ⟨ge w wz, le w⟩
  obtain ⟨A, B, C, ab, ac, bc, hn, mem, -, le8, tile, rim⟩ := LinkData.open_three c0_lt_one (by norm_num) [(link444, words444)] links openTriples
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using link444_rows)
    (by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using link444_num)
    (by simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]; rfl)
    (fun b b1 b2 c c1 c2 => ⟨_, List.mem_singleton.mpr rfl, cov4 b b1 b2 c c1 c2⟩) links_rows links_num
    (fun a a1 a2 b b1 b2 c c1 c2 => cov5 a a1 a2 b b1 b2 c c1 c2) cliqueTiles cliqueNum H s le h3 one near far
  refine ⟨A, B, C, h3, hn, ⟨ab, ac, bc⟩, mem, fun v hv => ?_, tile⟩
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  have nv : ¬ T.edge Z v := fun e => by
    have := Atlas.mem_nbr.mpr e
    rw [hn] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h | h
    · exact hv.2.1 h
    · exact hv.2.2.1 h
    · exact hv.2.2.2 h
  refine ⟨ge v hv.1, ?_⟩
  by_contra q
  have h8 : (T.nbr v).card = 8 := by have := le8 v; omega
  exact TwoData.two_centres two38_0 c0_lt_one two38_0_rows two38_0_num H s (Ne.symm hv.1) h3 h8 ⟨fun e => absurd e nv, fun h => absurd h (by decide)⟩ (fun _ => rZ) (fun _ => rim v hv.1 nv)
    fun w wz _ => ⟨ge w wz, le w⟩

/-- **The five cases** -/
theorem cases (H : IsHull T c0 Y R g) (s : Sep c0 Y) : (Clique T ∧ (Others T ∅ ∨ (∃ a, (T.nbr a).card = 8 ∧ Others T {a}) ∨ (∃ a, (T.nbr a).card = 9 ∧ Others T {a}) ∨
      ∃ a b, a ≠ b ∧ (T.nbr a).card = 8 ∧ (T.nbr b).card = 8 ∧ Others T {a, b})) ∨ OneThree openTriples T := by
  classical
  by_cases h3 : ∃ Z, (T.nbr Z).card = 3
  · obtain ⟨Z, h⟩ := h3
    exact Or.inr ⟨Z, three H s h⟩
  have ge : ∀ v, 4 ≤ (T.nbr v).card := fun v => by
    have := H.reg.degree v
    have : (T.nbr v).card ≠ 3 := fun h => h3 ⟨v, h⟩
    omega
  have le := le_nine H s
  refine Or.inl ⟨H.cliqueP s ge cliqueTiles cliqueNum, ?_⟩
  by_cases h9 : ∃ a, (T.nbr a).card = 9
  · obtain ⟨a, ha⟩ := h9
    refine Or.inr (Or.inr (Or.inl ⟨a, ha, fun v hv => ⟨ge v, ?_⟩⟩))
    rw [Finset.mem_singleton] at hv
    have h1 : (T.nbr v).card ≠ 9 := fun h => hv (no99 H s (fun v => ⟨ge v, le v⟩) h ha)
    have h2 : (T.nbr v).card ≠ 8 := fun h => hv (no98 H s (fun v => ⟨ge v, le v⟩) ha h).symm
    have := le v
    omega
  have le8 : ∀ v, (T.nbr v).card ≤ 8 := fun v => by
    have := le v
    have : (T.nbr v).card ≠ 9 := fun h => h9 ⟨v, h⟩
    omega
  by_cases h8 : ∃ a, (T.nbr a).card = 8
  · obtain ⟨a, ha⟩ := h8
    by_cases h8' : ∃ b, a ≠ b ∧ (T.nbr b).card = 8
    · obtain ⟨b, ab, hb⟩ := h8'
      refine Or.inr (Or.inr (Or.inr ⟨a, b, ab, ha, hb, fun v hv => ⟨ge v, ?_⟩⟩))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      have h1 : (T.nbr v).card ≠ 8 := fun h => no888 H s (fun v => ⟨ge v, le8 v⟩) ab (Ne.symm hv.1) (Ne.symm hv.2) ha hb h
      have := le8 v
      omega
    · refine Or.inr (Or.inl ⟨a, ha, fun v hv => ⟨ge v, ?_⟩⟩)
      rw [Finset.mem_singleton] at hv
      have h1 : (T.nbr v).card ≠ 8 := fun h => h8' ⟨v, Ne.symm hv, h⟩
      have := le8 v
      omega
  · refine Or.inl fun v _ => ⟨ge v, ?_⟩
    have h1 : (T.nbr v).card ≠ 8 := fun h => h8 ⟨v, h⟩
    have := le8 v
    omega

/-- **The five searches together**: degrees 4 to 7, one 8, one 9, two 8s, one 3 -/
theorem all_searches {L L8 L9 L88 L3 : List (List (Triple 31))} (a : SSearchD c0 4 7 L) (b : SSearch8 c0 L8) (c : SSearchP c0 OneNine L9) (d : SSearchP c0 TwoEight L88)
    (e : SSearchP c0 (OneThree openTriples) L3) : SSearch c0 (L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) :=
  five_searches a b c d e fun H s => cases H s

end N31
#print axioms N31.cases
#print axioms N31.all_searches
