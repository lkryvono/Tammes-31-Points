import Tammes.DegRim
import Tammes.DegCls

/-! # One vertex of degree 3 that is not excluded (worker D)

`no_three` (Tammes/DegLinkN.lean) excludes a vertex of degree 3 if certificates for all triples of degrees of its neighbours exist. For 25 and 31 points a few triples `op` stay
open. `open_three`: then the neighbours have one of these triples (in the order of the degrees), every 3-cycle of edges is a tile or the link of `Z`, the degrees are at most `hj`,
and around a vertex that is not a neighbour of `Z` the neighbours span no other edges. -/

noncomputable section
namespace Tammes.LinkData
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem order3 {Z : Fin N} (h3 : (T.nbr Z).card = 3) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr Z = {A, B, C} ∧ (T.nbr A).card ≤ (T.nbr B).card ∧ (T.nbr B).card ≤ (T.nbr C).card := by
  classical
  obtain ⟨A, B, C, ab, ac, bc, hn⟩ := card_eq_three.mp h3
  have ord : ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr Z = {A, B, C} ∧ (T.nbr A).card ≤ (T.nbr B).card ∧ (T.nbr B).card ≤ (T.nbr C).card := by
    have p1 : ({A, B, C} : Finset (Fin N)) = {A, C, B} := by ext; simp; tauto
    have p2 : ({A, B, C} : Finset (Fin N)) = {B, A, C} := by ext; simp; tauto
    have p3 : ({A, B, C} : Finset (Fin N)) = {B, C, A} := by ext; simp; tauto
    have p4 : ({A, B, C} : Finset (Fin N)) = {C, A, B} := by ext; simp; tauto
    have p5 : ({A, B, C} : Finset (Fin N)) = {C, B, A} := by ext; simp; tauto
    rcases le_total (T.nbr A).card (T.nbr B).card with q1 | q1 <;> rcases le_total (T.nbr B).card (T.nbr C).card with q2 | q2 <;> rcases le_total (T.nbr A).card (T.nbr C).card with q3 | q3
    · exact ⟨A, B, C, ab, ac, bc, hn, q1, q2⟩
    · exact ⟨A, B, C, ab, ac, bc, hn, q1, q2⟩
    · exact ⟨A, C, B, ac, ab, bc.symm, hn.trans p1, q3, q2⟩
    · exact ⟨C, A, B, ac.symm, bc.symm, ab, hn.trans p4, q3, q1⟩
    · exact ⟨B, A, C, ab.symm, bc, ac, hn.trans p2, q1, q3⟩
    · exact ⟨B, C, A, bc, ab.symm, ac.symm, hn.trans p3, q2, q3⟩
    · exact ⟨C, B, A, bc.symm, ac.symm, ab.symm, hn.trans p5, q2, q1⟩
    · exact ⟨C, B, A, bc.symm, ac.symm, ab.symm, hn.trans p5, q2, q1⟩
  exact ord

/-- **The open triples around the only vertex of degree 3** -/
theorem open_three (h1 : c0 < 1) (hN : 5 ≤ N) (C4 CF : List (LinkData × List (ℕ × ℕ × ℕ))) {hi hj : ℕ} (op : List (ℕ × ℕ × ℕ))
    (rows4 : ∀ d ∈ C4, ∀ r ∈ d.1.rows, Holds c0 r) (num4 : ∀ d ∈ C4, d.1.Pre ∧ d.1.lo = 4 ∧ d.1.hi = hi ∧ ∀ k ∈ d.2, d.1.Num N (kf k.1 k.2.1 k.2.2)) (full4 : ∀ d ∈ C4, d.1.full = false)
    (cov4 : ∀ b ≤ hj, 4 ≤ b → ∀ c ≤ hj, b ≤ c → ∃ d ∈ C4, (4, b, c) ∈ d.2)
    (rowsF : ∀ d ∈ CF, ∀ r ∈ d.1.rows, Holds c0 r) (numF : ∀ d ∈ CF, d.1.Pre ∧ d.1.lo = 4 ∧ d.1.hi = hj ∧ ∀ k ∈ d.2, d.1.Num N (kf k.1 k.2.1 k.2.2))
    (covF : ∀ a ≤ hj, 5 ≤ a → ∀ b ≤ hj, a ≤ b → ∀ c ≤ hj, b ≤ c → (a, b, c) ∈ op ∨ ∃ d ∈ CF, (a, b, c) ∈ d.2)
    {a1 l b1 : ℝ} (B1 : CliqueTiles c0 a1 l b1) (n : CliqueNumP c0 a1) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (le : ∀ v, (T.nbr v).card ≤ hi)
    {Z : Fin N} (h3 : (T.nbr Z).card = 3) (one : ∀ v, (T.nbr v).card = 3 → v = Z) (near : ∀ v, T.edge Z v → (T.nbr v).card ≤ hj)
    (far : (∀ v, v ≠ Z → 4 ≤ (T.nbr v).card) → (∀ v, v ≠ Z → ¬ T.edge Z v → TwoData.Rim T v) → ∀ v, (T.nbr v).card ≤ hj) :
    ∃ A B C, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ T.nbr Z = {A, B, C} ∧ ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ op ∧ (∀ v, v ≠ Z → 4 ≤ (T.nbr v).card) ∧ (∀ v, (T.nbr v).card ≤ hj) ∧
      (∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (T.edge Z x ∧ T.edge Z u ∧ T.edge Z y)) ∧ ∀ v, v ≠ Z → ¬ T.edge Z v → TwoData.Rim T v := by
  classical
  have r := H.reg
  have ge : ∀ v, v ≠ Z → 4 ≤ (T.nbr v).card := fun v ne => by
    have := r.degree v
    rcases Nat.lt_or_ge 3 (T.nbr v).card with h | h
    · exact h
    · exact absurd (one v (by omega)) ne
  obtain ⟨A, B, C, ab, ac, bc, hn, o1, o2⟩ := order3 h3
  have K := link_of H hN h3 hn ab ac bc
  set c := cf Z A B C with hc
  have c1' : c 1 = A := rfl
  have c2' : c 2 = B := rfl
  have c3' : c 3 = C := rfl
  have n4 {v : Fin N} (e : T.edge Z v) : 4 ≤ (T.nbr v).card := ge v (r.ne e).symm
  have eA : T.edge Z A := K.e0 (show 1 < 4 by omega) le_rfl
  have eB : T.edge Z B := K.e0 (show 2 < 4 by omega) (by omega)
  have eC : T.edge Z C := K.e0 (show 3 < 4 by omega) (by omega)
  have dk : ∀ i < 4, (T.nbr (c i)).card = kf (T.nbr A).card (T.nbr B).card (T.nbr C).card i := fun i hi => by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact h3
    · rfl
    · rfl
    · rfl
  have a5 : 5 ≤ (T.nbr A).card := by
    by_contra q
    have a4 : (T.nbr A).card = 4 := by have := n4 eA; omega
    obtain ⟨d, hd, mem⟩ := cov4 _ (near B eB) (n4 eB) _ (near C eC) o2
    obtain ⟨pre, lo, hh, nums⟩ := num4 d hd
    rw [← a4] at mem
    exact link_out d.1 h1 (rows4 d hd) pre (nums _ mem) H s K (fun f => absurd f (by rw [full4 d hd]; decide)) dk h3 fun v o => ⟨by rw [lo]; exact ge v (o 0 (by omega)), by rw [hh]; exact le v⟩
  have d5 : ∀ i < 4, 1 ≤ i → 5 ≤ (T.nbr (c i)).card := fun i hi i1 => by
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rw [c1']; exact a5
    · rw [c2']; exact a5.trans o1
    · rw [c3']; exact a5.trans (o1.trans o2)
  have on : ∀ v, (T.nbr v).card ≤ 3 → v = c 0 := fun v hv => by by_contra ne; have := ge v ne; omega
  have cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, IsHull.Link3 T x u y w) ∨ ∃ w, IsHull.Link3 T y u x w :=
    fun x u y e1 e2 e3 => H.clique3 s (fun y w e hw => by
      have := on w hw; subst this
      obtain ⟨i, hi, i1, rfl⟩ := K.of0 (r.rev e)
      exact d5 i hi i1) B1 n x u y e1 e2 e3
  have tile : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (T.edge Z x ∧ T.edge Z u ∧ T.edge Z y) := fun x u y a b e => by
    rcases cl x u y a b e with h | h | ⟨w, h⟩ | ⟨w, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have := on w (h.card r); subst this
      exact Or.inr (Or.inr ⟨h.1.yx, h.2.1.yx, h.2.2.yx⟩)
    · have := on w (h.card r); subst this
      exact Or.inr (Or.inr ⟨h.2.2.yx, h.2.1.yx, h.1.yx⟩)
  have rim : ∀ v, v ≠ Z → ¬ T.edge Z v → TwoData.Rim T v := fun v vz nv => by
    have opp : ∀ x u, T.edge v x → T.edge v u → T.edge x u → T.turn x u = v ∨ T.turn u x = v := fun x u a b e => by
      rcases tile x u v e (r.rev b) a with t | t | t
      · exact Or.inl t.a.next
      · right; exact t.rot.a.next
      · exact absurd t.2.2 nv
    refine ⟨opp, fun x u y t ⟨e1, e2, e3⟩ => ?_⟩
    have b1 := (opp x u e1 e2 t.xu).resolve_left (by rw [t.a.next]; exact fun e => r.ne e3 e.symm)
    have b2 := (opp u y e2 e3 t.uy).resolve_left (by rw [t.b.next]; exact fun e => r.ne e1 e.symm)
    have q := r.two_rims t b1 b2
    have uz : u = Z := on u (by omega)
    exact nv (uz ▸ r.rev e2)
  have le8 := far ge rim
  refine ⟨A, B, C, ab, ac, bc, hn, ?_, ge, le8, tile, rim⟩
  rcases covF _ (le8 A) a5 _ (le8 B) o1 _ (le8 C) o2 with h | ⟨d, hd, mem⟩
  · exact h
  · exfalso
    obtain ⟨pre, lo, hh, nums⟩ := numF d hd
    exact link_out d.1 h1 (rowsF d hd) pre (nums _ mem) H s K (fun _ => full_of H K h3 on d5 cl) dk h3 fun v o => ⟨by rw [lo]; exact ge v (o 0 (by omega)), by rw [hh]; exact le8 v⟩

end Tammes.LinkData
#print axioms Tammes.LinkData.open_three
