import Tammes.DegLinkG

/-! # No vertex of degree 3 (worker D)

`no_three`: a list of certificates (`LinkData` with the triples of degrees that it excludes) that covers all triples `4 ≤ a ≤ b ≤ c ≤ hi` excludes a vertex of degree 3, if there are not two
of them. First the certificates without the property of the 3-cycles show that no neighbour has degree 4; then every 3-cycle is a tile or the link (Tammes/GeoClique3.lean), and the
certificates with this property exclude the rest. -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

namespace LinkData
/-- the four centres -/
def cf (Z A B C : Fin N) (i : ℕ) : Fin N := if i = 0 then Z else if i = 1 then A else if i = 2 then B else C
def kf (a b c : ℕ) (i : ℕ) : ℕ := if i = 0 then 3 else if i = 1 then a else if i = 2 then b else c

/-- a neighbour of a vertex of degree 3 touches the two others -/
theorem link_edge (r : T.Regular) {Z A B : Fin N} (h3 : (T.nbr Z).card = 3) (a : T.edge Z A) (b : T.edge Z B) (ne : A ≠ B) : T.edge A B := by
  classical
  have t := r.corner a
  have t' := r.corner (r.rev a)
  have s := r.sides a
  by_contra no
  have sub : ({A, B, T.turn Z A, T.turn A Z} : Finset (Fin N)) ⊆ T.nbr Z := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact Atlas.mem_nbr.mpr a
    · exact Atlas.mem_nbr.mpr b
    · exact Atlas.mem_nbr.mpr (r.rev t.yx)
    · exact Atlas.mem_nbr.mpr t'.uy
  have c := card_le_card sub
  have n1 : A ≠ T.turn Z A := r.ne t.uy
  have n2 : A ≠ T.turn A Z := (r.ne t'.yx).symm
  have n3 : B ≠ T.turn Z A := fun e => no (by rw [e]; exact t.uy)
  have n4 : B ≠ T.turn A Z := fun e => no (by rw [e]; exact r.rev t'.yx)
  rw [card_insert_of_notMem (by simp [ne, n1, n2]), card_insert_of_notMem (by simp [n3, n4]), card_insert_of_notMem (by simpa using s), card_singleton] at c
  omega

theorem no_link_tile (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {Z : Fin N} (h3 : (T.nbr Z).card = 3) {x u y : Fin N} (t : T.Tri x u y) : ¬ (T.edge Z x ∧ T.edge Z u ∧ T.edge Z y) := by
  have r := H.reg
  have rim : ∀ x u, T.edge Z x → T.edge Z u → T.edge x u → T.turn x u = Z ∨ T.turn u x = Z := fun x u a b e => r.rim_three h3 a b e
  intro e
  exact H.one_rim hN h3 t ⟨(rim x u e.1 e.2.1 t.xu).resolve_left (by rw [t.a.next]; exact (r.ne e.2.2).symm),
    (rim u y e.2.1 e.2.2 t.uy).resolve_left (by rw [t.b.next]; exact (r.ne e.1).symm)⟩

/-- two vertices of degree 3 are not neighbours -/
theorem not_adj (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {Z A : Fin N} (h3 : (T.nbr Z).card = 3) (ha : (T.nbr A).card = 3) (e : T.edge Z A) : False := by
  classical
  have r := H.reg
  have t := r.corner e
  set B := T.turn Z A with hB
  have eAB : T.edge A B := t.uy
  have eZB : T.edge Z B := r.rev t.yx
  -- the other tile at the edge `A B`
  have t1 := r.corner (r.rev eAB)
  have s := r.sides eAB
  rw [t.b.next] at s
  set C := T.turn B A with hC
  have eAC : T.edge A C := t1.uy
  have eZC : T.edge Z C := link_edge r ha (r.rev e) eAC s
  exact no_link_tile H hN h3 t1 ⟨eZB, e, eZC⟩

theorem link_of (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {Z A B C : Fin N} (h3 : (T.nbr Z).card = 3) (hn : T.nbr Z = {A, B, C}) (ab : A ≠ B) (ac : A ≠ C) (bc : B ≠ C) : Link T (cf Z A B C) := by
  have r := H.reg
  have nb (v : Fin N) : T.edge Z v ↔ v = A ∨ v = B ∨ v = C := by rw [← Atlas.mem_nbr, hn]; simp
  have eA := (nb A).mpr (Or.inl rfl)
  have eB := (nb B).mpr (Or.inr (Or.inl rfl))
  have eC := (nb C).mpr (Or.inr (Or.inr rfl))
  have zA := r.ne eA
  have zB := r.ne eB
  have zC := r.ne eC
  refine ⟨fun i hi j hj e => ?_, nb, fun i hi j hj i1 j1 ne => ?_, fun x u y t => no_link_tile H hN h3 t⟩
  · obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals first | rfl | (simp only [cf] at e; norm_num at e; first | exact absurd e zA | exact absurd e zB | exact absurd e zC | exact absurd e.symm zA | exact absurd e.symm zB | exact absurd e.symm zC | exact absurd e ab | exact absurd e ac | exact absurd e bc | exact absurd e.symm ab | exact absurd e.symm ac | exact absurd e.symm bc)
  · have L {a b : Fin N} (ha : T.edge Z a) (hb : T.edge Z b) (n : a ≠ b) := link_edge r h3 ha hb n
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals first
      | exact absurd rfl ne
      | exact L eA eB ab
      | exact L eA eC ac
      | exact L eB eA ab.symm
      | exact L eB eC bc
      | exact L eC eA ac.symm
      | exact L eC eB bc.symm

variable {c : ℕ → Fin N}
theorem Link.e0 (K : Link T c) {i : ℕ} (hi : i < 4) (h1 : 1 ≤ i) : T.edge (c 0) (c i) := (K.nb _).mpr (by
  obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl))
theorem Link.of0 (K : Link T c) {v : Fin N} (e : T.edge (c 0) v) : ∃ i < 4, 1 ≤ i ∧ v = c i := by
  rcases (K.nb v).mp e with h | h | h
  · exact ⟨1, by omega, le_rfl, h⟩
  · exact ⟨2, by omega, by omega, h⟩
  · exact ⟨3, by omega, by omega, h⟩
theorem Out.no {v : Fin N} (o : Out c v) (K : Link T c) : ¬ T.edge (c 0) v := fun e => by
  obtain ⟨i, hi, -, h⟩ := K.of0 e
  exact o i hi h

/-- **What the property of the 3-cycles gives around `Z`** -/
theorem full_of (H : IsHull T c0 Y R g) (K : Link T c) (h3 : (T.nbr (c 0)).card = 3) (one : ∀ v, (T.nbr v).card ≤ 3 → v = c 0) (d5 : ∀ i < 4, 1 ≤ i → 5 ≤ (T.nbr (c i)).card)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (∃ w, IsHull.Link3 T x u y w) ∨ ∃ w, IsHull.Link3 T y u x w) : Full T c := by
  classical
  have r := H.reg
  -- a 3-cycle that is not the link is a tile
  have tile {x u y : Fin N} (a : T.edge x u) (b : T.edge u y) (e : T.edge y x) (no : ¬ (T.edge (c 0) x ∧ T.edge (c 0) u ∧ T.edge (c 0) y)) : T.Tri x u y ∨ T.Tri y u x := by
    rcases cl x u y a b e with h | h | ⟨w, h⟩ | ⟨w, h⟩
    · exact Or.inl h
    · exact Or.inr h
    · have := one w (h.card r); subst this
      exact absurd ⟨h.1.yx, h.2.1.yx, h.2.2.yx⟩ no
    · have := one w (h.card r); subst this
      exact absurd ⟨h.2.2.yx, h.2.1.yx, h.1.yx⟩ no
  have opp : ∀ i < 4, 1 ≤ i → ∀ x u, T.edge (c i) x → T.edge (c i) u → T.edge x u → ¬ (T.edge (c 0) x ∧ T.edge (c 0) u) → T.turn x u = c i ∨ T.turn u x = c i := by
    intro i hi h1 x u e1 e2 e no
    rcases tile e (r.rev e2) e1 (fun h => no ⟨h.1, h.2.1⟩) with t | t
    · exact Or.inl t.a.next
    · right; exact t.rot.a.next
  -- a common neighbour of two vertices of the link
  have two : ∀ i < 4, ∀ j < 4, 1 ≤ i → 1 ≤ j → i ≠ j → ∀ x, Out c x → T.edge (c i) x → T.edge (c j) x → T.turn (c i) (c j) = x ∨ T.turn (c j) (c i) = x := by
    intro i hi j hj h1 h2 ne x o e1 e2
    rcases tile (K.tri i hi j hj h1 h2 ne) e2 (r.rev e1) (fun h => o.no K h.2.2) with t | t
    · exact Or.inl t.a.next
    · right; exact t.rot.a.next
  refine ⟨opp, ?_, ?_, ?_⟩
  · intro i hi h1 x u y t o ⟨e1, e2, e3⟩
    -- both other sides at `x` have a tile with the centre on the other side
    have a1 := (opp i hi h1 x u e1 e2 t.xu fun h => o.no K h.1).resolve_left (by rw [t.a.next]; exact fun e => r.ne e3 e.symm)
    have a2 := (opp i hi h1 y x e3 e1 t.yx fun h => o.no K h.2).resolve_left (by rw [t.c.next]; exact fun e => r.ne e2 e.symm)
    have := r.two_rims t.rot.rot a2 a1
    exact o 0 (by omega) (one x this)
  · intro i hi j hj h1 ij x y ox oy ne ⟨e1, e2, e3, e4⟩
    have a := two i hi j hj h1 (by omega) (by omega) x ox e1 e3
    have b := two i hi j hj h1 (by omega) (by omega) y oy e2 e4
    have z := r.rim_three h3 (K.e0 hi h1) (K.e0 hj (by omega)) (K.tri i hi j hj h1 (by omega) (by omega))
    have ox0 := ox 0 (by omega)
    have oy0 := oy 0 (by omega)
    rcases a with a | a <;> rcases b with b | b <;> rcases z with z | z <;> first
      | exact ne (a.symm.trans b)
      | exact ox0 (a.symm.trans z)
      | exact oy0 (b.symm.trans z)
  · intro x o ⟨e1, e2, e3⟩
    -- then the vertex number 1 has the neighbours `Z`, 2, `x`, 3 only
    have t2 := tile (K.tri 1 (by omega) 2 (by omega) le_rfl (by omega) (by omega)) e2 (r.rev e1) fun h => o.no K h.2.2
    have t3 := tile (K.tri 1 (by omega) 3 (by omega) le_rfl (by omega) (by omega)) e3 (r.rev e1) fun h => o.no K h.2.2
    have s2 := r.rim_three h3 (K.e0 (show 1 < 4 by omega) le_rfl) (K.e0 (show 2 < 4 by omega) (by omega)) (K.tri 1 (by omega) 2 (by omega) le_rfl (by omega) (by omega))
    have s3 := r.rim_three h3 (K.e0 (show 1 < 4 by omega) le_rfl) (K.e0 (show 3 < 4 by omega) (by omega)) (K.tri 1 (by omega) 3 (by omega) le_rfl (by omega) (by omega))
    have n0 := o 0 (by omega)
    have n23 : c 2 ≠ c 3 := fun e => absurd (K.inj 2 (by omega) 3 (by omega) e) (by omega)
    have w2 : T.turn (c 2) (c 1) = c 0 ∨ T.turn (c 2) (c 1) = x := by
      rcases t2 with t | t
      · left; rcases s2 with s | s
        · exact absurd (t.a.next.symm.trans s) n0
        · exact s
      · right; exact t.rot.a.next
    have w3 : T.turn (c 3) (c 1) = c 0 ∨ T.turn (c 3) (c 1) = x := by
      rcases t3 with t | t
      · left; rcases s3 with s | s
        · exact absurd (t.a.next.symm.trans s) n0
        · exact s
      · right; exact t.rot.a.next
    have wx : T.turn x (c 1) = c 2 ∨ T.turn x (c 1) = c 3 := by
      rcases t2 with t | t
      · left; exact t.rot.rot.a.next
      · rcases t3 with t' | t'
        · right; exact t'.rot.rot.a.next
        · exfalso; exact n23 (t.rot.rot.a.next.symm.trans t'.rot.rot.a.next |> fun e => by simpa using e)
    have w0 : T.turn (c 0) (c 1) = c 2 ∨ T.turn (c 0) (c 1) = c 3 := by
      have t := r.corner (K.e0 (show 1 < 4 by omega) le_rfl)
      rcases (K.nb _).mp (r.rev t.yx) with h | h | h
      · exact absurd h (r.ne t.uy).symm
      · exact Or.inl h
      · exact Or.inr h
    have four : T.nbr (c 1) ⊆ {c 0, c 2, c 3, x} := IsHull.nbr_sub r _ (r.rev (K.e0 (show 1 < 4 by omega) le_rfl)) (by simp) fun i hi _ => by
      simp only [mem_insert, mem_singleton] at hi ⊢
      rcases hi with rfl | rfl | rfl | rfl
      · rcases w0 with h | h <;> simp [h]
      · rcases w2 with h | h <;> simp [h]
      · rcases w3 with h | h <;> simp [h]
      · rcases wx with h | h <;> simp [h]
    have := d5 1 (by omega) le_rfl
    have := (card_le_card four).trans card_le_four
    omega

/-- **No vertex of degree 3** -/
theorem no_three (h1 : c0 < 1) (hN : 5 ≤ N) (Cs : List (LinkData × List (ℕ × ℕ × ℕ))) {hi : ℕ} (rows : ∀ d ∈ Cs, ∀ r ∈ d.1.rows, Holds c0 r)
    (num : ∀ d ∈ Cs, d.1.Pre ∧ d.1.lo = 4 ∧ d.1.hi = hi ∧ ∀ k ∈ d.2, d.1.Num N (kf k.1 k.2.1 k.2.2))
    (cov : ∀ a ≤ hi, 4 ≤ a → ∀ b ≤ hi, a ≤ b → ∀ c ≤ hi, b ≤ c → ∃ d ∈ Cs, (a, b, c) ∈ d.2 ∧ (d.1.full = true → 5 ≤ a))
    {a1 l b1 : ℝ} (B1 : CliqueTiles c0 a1 l b1) (n : CliqueNumP c0 a1) (H : IsHull T c0 Y R g) (s : Sep c0 Y) (le : ∀ v, (T.nbr v).card ≤ hi)
    (one : ∀ a b, (T.nbr a).card = 3 → (T.nbr b).card = 3 → a = b) (Z : Fin N) : (T.nbr Z).card ≠ 3 := by
  classical
  intro h3
  have r := H.reg
  have ge : ∀ v, v ≠ Z → 4 ≤ (T.nbr v).card := fun v ne => by
    have := r.degree v
    rcases Nat.lt_or_ge 3 (T.nbr v).card with h | h
    · exact h
    · exact absurd (one v Z (by omega) h3) ne
  -- the neighbours in the order of their degrees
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
  obtain ⟨A, B, C, ab, ac, bc, hn, o1, o2⟩ := ord
  have K := link_of H hN h3 hn ab ac bc
  set c := cf Z A B C with hc
  have c0' : c 0 = Z := rfl
  have c1' : c 1 = A := rfl
  have c2' : c 2 = B := rfl
  have c3' : c 3 = C := rfl
  have n4 {v : Fin N} (e : T.edge Z v) : 4 ≤ (T.nbr v).card := ge v (r.ne e).symm
  have eA : T.edge Z A := K.e0 (show 1 < 4 by omega) le_rfl
  have eB : T.edge Z B := K.e0 (show 2 < 4 by omega) (by omega)
  have eC : T.edge Z C := K.e0 (show 3 < 4 by omega) (by omega)
  obtain ⟨d, hd, mem, f5⟩ := cov _ (le A) (n4 eA) _ (le B) o1 _ (le C) o2
  obtain ⟨pre, lo, hh, nums⟩ := num d hd
  have dk : ∀ i < 4, (T.nbr (c i)).card = kf (T.nbr A).card (T.nbr B).card (T.nbr C).card i := fun i hi => by
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · exact h3
    · rfl
    · rfl
    · rfl
  refine link_out d.1 h1 (rows d hd) pre (nums _ mem) H s K (fun f => ?_) dk h3 fun v o => ⟨by rw [lo]; exact ge v (o 0 (by omega)), by rw [hh]; exact le v⟩
  have a5 := f5 f
  have d5 : ∀ i < 4, 1 ≤ i → 5 ≤ (T.nbr (c i)).card := fun i hi i1 => by
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · rw [c1']; exact a5
    · rw [c2']; exact a5.trans o1
    · rw [c3']; exact a5.trans (o1.trans o2)
  have on : ∀ v, (T.nbr v).card ≤ 3 → v = c 0 := fun v hv => by by_contra ne; have := ge v ne; omega
  refine full_of H K h3 on d5 fun x u y e1 e2 e3 => H.clique3 s (fun y w e hw => ?_) B1 n x u y e1 e2 e3
  have := on w hw; subst this
  obtain ⟨i, hi, i1, rfl⟩ := K.of0 (r.rev e)
  exact d5 i hi i1
end LinkData
end Tammes
#print axioms Tammes.LinkData.no_three
