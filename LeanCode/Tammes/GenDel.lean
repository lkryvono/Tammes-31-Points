import Tammes.GeoAtlas

/-! # Deletion of a vertex of degree 3

`T` is a triangulation with `n + 1` vertices, `h` a vertex of degree 3. `del T h` is the triangulation of the other `n` vertices (numbered by `h.succAbove`), in which
the three tiles at `h` are replaced by one tile, the `Rim`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Hull27.Del
open Atlas
variable {n : ℕ} {T : Atlas (n + 1)} {h x u y v : Fin (n + 1)} {i j k d : Fin n}

/-- the third vertex of the tile left of `x → u` after the deletion -/
def third (T : Atlas (n + 1)) (h x u : Fin (n + 1)) : Fin (n + 1) := if T.turn x u = h then T.turn h u else T.turn x u
/-- the number of `v` among the vertices except `h` -/
def back (h : Fin (n + 1)) (d : Fin n) (v : Fin (n + 1)) : Fin n := if H : ∃ i, h.succAbove i = v then H.choose else d

/-- **the triangulation without `h`** -/
def del (T : Atlas (n + 1)) (h : Fin (n + 1)) : Atlas n :=
  ⟨fun i j => T.edge (h.succAbove i) (h.succAbove j), fun i j => back h i (third T h (h.succAbove i) (h.succAbove j))⟩

theorem back_e : back h d (h.succAbove i) = i := by
  have H : ∃ j, h.succAbove j = h.succAbove i := ⟨i, rfl⟩
  rw [back, dif_pos H]; exact Fin.succAbove_right_injective H.choose_spec
theorem e_back (hv : v ≠ h) : h.succAbove (back h d v) = v := by
  have H : ∃ i, h.succAbove i = v := Fin.exists_succAbove_eq hv
  rw [back, dif_pos H]; exact H.choose_spec

structure Hyp (T : Atlas (n + 1)) (h : Fin (n + 1)) : Prop where
  r : T.Regular
  d3 : (T.nbr h).card = 3
  d4 : ∀ v, T.edge h v → 4 ≤ (T.nbr v).card

/-- the three tiles at `h`, `x u y` positively oriented -/
structure Rim (T : Atlas (n + 1)) (h x u y : Fin (n + 1)) : Prop where
  a : T.Tri x u h
  b : T.Tri u y h
  c : T.Tri y x h

theorem Rim.rot (R : Rim T h x u y) : Rim T h u y x := ⟨R.b, R.c, R.a⟩

theorem third_ne (r : T.Regular) (e : T.edge x u) : third T h x u ≠ h := by
  unfold third; split_ifs with a
  · have t := r.corner e; rw [a] at t
    exact r.back (r.rev t.b.edge)
  · exact a

theorem Hyp.ring (D : Hyp T h) (t : T.Tri x u h) : Rim T h x u (T.turn h u) := by
  have r := D.r
  have e1 : T.edge h u := r.rev t.b.edge
  have t2 := r.corner e1
  have hx : T.edge h x := t.c.edge
  have t3 := r.corner (r.rev hx)
  have wx : T.turn h u ≠ x := fun q => r.sides e1 (q.trans t.b.next.symm)
  have xu := r.ne t.a.edge
  have uw := r.ne t2.b.edge
  have z : T.turn x h = T.turn h u := by
    by_contra zw
    have zu : T.turn x h ≠ u := fun q => wx (r.inj (r.rev hx) t2.c.edge (q.trans t2.rot.rot.a.next.symm)).symm
    have zx := r.back (r.rev hx)
    have sub : ({x, u, T.turn h u, T.turn x h} : Finset (Fin (n + 1))) ⊆ T.nbr h := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact mem_nbr.mpr hx
      · exact mem_nbr.mpr e1
      · exact mem_nbr.mpr (r.rev t2.c.edge)
      · exact mem_nbr.mpr t3.b.edge
    have c := card_le_card sub
    rw [D.d3, card_insert_of_notMem (by simp [xu, wx.symm, zx.symm]), card_insert_of_notMem (by simp [uw, zu.symm]), card_insert_of_notMem (by simpa using Ne.symm zw),
      card_singleton] at c
    omega
  rw [z] at t3
  exact ⟨t, t2.rot, t3.rot.rot⟩

theorem Rim.third (R : Rim T h x u y) : third T h x u = y := by
  rw [Del.third, if_pos R.a.a.next]; exact R.b.rot.rot.a.next
theorem third_tri (t : T.Tri x u y) (hy : y ≠ h) : third T h x u = y := by
  rw [Del.third, t.a.next, if_neg hy]

/-- the tile left of `x → u` after the deletion -/
theorem Hyp.cases (D : Hyp T h) (e : T.edge x u) : T.Tri x u (third T h x u) ∨ Rim T h x u (third T h x u) := by
  have t := D.r.corner e
  by_cases a : T.turn x u = h
  · rw [a] at t
    have R := D.ring t
    rw [R.third]; exact Or.inr R
  · rw [third_tri t a]; exact Or.inl t

theorem Hyp.nbrs (D : Hyp T h) (R : Rim T h x u y) (e : T.edge h v) : v = x ∨ v = u ∨ v = y := by
  have r := D.r
  have sub : ({x, u, y} : Finset (Fin (n + 1))) ⊆ T.nbr h := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact mem_nbr.mpr R.a.c.edge
    · exact mem_nbr.mpr R.b.c.edge
    · exact mem_nbr.mpr R.c.c.edge
  have c : ({x, u, y} : Finset (Fin (n + 1))).card = 3 := card_eq_three.mpr ⟨x, u, y, r.ne R.a.a.edge, (r.ne R.c.a.edge).symm, r.ne R.b.a.edge, rfl⟩
  have q := eq_of_subset_of_card_le sub (by rw [c, D.d3])
  have m : v ∈ ({x, u, y} : Finset (Fin (n + 1))) := q ▸ mem_nbr.mpr e
  simpa using m

theorem Hyp.adj (D : Hyp T h) (e : T.edge h x) (f : T.edge h u) (ne : x ≠ u) : T.Tri x u h ∨ T.Tri u x h := by
  have R := D.ring (D.r.corner (D.r.rev e)).rot.rot
  rcases D.nbrs R f with q | q | q
  · rw [← q] at R; exact Or.inr R.a
  · exact absurd q.symm ne
  · rw [← q] at R; exact Or.inl R.b

theorem Hyp.rim (D : Hyp T h) : ∃ a b c, Rim T h (h.succAbove a) (h.succAbove b) (h.succAbove c) := by
  have r := D.r
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [D.d3]; norm_num : 0 < (T.nbr h).card)
  have R := D.ring (r.corner (r.rev (mem_nbr.mp hx))).rot.rot
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq (r.ne R.a.c.edge).symm
  obtain ⟨b, hb⟩ := Fin.exists_succAbove_eq (r.ne R.b.c.edge).symm
  obtain ⟨c, hc⟩ := Fin.exists_succAbove_eq (r.ne R.c.c.edge).symm
  exact ⟨a, b, c, by rw [ha, hb, hc]; exact R⟩

theorem del_edge : (del T h).edge i j ↔ T.edge (h.succAbove i) (h.succAbove j) := Iff.rfl
theorem e_turn (r : T.Regular) (e : (del T h).edge i j) : h.succAbove ((del T h).turn i j) = third T h (h.succAbove i) (h.succAbove j) :=
  e_back (third_ne r e)

theorem arc (e : T.edge (h.succAbove i) (h.succAbove j)) (t : third T h (h.succAbove i) (h.succAbove j) = h.succAbove k) : (del T h).Arc i j k :=
  ⟨e, by show back h i _ = k; rw [t, back_e]⟩

theorem tri_of (t : T.Tri (h.succAbove i) (h.succAbove j) (h.succAbove k)) : (del T h).Tri i j k :=
  ⟨arc t.a.edge (third_tri t (h.succAbove_ne _)), arc t.b.edge (third_tri t.rot (h.succAbove_ne _)), arc t.c.edge (third_tri t.rot.rot (h.succAbove_ne _))⟩
theorem tri_rim (R : Rim T h (h.succAbove i) (h.succAbove j) (h.succAbove k)) : (del T h).Tri i j k :=
  ⟨arc R.a.a.edge R.third, arc R.b.a.edge R.rot.third, arc R.c.a.edge R.rot.rot.third⟩

/-- **the tiles** -/
theorem Hyp.tri (D : Hyp T h) : (del T h).Tri i j k ↔
    T.Tri (h.succAbove i) (h.succAbove j) (h.succAbove k) ∨ Rim T h (h.succAbove i) (h.succAbove j) (h.succAbove k) := by
  refine ⟨fun t => ?_, fun t => t.elim tri_of tri_rim⟩
  have e := e_turn D.r t.a.edge
  rw [t.a.next] at e
  have := D.cases t.a.edge
  rwa [← e] at this

theorem Hyp.pure (D : Hyp T h) : (del T h).Pure := fun i j e => by
  refine ⟨(del T h).turn i j, D.tri.mpr ?_⟩
  rw [e_turn D.r e]; exact D.cases e

/-- **the degrees** -/
theorem card_nbr (r : T.Regular) (i : Fin n) : ((del T h).nbr i).card + (if T.edge h (h.succAbove i) then 1 else 0) = (T.nbr (h.succAbove i)).card := by
  have m : ((del T h).nbr i).map h.succAboveEmb = (T.nbr (h.succAbove i)).erase h := by
    ext v
    simp only [mem_map, mem_nbr, mem_erase, Fin.coe_succAboveEmb]
    constructor
    · rintro ⟨j, e, rfl⟩; exact ⟨h.succAbove_ne j, e⟩
    · rintro ⟨ne, e⟩
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne
      exact ⟨j, e, rfl⟩
  rw [← card_map h.succAboveEmb, m]
  split_ifs with e
  · exact card_erase_add_one (mem_nbr.mpr (r.rev e))
  · rw [erase_eq_of_notMem (fun q => e (r.rev (mem_nbr.mp q))), add_zero]

theorem Hyp.localCycle (D : Hyp T h) : (del T h).LocalCycle := by
  intro j P hc i ei hi k ek
  have key := D.r.cycle (h.succAbove j) (fun v => ∃ m, h.succAbove m = (if v = h then T.turn h (h.succAbove j) else v) ∧ P m) ?_ (h.succAbove i) ei
    ⟨i, by rw [if_neg (h.succAbove_ne i)], hi⟩ (h.succAbove k) ek
  · obtain ⟨m, hm, p⟩ := key
    rw [if_neg (h.succAbove_ne k)] at hm
    rwa [← Fin.succAbove_right_injective hm]
  · rintro x ex ⟨m, hm, p⟩
    by_cases xh : x = h
    · rw [if_pos xh] at hm
      rw [xh] at ex ⊢
      exact ⟨m, by rw [if_neg (D.r.back ex)]; exact hm, p⟩
    · rw [if_neg xh] at hm
      subst hm
      exact ⟨_, e_turn D.r ex, hc m ex p⟩

theorem Hyp.regular (D : Hyp T h) : (del T h).Regular where
  rev e := D.r.rev e
  ne e q := D.r.ne e (congrArg _ q)
  degree i := by
    have c := card_nbr (h := h) D.r i
    have g := D.r.degree (h.succAbove i)
    split_ifs at c with e
    · have := D.d4 _ e; omega
    · omega
  cycle := D.localCycle
  pure := D.pure

theorem hit_e : hit (h.succAbove i) (h.succAbove j) = hit i j := by simp [hit, Fin.succAbove_right_injective.eq_iff]
theorem hit_h : hit (h.succAbove i) h = 0 := by simp [hit, h.succAbove_ne]

theorem Hyp.sphere (D : Hyp T h) (s : T.Sphere) : (del T h).Sphere where
  toRegular := D.regular
  fill := by
    intro L F fl
    obtain ⟨p, hp⟩ := s.fill (L.map fun q => (h.succAbove q.1, h.succAbove q.2))
      (fun q hq => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq; exact F a ha)
      (fun v => by
        rw [flux, List.map_map]
        by_cases vh : v = h
        · subst vh; exact List.sum_eq_zero fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; simp [hit_h]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq vh
          rw [← fl i, flux]; congr 2; funext a; simp [hit_e])
    have w0 : ∀ v, wind (L.map fun q => (h.succAbove q.1, h.succAbove q.2)) v h = 0 := fun v => by
      rw [wind, List.map_map]
      exact List.sum_eq_zero fun a ha => by obtain ⟨b, -, rfl⟩ := List.mem_map.mp ha; simp [mark, hit_h]
    refine ⟨fun i j => p (h.succAbove i) (h.succAbove j), fun i j e => ⟨?_, ?_⟩⟩
    · show p (h.succAbove i) (h.succAbove j) = p _ (h.succAbove ((del T h).turn i j))
      rw [e_turn D.r e]
      have e' : T.edge (h.succAbove i) (h.succAbove j) := e
      by_cases a : T.turn (h.succAbove i) (h.succAbove j) = h
      · have t := D.r.corner e'
        rw [a] at t
        rw [third, if_pos a, (hp _ _ e').1, a, ← (hp _ _ (D.r.rev t.b.edge)).1]
        have := (hp _ _ t.b.edge).2
        rw [w0] at this; linarith
      · rw [third, if_neg a]; exact (hp _ _ e').1
    · rw [(hp _ _ e).2, wind, List.map_map, wind]; congr 2; funext a; simp [mark, hit_e]

theorem Hyp.linked (D : Hyp T h) (l : Linked (relation T) (support (relation T))) : Linked (relation (del T h)) (support (relation (del T h))) := by
  rw [relation_support D.r] at l
  rw [relation_support D.regular]
  intro P cl x _ px y _
  have key := l (fun v => ∃ m, P m ∧ (h.succAbove m = v ∨ (v = h ∧ T.edge h (h.succAbove m)))) ?_ (h.succAbove x) (mem_univ _) ⟨x, px, Or.inl rfl⟩
    (h.succAbove y) (mem_univ _)
  · obtain ⟨m, p, q | q⟩ := key
    · rwa [← Fin.succAbove_right_injective q]
    · exact absurd q.1 (h.succAbove_ne y)
  rintro v w _ _ e ⟨m, p, q⟩
  rw [relation_edge] at e
  by_cases wh : w = h
  · subst wh
    rcases q with rfl | ⟨rfl, _⟩
    · exact ⟨m, p, Or.inr ⟨rfl, D.r.rev e⟩⟩
    · exact absurd rfl (D.r.ne e)
  obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq wh
  refine ⟨k, ?_, Or.inl rfl⟩
  rcases q with rfl | ⟨rfl, f⟩
  · exact cl m k (mem_univ _) (mem_univ _) (relation_edge.mpr e) p
  · by_cases mk : m = k
    · rwa [← mk]
    · refine cl m k (mem_univ _) (mem_univ _) (relation_edge.mpr ?_) p
      rcases D.adj f e (fun q => mk (Fin.succAbove_right_injective q)) with t | t
      · exact t.a.edge
      · exact D.r.rev t.a.edge

/-- **every 3-cycle is a tile** -/
theorem Hyp.clique (D : Hyp T h)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (T.edge h x ∧ T.edge h u ∧ T.edge h y)) :
    ∀ i j k, (del T h).edge i j → (del T h).edge j k → (del T h).edge k i → (del T h).Tri i j k ∨ (del T h).Tri k j i := by
  intro i j k e f g
  rcases cl _ _ _ e f g with t | t | ⟨a, b, c⟩
  · exact Or.inl (tri_of t)
  · exact Or.inr (tri_of t)
  · rcases D.adj a b (D.r.ne e) with t | t
    · have R := D.ring t
      rcases D.nbrs R c with q | q | q
      · exact absurd q (D.r.ne g)
      · exact absurd q.symm (D.r.ne f)
      · rw [← q] at R; exact Or.inl (tri_rim R)
    · have R := D.ring t
      rcases D.nbrs R c with q | q | q
      · exact absurd q.symm (D.r.ne f)
      · exact absurd q (D.r.ne g)
      · rw [← q] at R; exact Or.inr (tri_rim R.rot.rot)

/-! ## The rim, sums over the tiles -/

/-- the rim is one tile -/
theorem Hyp.same (D : Hyp T h) {a b c : Fin (n + 1)} (R : Rim T h x u y) (S : Rim T h a b c) :
    (x = a ∧ u = b ∧ y = c) ∨ (x = b ∧ u = c ∧ y = a) ∨ (x = c ∧ u = a ∧ y = b) := by
  have go : ∀ {a b c}, Rim T h a b c → x = a → x = a ∧ u = b ∧ y = c := by
    rintro a b c S rfl
    have ub : u = b := R.a.c.next.symm.trans S.a.c.next
    subst ub
    exact ⟨rfl, rfl, R.third.symm.trans S.third⟩
  rcases D.nbrs S R.a.c.edge with q | q | q
  · exact Or.inl (go S q)
  · exact Or.inr (Or.inl (go S.rot q))
  · exact Or.inr (Or.inr (go S.rot.rot q))

section sums
variable {a b c : Fin n}

theorem Hyp.ne_rim (D : Hyp T h) (R : Rim T h (h.succAbove a) (h.succAbove b) (h.succAbove c)) : a ≠ b ∧ b ≠ c ∧ c ≠ a :=
  ⟨fun q => D.r.ne R.a.a.edge (congrArg _ q), fun q => D.r.ne R.b.a.edge (congrArg _ q), fun q => D.r.ne R.c.a.edge (congrArg _ q)⟩

/-- the neighbours of `h` -/
theorem Hyp.edge_iff (D : Hyp T h) (R : Rim T h (h.succAbove a) (h.succAbove b) (h.succAbove c)) (i : Fin n) : T.edge h (h.succAbove i) ↔ i = a ∨ i = b ∨ i = c := by
  constructor
  · intro e
    rcases D.nbrs R e with q | q | q
    · exact Or.inl (Fin.succAbove_right_injective q)
    · exact Or.inr (Or.inl (Fin.succAbove_right_injective q))
    · exact Or.inr (Or.inr (Fin.succAbove_right_injective q))
  · rintro (rfl | rfl | rfl)
    · exact R.a.c.edge
    · exact R.b.c.edge
    · exact R.c.c.edge

theorem sum_three {M : Type*} [AddCommMonoid M] {α : Type*} [Fintype α] [DecidableEq α] (f : α → M) {a b c : α} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (z : ∀ i, i ≠ a → i ≠ b → i ≠ c → f i = 0) : ∑ i, f i = f a + f b + f c := by
  rw [← sum_subset (subset_univ ({a, b, c} : Finset α)) (fun i _ hi => by simp only [mem_insert, mem_singleton, not_or] at hi; exact z i hi.1 hi.2.1 hi.2.2),
    sum_insert (by simp [ab, ca.symm]), sum_insert (by simp [bc]), sum_singleton, add_assoc]

/-- **Sums over the tiles** (every tile three times, once for each of its darts): the three tiles at `h` in place of the rim. -/
theorem Hyp.sum_tiles (D : Hyp T h) (R : Rim T h (h.succAbove a) (h.succAbove b) (h.succAbove c)) (F : Fin (n + 1) → Fin (n + 1) → Fin (n + 1) → ℤ)
    (rot : ∀ x u y, F x u y = F u y x) :
    ∑ x, ∑ u ∈ T.nbr x, F x u (T.turn x u) + 3 * F (h.succAbove a) (h.succAbove b) (h.succAbove c) =
      ∑ i, ∑ j ∈ (del T h).nbr i, F (h.succAbove i) (h.succAbove j) (h.succAbove ((del T h).turn i j)) +
        3 * (F h (h.succAbove a) (h.succAbove b) + F h (h.succAbove b) (h.succAbove c) + F h (h.succAbove c) (h.succAbove a)) := by
  obtain ⟨ab, bc, ca⟩ := D.ne_rim R
  have r := D.r
  have cv : ∀ x, ∑ u ∈ T.nbr x, F x u (T.turn x u) = ∑ u, if T.edge x u then F x u (T.turn x u) else 0 := fun x => sum_filter _ _
  have cv' : ∀ i, ∑ j ∈ (del T h).nbr i, F (h.succAbove i) (h.succAbove j) (h.succAbove ((del T h).turn i j)) =
      ∑ j, if T.edge (h.succAbove i) (h.succAbove j) then F (h.succAbove i) (h.succAbove j) (third T h (h.succAbove i) (h.succAbove j)) else 0 := fun i => by
    rw [nbr, sum_filter]
    exact sum_congr rfl fun j _ => by
      by_cases e : T.edge (h.succAbove i) (h.succAbove j)
      · rw [if_pos (show (del T h).edge i j from e), if_pos e, e_turn r e]
      · rw [if_neg (show ¬(del T h).edge i j from e), if_neg e]
  simp only [cv, cv']
  rw [Fin.sum_univ_succAbove _ h, Fin.sum_univ_succAbove _ h, if_neg (fun e => r.ne e rfl), zero_add]
  simp only [Fin.sum_univ_succAbove _ h (M := ℤ), sum_add_distrib]
  -- darts from `h` and to `h`
  have no : ∀ i, i ≠ a → i ≠ b → i ≠ c → ¬T.edge h (h.succAbove i) := fun i x y z e => by
    rcases (D.edge_iff R i).mp e with q | q | q
    exacts [x q, y q, z q]
  rw [sum_three _ ab bc ca (fun i x y z => if_neg (no i x y z)), sum_three (fun i => if T.edge (h.succAbove i) h then F (h.succAbove i) h (T.turn (h.succAbove i) h) else 0)
    ab bc ca (fun i x y z => if_neg fun e => no i x y z (r.rev e))]
  rw [if_pos R.a.c.edge, if_pos R.b.c.edge, if_pos R.c.c.edge, R.a.c.next, R.b.c.next, R.c.c.next, if_pos R.c.b.edge, if_pos R.a.b.edge, if_pos R.b.b.edge,
    R.c.b.next, R.a.b.next, R.b.b.next]
  -- darts between the other vertices
  have key : ∑ p : Fin n × Fin n, ((if T.edge (h.succAbove p.1) (h.succAbove p.2) then F (h.succAbove p.1) (h.succAbove p.2) (T.turn (h.succAbove p.1) (h.succAbove p.2)) else 0) -
      (if T.edge (h.succAbove p.1) (h.succAbove p.2) then F (h.succAbove p.1) (h.succAbove p.2) (third T h (h.succAbove p.1) (h.succAbove p.2)) else 0)) =
      (F (h.succAbove a) (h.succAbove b) h - F (h.succAbove a) (h.succAbove b) (h.succAbove c)) + (F (h.succAbove b) (h.succAbove c) h - F (h.succAbove b) (h.succAbove c) (h.succAbove a)) +
        (F (h.succAbove c) (h.succAbove a) h - F (h.succAbove c) (h.succAbove a) (h.succAbove b)) := by
    rw [sum_three _ (a := (a, b)) (b := (b, c)) (c := (c, a)) (by simp [ab]) (by simp [bc]) (by simp [ca])]
    · dsimp only
      rw [if_pos R.a.a.edge, if_pos R.a.a.edge, if_pos R.b.a.edge, if_pos R.b.a.edge, if_pos R.c.a.edge, if_pos R.c.a.edge, R.a.a.next, R.b.a.next, R.c.a.next, R.third,
        R.rot.third, R.rot.rot.third]
    · rintro ⟨i, j⟩ h1 h2 h3
      dsimp only
      by_cases e : T.edge (h.succAbove i) (h.succAbove j)
      · rw [if_pos e, if_pos e, sub_eq_zero]
        have t := r.corner e
        by_cases q : T.turn (h.succAbove i) (h.succAbove j) = h
        · rw [q] at t
          rcases D.same (D.ring t) R with ⟨x, y, -⟩ | ⟨x, y, -⟩ | ⟨x, y, -⟩
          · exact absurd (Prod.ext (Fin.succAbove_right_injective x) (Fin.succAbove_right_injective y)) h1
          · exact absurd (Prod.ext (Fin.succAbove_right_injective x) (Fin.succAbove_right_injective y)) h2
          · exact absurd (Prod.ext (Fin.succAbove_right_injective x) (Fin.succAbove_right_injective y)) h3
        · rw [third, if_neg q]
      · rw [if_neg e, if_neg e, sub_zero]
  rw [sum_sub_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type] at key
  dsimp only at key
  have q1 := rot (h.succAbove a) (h.succAbove b) h
  have q2 := rot (h.succAbove b) (h.succAbove c) h
  have q3 := rot (h.succAbove c) (h.succAbove a) h
  have q4 := rot (h.succAbove a) (h.succAbove b) (h.succAbove c)
  have q5 := rot (h.succAbove b) (h.succAbove c) (h.succAbove a)
  have q6 := rot (h.succAbove b) h (h.succAbove a)
  have q7 := rot h (h.succAbove a) (h.succAbove b)
  have q8 := rot h (h.succAbove b) (h.succAbove c)
  have q9 := rot h (h.succAbove c) (h.succAbove a)
  linarith

/-- twice the number of edges -/
theorem Hyp.degsum (D : Hyp T h) (s : (∑ v, (T.nbr v).card) + 12 = 6 * (n + 1)) : (∑ i, ((del T h).nbr i).card) + 12 = 6 * n := by
  obtain ⟨a, b, c, R⟩ := D.rim
  obtain ⟨ab, bc, ca⟩ := D.ne_rim R
  have k : ∑ i, (if T.edge h (h.succAbove i) then 1 else 0) = 3 := by
    rw [sum_three _ ab bc ca (fun i x y z => if_neg fun e => by rcases (D.edge_iff R i).mp e with q | q | q; exacts [x q, y q, z q]),
      if_pos R.a.c.edge, if_pos R.b.c.edge, if_pos R.c.c.edge]
  rw [Fin.sum_univ_succAbove _ h, D.d3, ← sum_congr rfl (fun i _ => card_nbr D.r i), sum_add_distrib, k] at s
  omega
end sums

/-! ## Back: from a numbering of the vertices of `del T h` to one of `T` -/

/-- labels `1 .. n` for the vertices of `del T h`, the label `n + 1` for `h` -/
def lift (h : Fin (n + 1)) (φ : ℕ → Fin n) (x : ℕ) : Fin (n + 1) := if x = n + 1 then h else h.succAbove (φ x)
theorem lift_new {φ : ℕ → Fin n} : lift h φ (n + 1) = h := if_pos rfl
theorem lift_old {φ : ℕ → Fin n} {x : ℕ} (hx : x ≤ n) : lift h φ x = h.succAbove (φ x) := if_neg (by omega)
theorem lift_inj {φ : ℕ → Fin n} (inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → φ x = φ y → x = y) :
    ∀ x y, 1 ≤ x → x ≤ n + 1 → 1 ≤ y → y ≤ n + 1 → lift h φ x = lift h φ y → x = y := by
  intro x y x1 x2 y1 y2 e
  by_cases p : x = n + 1 <;> by_cases q : y = n + 1
  · omega
  · rw [p, lift_new, lift_old (by omega)] at e; exact absurd e.symm (h.succAbove_ne _)
  · rw [q, lift_new, lift_old (by omega)] at e; exact absurd e (h.succAbove_ne _)
  · rw [lift_old (by omega), lift_old (by omega)] at e
    exact inj x y x1 (by omega) y1 (by omega) (Fin.succAbove_right_injective e)

/-- **The tiles of `T`**: those of `del T h` except the rim, and three tiles at the label `n + 1`. -/
theorem Hyp.lift_tri (D : Hyp T h) {φ : ℕ → Fin n} (inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → φ x = φ y → x = y) {a b c x y z : ℕ}
    (R : Rim T h (h.succAbove (φ a)) (h.succAbove (φ b)) (h.succAbove (φ c))) (ha : 1 ≤ a ∧ a ≤ n) (hb : 1 ≤ b ∧ b ≤ n) (hc : 1 ≤ c ∧ c ≤ n)
    (hx : 1 ≤ x ∧ x ≤ n) (hy : 1 ≤ y ∧ y ≤ n) (hz : 1 ≤ z ∧ z ≤ n) (t : (del T h).Tri (φ x) (φ y) (φ z))
    (no : ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = c) ∧ ¬(x = c ∧ y = a)) : T.Tri (lift h φ x) (lift h φ y) (lift h φ z) := by
  rw [lift_old hx.2, lift_old hy.2, lift_old hz.2]
  rcases D.tri.mp t with t | S
  · exact t
  · exfalso
    have go : ∀ {u v : ℕ}, 1 ≤ u ∧ u ≤ n → 1 ≤ v ∧ v ≤ n → h.succAbove (φ u) = h.succAbove (φ v) → u = v := fun u v e =>
      inj _ _ u.1 u.2 v.1 v.2 (Fin.succAbove_right_injective e)
    rcases D.same S R with ⟨p, q, -⟩ | ⟨p, q, -⟩ | ⟨p, q, -⟩
    · exact no.1 ⟨go hx ha p, go hy hb q⟩
    · exact no.2.1 ⟨go hx hb p, go hy hc q⟩
    · exact no.2.2 ⟨go hx hc p, go hy ha q⟩

theorem Rim.lift_tri {φ : ℕ → Fin n} {a b : ℕ} {y : Fin (n + 1)} (R : Rim T h (h.succAbove (φ a)) (h.succAbove (φ b)) y) (ha : a ≤ n) (hb : b ≤ n) :
    T.Tri (lift h φ a) (lift h φ b) (lift h φ (n + 1)) := by
  rw [lift_old ha, lift_old hb, lift_new]; exact R.a

end Tammes.Hull27.Del
#print axioms Tammes.Hull27.Del.Hyp.clique
#print axioms Tammes.Hull27.Del.Hyp.sphere
#print axioms Tammes.Hull27.Del.Hyp.linked
#print axioms Tammes.Hull27.Del.Hyp.sum_tiles
#print axioms Tammes.Hull27.Del.Hyp.degsum
#print axioms Tammes.Hull27.Del.Hyp.lift_tri
