import Tammes.DegLinkN
import Tammes.MainDeg

/-! # Two exceptional vertices, the end (worker D): the hypothesis `Rim` of `TwoData.two_centres` from degree 3 or from "every 3-cycle is a tile"; at most one vertex of degree 3; at most
one vertex of degree `k` -/

noncomputable section
namespace Tammes
open Finset Hull27 CertK
open scoped RealInnerProductSpace
variable {N : ℕ} {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}

theorem TwoData.rim_of_three (H : IsHull T c0 Y R g) (hN : 5 ≤ N) {C : Fin N} (h3 : (T.nbr C).card = 3) : TwoData.Rim T C :=
  ⟨fun _ _ a b e => H.reg.rim_three h3 a b e, fun _ _ _ t => LinkData.no_link_tile H hN h3 t⟩

theorem TwoData.rim_of_clique (r : T.Regular) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (C : Fin N) :
    TwoData.Rim T C := by
  have opp : ∀ x u, T.edge C x → T.edge C u → T.edge x u → T.turn x u = C ∨ T.turn u x = C := fun x u a b e => by
    rcases cl x u C e (r.rev b) a with t | t
    · exact Or.inl t.a.next
    · right; exact t.rot.a.next
  refine ⟨opp, fun x u y t ⟨e1, e2, e3⟩ => ?_⟩
  have a1 := (opp x u e1 e2 t.xu).resolve_left (by rw [t.a.next]; exact fun e => r.ne e3 e.symm)
  have a2 := (opp u y e2 e3 t.uy).resolve_left (by rw [t.b.next]; exact fun e => r.ne e1 e.symm)
  have := r.two_rims t a1 a2
  have := d4 u
  omega

/-- at most one vertex of degree 3 -/
theorem TwoData.one_three (D : TwoData) (h1 : c0 < 1) (hN : 5 ≤ N) (h : ∀ r ∈ D.rows, Holds c0 r) (num : D.Num N) (k : D.k0 = 3 ∧ D.k1 = 3 ∧ D.lo = 3 ∧ D.adj = false)
    (H : IsHull T c0 Y R g) (s : Sep c0 Y) (le : ∀ v, (T.nbr v).card ≤ D.hi) (a b : Fin N) (ha : (T.nbr a).card = 3) (hb : (T.nbr b).card = 3) : a = b := by
  by_contra ne
  obtain ⟨k0, k1, lo, adj⟩ := k
  refine D.two_centres h1 h num H s ne (by rw [ha, k0]) (by rw [hb, k1]) ⟨fun e => (LinkData.not_adj H hN ha hb e).elim, fun e => by rw [adj] at e; exact absurd e (by decide)⟩
    (fun _ => TwoData.rim_of_three H hN ha) (fun _ => TwoData.rim_of_three H hN hb) fun v _ _ => ⟨by rw [lo]; exact H.reg.degree v, le v⟩

/-- at most one vertex of degree `k`, from the two certificates (not neighbours, neighbours) -/
theorem TwoData.one_big (D E : TwoData) (h1 : c0 < 1) {k : ℕ} (h : ∀ r ∈ D.rows, Holds c0 r) (h' : ∀ r ∈ E.rows, Holds c0 r) (num : D.Num N) (num' : E.Num N)
    (a1 : D.k0 = k ∧ D.k1 = k ∧ D.lo = 4 ∧ D.adj = false) (a2 : E.k0 = k ∧ E.k1 = k ∧ E.lo = 4 ∧ E.adj = true) (H : IsHull T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (le : ∀ v, (T.nbr v).card ≤ D.hi) (le' : ∀ v, (T.nbr v).card ≤ E.hi)
    {a b : Fin N} (ha : (T.nbr a).card = k) (hb : (T.nbr b).card = k) : a = b := by
  by_contra ne
  have rim := fun C => TwoData.rim_of_clique H.reg cl d4 C
  by_cases e : T.edge a b
  · obtain ⟨k0, k1, lo, adj⟩ := a2
    exact E.two_centres h1 h' num' H s ne (by rw [ha, k0]) (by rw [hb, k1]) (by simp [e, adj]) (fun _ => rim a) (fun _ => rim b) fun v _ _ => ⟨by rw [lo]; exact d4 v, le' v⟩
  · obtain ⟨k0, k1, lo, adj⟩ := a1
    exact D.two_centres h1 h num H s ne (by rw [ha, k0]) (by rw [hb, k1]) (by simp [e, adj]) (fun _ => rim a) (fun _ => rim b) fun v _ _ => ⟨by rw [lo]; exact d4 v, le v⟩
end Tammes
#print axioms Tammes.TwoData.one_three
#print axioms Tammes.TwoData.one_big
