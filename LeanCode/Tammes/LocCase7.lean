import Tammes.LocSeven
import Tammes.LocCase

/-! # Local uniqueness for a reference with a vertex of degree 7 (no holes)

`Inst.unique_ref7` is `Inst.unique_ref` with the checks `ok27`, `ok37` of `Tammes/LocSevenK.lean`; `A`: the corners below 90 degrees. -/

noncomputable section
namespace Tammes
open RefK
open scoped RealInnerProductSpace

theorem Loc.K.Inst.unique_ref7 (D : Loc.K.Inst) {A : List Loc.K.N3} (h1 : D.ok1 = true) (h2 : D.ok27 A = true) (h3 : D.ok37 A = true) {N N' : ℕ} (hN : D.N = N)
    {table : Fin N' → Fin 3 → ℤ} {K Z : List (ℕ × ℕ)} {lo hi : ℕ} {c : ℝ} {X : Fin N' → V} (H : IsRef table K Z lo hi c X) (s : Fin N → Fin N')
    (hs : ∀ i m, table (s i) m = Loc.K.co D.T i m)
    (hK : ∀ i j : Fin N, ((i : ℕ), (j : ℕ)) ∈ D.C → (((s i : ℕ), (s j : ℕ)) ∈ K ∨ ((s j : ℕ), (s i : ℕ)) ∈ K) ∧ i ≠ j)
    {E : List (Fin N × Fin N)} (hE : (E.map fun e => ((e.1 : ℕ), (e.2 : ℕ))) = D.E)
    {M : List (Triple N)} (hM : (M.map fun f => ((f.1 : ℕ), (f.2.1 : ℕ), (f.2.2 : ℕ))) = D.M) {del : ℝ} (hdel : del = (D.p : ℝ) / D.q)
    (hD : D.Dg = [] := by rfl) :
    SUnique c (fun i => X (s i)) E M (fun i j => (tp table (s i) (s j) : ℝ) / 10 ^ 24) del := by
  subst hN
  intro Y hY near
  obtain ⟨n1, t, ht, n2⟩ := near
  obtain ⟨R, h⟩ := D.map7 h1 h2 h3 hM (X := fun i => X (s i)) (fun i => H.sph _) (fun i m => by
      have h := H.tab (s i) m
      rw [hs] at h; exact h.le) (fun i j h => ⟨by
      rcases (hK i j h).1 with h | h
      · exact H.con _ _ h
      · rw [real_inner_comm]; exact H.con _ _ h, (hK i j h).2⟩) hY (by
    rw [← hE]
    refine Loc.K.Inst.Kn.of_list fun e he => ?_
    have z : D.size e.1 e.2 = D.p := by unfold Loc.K.Inst.size; rw [hD]; rfl
    have q : (tp table (s e.1) (s e.2) : ℝ) = Loc.K.gr D.T e.1 e.2 := by
      unfold tp Loc.K.gr
      rw [hs, hs, hs, hs, hs, hs]; rfl
    rw [z, ← hdel, ← q]
    exact n1 e he) ht n2
  exact ⟨R, Equiv.refl _, h⟩

end Tammes
#print axioms Tammes.Loc.K.Inst.unique_ref7
