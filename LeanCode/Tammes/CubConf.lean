import Tammes.CubTree
import Tammes.MainEnds

/-! # A configuration with the triangulation of the map: angle sums, and the box of the tree checker -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset CertK Gen Hull27
open scoped RealInnerProductSpace

/-- the products of the edges `es` -/
def xe (es : List (ℕ × ℕ)) (y : ℕ → V) (e : ℕ) : ℝ := ⟪y (es.getD e (0, 0)).1, y (es.getD e (0, 0)).2⟫
/-- the list `es` has the edges of the faces at their places -/
def Edg (nv : ℕ) (fs : List Fc) (es : List (ℕ × ℕ)) : Prop := ∀ f ∈ fs, (f.v0 < nv ∧ f.v1 < nv ∧ f.v2 < nv) ∧
  (es.getD f.a (0, 0) = (f.v1, f.v2) ∨ es.getD f.a (0, 0) = (f.v2, f.v1)) ∧ (es.getD f.b (0, 0) = (f.v2, f.v0) ∨ es.getD f.b (0, 0) = (f.v0, f.v2)) ∧ (es.getD f.c (0, 0) = (f.v0, f.v1) ∨ es.getD f.c (0, 0) = (f.v1, f.v0))
instance (nv fs es) : Decidable (Edg nv fs es) := by unfold Edg; infer_instance

theorem Edg.x {nv : ℕ} {fs : List Fc} {es : List (ℕ × ℕ)} (E : Edg nv fs es) (y : ℕ → V) {f : Fc} (hf : f ∈ fs) :
    xe es y f.a = ⟪y f.v1, y f.v2⟫ ∧ xe es y f.b = ⟪y f.v2, y f.v0⟫ ∧ xe es y f.c = ⟪y f.v0, y f.v1⟫ := by
  obtain ⟨-, a, b, c⟩ := E f hf
  unfold xe
  refine ⟨?_, ?_, ?_⟩
  · rcases a with a | a <;> rw [a]; exact real_inner_comm _ _
  · rcases b with a | a <;> rw [a]; exact real_inner_comm _ _
  · rcases c with a | a <;> rw [a]; exact real_inner_comm _ _

variable {N : ℕ} [NeZero N]
/-- the triples of the faces -/
def tris (N : ℕ) [NeZero N] (fs : List Fc) : List (Triple N) := fs.map fun f => (fin N f.v0, fin N f.v1, fin N f.v2)

theorem ang_conf {T : Atlas N} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {σ : Equiv.Perm (Fin N)} {fs : List Fc} {es : List (ℕ × ℕ)} (E : Edg N fs es)
    (r : T.Regular) (m : Metric T c0 Y R g) (S : Shows T σ (tris N fs)) : AngS N fs (xe es fun i => Y (σ (fin N i))) := by
  intro w
  let w' : Fin N → ℝ := fun v => (w (σ.symm v) : ℝ)
  have a := S.sum fun x u => om (R x u) (g x u) * (w' x + w' u)
  have b : ∑ x, ∑ u ∈ T.nbr x, om (R x u) (g x u) * (w' x + w' u) = 2 * Real.pi * ∑ x, w' x := by
    have swap : ∑ x, ∑ u ∈ T.nbr x, om (R x u) (g x u) * w' u = ∑ x, ∑ u ∈ T.nbr x, om (R u x) (g u x) * w' x := by
      simp only [Atlas.nbr, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => ?_
      by_cases e : T.edge x u
      · rw [if_pos e, if_pos (r.rev e)]
      · rw [if_neg e, if_neg fun h => e (r.rev h)]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [swap, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← m.sum x, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => by ring
  have c : ∑ x, w' x = ∑ v ∈ range N, (w v : ℝ) := by
    show ∑ x, (fun v : Fin N => ((w (v : ℕ) : ℤ) : ℝ)) (σ.symm x) = _
    rw [Equiv.sum_comp σ.symm fun v : Fin N => ((w (v : ℕ) : ℤ) : ℝ), Finset.sum_range]
  rw [← c, ← b, a, tris, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun f hf => ?_)
  obtain ⟨⟨h0, h1, h2⟩, -⟩ := E f hf
  obtain ⟨xa, xb, xc⟩ := E.x (fun i => Y (σ (fin N i))) hf
  have t := S.tri _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
  have fv : ∀ {v : ℕ}, v < N → w' (σ (fin N v)) = w v := fun {v} hv => by
    show ((w ((σ.symm (σ (fin N v)) : Fin N) : ℕ) : ℤ) : ℝ) = _
    rw [Equiv.symm_apply_apply]; congr 2; exact Nat.mod_eq_of_lt hv
  have cor : ∀ {x u y : Fin N}, T.Tri x u y → angle ⟪Y x, Y y⟫ ⟪Y u, Y x⟫ ⟪Y u, Y y⟫ = om (R x u) (g x u) + om (R u y) (g u y) := fun {x u y} t => by
    have := m.corner x u t.xu
    rwa [t.a.next] at this
  have c1 := cor t
  have c2 := cor t.rot
  have c0' := cor t.rot.rot
  show Tay.Om (w f.v0) (w f.v1) (w f.v2) (xe es _ f.a) (xe es _ f.b) (xe es _ f.c) = om _ _ * (w' (σ (fin N f.v0)) + w' (σ (fin N f.v1))) + om _ _ * (w' (σ (fin N f.v1)) + w' (σ (fin N f.v2))) + om _ _ * (w' (σ (fin N f.v2)) + w' (σ (fin N f.v0)))
  rw [xa, xb, xc, fv h0, fv h1, fv h2]
  have e0 := (show angle ⟪Y (σ (fin N f.v1)), Y (σ (fin N f.v2))⟫ ⟪Y (σ (fin N f.v0)), Y (σ (fin N f.v1))⟫ ⟪Y (σ (fin N f.v2)), Y (σ (fin N f.v0))⟫ = _ by
    rw [angle_symm]; congr 1 <;> exact real_inner_comm _ _).trans c0'
  have e1 := (show angle ⟪Y (σ (fin N f.v2)), Y (σ (fin N f.v0))⟫ ⟪Y (σ (fin N f.v1)), Y (σ (fin N f.v2))⟫ ⟪Y (σ (fin N f.v0)), Y (σ (fin N f.v1))⟫ = _ by
    rw [angle_symm]; congr 1 <;> exact real_inner_comm _ _).trans c1
  have e2 := (show angle ⟪Y (σ (fin N f.v0)), Y (σ (fin N f.v1))⟫ ⟪Y (σ (fin N f.v2)), Y (σ (fin N f.v0))⟫ ⟪Y (σ (fin N f.v1)), Y (σ (fin N f.v2))⟫ = _ by
    rw [angle_symm]; congr 1 <;> exact real_inner_comm _ _).trans c2
  unfold Tay.Om
  rw [e0, e1, e2]; ring
end Tammes.Cub
