import Tammes.LaneC3

/-! # One more triangle at an open dart: the geometry

`Step`: what the new view, labelling and holes have to do with the old ones. `Wk.step`: at every open dart of a part of the triangulation there is such a step. It
comes from `Real.third`. -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {a b c x y : ℕ} {H L : List ℕ}

/-- new edge or not -/
def e01 (V : View) (x y : ℕ) : ℕ := if V.τ x y = 0 then 1 else 0
structure Step (T : Atlas nv) (V : View) (φ : ℕ → Fin nv) (Hs : List (List ℕ)) (a b c : ℕ) (L : List ℕ) (V' : View) (φ' : ℕ → Fin nv) (Hs' : List (List ℕ)) : Prop where
  real : Wide.Real T z0 V' 0 (fun _ => False) Hs' φ'
  n : V.id c ∧ V'.n = V.n ∨ c = V.n + 1 ∧ V'.n = V.n + 1 ∧ V.n < nv
  τ : V'.τ = Wide.tri V.τ a b c
  lab : V'.lab = V.lab
  mark : V'.mark = V.mark
  kn : ∀ x, V'.kn x = V.kn x + inc a b c (e01 V c b) (e01 V a c) x
  same : ∀ x, V.id x → φ' x = φ x
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  t2 : V.τ b c = 0
  t3 : V.τ c a = 0
  old : L ∈ Hs
  aL : a ∈ L
  bL : b ∈ L
  cL : V.id c → c ∈ L
  holes : ∀ H' ∈ Hs', H' ∈ Hs ∨ ∀ x ∈ H', x ∈ L ∨ x = c

/-- pending vertices are forgotten -/
theorem unP {P : ℕ → Prop} (R : Wide.Real T z0 V 0 P Hs φ) (cap : Cap T) :
    Wide.Real T z0 { V with occ := fun x => Hs.flatten.count x } 0 (fun _ => False) Hs φ :=
  { R with
    map := { R.map with }
    labrm := fun x i h => R.labrm x i (Or.inr (h.resolve_left id))
    occ := fun x h => by simp
    big := fun v hv => absurd (cap v) (by omega) }

/-- a hole through the dart `a b` begins with it -/
theorem ring_begin (hab : (a, b) ∈ ring H) (ne : a ≠ b) (nd : H.Nodup) : ∃ m, (∀ x, x ∈ H ↔ x ∈ a :: b :: m) ∧ (a :: b :: m).Nodup ∧ (ring H).Perm (ring (a :: b :: m)) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem (ring_fst_mem hab)
  have p := ring_rot l1 (a :: l2)
  have pm : (l1 ++ a :: l2).Perm (a :: (l2 ++ l1)) := List.perm_append_comm
  have nd' := pm.nodup_iff.mp nd
  rw [List.cons_append] at p
  have h := p.mem_iff.mp hab
  cases e : l2 ++ l1 with
  | nil => rw [e] at h; simp [ring, steps] at h; exact absurd h.symm ne
  | cons d m =>
    rw [e] at h nd' p pm
    have : b = d := steps_unique (l := d :: m) (z := a) nd' h (by simp [steps])
    subst this
    exact ⟨m, fun x => pm.mem_iff, nd', p⟩

theorem Wk.step (W : Wk T v0 V φ Hs) (ht : T.Sphere) (pure : T.Pure) (cap : Cap T) (h0 : V.τ a b = 0) (h1 : V.τ b a ≠ 0) :
    ∃ c L V' φ' Hs', Step T V φ Hs a b c L V' φ' Hs' := by
  have M := W.real
  obtain ⟨H, hH, hab⟩ := List.mem_flatMap.mp ((M.map.bd a b).mpr ⟨h0, h1⟩)
  have nab : a ≠ b := by rintro rfl; exact h1 h0
  obtain ⟨m, mem, ndm, pr⟩ := ring_begin hab nab (M.nd H hH)
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hH
  have R : Wide.Real T z0 V 0 (fun _ => False) ((a :: b :: m) :: (l1 ++ l2)) φ := by
    refine M.holes (fun H' h => ?_) ?_
    · rcases List.mem_cons.mp h with rfl | h
      · exact ndm
      · exact M.nd H' (by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto)
    · simp only [List.flatMap_append, List.flatMap_cons]
      refine (List.perm_append_comm_assoc _ _ _).trans ?_
      exact List.Perm.append_right _ pr
  have old : ∀ H' ∈ l1 ++ l2, H' ∈ l1 ++ H :: l2 := fun H' h => by simp only [List.mem_append, List.mem_cons] at h ⊢; tauto
  have aH := (mem a).mpr (by simp); have bH := (mem b).mpr (by simp)
  have opn : ∀ p ∈ ring (a :: b :: m), V.τ p.1 p.2 = 0 ∧ V.τ p.2 p.1 ≠ 0 := fun p hp => ring_open R (by simp) hp
  have hm : m ≠ [] := by
    rintro rfl
    have := opn (b, a) (by simp [ring, steps]); exact h1 this.1
  rcases R.third ht pure hm W.blank with ⟨t, hv, et, nn, ia, ib, -⟩ | ⟨c, m2, rfl, h2, A, z, F, -⟩ | ⟨c, m1, rfl, h2, A, z, F, -⟩ | ⟨c, m1, m2, rfl, h2, h3, A, z1, z2, F, -⟩ | ⟨c, rfl, A, F⟩
  · obtain ⟨φ', F, o⟩ := third_new R ht pure W.blank hv et (min_le_right _ 7)
    have z := fun y => R.zero (x := V.n + 1) (y := y) (by omega)
    refine ⟨V.n + 1, H, _, φ', _, F, Or.inr ⟨rfl, rfl, nn⟩, rfl, rfl, rfl, fun x => ?_, o, nab, by have := ia.2; omega, by have := ib.2; omega, (z b).2, (z a).1, hH, aH, bH, fun h => by have := h.2; omega, fun H' h => ?_⟩
    · show V.kn x + inc a b (V.n + 1) 1 1 x = _
      rw [e01, e01, if_pos (z b).1, if_pos (z a).2]
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr fun x hx => by
          simp only [List.mem_cons] at hx
          rw [mem]; simp only [List.mem_cons]; tauto
      · exact Or.inl (old _ h)
  · have k : V.τ c b ≠ 0 := (opn (b, c) (by simp [ring, steps])).2
    refine ⟨c, H, _, φ, _, unP F cap, Or.inl ⟨A.ic, rfl⟩, rfl, rfl, rfl, fun x => ?_, fun _ _ => rfl, nab, A.ac, A.bc, A.t2, A.t3, hH, aH, bH, fun _ => (mem c).mpr (by simp), fun H' h => ?_⟩
    · show V.kn x + inc a b c 0 1 x = _
      rw [e01, e01, if_neg k, if_pos z]
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr fun x hx => by
          simp only [List.mem_cons] at hx
          rw [mem]; simp only [List.mem_cons]; tauto
      · exact Or.inl (old _ h)
  · have k : V.τ a c ≠ 0 := (opn (c, a) (by simp [ring, steps, steps_append])).2
    refine ⟨c, H, _, φ, _, unP F cap, Or.inl ⟨A.ic, rfl⟩, rfl, rfl, rfl, fun x => ?_, fun _ _ => rfl, nab, A.ac, A.bc, A.t2, A.t3, hH, aH, bH, fun _ => (mem c).mpr (by simp), fun H' h => ?_⟩
    · show V.kn x + inc a b c 1 0 x = _
      rw [e01, e01, if_neg k, if_pos z]
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr fun x hx => by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rw [mem]; simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false]; tauto
      · exact Or.inl (old _ h)
  · refine ⟨c, H, _, φ, _, F, Or.inl ⟨A.ic, rfl⟩, rfl, rfl, rfl, fun x => ?_, fun _ _ => rfl, nab, A.ac, A.bc, A.t2, A.t3, hH, aH, bH, fun _ => (mem c).mpr (by simp), fun H' h => ?_⟩
    · show V.kn x + inc a b c 1 1 x = _
      rw [e01, e01, if_pos z1, if_pos z2]
    · rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr fun x hx => by
          simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rw [mem]; simp only [List.mem_cons, List.mem_append]; tauto
      rcases List.mem_cons.mp h with rfl | h
      · exact Or.inr fun x hx => by
          simp only [List.mem_cons] at hx
          rw [mem]; simp only [List.mem_cons, List.mem_append]; tauto
      · exact Or.inl (old _ h)
  · have k1 : V.τ c b ≠ 0 := (opn (b, c) (by simp [ring, steps])).2
    have k2 : V.τ a c ≠ 0 := (opn (c, a) (by simp [ring, steps])).2
    have q : V.τ b a ≠ c := fun e => by
      have := W.rev b a h1
      rw [e] at this
      rcases this with h | h | h
      · exact h h0
      · exact h A.t3
      · exact h A.t2
    refine ⟨c, H, _, φ, _, unP (F q) cap, Or.inl ⟨A.ic, rfl⟩, rfl, rfl, rfl, fun x => ?_, fun _ _ => rfl, nab, A.ac, A.bc, A.t2, A.t3, hH, aH, bH, fun _ => (mem c).mpr (by simp), fun H' h => Or.inl (old _ h)⟩
    show V.kn x + inc a b c 0 0 x = _
    rw [e01, e01, if_neg k1, if_neg k2]
end Tammes.Lane
