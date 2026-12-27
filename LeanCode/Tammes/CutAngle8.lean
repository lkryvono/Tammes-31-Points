import Tammes.CutAngle

/-! # The step ANGLE of the search with one vertex of another degree (worker E)

The same as the second half of Tammes/CutAngle.lean, with one weaker hypothesis: only the vertices whose degree is NOT known must have degrees 4 to 7 (field `reg` of `Part`). So one known vertex
may have degree 8: the search from a vertex of degree 8. Written by work/e/a8/m1.py. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Cut.H8
open Hull27 Hull27.Atlas
open _root_.Tammes.Star (ds ds_add ds_sub)
open FaceK (nd)
open Grid (ndv4)
variable {N : ℕ} {T : Atlas N}

/-! ### Parts of the triangulation with labels -/
/-- **What the search knows**: `φ` numbers the known vertices `1 … n`; `F`: known faces, the least label first; `h i ≠ 0` is the degree of the vertex `i`, `h i = 0` if it is not known;
`q j`: the number of the vertices of degree `j` without the vertices with `h i ≠ 0`. -/
structure Part (T : Atlas N) (n : ℕ) (φ : ℕ → Fin N) (F : List (ℕ × ℕ × ℕ)) (h q : ℕ → ℕ) : Prop where
  inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → φ x = φ y → x = y
  nd : F.Nodup
  lt : ∀ f ∈ F, f.1 < f.2.1 ∧ f.1 < f.2.2
  lab : ∀ f ∈ F, 1 ≤ f.1 ∧ f.2.1 ≤ n ∧ f.2.2 ≤ n
  tri : ∀ f ∈ F, T.Tri (φ f.1) (φ f.2.1) (φ f.2.2)
  deg : ∀ i, 1 ≤ i → i ≤ n → h i ≠ 0 → (T.nbr (φ i)).card = h i
  reg : ∀ v, Free n φ h v → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7
  quo : ∀ j, 4 ≤ j → j ≤ 7 → q j = (univ.filter fun v => (T.nbr v).card = j ∧ Free n φ h v).card

namespace Part
variable {n : ℕ} {φ : ℕ → Fin N} {F : List (ℕ × ℕ × ℕ)} {h q : ℕ → ℕ}
def mp (φ : ℕ → Fin N) (f : ℕ × ℕ × ℕ) : Triple N := (φ f.1, φ f.2.1, φ f.2.2)

/-- the labels of a dart -/
theorem ids (P : Part T n φ F h q) {p : ℕ × ℕ} (hp : p ∈ F.flatMap dl) : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hp
  have a := P.lt f hf
  have b := P.lab f hf
  simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> dsimp only <;> omega

theorem dl_mp (φ : ℕ → Fin N) (F : List (ℕ × ℕ × ℕ)) : (F.map (mp φ)).flatMap dl = (F.flatMap dl).map (Prod.map φ φ) := by
  induction F with
  | nil => rfl
  | cons f L ih => simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]; rfl

theorem inj2 (P : Part T n φ F h q) {p p' : ℕ × ℕ} (hp : p ∈ F.flatMap dl) (hp' : p' ∈ F.flatMap dl) (e : Prod.map φ φ p = Prod.map φ φ p') : p = p' := by
  have a := P.ids hp
  have b := P.ids hp'
  have e := Prod.mk.inj e
  exact Prod.ext (P.inj _ _ a.1.1 a.1.2 b.1.1 b.1.2 e.1) (P.inj _ _ a.2.1 a.2.2 b.2.1 b.2.2 e.2)

theorem nodup1 (P : Part T n φ F h q) (r : T.Regular) : (F.flatMap dl).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun f hf => ?_, P.nd.imp_of_mem fun {f f'} hf hf' ne => ?_⟩
  · have a := P.lt f hf
    have b : f.2.1 ≠ f.2.2 := fun e => r.ne (P.tri f hf).uy (by rw [e])
    simp only [dl, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, not_and, List.nodup_nil, not_false_eq_true, and_true]
    omega
  · intro p hp hp'
    refine ne ?_
    have a := P.lt f hf; have a' := P.lt f' hf'
    have b := P.lab f hf; have b' := P.lab f' hf'
    have t := P.tri f hf; have t' := P.tri f' hf'
    have th : ∀ {x u y x' u' y' : ℕ}, T.Tri (φ x) (φ u) (φ y) → T.Tri (φ x') (φ u') (φ y') → x = x' → u = u' → 1 ≤ y → y ≤ n → 1 ≤ y' → y' ≤ n → y = y' := by
      rintro x u y _ _ y' t t' rfl rfl h1 h2 h3 h4
      exact P.inj _ _ h1 h2 h3 h4 (t.a.next.symm.trans t'.a.next)
    obtain ⟨x, y, z⟩ := f
    obtain ⟨x', y', z'⟩ := f'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at hp hp' a a' b b' t t' ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hp' with e | e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
    · have := th t t' e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
    · have := th t t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot t' e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
    · have := th t.rot t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t' e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]

theorem nodup (P : Part T n φ F h q) (r : T.Regular) : ((F.map (mp φ)).flatMap dl).Nodup := by
  rw [dl_mp]; exact (P.nodup1 r).map_on fun _ a _ b e => P.inj2 a b e

theorem mem_dl (P : Part T n φ F h q) {a b : ℕ} (a1 : 1 ≤ a) (an : a ≤ n) (b1 : 1 ≤ b) (bn : b ≤ n) :
    (φ a, φ b) ∈ (F.map (mp φ)).flatMap dl ↔ (a, b) ∈ F.flatMap dl := by
  rw [dl_mp, List.mem_map]
  constructor
  · rintro ⟨p, hp, e⟩
    have i := P.ids hp
    have e := Prod.mk.inj e
    have : p = (a, b) := Prod.ext (P.inj _ _ i.1.1 i.1.2 a1 an e.1) (P.inj _ _ i.2.1 i.2.2 b1 bn e.2)
    rwa [← this]
  · exact fun k => ⟨_, k, rfl⟩

theorem tri' (P : Part T n φ F h q) : ∀ f ∈ F.map (mp φ), T.Tri f.1 f.2.1 f.2.2 := by
  intro f hf
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  exact P.tri f' hf'

/-- a sum over the corners of the known faces -/
theorem sum_fc (P : Part T n φ F h q) (a : ℕ → ℝ) : (F.map fun f => a f.1 + a f.2.1 + a f.2.2).sum = ∑ i ∈ Icc 1 n, (fc F i : ℝ) * a i := by
  have e : (F.map fun f => a f.1 + a f.2.1 + a f.2.2).sum = ((F.flatMap ve).map a).sum := by
    clear P
    induction F with
    | nil => rfl
    | cons f L ih => simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, ih, ve, List.map_nil, List.sum_nil]; ring
  rw [e, sum_list_map_count]
  simp only [nsmul_eq_mul]
  refine sum_subset (fun i hi => ?_) fun i _ hi => ?_
  · obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hi)
    have a := P.lt f hf
    have b := P.lab f hf
    simp only [ve, List.mem_cons, List.not_mem_nil, or_false] at k
    rw [mem_Icc]; omega
  · rw [List.count_eq_zero.mpr fun k => hi (List.mem_toFinset.mpr k)]; simp

/-- a vertex with all its faces: every face at it is known -/
theorem full (P : Part T n φ F h q) (r : T.Regular) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) (h0 : h i ≠ 0) (e : fc F i = h i) {u : Fin N} (k : T.edge (φ i) u) :
    (φ i, u) ∈ (F.map (mp φ)).flatMap dl := by
  have a := sum_known P.tri' (P.nodup r) fun x _ => if x = φ i then (1 : ℝ) else 0
  rw [List.map_map] at a
  have b : (F.map ((fun f : Triple N => (if f.1 = φ i then (1 : ℝ) else 0) + (if f.2.1 = φ i then 1 else 0) + if f.2.2 = φ i then 1 else 0) ∘ mp φ)).sum
      = (F.map fun f => (if f.1 = i then (1 : ℝ) else 0) + (if f.2.1 = i then 1 else 0) + if f.2.2 = i then 1 else 0).sum := by
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have a := P.lt f hf
    have b := P.lab f hf
    have ph {x : ℕ} (h1 : 1 ≤ x) (h2 : x ≤ n) : φ x = φ i ↔ x = i := ⟨P.inj _ _ h1 h2 i1 i2, congrArg φ⟩
    simp only [Function.comp, mp, ph b.1 (by omega), ph (by omega : 1 ≤ f.2.1) b.2.1, ph (by omega : 1 ≤ f.2.2) b.2.2]
  rw [b, P.sum_fc fun x => if x = i then (1 : ℝ) else 0] at a
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_Icc, i1, i2, and_self, if_true] at a
  by_contra no
  have c : ds T (fun x u => if (x, u) ∈ (F.map (mp φ)).flatMap dl then (if x = φ i then (1 : ℝ) else 0) else 0) < (T.nbr (φ i)).card := by
    have e1 : ds T (fun x u => if (x, u) ∈ (F.map (mp φ)).flatMap dl then (if x = φ i then (1 : ℝ) else 0) else 0)
        = ds T fun x u => if x = φ i then (if (x, u) ∈ (F.map (mp φ)).flatMap dl then 1 else 0) else 0 := Star.ds_congr fun x u _ => by split_ifs <;> rfl
    rw [e1, Star.ds_at (p := fun x u => if (x, u) ∈ (F.map (mp φ)).flatMap dl then (1 : ℝ) else 0)]
    unfold Star.st
    calc _ < ∑ u ∈ T.nbr (φ i), (1 : ℝ) := sum_lt_sum (fun u _ => by dsimp only; split_ifs <;> norm_num) ⟨u, mem_nbr.mpr k, by dsimp only; rw [if_neg no]; norm_num⟩
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]
  rw [a, P.deg i i1 i2 h0, e] at c
  exact lt_irrefl _ c

/-- the number of the known vertices -/
theorem le (P : Part T n φ F h q) : n ≤ N := by
  have := card_le_card_of_injOn (s := Icc 1 n) (t := (univ : Finset (Fin N))) φ (fun _ _ => mem_univ _) fun x hx y hy e =>
    P.inj x y (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 e
  simpa using this

/-- the unseen vertices -/
def un (n : ℕ) (φ : ℕ → Fin N) : Finset (Fin N) := univ \ (Icc 1 n).image φ
theorem mem_un {v : Fin N} : v ∈ un n φ ↔ ∀ i, 1 ≤ i → i ≤ n → φ i ≠ v := by
  simp only [un, mem_sdiff, mem_univ, true_and, mem_image, mem_Icc, not_exists, not_and, and_imp]
/-- a sum over all vertices: the known and the unseen ones -/
theorem split (P : Part T n φ F h q) (a : Fin N → ℝ) : ∑ v, a v = ∑ i ∈ Icc 1 n, a (φ i) + ∑ v ∈ un n φ, a v := by
  rw [un, ← sum_image (f := a) (g := φ) (s := Icc 1 n) fun x hx y hy e => P.inj x y (mem_Icc.mp hx).1 (mem_Icc.mp hx).2 (mem_Icc.mp hy).1 (mem_Icc.mp hy).2 e, add_comm]
  exact (sum_sdiff (subset_univ _)).symm
theorem card_un (P : Part T n φ F h q) : ((un n φ).card : ℝ) = N - n := by
  have := P.split fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin, Nat.card_Icc, Nat.add_sub_cancel] at this
  linarith

/-- the quotas: a function of the degree, summed over the vertices without known degree -/
theorem quota (P : Part T n φ F h q) (a : ℕ → ℝ) :
    ∑ j ∈ Icc 4 7, (q j : ℝ) * a j = (∑ i ∈ Icc 1 n, if h i = 0 then a (T.nbr (φ i)).card else 0) + ∑ v ∈ un n φ, a (T.nbr v).card := by
  have b := P.split fun v => if Free n φ h v then a (T.nbr v).card else 0
  have c1 : ∀ i ∈ Icc 1 n, (if Free n φ h (φ i) then a (T.nbr (φ i)).card else 0) = if h i = 0 then a (T.nbr (φ i)).card else 0 := by
    intro i hi
    have hi := mem_Icc.mp hi
    refine if_congr ⟨fun k => ?_, fun k i' h1 h2 h3 e => h3 (P.inj _ _ h1 h2 hi.1 hi.2 e ▸ k)⟩ rfl rfl
    by_contra h0; exact k i hi.1 hi.2 h0 rfl
  have c2 : ∀ v ∈ un n φ, (if Free n φ h v then a (T.nbr v).card else 0) = a (T.nbr v).card := fun v hv =>
    if_pos fun i h1 h2 _ => mem_un.mp hv i h1 h2
  rw [sum_congr rfl c1, sum_congr rfl c2] at b
  rw [← b, ← sum_filter (p := Free n φ h), ← sum_fiberwise_of_maps_to (t := Icc 4 7) (g := fun v => (T.nbr v).card) fun v hv => mem_Icc.mpr (P.reg v (mem_filter.mp hv).2)]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_Icc.mp hj
  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, nsmul_eq_mul, P.quo j hj.1 hj.2, filter_filter]
  simp only [and_comm]
theorem quota_pos (P : Part T n φ F h q) {v : Fin N} (k : Free n φ h v) : q (T.nbr v).card ≠ 0 := by
  rw [P.quo _ (P.reg v k).1 (P.reg v k).2]
  exact (card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, rfl, k⟩⟩).ne'

/-- the label of a vertex, 0 for the unseen ones -/
def lb (n : ℕ) (φ : ℕ → Fin N) (v : Fin N) : ℕ := if k : ∃ i, 1 ≤ i ∧ i ≤ n ∧ φ i = v then k.choose else 0
theorem lb_eq (P : Part T n φ F h q) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) : lb n φ (φ i) = i := by
  have k : ∃ j, 1 ≤ j ∧ j ≤ n ∧ φ j = φ i := ⟨i, i1, i2, rfl⟩
  unfold lb; rw [dif_pos k]
  exact P.inj _ _ k.choose_spec.1 k.choose_spec.2.1 i1 i2 k.choose_spec.2.2
theorem lb_ph {v : Fin N} (k : 1 ≤ lb n φ v) : φ (lb n φ v) = v ∧ lb n φ v ≤ n := by
  unfold lb at k ⊢
  split_ifs at k ⊢ with e
  · exact ⟨e.choose_spec.2.2, e.choose_spec.2.1⟩
  · omega
/-- a vertex is known or unseen -/
theorem cases (v : Fin N) : (∃ i, 1 ≤ i ∧ i ≤ n ∧ φ i = v) ∨ v ∈ un n φ := by
  by_cases k : ∃ i, 1 ≤ i ∧ i ≤ n ∧ φ i = v
  · exact .inl k
  · exact .inr (mem_un.mpr fun i a b c => k ⟨i, a, b, c⟩)
theorem not_un {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) : φ i ∉ un n φ := fun k => mem_un.mp k i i1 i2 rfl
end Part

section final
variable {n : ℕ} {φ : ℕ → Fin N} {F : List (ℕ × ℕ × ℕ)} {h q lo : ℕ → ℕ} {c0 : ℝ} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ} {m : ℕ} {l : List ℕ}
  {w lam : ℕ → ℤ} {wu lu eta pu : ℕ → ℤ} {C : ℤ × ℤ × ℤ} {e : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ} {mx : ℕ × ℕ × ℕ → ℤ} {co : ℕ → ℕ → ℕ → ℤ} {H : ℤ} {b : ℕ → ℤ} {U pn : ℤ}

/-- **The step ANGLE.** No triangulation with the known part `Part T n φ F h q` belongs to a configuration.
`w lam`: weight and price of the known vertices, `wu lu`: of the unseen vertices, by the degree; `eta`: prices of the quotas; `e`: multiplier and transfer of an edge between two known
faces, `C` on all other edges; `mx`: bounds of the known faces; `co`: bound of a corner, `H`: bound of an unknown face; `b`, `U`: bounds of the terms of a known and of an unseen vertex;
`pu`, `pn`: lower bounds of `2 π` times the weights. -/
theorem angle (P : Part T n φ F h q) (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) (cov : Grid.Cov c0 m l) (m0 : 0 < m)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * N) (low : ∀ i, 1 ≤ i → i ≤ n → h i = 0 → lo i ≤ (T.nbr (φ i)).card)
    (cn : NN (com C)) (en : ∀ x y, (x, y) ∈ F.flatMap dl → (y, x) ∈ F.flatMap dl → NN (e x y) ∧ e y x = op (e x y))
    (eb : ∀ x y, (x, y) ∈ F.flatMap dl → (y, x) ∉ F.flatMap dl → e x y = com C)
    (known : ∀ f ∈ F, ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD k 0) i0 (sd w e f.1 f.2.1) + ndv4 (l.getD k 0) i1 (sd w e f.2.1 f.2.2) + ndv4 (l.getD k 0) i2 (sd w e f.2.2 f.1) ≤ mx f)
    (slot : ∀ i, 1 ≤ i → i ≤ n → ¬ (h i ≠ 0 ∧ fc F i = h i) → Slot l m co (w i) (lam i))
    (slotu : n < N → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → Slot l m co (wu j) (lu j))
    (out : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD k 0) i0 (com C) + ndv4 (l.getD k 0) i1 (com C) + ndv4 (l.getD k 0) i2 (com C) + co k i2 i0 + co k i0 i1 + co k i1 i2 ≤ H)
    (b1 : ∀ i, 1 ≤ i → i ≤ n → h i ≠ 0 → ((h i : ℤ) - fc F i) * lam i ≤ b i)
    (b2 : ∀ i, 1 ≤ i → i ≤ n → h i = 0 → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → lo i ≤ j → ((j : ℤ) - fc F i) * lam i - eta j ≤ b i)
    (b3 : n < N → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → (pu j : ℝ) ≤ 2 * Real.pi * 65536 * wu j ∧ j * lu j - eta j - pu j ≤ U)
    (pn1 : (pn : ℝ) ≤ 2 * Real.pi * 65536 * ∑ i ∈ Icc 1 n, (w i : ℝ))
    (fin : (F.map mx).sum + H * (2 * N - 4 - F.length) + ∑ j ∈ Icc 4 7, (q j : ℤ) * eta j + ∑ i ∈ Icc 1 n, b i + (N - n) * U < pn) : False := by
  set D := F.flatMap dl with hD
  let L := Part.lb n φ
  let wv : Fin N → ℤ := fun v => if v ∈ Part.un n φ then wu (T.nbr v).card else w (L v)
  let lv : Fin N → ℤ := fun v => if v ∈ Part.un n φ then lu (T.nbr v).card else lam (L v)
  let ev : Fin N → Fin N → ℤ × ℤ × ℤ × ℤ := fun x u => if (L x, L u) ∈ D ∧ (L u, L x) ∈ D then e (L x) (L u) else com C
  have wk : ∀ i, 1 ≤ i → i ≤ n → wv (φ i) = w i := fun i i1 i2 => by simp only [wv, if_neg (Part.not_un i1 i2), L, P.lb_eq i1 i2]
  have lk : ∀ i, 1 ≤ i → i ≤ n → lv (φ i) = lam i := fun i i1 i2 => by simp only [lv, if_neg (Part.not_un i1 i2), L, P.lb_eq i1 i2]
  have wn : ∀ v ∈ Part.un n φ, wv v = wu (T.nbr v).card := fun v hv => if_pos hv
  have ln : ∀ v ∈ Part.un n φ, lv v = lu (T.nbr v).card := fun v hv => if_pos hv
  have fr : ∀ v ∈ Part.un n φ, Free n φ h v := fun v hv i i1 i2 _ => Part.mem_un.mp hv i i1 i2
  have unN : ∀ v ∈ Part.un n φ, n < N ∧ q (T.nbr v).card ≠ 0 := fun v hv => by
    refine ⟨?_, P.quota_pos fun i i1 i2 _ => Part.mem_un.mp hv i i1 i2⟩
    have c := P.card_un
    have : (0 : ℝ) < ((Part.un n φ).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨v, hv⟩
    rw [c] at this
    exact_mod_cast sub_pos.mp this
  -- the edges
  have opop : ∀ a, op (op a) = a := fun a => by simp [op]
  have opc : op (com C) = com C := by simp [op, com]
  have back : ∀ x u, (L x, L u) ∈ D → (x, u) ∈ (F.map (Part.mp φ)).flatMap dl := fun x u k => by
    have i := P.ids k
    have a := Part.lb_ph i.1.1
    have a' := Part.lb_ph i.2.1
    have := (P.mem_dl i.1.1 i.1.2 i.2.1 i.2.2).mpr k
    simp only [L] at this
    rwa [a.1, a'.1] at this
  have ek : ∀ x y, (x, y) ∈ D → ev (φ x) (φ y) = e x y := fun x y k => by
    have i := P.ids k
    simp only [ev, L, P.lb_eq i.1.1 i.1.2, P.lb_eq i.2.1 i.2.2]
    split_ifs with c
    · rfl
    · exact (eb x y k fun k' => c ⟨k, k'⟩).symm
  have sdk : ∀ x y, (x, y) ∈ D → sd wv ev (φ x) (φ y) = sd w e x y := fun x y k => by
    have i := P.ids k
    simp only [sd, wk _ i.1.1 i.1.2, wk _ i.2.1 i.2.2, ek x y k]
  have a := part r M s h0 h1 P.tri' (P.nodup r) wv lv ev
    (fun x u _ => by
      simp only [ev]
      split_ifs with c d d
      · exact (en _ _ d.1 d.2).2
      · exact absurd ⟨c.2, c.1⟩ d
      · exact absurd ⟨d.2, d.1⟩ c
      · exact opc.symm)
    (fun x u _ => by simp only [ev]; split_ifs with c; exacts [(en _ _ c.1 c.2).1, cn])
    (m := fun t => mx (L t.1, L t.2.1, L t.2.2)) (H := H)
    (fun f' hf' => by
      obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
      have d {p : ℕ × ℕ} (hp : p ∈ dl f) : p ∈ D := List.mem_flatMap.mpr ⟨f, hf, hp⟩
      have d1 : (f.1, f.2.1) ∈ D := d (by simp [dl])
      have d2 : (f.2.1, f.2.2) ∈ D := d (by simp [dl])
      have d3 : (f.2.2, f.1) ∈ D := d (by simp [dl])
      simp only [Part.mp, sdk _ _ d1, sdk _ _ d2, sdk _ _ d3, L, P.lb_eq (P.ids d1).1.1 (P.ids d1).1.2, P.lb_eq (P.ids d2).1.1 (P.ids d2).1.2, P.lb_eq (P.ids d3).1.1 (P.ids d3).1.2]
      exact bound4 cov m0 (known f hf))
    (fun x u y t no => by
      have n1 : (u, y) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => no (known_rot P.tri' t.rot.rot (known_rot P.tri' t.rot h))
      have n2 : (y, x) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => no (known_rot P.tri' t.rot.rot h)
      have ec : ∀ x u, (x, u) ∉ (F.map (Part.mp φ)).flatMap dl → ev x u = com C := fun x u no => if_neg fun k => no (back x u k.1)
      have sl : ∀ x u, T.edge x u → (x, u) ∉ (F.map (Part.mp φ)).flatMap dl → Slot l m co (wv x) (lv x) := fun x u k no => by
        rcases Part.cases (n := n) (φ := φ) x with ⟨i, i1, i2, rfl⟩ | hx
        · rw [wk i i1 i2, lk i i1 i2]
          exact slot i i1 i2 fun c => no (P.full r i1 i2 c.1 c.2 k)
        · rw [wn x hx, ln x hx]
          exact slotu (unN x hx).1 _ (P.reg x (fr x hx)).1 (P.reg x (fr x hx)).2 (unN x hx).2
      have := bound_out cov m0 (f := com C) (H := H) out (sl _ _ t.xu no) (sl _ _ t.uy n1) (sl _ _ t.yx n2)
      simpa only [sd, ec _ _ no, ec _ _ n1, ec _ _ n2] using this)
  -- the sums
  have dg : (∑ v, ((T.nbr v).card : ℝ)) = 6 * N - 12 := by
    have : ((∑ v, (T.nbr v).card : ℕ) : ℝ) + 12 = 6 * N := by exact_mod_cast deg
    push_cast at this; linarith
  have s1 : ((F.map (Part.mp φ)).map fun f : Triple N => ((mx (L f.1, L f.2.1, L f.2.2) : ℤ) : ℝ)).sum = (((F.map mx).sum : ℤ) : ℝ) := by
    rw [List.map_map, Int.cast_list_sum, List.map_map]
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have x := P.lt f hf
    have y := P.lab f hf
    simp only [Function.comp, Part.mp, L, P.lb_eq y.1 (by omega : f.1 ≤ n), P.lb_eq (by omega : 1 ≤ f.2.1) y.2.1, P.lb_eq (by omega : 1 ≤ f.2.2) y.2.2]
  have s2 : ((F.map (Part.mp φ)).map fun f : Triple N => (lv f.1 + lv f.2.1 + lv f.2.2 : ℝ)).sum = ∑ i ∈ Icc 1 n, (fc F i : ℝ) * lam i := by
    rw [← P.sum_fc fun i => (lam i : ℝ), List.map_map]
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have x := P.lt f hf
    have y := P.lab f hf
    simp only [Function.comp, Part.mp, lk _ y.1 (by omega : f.1 ≤ n), lk _ (by omega : 1 ≤ f.2.1) y.2.1, lk _ (by omega : 1 ≤ f.2.2) y.2.2]
  rw [s1, s2, dg, List.length_map, P.split, P.split] at a
  have t1 : ∑ i ∈ Icc 1 n, ((wv (φ i) : ℤ) : ℝ) = ∑ i ∈ Icc 1 n, (w i : ℝ) := sum_congr rfl fun i hi => by rw [wk i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have t2 : ∑ v ∈ Part.un n φ, ((wv v : ℤ) : ℝ) = ∑ v ∈ Part.un n φ, (wu (T.nbr v).card : ℝ) := sum_congr rfl fun v hv => by rw [wn v hv]
  have t3 : ∑ i ∈ Icc 1 n, ((T.nbr (φ i)).card : ℝ) * lv (φ i) = ∑ i ∈ Icc 1 n, ((T.nbr (φ i)).card : ℝ) * lam i := sum_congr rfl fun i hi => by rw [lk i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have t4 : ∑ v ∈ Part.un n φ, ((T.nbr v).card : ℝ) * lv v = ∑ v ∈ Part.un n φ, ((T.nbr v).card : ℝ) * lu (T.nbr v).card := sum_congr rfl fun v hv => by rw [ln v hv]
  rw [t1, t2, t3, t4] at a
  have qu := P.quota fun j => (eta j : ℝ)
  -- the known vertices
  have k1 : ∑ i ∈ Icc 1 n, (((T.nbr (φ i)).card : ℝ) * lam i - fc F i * lam i) ≤ ∑ i ∈ Icc 1 n, ((b i : ℝ) + if h i = 0 then (eta (T.nbr (φ i)).card : ℝ) else 0) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨i1, i2⟩ := mem_Icc.mp hi
    split_ifs with z
    · have fi : Free n φ h (φ i) := fun j j1 j2 nz e => nz (P.inj _ _ j1 j2 i1 i2 e ▸ z)
      have := b2 i i1 i2 z _ (P.reg _ fi).1 (P.reg _ fi).2 (P.quota_pos fi) (low i i1 i2 z)
      have : (((T.nbr (φ i)).card : ℝ) - fc F i) * lam i - eta (T.nbr (φ i)).card ≤ b i := by exact_mod_cast this
      linarith
    · have := b1 i i1 i2 z
      have : ((h i : ℝ) - fc F i) * lam i ≤ b i := by exact_mod_cast this
      rw [P.deg i i1 i2 z]; linarith
  -- the unseen vertices
  have k2 : ∑ v ∈ Part.un n φ, (((T.nbr v).card : ℝ) * lu (T.nbr v).card - 2 * Real.pi * 65536 * wu (T.nbr v).card) ≤ ∑ v ∈ Part.un n φ, ((U : ℝ) + eta (T.nbr v).card) := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨nN, qv⟩ := unN v hv
    obtain ⟨x, y⟩ := b3 nN _ (P.reg v (fr v hv)).1 (P.reg v (fr v hv)).2 qv
    have y : ((T.nbr v).card : ℝ) * lu (T.nbr v).card - eta (T.nbr v).card - pu (T.nbr v).card ≤ U := by exact_mod_cast y
    linarith
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, P.card_un, ← mul_sum] at k1 k2
  have fin : (((F.map mx).sum : ℤ) : ℝ) + H * (2 * N - 4 - F.length) + ∑ j ∈ Icc 4 7, (q j : ℝ) * eta j + ∑ i ∈ Icc 1 n, (b i : ℝ) + (N - n) * U < pn := by exact_mod_cast fin
  nlinarith

end final

end Tammes.Cut.H8
