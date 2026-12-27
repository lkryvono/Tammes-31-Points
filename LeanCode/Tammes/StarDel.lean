import Tammes.GenDel
import Tammes.StarOut

/-! # The sum over the tiles with a vertex of degree 3 (worker D)

`Z` has degree 3, `T' = del T Z` is the triangulation without `Z`: its three tiles are replaced by one tile `a b c`. Weights, edges and corner prices are given on `T'`; `Z` gets a weight `z` and three
edges `F`, its three tiles have the bounds `Ma`, `Mb`, `Mc`. `sum_corners_del`: the inequality of `sum_corners` with the prices of the tile `a b c` replaced by `Ma + Mb + Mc`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas Hull27.Del
variable {n : ℕ} {T : Atlas (n + 1)} {Z : Fin (n + 1)} {a b c : Fin n} {R g : Fin (n + 1) → Fin (n + 1) → ℝ} {Y : Fin (n + 1) → V} {c0 : ℝ}

/-- weights with `Z` -/
def wZ (Z : Fin (n + 1)) (d : Fin n) (w : Fin n → ℤ) (z : ℤ) (x : Fin (n + 1)) : ℤ := if x = Z then z else w (back Z d x)
/-- edges with `Z` -/
def eZ (Z : Fin (n + 1)) (d : Fin n) (E : Fin n → Fin n → Ed) (F : Fin n → Ed) (x y : Fin (n + 1)) : Ed :=
  if x = Z then (if y = Z then (0, 0, 0) else F (back Z d y)) else if y = Z then Ed.rev (F (back Z d x)) else E (back Z d x) (back Z d y)
/-- prices with `Z` -/
def pZ (Z : Fin (n + 1)) (d : Fin n) (p : Fin n → Fin n → ℤ) (G : Fin n → ℤ) (x y : Fin (n + 1)) : ℤ :=
  if x = Z then (if y = Z then 0 else G (back Z d y)) else if y = Z then 0 else p (back Z d x) (back Z d y)

section
variable {d : Fin n} {w : Fin n → ℤ} {z : ℤ} {E : Fin n → Fin n → Ed} {F : Fin n → Ed} {p : Fin n → Fin n → ℤ} {G : Fin n → ℤ} {i j : Fin n}
theorem wZ_Z : wZ Z d w z Z = z := if_pos rfl
theorem wZ_e : wZ Z d w z (Z.succAbove i) = w i := by rw [wZ, if_neg (Z.succAbove_ne i), back_e]
theorem eZ_Z : eZ Z d E F Z (Z.succAbove i) = F i := by rw [eZ, if_pos rfl, if_neg (Z.succAbove_ne i), back_e]
theorem eZ_r : eZ Z d E F (Z.succAbove i) Z = Ed.rev (F i) := by rw [eZ, if_neg (Z.succAbove_ne i), if_pos rfl, back_e]
theorem eZ_e : eZ Z d E F (Z.succAbove i) (Z.succAbove j) = E i j := by rw [eZ, if_neg (Z.succAbove_ne i), if_neg (Z.succAbove_ne j), back_e, back_e]
theorem pZ_Z : pZ Z d p G Z (Z.succAbove i) = G i := by rw [pZ, if_pos rfl, if_neg (Z.succAbove_ne i), back_e]
theorem pZ_r : pZ Z d p G (Z.succAbove i) Z = 0 := by rw [pZ, if_neg (Z.succAbove_ne i), if_pos rfl]
theorem pZ_e : pZ Z d p G (Z.succAbove i) (Z.succAbove j) = p i j := by rw [pZ, if_neg (Z.succAbove_ne i), if_neg (Z.succAbove_ne j), back_e, back_e]
end

/-- **The sum over all tiles of `T`, with data on `del T Z`** -/
theorem sum_corners_del (D : Del.Hyp T Z) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) (Rm : Rim T Z (Z.succAbove a) (Z.succAbove b) (Z.succAbove c))
    (w : Fin n → ℤ) (E : Fin n → Fin n → Ed) (p : Fin n → Fin n → ℤ) (e0 : ∀ x y, 0 ≤ (E x y).1 ∧ 0 ≤ (E x y).2.1) (er : ∀ x y, (del T Z).edge x y → E y x = Ed.rev (E x y))
    (t : ∀ x u y, T.Tri (Z.succAbove x) (Z.succAbove u) (Z.succAbove y) → TileBound c0 (w x + w u, E x u) (w u + w y, E u y) (w y + w x, E y x) (p x u + p u y + p y x))
    (z : ℤ) (F : Fin n → Ed) (f0 : ∀ x, 0 ≤ (F x).1 ∧ 0 ≤ (F x).2.1) (Ma Mb Mc : ℤ)
    (ta : TileBound c0 (w a + w b, E a b) (w b + z, Ed.rev (F b)) (z + w a, F a) Ma) (tb : TileBound c0 (w b + w c, E b c) (w c + z, Ed.rev (F c)) (z + w b, F b) Mb)
    (tc : TileBound c0 (w c + w a, E c a) (w a + z, Ed.rev (F a)) (z + w c, F c) Mc) :
    2 * Real.pi * 2 ^ 16 * ((∑ v, w v + z : ℤ) : ℝ) ≤ ((∑ x, ∑ u ∈ (del T Z).nbr x, p x u - (p a b + p b c + p c a) + (Ma + Mb + Mc) : ℤ) : ℝ) := by
  have r := D.r
  obtain ⟨ab, bc, ca⟩ := D.ne_rim Rm
  let G : Fin n → ℤ := fun i => if i = a then Ma - p a b else if i = b then Mb - p b c else Mc - p c a
  have Ga : G a = Ma - p a b := if_pos rfl
  have Gb : G b = Mb - p b c := (if_neg ab.symm).trans (if_pos rfl)
  have Gc : G c = Mc - p c a := (if_neg ca).trans (if_neg bc.symm)
  let W := wZ Z a w z
  let K := eZ Z a E F
  let P := pZ Z a p G
  have ex (v : Fin (n + 1)) : v = Z ∨ ∃ i, Z.succAbove i = v := by
    by_cases q : v = Z
    · exact Or.inl q
    · exact Or.inr (Fin.exists_succAbove_eq q)
  have rr (E : Ed) : E.rev.rev = E := by unfold Ed.rev; simp
  have rv (x y : Fin (n + 1)) (e : T.edge x y) : K y x = Ed.rev (K x y) := by
    rcases ex x with rfl | ⟨i, rfl⟩ <;> rcases ex y with rfl | ⟨j, rfl⟩
    · exact absurd rfl (r.ne e)
    · show eZ x a E F _ _ = Ed.rev (eZ x a E F _ _); rw [eZ_r, eZ_Z]
    · show eZ y a E F _ _ = Ed.rev (eZ y a E F _ _); rw [eZ_r, eZ_Z, rr]
    · show eZ Z a E F _ _ = Ed.rev (eZ Z a E F _ _); rw [eZ_e, eZ_e]; exact er i j e
  have k0 (x y) : 0 ≤ (K x y).1 ∧ 0 ≤ (K x y).2.1 := by
    show 0 ≤ (eZ Z a E F x y).1 ∧ 0 ≤ (eZ Z a E F x y).2.1
    unfold eZ; split_ifs
    · exact ⟨le_rfl, le_rfl⟩
    · exact f0 _
    · exact f0 _
    · exact e0 _ _
  -- a tile at `Z`
  have atZ (x u : Fin (n + 1)) (t : T.Tri x u Z) : TileBound c0 (W x + W u, K x u) (W u + W Z, K u Z) (W Z + W x, K Z x) (P x u + P u Z + P Z x) := by
    have S := D.ring t
    have one {i j k : Fin n} {N : ℤ} (h : TileBound c0 (w i + w j, E i j) (w j + z, Ed.rev (F j)) (z + w i, F i) N) (hG : G i = N - p i j) :
        TileBound c0 (W (Z.succAbove i) + W (Z.succAbove j), K (Z.succAbove i) (Z.succAbove j)) (W (Z.succAbove j) + W Z, K (Z.succAbove j) Z) (W Z + W (Z.succAbove i), K Z (Z.succAbove i))
          (P (Z.succAbove i) (Z.succAbove j) + P (Z.succAbove j) Z + P Z (Z.succAbove i)) := by
      show TileBound c0 (wZ Z a w z _ + wZ Z a w z _, eZ Z a E F _ _) (wZ Z a w z _ + wZ Z a w z _, eZ Z a E F _ _) (wZ Z a w z _ + wZ Z a w z _, eZ Z a E F _ _)
        (pZ Z a p G _ _ + pZ Z a p G _ _ + pZ Z a p G _ _)
      rw [wZ_e, wZ_e, wZ_Z, eZ_e, eZ_r, eZ_Z, pZ_e, pZ_r, pZ_Z, hG, show p i j + 0 + (N - p i j) = N by ring]
      exact h
    rcases D.same Rm S with ⟨rfl, rfl, -⟩ | ⟨rfl, -, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact one (k := a) ta Ga
    · exact one (k := a) tc Gc
    · exact one (k := a) tb Gb
  have key := sum_corners r M s h1 W (fun x y => (K x y).1) (fun x y => (K x y).2.1) (fun x y => (K x y).2.2) P (fun _ _ => 0)
    (fun x y => (k0 x y).1) (fun x y => (k0 x y).2) (fun x y q => by rw [rv x y q]; rfl) (fun x y q => by rw [rv x y q]; rfl) (fun x y q => by rw [rv x y q]; rfl) (fun _ _ _ => by simp)
    (fun x v y q => by
      rw [show P x v + P v y + P y x - (0 + 0 + 0) = P x v + P v y + P y x by ring]
      rcases ex y with rfl | ⟨k, rfl⟩
      · exact atZ x v q
      rcases ex v with rfl | ⟨j, rfl⟩
      · have := TileBound.rot' (atZ _ _ q.rot.rot)
        rwa [show P x v + P v (v.succAbove k) + P (v.succAbove k) x = P (v.succAbove k) x + P x v + P v (v.succAbove k) by ring]
      rcases ex x with rfl | ⟨i, rfl⟩
      · have := TileBound.rot' (TileBound.rot' (atZ _ _ q.rot))
        rwa [show P x (x.succAbove j) + P (x.succAbove j) (x.succAbove k) + P (x.succAbove k) x = P (x.succAbove j) (x.succAbove k) + P (x.succAbove k) x + P x (x.succAbove j) by ring]
      have := t i j k q
      show TileBound c0 (wZ Z a w z _ + wZ Z a w z _, eZ Z a E F _ _) (wZ Z a w z _ + wZ Z a w z _, eZ Z a E F _ _) (wZ Z a w z _ + wZ Z a w z _, eZ Z a E F _ _)
        (pZ Z a p G _ _ + pZ Z a p G _ _ + pZ Z a p G _ _)
      rw [wZ_e, wZ_e, wZ_e, eZ_e, eZ_e, eZ_e, pZ_e, pZ_e, pZ_e]
      exact this)
  have s1 : ∑ v, W v = ∑ v, w v + z := by
    rw [Fin.sum_univ_succAbove _ Z, add_comm]
    exact congrArg₂ _ (sum_congr rfl fun i _ => wZ_e) wZ_Z
  have s2 : ∑ x, ∑ u ∈ T.nbr x, P x u = ∑ x, ∑ u ∈ (del T Z).nbr x, p x u - (p a b + p b c + p c a) + (Ma + Mb + Mc) := by
    rw [Fin.sum_univ_succAbove _ Z]
    have o (i : Fin n) : ∑ u ∈ T.nbr (Z.succAbove i), P (Z.succAbove i) u = ∑ u ∈ (del T Z).nbr i, p i u := by
      have m : ((del T Z).nbr i).map Z.succAboveEmb = (T.nbr (Z.succAbove i)).erase Z := by
        ext v
        simp only [mem_map, mem_nbr, mem_erase, Fin.coe_succAboveEmb]
        constructor
        · rintro ⟨j, e, rfl⟩; exact ⟨Z.succAbove_ne j, e⟩
        · rintro ⟨ne, e⟩
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ne
          exact ⟨j, e, rfl⟩
      have q : ∑ u ∈ (T.nbr (Z.succAbove i)).erase Z, P (Z.succAbove i) u = ∑ u ∈ T.nbr (Z.succAbove i), P (Z.succAbove i) u := sum_erase _ pZ_r
      rw [← q, ← m, sum_map]
      exact sum_congr rfl fun j _ => pZ_e
    have nZ : T.nbr Z = {Z.succAbove a, Z.succAbove b, Z.succAbove c} := by
      ext v
      simp only [mem_nbr, mem_insert, mem_singleton]
      refine ⟨fun e => D.nbrs Rm e, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact Rm.a.c.edge
      · exact Rm.b.c.edge
      · exact Rm.c.c.edge
    have inj := Fin.succAbove_right_injective (p := Z)
    rw [sum_congr rfl fun i _ => o i, nZ, sum_insert (by simp [inj.eq_iff, ab, ca.symm]), sum_insert (by simp [inj.eq_iff, bc]), sum_singleton]
    have pa : P Z (Z.succAbove a) = Ma - p a b := pZ_Z.trans Ga
    have pb : P Z (Z.succAbove b) = Mb - p b c := pZ_Z.trans Gb
    have pc : P Z (Z.succAbove c) = Mc - p c a := pZ_Z.trans Gc
    rw [pa, pb, pc]; ring
  rw [s1, s2] at key
  exact key
end Tammes.Star
#print axioms Tammes.Star.sum_corners_del
