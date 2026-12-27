import Tammes.StarPatch
import Tammes.CertBox

/-! # Lower bounds for stars with intervals for the sides (worker B)

The theorems `Hyp.face_ge`, `Hyp.D_ge`, `Hyp.R_ge` of worker E (`Tammes/StarCost.lean`, `Tammes/StarPatch.lean`) with one hypothesis `LF` for every concrete triangle instead of a bound for
all tiles. So the bound of a face is needed only for the lengths that the sides of this triangle have: `Hyp.face_box`. The file is written by work/face/box/mkpatch.py from the two files. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Star
open Hull27 Hull27.Atlas
open CertK (InF)
variable {nv : ℕ} {T : Atlas nv}

/-- the bound `FB` of a face for sides whose coordinates lie in the intervals `I0`, `I1`, `I2` -/
def FBx (c0 : ℝ) (e an : ℤ) (f0 f1 f2 : ℤ × ℤ × ℤ × ℤ) (m0 m1 m2 : Bool) (I0 I1 I2 : ℕ) (M : ℤ) : Prop := ∀ R g0 g1 g2 : ℝ, Tile c0 c0 R g0 g1 g2 →
  InF I0 (xs c0 R g0) → InF I1 (xs c0 R g1) → InF I2 (xs c0 R g2) →
  2 ^ 16 * (side c0 f0.1 f0.2.1 f0.2.2.1 f0.2.2.2 R g0 + side c0 f1.1 f1.2.1 f1.2.2.1 f1.2.2.2 R g1 + side c0 f2.1 f2.2.1 f2.2.2.1 f2.2.2.2 R g2)
    + e * ((if m0 then max 0 (2 ^ 16 * (om R g2 + om R g0) - an) else 0) + (if m1 then max 0 (2 ^ 16 * (om R g0 + om R g1) - an) else 0)
      + if m2 then max 0 (2 ^ 16 * (om R g1 + om R g2) - an) else 0) ≤ M
/-- the lower bound of the cost of the triangle `x u y` in terms of the ends of its sides -/
def LF (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (S q b e an : ℤ) (lo : Fin nv → ℝ) (x u y : Fin nv) (w0 w1 w2 : ℤ) (E0 E1 E2 : Ed) (m0 m1 m2 : Bool) (M : ℤ) : Prop :=
  rho c0 R g q w0 E0 x u + rho c0 R g q w1 E1 u y + rho c0 R g q w2 E2 y x - b - M - e * (if m0 then 0 else kap T R g an lo x u) - e * (if m1 then 0 else kap T R g an lo u y)
    - e * (if m2 then 0 else kap T R g an lo y x) ≤ cost T c0 R g S q b e an lo x u

variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {S q b e an : ℤ} {lo : Fin nv → ℝ} {Y : Fin nv → V} (H : Hyp T c0 Y R g q e lo)

local notation "P" => cost T c0 R g S q b e an lo
local notation "ρ" => rho c0 R g q
local notation "Ω" x:max u:max => oo R g x u + oo R g u x
local notation "κ" => kap T R g an lo
local notation "tau" => 2 * (2 ^ 16 * Real.pi)

include H

/-- **One face.** `w0, w1, w2` the weights of the sides; the corners without mark remain. -/
theorem Hyp.face_box {x u y : Fin nv} (t : T.Tri x u y) {w0 w1 w2 : ℤ} {E0 E1 E2 : Ed} {m0 m1 m2 : Bool} {M : ℤ}
    {I0 I1 I2 : ℕ} (h : FBx c0 e an (sd (w0 - 2 * S) E0) (sd (w1 - 2 * S) E1) (sd (w2 - 2 * S) E2) m0 m1 m2 I0 I1 I2 M)
    (i0 : InF I0 (xx c0 R g x u)) (i1 : InF I1 (xx c0 R g u y)) (i2 : InF I2 (xx c0 R g y x)) :
    LF T c0 R g S q b e an lo x u y w0 w1 w2 E0 E1 E2 m0 m1 m2 M := by
  have R1 : R u y = R x u := H.M.R_tri t
  have R2 : R y x = R x u := (H.M.R_tri t.rot).trans R1
  have h := h _ _ _ _ (H.M.tile H.r H.s t) i0 (by unfold xx at i1; rwa [R1] at i1) (by unfold xx at i2; rwa [R2] at i2)
  unfold LF
  have k0 := H.kap_le (an := an) t
  have k1 := H.kap_le (an := an) t.rot
  have k2 := H.kap_le (an := an) t.rot.rot
  rw [R1] at k1; rw [R2] at k2
  have a0 : e * kap T R g an lo x u ≤ e * (if m0 then max 0 (2 ^ 16 * (om (R x u) (g y x) + om (R x u) (g x u)) - an) else 0) + e * (if m0 then 0 else kap T R g an lo x u) := by
    cases m0 <;> simp; exact k0
  have a1 : e * kap T R g an lo u y ≤ e * (if m1 then max 0 (2 ^ 16 * (om (R x u) (g x u) + om (R x u) (g u y)) - an) else 0) + e * (if m1 then 0 else kap T R g an lo u y) := by
    cases m1 <;> simp; exact k1
  have a2 : e * kap T R g an lo y x ≤ e * (if m2 then max 0 (2 ^ 16 * (om (R x u) (g u y) + om (R x u) (g y x)) - an) else 0) + e * (if m2 then 0 else kap T R g an lo y x) := by
    cases m2 <;> simp; exact k2
  generalize (if m0 then max 0 (2 ^ 16 * (om (R x u) (g y x) + om (R x u) (g x u)) - an) else (0 : ℝ)) = A0 at h a0
  generalize (if m1 then max 0 (2 ^ 16 * (om (R x u) (g x u) + om (R x u) (g u y)) - an) else (0 : ℝ)) = A1 at h a1
  generalize (if m2 then max 0 (2 ^ 16 * (om (R x u) (g u y) + om (R x u) (g y x)) - an) else (0 : ℝ)) = A2 at h a2
  have ex : xx c0 R g x u = xs c0 (R x u) (g x u) := rfl
  have eu : xx c0 R g u y = xs c0 (R x u) (g u y) := by unfold xx; rw [R1]
  have ey : xx c0 R g y x = xs c0 (R x u) (g y x) := by unfold xx; rw [R2]
  have ox : oo R g x u = 2 ^ 16 * om (R x u) (g x u) := rfl
  have ou : oo R g u y = 2 ^ 16 * om (R x u) (g u y) := by unfold oo; rw [R1]
  have oy : oo R g y x = 2 ^ 16 * om (R x u) (g y x) := by unfold oo; rw [R2]
  unfold cost shr
  rw [t.a.next]
  unfold side sd at h
  rw [← ex, ← eu, ← ey] at h
  unfold rho
  have o1 : om (R x u) (g x u) = oo R g x u / 2 ^ 16 := by rw [ox]; ring
  have o2 : om (R x u) (g u y) = oo R g u y / 2 ^ 16 := by rw [ou]; ring
  have o3 : om (R x u) (g y x) = oo R g y x / 2 ^ 16 := by rw [oy]; ring
  push_cast at h
  rw [o1, o2, o3] at h
  linarith

/-- the faces of a star without two adjacent ones: `U k` the edge to the neighbour `k`, `M k` the bound of the face between `k` and `k + 1` -/
theorem Hyp.fanx {v u : Fin nv} (k0 : T.edge v u) {m : ℤ} {U : ℕ → Ed} {M : ℕ → ℤ} {a c : ℕ}
    (h : ∀ k, a ≤ k → k < a + c → LF T c0 R g S q b e an lo v (lk T v u k) (lk T v u (k + 1)) m 0 m (U k) (0, q, 0) (U (k + 1)).rev false true true (M k)) :
    ∑ k ∈ range c, (ρ m (U (a + k)) v (lk T v u (a + k)) + ρ m (U (a + k + 1)).rev (lk T v u (a + k + 1)) v - e * κ v (lk T v u (a + k)) - (b + M (a + k)))
      ≤ ∑ k ∈ range c, P v (lk T v u (a + k)) := by
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  have t := lk_tri H.r k0 (a + k)
  have := h (a + k) (by omega) (by omega)
  unfold LF at this
  have := H.rho_free t.uy
  simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true] at *
  linarith

/-- **One star**, the edges `W i` to the neighbours, `M i` the bound of the face `i` -/
theorem Hyp.L_box {v u : Fin nv} (k0 : T.edge v u) {d : ℕ} (hd : (T.nbr v).card = d) {m : ℤ} {W : ℕ → Ed} {M : ℕ → ℤ} (pW : W d = W 0) (hW : ∀ i < d, 0 ≤ (W i).1 ∧ 0 ≤ (W i).2.1)
    (f : ∀ i < d, LF T c0 R g S q b e an lo v (lk T v u i) (lk T v u (i + 1)) m 0 m (W i) (0, q, 0) (W (i + 1)).rev false true true (M i)) :
    m * tau - lw e an (lo v) d - ∑ i ∈ range d, ((b : ℝ) + M i) ≤ st T P v := by
  have a := H.fanx (b := b) (an := an) k0 (U := W) (M := M) (a := 0) (c := d) fun k _ hk => f k (by omega)
  simp only [Nat.zero_add] at a
  have s : ∑ i ∈ range d, ρ m (W (i + 1)).rev (lk T v u (i + 1)) v = ∑ i ∈ range d, ρ m (W i).rev (lk T v u i) v :=
    shift (fun i => ρ m (W i).rev (lk T v u i) v) (by show ρ m (W d).rev (lk T v u d) v = _; rw [pW, ← hd, lk_card0 H.r k0]; rfl)
  have a1 := H.ang v
  have a2 := H.kap_sum (an := an) v
  rw [sum_lk H.r k0, hd] at a1 a2
  have p : ∑ i ∈ range d, (m : ℝ) * (Ω v (lk T v u i)) ≤ ∑ i ∈ range d, (ρ m (W i) v (lk T v u i) + ρ m (W i).rev (lk T v u i) v) :=
    sum_le_sum fun i hi => H.rho_pair (lk_edge H.r k0 _) (hW _ (mem_range.mp hi)).1 (hW _ (mem_range.mp hi)).2
  rw [← mul_sum, a1, sum_add_distrib] at p
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, s, ← mul_sum, a2] at a
  have e' : st T P v = ∑ i ∈ range d, P v (lk T v u i) := by unfold st; rw [sum_lk H.r k0, hd]
  rw [e']; unfold lw; linarith

/-- **Two adjacent stars.** `V k`, `U k`: the edges at `v`, `x`, from the other centre on -/
theorem Hyp.D_box {v x : Fin nv} (k0 : T.edge v x) {n k : ℕ} (hv : (T.nbr v).card = n + 2) (hx : (T.nbr x).card = k + 2) {m0 m1 : ℤ} {E : Ed} {V U : ℕ → Ed} {M0 M1 : ℤ} {MV MU : ℕ → ℤ}
    (hE : 0 ≤ E.1 ∧ 0 ≤ E.2.1) (hV : ∀ i, 1 ≤ i → i < n + 2 → 0 ≤ (V i).1 ∧ 0 ≤ (V i).2.1) (hU : ∀ i, 1 ≤ i → i < k + 2 → 0 ≤ (U i).1 ∧ 0 ≤ (U i).2.1)
    (f0 : LF T c0 R g S q b e an lo x (lk T x v (k + 1)) v m1 m0 (m0 + m1) (U (k + 1)) (V 1).rev E false true false M0)
    (f1 : LF T c0 R g S q b e an lo v (lk T v x (n + 1)) x m0 m1 (m0 + m1) (V (n + 1)) (U 1).rev E.rev false true false M1)
    (fV : ∀ i, 1 ≤ i → i < 1 + n → LF T c0 R g S q b e an lo v (lk T v x i) (lk T v x (i + 1)) m0 0 m0 (V i) (0, q, 0) (V (i + 1)).rev false true true (MV i))
    (fU : ∀ i, 1 ≤ i → i < 1 + k → LF T c0 R g S q b e an lo x (lk T x v i) (lk T x v (i + 1)) m1 0 m1 (U i) (0, q, 0) (U (i + 1)).rev false true true (MU i)) :
    (m0 + m1) * tau - lw e an (lo v) (n + 2) - lw e an (lo x) (k + 2) - (b + M0) - (b + M1) - ∑ i ∈ range n, ((b : ℝ) + MV (1 + i)) - ∑ i ∈ range k, ((b : ℝ) + MU (1 + i)) ≤ Ds T P v x := by
  have r := H.r
  have k1 := r.rev k0
  have a := H.fanx (b := b) (an := an) k0 fV
  have c := H.fanx (b := b) (an := an) k1 fU
  have s1 : st T P v = P v x + ∑ i ∈ range n, P v (lk T v x (1 + i)) + P v (lk T v x (n + 1)) := by
    unfold st; rw [sum_lk r k0, hv, sum_range_succ, sum_range_succ']; simp only [Nat.add_comm 1, lk_zero]; ring
  have s2 : st T P x = P x v + ∑ i ∈ range k, P x (lk T x v (1 + i)) + P x (lk T x v (k + 1)) := by
    unfold st; rw [sum_lk r k1, hx, sum_range_succ, sum_range_succ']; simp only [Nat.add_comm 1, lk_zero]; ring
  have l1 : lk T v x (n + 1) = lk T x v 1 := by have := lk_last r k1; rwa [hv] at this
  have l2 : lk T x v (k + 1) = lk T v x 1 := by have := lk_last r k0; rwa [hx] at this
  have l3 : lk T v x (n + 1 + 1) = x := by have := lk_card0 r k0; rwa [hv] at this
  have l4 : lk T x v (k + 1 + 1) = v := by have := lk_card0 r k1; rwa [hx] at this
  have t1 := lk_tri r k0 (n + 1)
  have t2 := lk_tri r k1 (k + 1)
  rw [l3] at t1; rw [l4] at t2
  have g1 := f1
  have g0 := f0
  unfold LF at g0 g1
  have p := H.rho_pair k0 (m := m0 + m1) hE.1 hE.2
  have q1 := H.round (an := an) k0 hv (m := m0) hV
  have q2 := H.round (an := an) k1 hx (m := m1) hU
  simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true] at g0 g1
  rw [sum_sub_distrib] at a c
  unfold Ds
  rw [s1, s2]
  rw [← l1] at q2
  rw [← l2] at q1
  push_cast at p ⊢
  linarith

/-- **A star with its second ring.** `d` neighbours `x i` of degrees `n i + 4`; `W i` the edges from the centre, `Z i` between `x i` and `x (i + 1)`, `U i j` the other edges at `x i`;
`MC i` the bound of the face at the centre, `MO i` of the face opposite to the centre, `MF i j` of the faces that touch only `x i`. -/
theorem Hyp.R_box {v u : Fin nv} (k0 : T.edge v u) {d : ℕ} (hd : (T.nbr v).card = d) {n : ℕ → ℕ} (hn : ∀ i, (T.nbr (lk T v u i)).card = n i + 4)
    {m0 : ℤ} {m : ℕ → ℤ} {W Z : ℕ → Ed} {U : ℕ → ℕ → Ed} {MC MO : ℕ → ℤ} {MF : ℕ → ℕ → ℤ} (pm : m d = m 0) (pW : W d = W 0) (pU : U d = U 0)
    (hW : ∀ i < d, 0 ≤ (W i).1 ∧ 0 ≤ (W i).2.1) (hZ : ∀ i < d, 0 ≤ (Z i).1 ∧ 0 ≤ (Z i).2.1) (hU : ∀ i < d, ∀ k, k < n i + 1 → 0 ≤ (U i k).1 ∧ 0 ≤ (U i k).2.1)
    (fC : ∀ i < d, LF T c0 R g S q b e an lo v (lk T v u i) (lk T v u (i + 1)) (m0 + m i) (m i + m (i + 1)) (m0 + m (i + 1)) (W i) (Z i) (W (i + 1)).rev false false false (MC i))
    (fO : ∀ i < d, LF T c0 R g S q b e an lo (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (n i + 2)) (m i + m (i + 1)) (m i) (m (i + 1)) (Z i).rev (U i (n i)) (U (i + 1) 0).rev false false true (MO i))
    (fF : ∀ i < d, ∀ j < n i, LF T c0 R g S q b e an lo (lk T v u i) (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1)) (m i) 0 (m i) (U i j) (0, q, 0) (U i (j + 1)).rev false true true (MF i j)) :
    (m0 + ∑ i ∈ range d, (m i : ℝ)) * tau - lw e an (lo v) d - ∑ i ∈ range d, lw e an (lo (lk T v u i)) (n i + 4)
      - ∑ i ∈ range d, ((b + MC i) + (b + MO i) + ∑ j ∈ range (n i), ((b : ℝ) + MF i j)) ≤ Rs T P v := by
  have r := H.r
  have rot : ∀ x u, T.edge x u → P u (T.turn x u) = P x u := fun x u h => by unfold cost; rw [(r.corner h).b.next]; ring
  let x := lk T v u
  let c := fun i => lk T (x i) v
  have xe (i : ℕ) : T.edge v (x i) := lk_edge r k0 i
  -- the part of the face sum with the index `i` and the part with the index `i + 1`
  let A : ℕ → ℝ := fun i => ρ (m0 + m i) (W i) v (x i) + ∑ j ∈ range (n i), (ρ (m i) (U i j) (x i) (c i (2 + j)) + ρ (m i) (U i (j + 1)).rev (c i (2 + j + 1)) (x i) - e * κ (x i) (c i (2 + j)))
    + ρ (m i) (U i (n i)) (x i) (c i (n i + 2)) - e * κ v (x i) - e * κ (x i) (c i (n i + 2)) - e * κ (x i) (c i (n i + 3)) + m i * (Ω (x i) (c i (n i + 3)))
  let C : ℕ → ℝ := fun i => ρ (m0 + m i) (W i).rev (x i) v + ρ (m i) (U i 0).rev (c i 2) (x i) - e * κ (x i) (c i 1) - e * κ (x i) v + m i * (Ω (x i) (c i 1))
  have xd : x d = x 0 := by show lk T v u d = u; rw [← hd]; exact lk_card0 r k0
  have Cd : C d = C 0 := by simp only [C, c]; rw [xd, pm, pW, pU]
  have step : ∀ i ∈ range d, A i + C (i + 1) - ((b + MC i) + (b + MO i) + ∑ j ∈ range (n i), ((b : ℝ) + MF i j))
      ≤ P v (x i) + P (x (i + 1)) (x i) + ∑ j ∈ range (n i), P (x i) (c i (2 + j)) := by
    intro i hi
    have hi := mem_range.mp hi
    have e' := r.rev (xe i)
    have last : c i (n i + 3) = x (i + 1) := by
      have := lk_last r (xe i)
      rw [hn i, lk_succ, lk_zero, show n i + 4 - 1 = n i + 3 by omega, ← lk_succ] at this
      exact this
    have one : c (i + 1) 1 = x i := by
      have := lk_one r (xe i)
      rw [show T.turn v (x i) = x (i + 1) from (lk_succ i).symm] at this; exact this
    have tO : T.Tri (x (i + 1)) (x i) (c i (n i + 2)) := by
      have := lk_tri r e' (n i + 2)
      rw [show lk T (x i) v (n i + 2 + 1) = x (i + 1) from last] at this
      exact this.rot.rot
    have two : c (i + 1) 2 = c i (n i + 2) := by
      show lk T (x (i + 1)) v (1 + 1) = _
      rw [lk_succ, show lk T (x (i + 1)) v 1 = x i from one]; exact tO.a.next
    have g1 := fC i hi
    have g2 := fO i hi
    unfold LF at g1 g2
    have g3 := H.fanx (b := b) (an := an) e' (m := m i) (U := fun k => U i (k - 2)) (M := fun k => MF i (k - 2)) (a := 2) (c := n i) fun k k1 k2 => by
      have := fF i hi (k - 2) (by omega)
      rwa [show k - 2 + 1 = k + 1 - 2 by omega, show 2 + (k - 2) = k by omega] at this
    have z := H.rho_pair (lk_tri r k0 i).uy (m := m i + m (i + 1)) (hZ i hi).1 (hZ i hi).2
    simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true, Nat.add_sub_cancel_left, show ∀ k, 2 + k + 1 - 2 = k + 1 from fun k => by omega] at g1 g2 g3
    rw [sum_sub_distrib] at g3
    simp only [A, C]
    rw [last, one, two]
    simp only [x, c] at g1 g2 g3 z ⊢
    push_cast at z ⊢
    linarith
  have fin : ∀ i ∈ range d, m0 * (Ω v (x i)) + m i * tau - lw e an (lo (x i)) (n i + 4) - e * κ v (x i) ≤ A i + C i := by
    intro i hi
    have hi := mem_range.mp hi
    have s := H.rho_pair (xe i) (m := m0 + m i) (hW i hi).1 (hW i hi).2
    have t := H.round3 (an := an) (r.rev (xe i)) (hn i) (m := m i) (hU i hi)
    simp only [A, C]
    simp only [c]
    push_cast at s
    linarith
  have s1 := sum_le_sum step
  have s2 := sum_le_sum fin
  rw [sum_sub_distrib, sum_add_distrib, shift C Cd, ← sum_add_distrib] at s1
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul] at s2
  have a1 := H.ang v
  have a2 := H.kap_sum (an := an) v
  rw [sum_lk r k0, hd] at a1 a2
  rw [Rs_sum r rot k0 hn, hd]
  refine le_trans ?_ s1
  rw [← sum_add_distrib, a1, a2] at s2
  simp only [sum_add_distrib] at s2 ⊢
  unfold lw at s2 ⊢
  simp only [x] at s2
  linarith

end Tammes.Star
