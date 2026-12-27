import Tammes.JointPay
import Tammes.FaceBoxCov

/-! # What the price of a star pays: statement (1) of the cut JOINT (worker B)

`L_j`, `R_j`: `Hyp.L_box`, `Hyp.R_box` (`Tammes/FaceBoxPatch.lean`) for any cost `p` of the faces that is at least the full cost at the faces without a side outside and loses at most the half
refund of the outer side at the others. The two proofs use of an outer side only that `rho` with the weight 0 IS the half refund (`rho_half`), so nothing is lost. `sgj, rwj` (rows of
`Tammes/StarK.lean`), `sgbj, rwbj` (trees of boxes) and `rowsJ`: the interface `RowsJ` of worker E for lists with rows of both kinds. The long proofs are written by work/face/box/mkjoint.py from the
existing files. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open BoxK (fld Tr)
open CertK (InF and2_iff fast_force all_iff fld_lt)
variable {nv : ℕ} {T : Atlas nv}

section patch
variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {S q b e an : ℤ} {lo : Fin nv → ℝ} {Y : Fin nv → V} {p : Fin nv → Fin nv → ℝ}

theorem rho_half (x u : Fin nv) : rho c0 R g q 0 (0, q, 0) x u = half c0 R g q x u := by unfold rho half; push_cast; ring
theorem shift' {F : ℕ → ℝ} {d : ℕ} (h : F d = F 0) : ∑ i ∈ range d, F (i + 1) = ∑ i ∈ range d, F i := by
  have a := sum_range_succ F d
  have b := sum_range_succ' F d
  linarith

variable (H : Hyp T c0 Y R g q e lo)
local notation "P" => cost T c0 R g S q b e an lo
local notation "ρ" => rho c0 R g q
local notation "Ω" x:max u:max => oo R g x u + oo R g u x
local notation "κ" => kap T R g an lo
local notation "tau" => 2 * (2 ^ 16 * Real.pi)
include H

theorem Hyp.fanj {v u : Fin nv} (k0 : T.edge v u) {m : ℤ} {U : ℕ → Ed} {M : ℕ → ℤ} {a c : ℕ} (k1 : ∀ x, T.edge v x → P v x - half c0 R g q x (T.turn v x) ≤ p v x)
    (h : ∀ k, a ≤ k → k < a + c → LF T c0 R g S q b e an lo v (lk T v u k) (lk T v u (k + 1)) m 0 m (U k) (0, q, 0) (U (k + 1)).rev false true true (M k)) :
    ∑ k ∈ range c, (ρ m (U (a + k)) v (lk T v u (a + k)) + ρ m (U (a + k + 1)).rev (lk T v u (a + k + 1)) v - e * κ v (lk T v u (a + k)) - (b + M (a + k)))
      ≤ ∑ k ∈ range c, p v (lk T v u (a + k)) := by
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  have t := lk_tri H.r k0 (a + k)
  have := h (a + k) (by omega) (by omega)
  unfold LF at this
  have w := k1 _ t.xu
  rw [t.a.next, ← rho_half] at w
  simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true] at *
  linarith

theorem Hyp.L_j {v u : Fin nv} (k0 : T.edge v u) {d : ℕ} (hd : (T.nbr v).card = d) {m : ℤ} {W : ℕ → Ed} {M : ℕ → ℤ} (k1 : ∀ x, T.edge v x → P v x - half c0 R g q x (T.turn v x) ≤ p v x) (pW : W d = W 0) (hW : ∀ i < d, 0 ≤ (W i).1 ∧ 0 ≤ (W i).2.1)
    (f : ∀ i < d, LF T c0 R g S q b e an lo v (lk T v u i) (lk T v u (i + 1)) m 0 m (W i) (0, q, 0) (W (i + 1)).rev false true true (M i)) :
    m * tau - lw e an (lo v) d - ∑ i ∈ range d, ((b : ℝ) + M i) ≤ st T p v := by
  have a := H.fanj (b := b) (an := an) k0 k1 (U := W) (M := M) (a := 0) (c := d) fun k _ hk => f k (by omega)
  simp only [Nat.zero_add] at a
  have s : ∑ i ∈ range d, ρ m (W (i + 1)).rev (lk T v u (i + 1)) v = ∑ i ∈ range d, ρ m (W i).rev (lk T v u i) v :=
    shift' (F := fun i => ρ m (W i).rev (lk T v u i) v) (by show ρ m (W d).rev (lk T v u d) v = _; rw [pW, ← hd, lk_card0 H.r k0]; rfl)
  have a1 := H.ang v
  have a2 := H.kap_sum (an := an) v
  rw [sum_lk H.r k0, hd] at a1 a2
  have pp : ∑ i ∈ range d, (m : ℝ) * (Ω v (lk T v u i)) ≤ ∑ i ∈ range d, (ρ m (W i) v (lk T v u i) + ρ m (W i).rev (lk T v u i) v) :=
    sum_le_sum fun i hi => H.rho_pair (lk_edge H.r k0 _) (hW _ (mem_range.mp hi)).1 (hW _ (mem_range.mp hi)).2
  rw [← mul_sum, a1, sum_add_distrib] at pp
  rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib, s, ← mul_sum, a2] at a
  have e' : st T p v = ∑ i ∈ range d, p v (lk T v u i) := by unfold st; rw [sum_lk H.r k0, hd]
  rw [e']; unfold lw; linarith

theorem Hyp.R_j {v u : Fin nv} (k0 : T.edge v u) {d : ℕ} (hd : (T.nbr v).card = d) {n : ℕ → ℕ} (hn : ∀ i, (T.nbr (lk T v u i)).card = n i + 4)
    {m0 : ℤ} {m : ℕ → ℤ} {W Z : ℕ → Ed} {U : ℕ → ℕ → Ed} {MC MO : ℕ → ℤ} {MF : ℕ → ℕ → ℤ} (rot : ∀ x u, T.edge x u → p u (T.turn x u) = p x u)
    (b1 : ∀ x, T.edge v x → P v x ≤ p v x) (b2 : ∀ x, T.edge v x → P (T.turn v x) x ≤ p (T.turn v x) x)
    (b3 : ∀ x, T.edge v x → ∀ y, T.edge x y → P x y - half c0 R g q y (T.turn x y) ≤ p x y) (pm : m d = m 0) (pW : W d = W 0) (pU : U d = U 0)
    (hW : ∀ i < d, 0 ≤ (W i).1 ∧ 0 ≤ (W i).2.1) (hZ : ∀ i < d, 0 ≤ (Z i).1 ∧ 0 ≤ (Z i).2.1) (hU : ∀ i < d, ∀ k, k < n i + 1 → 0 ≤ (U i k).1 ∧ 0 ≤ (U i k).2.1)
    (fC : ∀ i < d, LF T c0 R g S q b e an lo v (lk T v u i) (lk T v u (i + 1)) (m0 + m i) (m i + m (i + 1)) (m0 + m (i + 1)) (W i) (Z i) (W (i + 1)).rev false false false (MC i))
    (fO : ∀ i < d, LF T c0 R g S q b e an lo (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (n i + 2)) (m i + m (i + 1)) (m i) (m (i + 1)) (Z i).rev (U i (n i)) (U (i + 1) 0).rev false false true (MO i))
    (fF : ∀ i < d, ∀ j < n i, LF T c0 R g S q b e an lo (lk T v u i) (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1)) (m i) 0 (m i) (U i j) (0, q, 0) (U i (j + 1)).rev false true true (MF i j)) :
    (m0 + ∑ i ∈ range d, (m i : ℝ)) * tau - lw e an (lo v) d - ∑ i ∈ range d, lw e an (lo (lk T v u i)) (n i + 4)
      - ∑ i ∈ range d, ((b + MC i) + (b + MO i) + ∑ j ∈ range (n i), ((b : ℝ) + MF i j)) ≤ Rs T p v := by
  have r := H.r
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
      ≤ p v (x i) + p (x (i + 1)) (x i) + ∑ j ∈ range (n i), p (x i) (c i (2 + j)) := by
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
    have h1 := b1 _ (xe i)
    have h2 := b2 _ (xe i)
    rw [show T.turn v (x i) = x (i + 1) from (lk_succ i).symm] at h2
    have g3 := H.fanj (b := b) (an := an) e' (b3 _ (xe i)) (m := m i) (U := fun k => U i (k - 2)) (M := fun k => MF i (k - 2)) (a := 2) (c := n i) fun k k1 k2 => by
      have := fF i hi (k - 2) (by omega)
      rwa [show k - 2 + 1 = k + 1 - 2 by omega, show 2 + (k - 2) = k by omega] at this
    have z := H.rho_pair (lk_tri r k0 i).uy (m := m i + m (i + 1)) (hZ i hi).1 (hZ i hi).2
    simp only [if_true, if_false, mul_zero, sub_zero, Bool.false_eq_true, Nat.add_sub_cancel_left, show ∀ k, 2 + k + 1 - 2 = k + 1 from fun k => by omega] at g1 g2 g3
    rw [sum_sub_distrib] at g3
    simp only [A, C]
    rw [last, one, two]
    simp only [x, c] at g1 g2 g3 z h1 h2 ⊢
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
  rw [sum_sub_distrib, sum_add_distrib, shift' Cd, ← sum_add_distrib] at s1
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

end patch

section cost
variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {I : Fin nv → Prop}

theorem outI_le (H : Hyp T c0 Y R g P.q P.e (mark T)) {x u : Fin nv} (k : T.edge x u) : outI c0 R g P.q I x u ≤ half c0 R g P.q x u := by
  unfold outI; split_ifs
  · exact half_pos H k
  · exact le_rfl
theorem outI_z {x u : Fin nv} (h : I x ∨ I u) : outI c0 R g P.q I x u = 0 := by unfold outI; rw [if_pos h]
theorem outI_comm (H : Hyp T c0 Y R g P.q P.e (mark T)) {x u : Fin nv} (k : T.edge x u) : outI c0 R g P.q I x u = outI c0 R g P.q I u x := by
  have h : half c0 R g P.q x u = half c0 R g P.q u x := by unfold half; rw [H.xr k, add_comm (oo R g x u)]
  unfold outI; rw [h, if_congr (or_comm (a := I x)) rfl rfl]
theorem pcI_rot (H : Hyp T c0 Y R g P.q P.e (mark T)) {x u : Fin nv} (k : T.edge x u) : pcI T c0 R g P I u (T.turn x u) = pcI T c0 R g P I x u := by
  have t := H.r.corner k
  unfold pcI pc cost
  rw [t.b.next]; ring
/-- a face with a marked corner `x` loses at most the half refund of the opposite side -/
theorem pcI_one (H : Hyp T c0 Y R g P.q P.e (mark T)) {x u : Fin nv} (k : T.edge x u) (h : I x) : pc T c0 R g P x u - half c0 R g P.q u (T.turn x u) ≤ pcI T c0 R g P I x u := by
  have := outI_le (I := I) H (H.r.corner k).uy
  unfold pcI; rw [outI_z (.inl h), outI_z (.inr h)]; linarith
/-- a face with two marked corners loses nothing -/
theorem pcI_two {x u : Fin nv} (h : I x) (h' : I u) : pcI T c0 R g P I x u = pc T c0 R g P x u := by
  unfold pcI; rw [outI_z (.inl h), outI_z (.inr h), outI_z (.inl h')]; ring
theorem pcI_flip (H : Hyp T c0 Y R g P.q P.e (mark T)) {x u : Fin nv} (k : T.edge x u) :
    pcI (Wide.flip T) c0 (fun x u => R u x) (fun x u => g u x) P I x u = pcI T c0 R g P I u x := by
  have t := H.r.corner (H.r.rev k)
  have o (a b : Fin nv) : outI c0 (fun x u => R u x) (fun x u => g u x) P.q I a b = outI c0 R g P.q I b a := by
    have h : half c0 (fun x u => R u x) (fun x u => g u x) P.q a b = half c0 R g P.q b a := by
      show P.q / 2 * (xx c0 R g b a ^ 2 * (oo R g b a + oo R g a b)) = _
      rfl
    unfold outI; rw [h, if_congr (or_comm (a := I a)) rfl rfl]
  unfold pcI
  rw [cost_flip H k, o, o, o]
  show pc T c0 R g P u x - (outI c0 R g P.q I u x + outI c0 R g P.q I (T.turn u x) u + outI c0 R g P.q I x (T.turn u x)) = _
  ring
/-- the face without any refund, from the test `base` -/
theorem pcI_pos {m : ℕ} {l : List ℕ} (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) {x u : Fin nv} (k : T.edge x u) : 0 ≤ pcI T c0 R g P I x u := by
  have q := base_q B
  unfold base at B
  simp only [and2_iff] at B
  have h := f8_ok G B.2.2
  have b : P.b ≤ 1099511627776 := Nat.le_of_ble_eq_true B.1
  rw [ed_bd q] at h
  have e : (((Nat.sub 1099511627776 P.b : ℕ) : ℤ) - 1099511627776) = -(P.b : ℤ) := by
    have : Nat.sub 1099511627776 P.b + P.b = 1099511627776 := Nat.sub_add_cancel b
    omega
  rw [e] at h
  have t := H.r.corner k
  have := H.face_ge (b := P.b) (an := P.an) t (S := P.S) (w0 := 0) (w1 := 0) (w2 := 0) (E0 := (0, (P.q : ℤ), 0)) (E1 := (0, (P.q : ℤ), 0)) (E2 := (0, (P.q : ℤ), 0)) (m0 := true) (m1 := true) (m2 := true)
    (M := -(P.b : ℤ)) (by simpa [sd] using h)
  rw [rho_half, rho_half, rho_half] at this
  have a := outI_le (I := I) H t.xu
  have b := outI_le (I := I) H t.uy
  have c := outI_le (I := I) H t.yx
  simp only [if_true, mul_zero, sub_zero] at this
  push_cast at this
  unfold pcI pc; linarith
end cost

section rows
variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {m : ℕ} {l d : List ℕ} {L : List BoxK.Bb}
/-- the marked vertices of a star with its second ring -/
abbrev IR (T : Atlas nv) (v y : Fin nv) : Prop := y = v ∨ T.edge v y
theorem ls_j (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {n s : ℕ} {r : BoxK.Ls} {Z : ℕ} (h : BoxK.lsOK P L n s r Z = true) {v u : Fin nv}
    (e : T.edge v u) (hv : (T.nbr v).card = n + 4) (hZ : InZ (16 * (n + 4)) Z (XS T c0 R g v u)) : (s : ℝ) ≤ st T (pcI T c0 R g P fun y => y = v) v := by
  unfold BoxK.lsOK at h
  simp only [fast_force] at h
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨a, h, ea⟩ := wt_ok h
  obtain ⟨o, h, eo⟩ := wt_ok h
  obtain ⟨hF, k⟩ := and2_iff.mp h
  rw [z0_eq, add_zero] at ea
  rw [z0_eq, zero_add] at eo
  have h0 : lng r.M = n + 4 := Nat.eq_of_beq_eq_true h0
  have hF := all_iff.mp hF
  have hF : ∀ i < n + 4, _ := hF
  have E0 (i : ℕ) (hi : i < n + 4) : InF (fld Z (16 * i)) (xx c0 R g v (lk T v u i)) := by
    have := hZ (16 * i) (by omega)
    unfold XS at this
    rwa [if_pos (by omega), show 16 * i / 16 = i by omega] at this
  have E1 (i : ℕ) (hi : i < n + 4) : InF (fld Z (16 * i + 1)) (xx c0 R g (lk T v u i) (lk T v u (i + 1))) := by
    have := hZ (16 * i + 1) (by omega)
    unfold XS at this
    rwa [if_neg (by omega), show (16 * i + 1) / 16 = i by omega] at this
  have E2 (i : ℕ) (hi : i < n + 4) : InF (fld Z (16 * ((i + 1) % (n + 4)))) (xx c0 R g (lk T v u (i + 1)) v) := by
    have := E0 ((i + 1) % (n + 4)) (Nat.mod_lt _ (by omega))
    rw [← hv, ← lk_mod H.r e, ← H.xr (lk_edge H.r e _)] at this
    rwa [hv] at this
  have key : ∀ i < n + 4, LF T c0 R g P.S P.q P.b P.e P.an (mark T) v (lk T v u i) (lk T v u (i + 1)) ((r.m : ℤ) - 1048576) 0 ((r.m : ℤ) - 1048576) (ed (nth r.W (i % (n + 4)))) (0, (P.q : ℤ), 0)
      (Ed.rev (ed (nth r.W ((i + 1) % (n + 4))))) false true true ((nth r.M i : ℤ) - 1099511627776) := by
    intro i hi
    have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) (hF i hi)
    rw [sd_eq ea, sd_eq eo, sd_eq ea, ed_rv, ed_bd hq] at f
    rw [Nat.mod_eq_of_lt hi]
    exact H.face_box (lk_tri H.r e i) f (E0 i hi) (E1 i hi) (E2 i hi)
  have := H.L_j (b := P.b) (an := P.an) e hv (fun _ k => pcI_one (I := fun y => y = v) H k rfl) (W := fun i => ed (nth r.W (i % (n + 4)))) (M := fun i => (nth r.M i : ℤ) - 1099511627776) (by simp only [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ed0 _) key
  have k := score_ok k
  have hm : mark T v = if n + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hv]
  rw [hm, lw_eq'] at this
  refine le_trans (k.trans (le_of_eq ?_)) this
  have e2 : ((Nat.add n 4 : ℕ) : ℝ) = n + 4 := by show ((n + 4 : ℕ) : ℝ) = _; push_cast; ring
  rw [e2, sumL_eq, h0]; push_cast
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- **One star** -/
theorem star_j (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {n s : ℕ} {t : Tr BoxK.Ls} (h : BoxK.starOK P L n s t = true) {v : Fin nv}
    (hv : (T.nbr v).card = n + 4) : (s : ℝ) ≤ st T (pcI T c0 R g P fun y => y = v) v := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
  have e := mem_nbr.mp hu
  unfold BoxK.starOK at h
  rw [fast_force] at h
  refine tree_ok (K := 16 * (n + 4)) (X := XS T c0 R g v u) (fun a Z h i => ls_j G hq H h e hv i) t _ h (full_ok _ fun p _ => ?_)
  unfold XS; split_ifs
  · exact H.x0 (lk_edge H.r e _)
  · exact H.x0 (lk_tri H.r e _).uy


/-- the face opposite to the centre -/
theorem opp (r : T.Regular) {v u : Fin nv} (e : T.edge v u) {i n : ℕ} (h : (T.nbr (lk T v u i)).card = n + 4) : T.Tri (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (n + 2)) := by
  have xe := lk_edge r e i
  have last : lk T (lk T v u i) v (n + 2 + 1) = lk T v u (i + 1) := by
    have := lk_last r xe
    rw [h, lk_succ, lk_zero, show n + 4 - 1 = n + 2 + 1 by omega, ← lk_succ] at this
    exact this
  have := lk_tri r (r.rev xe) (n + 2)
  rw [last] at this
  exact this.rot.rot

theorem lr_j {d' : List ℕ} (G : BoxK.Good c0 m l d' L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {w : List ℕ} {s : ℕ} {r : BoxK.Lr} {Z : ℕ} (h : BoxK.lrOK P L w s r Z = true) {v u : Fin nv}
    (e : T.edge v u) (hw : Word T v u w) (w6 : ∀ i < w.length, nth w i ≤ 6) (hZ : InZ (16 * w.length) Z (XR T c0 R g v u)) : (s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
  obtain ⟨hd, hw⟩ := hw
  unfold BoxK.lrOK at h
  simp only [fast_force, and2_iff, all_iff, lenLL] at h
  rw [← hd] at w6 hZ
  rw [len_eq w, ← hd] at h
  set d := (T.nbr v).card with hdd
  obtain ⟨⟨d4, l1, l2, l3, l4⟩, hF, k⟩ := h
  have d4 : 4 ≤ d := Nat.le_of_ble_eq_true d4
  have l1 : lng r.m = d := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MC = d := Nat.eq_of_beq_eq_true l2
  have l3 : lng r.MO = d := Nat.eq_of_beq_eq_true l3
  have l4 : r.MF.length = d := Nat.eq_of_beq_eq_true l4
  have lw' : lng w = d := by rw [len_eq, hd]
  have hn (i : ℕ) : (T.nbr (lk T v u i)).card = nth w (i % d) + 4 := by
    rw [lk_mod H.r e i, nth_eq]; exact hw _ (by rw [← hd]; exact Nat.mod_lt _ (by omega))
  have F (i : ℕ) (hi : i < d) := hF i hi
  have md (i : ℕ) (hi : i < d) : i % d = i := Nat.mod_eq_of_lt hi
  -- the edges of the box
  have E0 (i : ℕ) (hi : i < d) : InF (fld Z (16 * i)) (xx c0 R g v (lk T v u i)) := by
    have := hZ (16 * i) (by omega); unfold XR at this
    rwa [if_pos (by omega), show 16 * i / 16 = i by omega] at this
  have E1 (i : ℕ) (hi : i < d) : InF (fld Z (16 * i + 1)) (xx c0 R g (lk T v u i) (lk T v u (i + 1))) := by
    have := hZ (16 * i + 1) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_pos (by omega), show (16 * i + 1) / 16 = i by omega] at this
  have E2 (i j : ℕ) (hi : i < d) (hj : j ≤ 6) : InF (fld Z (16 * i + (2 + j))) (xx c0 R g (lk T v u i) (lk T (lk T v u i) v (2 + j))) := by
    have := hZ (16 * i + (2 + j)) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (16 * i + (2 + j)) / 16 = i by omega, show (16 * i + (2 + j)) % 16 = 2 + j by omega] at this
  have E3 (i j : ℕ) (hi : i < d) (hj : j < 6) : InF (fld Z (16 * i + (9 + j))) (xx c0 R g (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1))) := by
    have := hZ (16 * i + (9 + j)) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (16 * i + (9 + j)) / 16 = i by omega, show (16 * i + (9 + j)) % 16 - 7 = 2 + j by omega] at this
  have E4 (i : ℕ) (hi : i < d) : InF (fld Z (16 * ((i + 1) % d))) (xx c0 R g (lk T v u (i + 1)) v) := by
    have := E0 ((i + 1) % d) (Nat.mod_lt _ (by omega))
    rwa [← lk_mod H.r e, ← H.xr (lk_edge H.r e _)] at this
  have key : ∀ i < d, LF T c0 R g P.S P.q P.b P.e P.an (mark T) v (lk T v u i) (lk T v u (i + 1)) (((r.m0 : ℤ) - 1048576) + ((nth r.m (i % d) : ℤ) - 1048576))
        (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576)) (((r.m0 : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576))
        (ed (nth r.W (i % d))) (ed (nth r.Z (i % d))) (Ed.rev (ed (nth r.W ((i + 1) % d)))) false false false ((nth r.MC (i % d) : ℤ) - 1099511627776)
      ∧ LF T c0 R g P.S P.q P.b P.e P.an (mark T) (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (nth w (i % d) + 2))
        (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576)) ((nth r.m (i % d) : ℤ) - 1048576) ((nth r.m ((i + 1) % d) : ℤ) - 1048576)
        (Ed.rev (ed (nth r.Z (i % d)))) (ed (nth (nthL r.U (i % d)) (nth w (i % d)))) (Ed.rev (ed (nth (nthL r.U ((i + 1) % d)) 0))) false false true ((nth r.MO (i % d) : ℤ) - 1099511627776)
      ∧ lng (nthL r.MF (i % d)) = nth w (i % d)
      ∧ ∀ j < nth w (i % d), LF T c0 R g P.S P.q P.b P.e P.an (mark T) (lk T v u i) (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1))
        ((nth r.m (i % d) : ℤ) - 1048576) 0 ((nth r.m (i % d) : ℤ) - 1048576) (ed (nth (nthL r.U (i % d)) j)) (0, (P.q : ℤ), 0) (Ed.rev (ed (nth (nthL r.U (i % d)) (j + 1))))
        false true true ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776) := by
    intro i hi
    have h := F i hi
    unfold BoxK.ringFace at h
    simp only [fast_force] at h
    rw [show Nat.mod (Nat.add i 1) d = (i + 1) % d from rfl] at h
    obtain ⟨a0, h, e0⟩ := wt_ok h
    obtain ⟨a1, h, e1⟩ := wt_ok h
    obtain ⟨a2, h, e2⟩ := wt_ok h
    obtain ⟨ax, h, ex⟩ := wt_ok h
    obtain ⟨ay, h, ey⟩ := wt_ok h
    obtain ⟨o, h, eo⟩ := wt_ok h
    simp only [and2_iff, all_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [z0_eq, add_zero] at ex ey
    rw [z0_eq, zero_add] at eo
    have w6 := w6 i hi
    have hni := hn i
    rw [md i hi] at hni ⊢
    -- the vertex opposite to the centre
    have xe := lk_edge H.r e i
    have e' := H.r.rev xe
    have last : lk T (lk T v u i) v (nth w i + 3) = lk T v u (i + 1) := by
      have := lk_last H.r xe
      rw [hni, lk_succ, lk_zero, show nth w i + 4 - 1 = nth w i + 3 by omega, ← lk_succ] at this
      exact this
    have one : lk T (lk T v u (i + 1)) v 1 = lk T v u i := by
      have := lk_one H.r xe
      rw [show T.turn v (lk T v u i) = lk T v u (i + 1) from (lk_succ i).symm] at this; exact this
    have tO : T.Tri (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (nth w i + 2)) := by
      have := lk_tri H.r e' (nth w i + 2)
      rw [show lk T (lk T v u i) v (nth w i + 2 + 1) = lk T v u (i + 1) from last] at this
      exact this.rot.rot
    have two : lk T (lk T v u (i + 1)) v 2 = lk T (lk T v u i) v (nth w i + 2) := by
      show lk T (lk T v u (i + 1)) v (1 + 1) = _
      rw [lk_succ, one]; exact tO.a.next
    have E5 : InF (fld Z (16 * ((i + 1) % d) + 2)) (xx c0 R g (lk T (lk T v u i) v (nth w i + 2)) (lk T v u (i + 1))) := by
      have := E2 ((i + 1) % d) 0 (Nat.mod_lt _ (by omega)) (by omega)
      rw [← lk_mod H.r e] at this
      rw [← two, H.xr (lk_edge H.r (H.r.rev (lk_edge H.r e (i + 1))) 2)]
      exact this
    refine ⟨?_, ?_, Nat.eq_of_beq_eq_true h3, fun j hj => ?_⟩
    · have f := x0_ok (P := P) G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h1
      rw [sd_eq e0, sd_eq e1, sd_eq e2, ed_rv] at f
      exact H.face_box (lk_tri H.r e i) f (E0 i hi) (E1 i hi) (E4 i hi)
    · have f := x2_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h2
      rw [sd_eq e1, sd_eq ex, sd_eq ey, ed_rv, ed_rv] at f
      exact H.face_box tO f (by rw [H.xr (lk_tri H.r e i).uy]; exact E1 i hi) (by
          have := E2 i (nth w i) hi w6
          show InF (fld Z (16 * i + (2 + nth w i))) _
          rwa [Nat.add_comm 2 (nth w i)] at this ⊢) E5
    · have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) (h4 j hj)
      rw [sd_eq ex, sd_eq eo, sd_eq ex, ed_rv, ed_bd hq] at f
      exact H.face_box (lk_tri H.r e' (2 + j)) f (E2 i j hi (by omega)) (E3 i j hi (by omega))
        (by
          rw [H.xr (lk_edge H.r e' _)]
          have := E2 i (j + 1) hi (by omega)
          show InF (fld Z (16 * i + (3 + j))) _
          rwa [show 3 + j = 2 + (j + 1) by ring])
  have := H.R_j (b := P.b) (an := P.an) e hdd.symm (n := fun i => nth w (i % d)) hn (fun _ _ k => pcI_rot H k) (fun _ k => (pcI_two (I := IR T v) (.inl rfl) (.inr k)).ge)
    (fun _ k => (pcI_two (I := IR T v) (.inr (H.r.rev (H.r.corner k).yx)) (.inr k)).ge) (fun _ k _ k' => pcI_one (I := IR T v) H k' (.inr k)) (m0 := (r.m0 : ℤ) - 1048576) (m := fun i => (nth r.m (i % d) : ℤ) - 1048576)
    (W := fun i => ed (nth r.W (i % d))) (Z := fun i => ed (nth r.Z (i % d))) (U := fun i j => ed (nth (nthL r.U (i % d)) j))
    (MC := fun i => (nth r.MC (i % d) : ℤ) - 1099511627776) (MO := fun i => (nth r.MO (i % d) : ℤ) - 1099511627776)
    (MF := fun i j => (nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776)
    (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ed0 _) (fun _ _ => ed0 _) (fun _ _ _ _ => ed0 _) (fun i hi => (key i hi).1) (fun i hi => (key i hi).2.1) (fun i hi => (key i hi).2.2.2)
  refine le_trans ?_ this
  have k := score_ok k
  refine k.trans (le_of_eq ?_)
  have hm : mark T v = if (d - 4) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [← hdd, Nat.sub_add_cancel d4]
  have hm' (i : ℕ) : mark T (lk T v u i) = if nth w (i % d) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hn i]
  have a1 : lw P.e P.an (mark T v) d = P.e * low (d - 4) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * lowd (d - 4) := by
    have := lw_eq' (P := P) (d - 4)
    rw [Nat.sub_add_cancel d4] at this
    rw [hm, Nat.sub_add_cancel d4]; exact this
  have a2 : ∑ i ∈ range d, lw P.e P.an (mark T (lk T v u i)) (nth w (i % d) + 4) = P.e * (cnt low w : ℕ) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * (cnt lowd w : ℕ) := by
    rw [cnt_eq, cnt_eq, lw']
    push_cast
    rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hm', lw_eq', md i (mem_range.mp hi)]
  have a3 : ∑ i ∈ range d, (((nth r.m (i % d) : ℤ) - 1048576 : ℤ) : ℝ) = (sumL r.m : ℕ) - 1048576 * d := by
    rw [sumL_eq, l1]; push_cast
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun i hi => by rw [md i (mem_range.mp hi)]]; ring
  have a4 : ∑ i ∈ range d, (((P.b : ℤ) : ℝ) + ((nth r.MC (i % d) : ℤ) - 1099511627776 : ℤ) + (((P.b : ℤ) : ℝ) + ((nth r.MO (i % d) : ℤ) - 1099511627776 : ℤ))
      + ∑ j ∈ range (nth w (i % d)), (((P.b : ℤ) : ℝ) + ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776 : ℤ)))
      = (2 * d + (sumL w : ℕ)) * (P.b - 1099511627776) + (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    rw [sumLL_eq, l4, sumL_eq w, lw', sumL_eq r.MC, l2, sumL_eq r.MO, l3]
    push_cast
    have t : ∀ i ∈ range d, ((P.b : ℝ) + ((nth r.MC (i % d) : ℝ) - 1099511627776) + ((P.b : ℝ) + ((nth r.MO (i % d) : ℝ) - 1099511627776))
        + ∑ j ∈ range (nth w (i % d)), ((P.b : ℝ) + ((nth (nthL r.MF (i % d)) j : ℝ) - 1099511627776)))
        = 2 * (P.b - 1099511627776) + nth w i * (P.b - 1099511627776) + nth r.MC i + nth r.MO i + (sumL (nthL r.MF i) : ℕ) := fun i hi => by
      have hi := mem_range.mp hi
      have := (key i hi).2.2.1
      rw [md i hi] at this ⊢
      rw [sumL_eq, this]
      push_cast
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [sum_congr rfl t]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]; ring
  rw [a1, a2, a3, a4]
  have e1 : ((Nat.add r.m0 (sumL r.m) : ℕ) : ℝ) = r.m0 + (sumL r.m : ℕ) := by show ((r.m0 + sumL r.m : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add d 1 : ℕ) : ℝ) = d + 1 := by show ((d + 1 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF) : ℕ) : ℝ) = (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    show ((sumL r.MC + sumL r.MO + sumLL r.MF : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (Nat.mul 2 d) (sumL w) : ℕ) : ℝ) = 2 * d + (sumL w : ℕ) := by show ((2 * d + sumL w : ℕ) : ℝ) = _; push_cast; ring
  have e5 : ((Nat.add (low (Nat.sub d 4)) (cnt low w) : ℕ) : ℝ) = low (d - 4) + (cnt low w : ℕ) := by show ((low (d - 4) + cnt low w : ℕ) : ℝ) = _; push_cast; ring
  have e6 : ((Nat.add (lowd (Nat.sub d 4)) (cnt lowd w) : ℕ) : ℝ) = lowd (d - 4) + (cnt lowd w : ℕ) := by show ((lowd (d - 4) + cnt lowd w : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  push_cast; ring

/-- **A star with its second ring**, `w` the degrees of the neighbours minus 4 -/
theorem ring_j (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {w : List ℕ} {s : ℕ} {t : Tr BoxK.Lr} (h : BoxK.ringOK P L w s t = true) {v u : Fin nv}
    (e : T.edge v u) (hw : Word T v u w) : (s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
  unfold BoxK.ringOK at h
  simp only [fast_force, and2_iff, all_iff] at h
  obtain ⟨h6, h⟩ := h
  rw [len_eq] at h6 h
  refine tree_ok (K := 16 * w.length) (X := XR T c0 R g v u) (fun a Z h i => lr_j G hq H h e hw (fun i hi => Nat.le_of_ble_eq_true (h6 i hi)) i) t _ h (full_ok _ fun p _ => ?_)
  have xe (i : ℕ) := H.r.rev (lk_edge H.r e i)
  unfold XR; split_ifs
  · exact H.x0 (lk_edge H.r e _)
  · exact H.x0 (lk_tri H.r e _).uy
  · exact H.x0 (lk_edge H.r (xe _) _)
  · exact H.x0 (lk_tri H.r (xe _) _).uy

theorem sg_j (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) {r : Sg} (h : sgOK P r = true) {v : Fin nv} (hv : (T.nbr v).card = r.n + 4) :
    (r.s : ℝ) ≤ st T (pcI T c0 R g P fun y => y = v) v := by
  unfold sgOK at h
  obtain ⟨h, k⟩ := and2_iff.mp h
  obtain ⟨a, h, ea⟩ := wt_ok h
  obtain ⟨o, h, eo⟩ := wt_ok h
  simp only [fast_force] at h
  rw [z0_eq, add_zero] at ea
  rw [z0_eq, zero_add] at eo
  have f := f4_ok G h
  rw [sd_eq ea, sd_eq eo, sd_eq ea, ed_rv, ed_bd (base_q B)] at f
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
  have e := mem_nbr.mp hu
  have := H.L_j (b := P.b) (an := P.an) e hv (fun _ k => pcI_one (I := fun y => y = v) H k rfl) (W := fun _ => ed r.E) (M := fun _ => (r.M : ℤ) - 1099511627776) rfl (fun _ _ => ed0 _)
    (fun i _ => H.face_ge (b := P.b) (an := P.an) (lk_tri H.r e i) f)
  rw [sum_const, card_range, nsmul_eq_mul] at this
  have k := score_ok k
  have hm : mark T v = if r.n + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hv]
  rw [hm, lw_eq'] at this
  refine le_trans ?_ this
  refine k.trans (le_of_eq ?_)
  have e1 : ((Nat.mul (Nat.add r.n 4) r.M : ℕ) : ℝ) = (r.n + 4) * r.M := by show (((r.n + 4) * r.M : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add r.n 4 : ℕ) : ℝ) = r.n + 4 := by show ((r.n + 4 : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2]; push_cast; ring

theorem ro_j (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) {r : Rw} (h : ringOK P r = true) {v u : Fin nv} (e : T.edge v u)
    (hw : Word T v u r.w) : (r.s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
  obtain ⟨hd, hw⟩ := hw
  unfold ringOK at h
  simp only [fast_force, and2_iff, all_iff, lenLL] at h
  rw [len_eq r.w, ← hd] at h
  set d := (T.nbr v).card with hdd
  obtain ⟨⟨d4, l1, l2, l3, l4⟩, hF, k⟩ := h
  have d4 : 4 ≤ d := Nat.le_of_ble_eq_true d4
  have l1 : lng r.m = d := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MC = d := Nat.eq_of_beq_eq_true l2
  have l3 : lng r.MO = d := Nat.eq_of_beq_eq_true l3
  have l4 : r.MF.length = d := Nat.eq_of_beq_eq_true l4
  have lw' : lng r.w = d := by rw [len_eq, hd]
  have hn (i : ℕ) : (T.nbr (lk T v u i)).card = nth r.w (i % d) + 4 := by
    rw [lk_mod H.r e i, nth_eq]; exact hw _ (by rw [← hd]; exact Nat.mod_lt _ (by omega))
  have F (i : ℕ) (hi : i < d) := hF i hi
  have md (i : ℕ) (hi : i < d) : i % d = i := Nat.mod_eq_of_lt hi
  have key : ∀ i < d, FB c0 P.e P.an (sd (((r.m0 : ℤ) - 1048576) + ((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth r.W (i % d))))
        (sd (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth r.Z (i % d))))
        (sd (((r.m0 : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth r.W ((i + 1) % d))))) false false false ((nth r.MC (i % d) : ℤ) - 1099511627776)
      ∧ FB c0 P.e P.an (sd (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth r.Z (i % d)))))
        (sd (((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth (nthL r.U (i % d)) (nth r.w (i % d)))))
        (sd (((nth r.m ((i + 1) % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth (nthL r.U ((i + 1) % d)) 0)))) false false true ((nth r.MO (i % d) : ℤ) - 1099511627776)
      ∧ lng (nthL r.MF (i % d)) = nth r.w (i % d)
      ∧ ∀ j < nth r.w (i % d), FB c0 P.e P.an (sd (((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (ed (nth (nthL r.U (i % d)) j))) (sd (0 - 2 * P.S) (0, (P.q : ℤ), 0))
        (sd (((nth r.m (i % d) : ℤ) - 1048576) - 2 * P.S) (Ed.rev (ed (nth (nthL r.U (i % d)) (j + 1))))) false true true ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776) := by
    intro i hi
    have h := F i hi
    unfold ringFace at h
    simp only [fast_force] at h
    rw [show Nat.mod (Nat.add i 1) d = (i + 1) % d from rfl] at h
    obtain ⟨a0, h, e0⟩ := wt_ok h
    obtain ⟨a1, h, e1⟩ := wt_ok h
    obtain ⟨a2, h, e2⟩ := wt_ok h
    obtain ⟨ax, h, ex⟩ := wt_ok h
    obtain ⟨ay, h, ey⟩ := wt_ok h
    obtain ⟨o, h, eo⟩ := wt_ok h
    simp only [and2_iff, all_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [z0_eq, add_zero] at ex ey
    rw [z0_eq, zero_add] at eo
    rw [md i hi]
    refine ⟨?_, ?_, Nat.eq_of_beq_eq_true h3, fun j hj => ?_⟩
    · have f := f0_ok G h1
      rw [sd_eq e0, sd_eq e1, sd_eq e2, ed_rv] at f
      exact f
    · have f := f2_ok G h2
      rw [sd_eq e1, sd_eq ex, sd_eq ey, ed_rv, ed_rv] at f
      exact f
    · have f := f4_ok G (h4 j hj)
      rw [sd_eq ex, sd_eq eo, sd_eq ex, ed_rv, ed_bd (base_q B)] at f
      exact f
  have := H.R_j (b := P.b) (an := P.an) e hdd.symm (n := fun i => nth r.w (i % d)) hn (fun _ _ k => pcI_rot H k) (fun _ k => (pcI_two (I := IR T v) (.inl rfl) (.inr k)).ge)
    (fun _ k => (pcI_two (I := IR T v) (.inr (H.r.rev (H.r.corner k).yx)) (.inr k)).ge) (fun _ k _ k' => pcI_one (I := IR T v) H k' (.inr k)) (m0 := (r.m0 : ℤ) - 1048576) (m := fun i => (nth r.m (i % d) : ℤ) - 1048576)
    (W := fun i => ed (nth r.W (i % d))) (Z := fun i => ed (nth r.Z (i % d))) (U := fun i j => ed (nth (nthL r.U (i % d)) j))
    (MC := fun i => (nth r.MC (i % d) : ℤ) - 1099511627776) (MO := fun i => (nth r.MO (i % d) : ℤ) - 1099511627776)
    (MF := fun i j => (nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776)
    (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ed0 _) (fun _ _ => ed0 _) (fun _ _ _ _ => ed0 _) 
    (fun i hi => H.face_ge (lk_tri H.r e i) (key i hi).1) (fun i hi => H.face_ge (opp H.r e (hn i)) (key i hi).2.1)
    (fun i hi j hj => H.face_ge (lk_tri H.r (H.r.rev (lk_edge H.r e i)) (2 + j)) ((key i hi).2.2.2 j hj))
  refine le_trans ?_ this
  have k := score_ok k
  refine k.trans (le_of_eq ?_)
  have hm : mark T v = if (d - 4) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [← hdd, Nat.sub_add_cancel d4]
  have hm' (i : ℕ) : mark T (lk T v u i) = if nth r.w (i % d) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hn i]
  have a1 : lw P.e P.an (mark T v) d = P.e * low (d - 4) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * lowd (d - 4) := by
    have := lw_eq' (P := P) (d - 4)
    rw [Nat.sub_add_cancel d4] at this
    rw [hm, Nat.sub_add_cancel d4]; exact this
  have a2 : ∑ i ∈ range d, lw P.e P.an (mark T (lk T v u i)) (nth r.w (i % d) + 4) = P.e * (cnt low r.w : ℕ) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * (cnt lowd r.w : ℕ) := by
    rw [cnt_eq, cnt_eq, lw']
    push_cast
    rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hm', lw_eq', md i (mem_range.mp hi)]
  have a3 : ∑ i ∈ range d, (((nth r.m (i % d) : ℤ) - 1048576 : ℤ) : ℝ) = (sumL r.m : ℕ) - 1048576 * d := by
    rw [sumL_eq, l1]; push_cast
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun i hi => by rw [md i (mem_range.mp hi)]]; ring
  have a4 : ∑ i ∈ range d, (((P.b : ℤ) : ℝ) + ((nth r.MC (i % d) : ℤ) - 1099511627776 : ℤ) + (((P.b : ℤ) : ℝ) + ((nth r.MO (i % d) : ℤ) - 1099511627776 : ℤ))
      + ∑ j ∈ range (nth r.w (i % d)), (((P.b : ℤ) : ℝ) + ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776 : ℤ)))
      = (2 * d + (sumL r.w : ℕ)) * (P.b - 1099511627776) + (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    rw [sumLL_eq, l4, sumL_eq r.w, lw', sumL_eq r.MC, l2, sumL_eq r.MO, l3]
    push_cast
    have t : ∀ i ∈ range d, ((P.b : ℝ) + ((nth r.MC (i % d) : ℝ) - 1099511627776) + ((P.b : ℝ) + ((nth r.MO (i % d) : ℝ) - 1099511627776))
        + ∑ j ∈ range (nth r.w (i % d)), ((P.b : ℝ) + ((nth (nthL r.MF (i % d)) j : ℝ) - 1099511627776)))
        = 2 * (P.b - 1099511627776) + nth r.w i * (P.b - 1099511627776) + nth r.MC i + nth r.MO i + (sumL (nthL r.MF i) : ℕ) := fun i hi => by
      have hi := mem_range.mp hi
      have := (key i hi).2.2.1
      rw [md i hi] at this ⊢
      rw [sumL_eq, this]
      push_cast
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [sum_congr rfl t]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]; ring
  rw [a1, a2, a3, a4]
  have e1 : ((Nat.add r.m0 (sumL r.m) : ℕ) : ℝ) = r.m0 + (sumL r.m : ℕ) := by show ((r.m0 + sumL r.m : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add d 1 : ℕ) : ℝ) = d + 1 := by show ((d + 1 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF) : ℕ) : ℝ) = (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    show ((sumL r.MC + sumL r.MO + sumLL r.MF : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (Nat.mul 2 d) (sumL r.w) : ℕ) : ℝ) = 2 * d + (sumL r.w : ℕ) := by show ((2 * d + sumL r.w : ℕ) : ℝ) = _; push_cast; ring
  have e5 : ((Nat.add (low (Nat.sub d 4)) (cnt low r.w) : ℕ) : ℝ) = low (d - 4) + (cnt low r.w : ℕ) := by show ((low (d - 4) + cnt low r.w : ℕ) : ℝ) = _; push_cast; ring
  have e6 : ((Nat.add (lowd (Nat.sub d 4)) (cnt lowd r.w) : ℕ) : ℝ) = lowd (d - 4) + (cnt lowd r.w : ℕ) := by show ((lowd (d - 4) + cnt lowd r.w : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  push_cast; ring


/-! ### Rows for all hulls -/
def SgJ (c0 : ℝ) (nv : ℕ) (P : Pm) (r : Sg) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  ∀ v, (T.nbr v).card = r.n + 4 → (r.s : ℝ) ≤ st T (pcI T c0 R g P fun y => y = v) v
def RwJ (c0 : ℝ) (nv : ℕ) (P : Pm) (r : Rw) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  ∀ v u, T.edge v u → Word T v u r.w → (r.s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v
theorem sgj_of (G : Good c0 m l P.L) (B : base P = true) {S : List Sg} (h : allL (sgOK P) S = true) : ∀ r ∈ S, SgJ c0 nv P r :=
  fun r hr _ _ _ _ H _ hv => sg_j G B H (allL_iff.mp h r hr) hv
theorem rwj_of (G : Good c0 m l P.L) (B : base P = true) {S : List Rw} (h : allL (ringOK P) S = true) : ∀ r ∈ S, RwJ c0 nv P r :=
  fun r hr _ _ _ _ H _ _ e hw => ro_j G B H (allL_iff.mp h r hr) e hw
section
variable {S b q e an : ℕ} {F : List Bk}
theorem sgbj (G : BoxK.Good c0 m l d L) (hq : q < 65536) {n s : ℕ} {t : BoxK.Tr BoxK.Ls} (h : BoxK.starOK ⟨[], S, b, q, e, an⟩ L n s t = true) : SgJ c0 nv ⟨F, S, b, q, e, an⟩ (sb n s) :=
  fun _ _ _ _ H _ hv => star_j (P := ⟨[], S, b, q, e, an⟩) G hq H h hv
theorem rwbj (G : BoxK.Good c0 m l d L) (hq : q < 65536) {w : List ℕ} {s : ℕ} {t : BoxK.Tr BoxK.Lr} (h : BoxK.ringOK ⟨[], S, b, q, e, an⟩ L w s t = true) : RwJ c0 nv ⟨F, S, b, q, e, an⟩ (rb w s) :=
  fun _ _ _ _ H _ _ e hw => ring_j (P := ⟨[], S, b, q, _, an⟩) G hq H h e hw
end

/-- **A bound for one word is a bound for all its turns, in both directions.** -/
theorem turn_j {s : ℝ} {w : List ℕ} {v u : Fin nv} (H : Hyp T c0 Y R g P.q P.e (mark T)) (h4 : ∀ v, 4 ≤ (T.nbr v).card) (C : ∀ v, Cost T (pcI T c0 R g P (IR T v)))
    (h : ∀ (T : Atlas nv) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) → ∀ v u, T.edge v u → Word T v u w → s ≤ Rs T (pcI T c0 R g P (IR T v)) v)
    (e : T.edge v u) {k : ℕ} (z : wd T v u = w.rotate k ∨ wd T v u = w.reverse.rotate k) : s ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
  have key : ∀ w' : List ℕ, wd T v u = w'.rotate k → ∃ u', T.edge v u' ∧ wd T v u' = w' := by
    intro w' z
    have l : w'.length = (T.nbr v).card := by rw [← wd_len v u, z, List.length_rotate]
    have p0 : 0 < (T.nbr v).card := by have := h4 v; omega
    refine ⟨lk T v u ((T.nbr v).card - k % (T.nbr v).card), lk_edge H.r e _, ?_⟩
    rw [wd_rotate H.r e, z, List.rotate_rotate, ← List.rotate_mod, ← l]
    have := Nat.mod_lt k (show 0 < w'.length by omega)
    have h0 : (k + (w'.length - k % w'.length)) % w'.length = 0 := by
      have a := Nat.mod_add_div k w'.length
      have b : k + (w'.length - k % w'.length) = w'.length * (k / w'.length + 1) := by rw [Nat.mul_add]; omega
      rw [b]; exact Nat.mul_mod_right _ _
    rw [h0, List.rotate_zero]
  rcases z with z | z
  · obtain ⟨u', e', z⟩ := key _ z
    exact h T R g H v u' e' (wd_word h4 z)
  · obtain ⟨u', e', z⟩ := key _ z
    -- the neighbour before `u'`
    have e2 := H.r.rev e'
    have t := (H.r.corner e2)
    have a : T.edge v (T.turn u' v) := t.uy
    have n : T.turn v (T.turn u' v) = u' := t.b.next
    have f := wd_flip H.r a
    rw [n, z, List.reverse_reverse] at f
    have := h (Wide.flip T) _ _ H.flip v _ a (wd_word (T := Wide.flip T) h4 f)
    rwa [show IR (Wide.flip T) v = IR T v from rfl, Rs_flip H.r (C v) (fun x u k => pcI_flip H k)] at this


/-- **Statement (1) for a table**: all numbers of the table `V` are lower bounds without the half refunds outside. The hypotheses are those of `vok_src` without the pairs. -/
theorem rowsJ (G : Good c0 m l P.L) (B : base P = true) {V : Vl} {S : List Sg} {W0 W1 W2 W3 : List (List Rw)} (hS : ∀ r ∈ S, SgJ c0 nv P r)
    (h0 : ∀ l ∈ W0, ∀ r ∈ l, RwJ c0 nv P r) (h1 : ∀ l ∈ W1, ∀ r ∈ l, RwJ c0 nv P r) (h2 : ∀ l ∈ W2, ∀ r ∈ l, RwJ c0 nv P r) (h3 : ∀ l ∈ W3, ∀ r ∈ l, RwJ c0 nv P r)
    (cS : covS V S = true) (k0 : covD V.R0 64 4 W0 = true) (k1 : covD V.R1 256 5 W1 = true) (k2 : covD V.R2 1024 6 W2 = true) (k3 : covD V.R3 4096 7 W3 = true) :
    RowsJ c0 nv P V := by
  intro T Y R g H reg
  have cl (v) : cd T v < 4 := by have := reg v; unfold cd; omega
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := reg v; unfold cd; omega
  have C (I : Fin nv → Prop) : Cost T (pcI T c0 R g P I) := ⟨fun _ _ k => pcI_rot H k, fun _ _ k => pcI_pos G B H k⟩
  refine ⟨fun x u k => pcI_pos G B H k, fun v => ?_, fun v u e => ?_⟩
  · obtain ⟨r, hr, h⟩ := exL_iff (all_iff.mp cS _ (cl v))
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have h1 : r.n = cd T v := Nat.eq_of_beq_eq_true h1
    have h2 : f64 V.L (cd T v) ≤ r.s := Nat.le_of_ble_eq_true h2
    exact (Nat.cast_le.mpr h2).trans (hS r hr T Y R g H v (by rw [ca, h1]))
  · have q (W : List (List Rw)) (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r) : ∀ l' ∈ W, ∀ r ∈ l', ∀ z, Turn z r.w → (z = wd T v u → (r.s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v) := by
      rintro l' hl r hr z ⟨k, hk⟩ rfl
      exact turn_j H (fun v => (reg v).1) (fun v => C _) (fun T' R' g' H' v' u' e' w => hW l' hl r hr T' _ R' g' H' v' u' e' w) e hk
    have z4 : ∀ a ∈ wd T v u, a < 4 := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact cl _
    have fin (t d : ℕ) (W : List (List Rw)) (hW : ∀ l ∈ W, ∀ r ∈ l, RwJ c0 nv P r) (dd : (T.nbr v).card = d) (h : covD t (4 ^ (d - 1)) d W = true) :
        (f40 t (cod (wd T v u)) : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v := by
      rcases covD_ok (Q := fun z s => z = wd T v u → (s : ℝ) ≤ Rs T (pcI T c0 R g P (IR T v)) v) (by have := reg v; omega) (q W hW) h (by rw [wd_len, dd]) z4 with h | ⟨s, hs, h⟩
      · rw [h, Nat.cast_zero, Rs_eq H.r (C _)]
        exact add_nonneg (st_nonneg (C _) v) (sum_nonneg fun x hx => sum_nonneg fun b hb => by
          split_ifs
          · exact (C _).pos _ _ (mem_nbr.mp hb)
          · exact le_rfl)
      · exact (Nat.cast_le.mpr hs).trans (h rfl)
    have hc := ca v
    have h4 := cl v
    obtain h | h | h | h : cd T v = 0 ∨ cd T v = 1 ∨ cd T v = 2 ∨ cd T v = 3 := by omega
    all_goals rw [h] at hc ⊢
    · exact fin _ 4 W0 h0 hc k0
    · exact fin _ 5 W1 h1 hc k1
    · exact fin _ 6 W2 h2 hc k2
    · exact fin _ 7 W3 h3 hc k3


end rows
end Tammes.Star
