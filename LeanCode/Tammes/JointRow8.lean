import Tammes.JointRow
import Tammes.CutJoint8

/-! # The prices of the stars for a triangulation with a vertex of degree 8 (worker C)

`rowsJ8`: as `rowsJ` of Tammes/JointRow.lean (worker E), for triangulations with degrees 4 to 8: a star of degree 8 has no price, and the rings are only those without a vertex of degree 8.
`bud_ok8`: the budget without the correction for low degrees. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open BoxK (fld Tr)
open CertK (InF and2_iff fast_force all_iff fld_lt)
variable {nv : ℕ} {T : Atlas nv}

/-- the form of `RowsJ` for degrees 4 to 8 -/
def RowsJ8 (c0 : ℝ) (nv : ℕ) (P : Pm) (V : Vl) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) → (∀ x u, T.edge x u → 0 ≤ pcI T c0 R g P (fun _ => False) x u) ∧ POk8 V T c0 R g P

section rows
variable {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {m : ℕ} {l d : List ℕ} {L : List BoxK.Bb}

/-- **Statement (1) for a table**, for triangulations with vertices of degree 8: the hypotheses of `rowsJ`, and no price for a star of degree 8 -/
theorem rowsJ8 (G : Good c0 m l P.L) (B : base P = true) {V : Vl} {S : List Sg} {W0 W1 W2 W3 : List (List Rw)} (hS : ∀ r ∈ S, SgJ c0 nv P r)
    (h0 : ∀ l ∈ W0, ∀ r ∈ l, RwJ c0 nv P r) (h1 : ∀ l ∈ W1, ∀ r ∈ l, RwJ c0 nv P r) (h2 : ∀ l ∈ W2, ∀ r ∈ l, RwJ c0 nv P r) (h3 : ∀ l ∈ W3, ∀ r ∈ l, RwJ c0 nv P r)
    (cS : covS V S = true) (k0 : covD V.R0 64 4 W0 = true) (k1 : covD V.R1 256 5 W1 = true) (k2 : covD V.R2 1024 6 W2 = true) (k3 : covD V.R3 4096 7 W3 = true)
    (z8 : f64 V.L 4 = 0) : RowsJ8 c0 nv P V := by
  intro T Y R g H reg
  have cl (v) (l : (T.nbr v).card ≤ 7) : cd T v < 4 := by have := reg v; unfold cd; omega
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := reg v; unfold cd; omega
  have C (I : Fin nv → Prop) : Cost T (pcI T c0 R g P I) := ⟨fun _ _ k => pcI_rot H k, fun _ _ k => pcI_pos G B H k⟩
  refine ⟨fun x u k => pcI_pos G B H k, fun v => ?_, fun v u e l7 n7 => ?_⟩
  · rcases Nat.lt_or_ge 7 (T.nbr v).card with l7 | l7
    · have e : (T.nbr v).card = 8 := le_antisymm (reg v).2 l7
      rw [e, show 8 - 4 = 4 from rfl, z8, Nat.cast_zero]
      exact st_nonneg (C _) v
    show (f64 V.L (cd T v) : ℝ) ≤ _
    obtain ⟨r, hr, h⟩ := exL_iff (all_iff.mp cS _ (cl v l7))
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
      exact cl _ (n7 _ (lk_edge H.r e i))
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
    have h4 := cl v l7
    obtain h | h | h | h : cd T v = 0 ∨ cd T v = 1 ∨ cd T v = 2 ∨ cd T v = 3 := by omega
    all_goals rw [h] at hc ⊢
    · exact fin _ 4 W0 h0 hc k0
    · exact fin _ 5 W1 h1 hc k1
    · exact fin _ 6 W2 h2 hc k2
    · exact fin _ 7 W3 h3 hc k3

/-- **The budget**, if there is no correction for low degrees -/
theorem bud_ok8 (H : Hyp T c0 Y R g P.q P.e (mark T)) (e0 : P.e = 0) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (n2 : 2 ≤ nv) {B : ℕ}
    (h : bud P nv 0 0 B = true) : ds T (pc T c0 R g P) ≤ 3 * B := by
  unfold bud at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨-, h2⟩ := h
  have h2 : 411774832291321479168 * (P.S * nv - P.e * (0 + 0)) + 1000000000000000 * (P.e * P.an * (4 * 0 + 5 * 0)) ≤ 1000000000000000 * (B + P.b * (2 * nv - 4)) := Nat.le_of_ble_eq_true h2
  rw [e0] at h2
  simp only [zero_mul, Nat.sub_zero, mul_zero, add_zero] at h2
  have h2 := (Nat.cast_le (α := ℝ)).mpr h2
  push_cast [Nat.cast_sub (show 4 ≤ 2 * nv by omega)] at h2
  have dg : (∑ v, ((T.nbr v).card : ℝ)) + 12 = 6 * nv := by exact_mod_cast dg
  have s := H.sum (S := P.S) (b := P.b) (an := P.an)
  have s : ds T (pc T c0 R g P) = _ := s
  rw [s, e0]
  have p2 := Real.pi_lt_d20
  have k := mul_le_mul_of_nonneg_left (show 1000000000000000 * (2 * (2 ^ 16 * Real.pi)) ≤ (411774832291321479168 : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) (P.S * nv))
  push_cast at k ⊢
  have dg' : (∑ v, ((T.nbr v).card : ℝ)) = 6 * nv - 12 := by linarith
  rw [dg']
  simp only [zero_mul]
  linarith
end rows
end Tammes.Star
