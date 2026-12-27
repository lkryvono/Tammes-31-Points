import Tammes.TayAnc

/-! # The anchor: the points, and the angle sums (worker B) -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.Cub
open Tammes.TayK Tammes.Loc
open scoped RealInnerProductSpace

/-! ## The points -/
def aP (P v : ℕ) : V := !₂[(XZ P v : ℝ) / nZ P v, (YZ P v : ℝ) / nZ P v, (ZZ P v : ℝ) / nZ P v]
theorem aP_0 (P v : ℕ) : aP P v 0 = (XZ P v : ℝ) / nZ P v := rfl
theorem aP_1 (P v : ℕ) : aP P v 1 = (YZ P v : ℝ) / nZ P v := rfl
theorem aP_2 (P v : ℕ) : aP P v 2 = (ZZ P v : ℝ) / nZ P v := rfl
theorem nR_pos (P v : ℕ) : (0:ℝ) < nZ P v := by exact_mod_cast nZ_pos P v
theorem aP_inner (P i j : ℕ) : ⟪aP P i, aP P j⟫ = (IZ P i j : ℝ) / (nZ P i * nZ P j) := by
  have h1 := (nR_pos P i).ne'; have h2 := (nR_pos P j).ne'
  rw [inner3, aP_0, aP_0, aP_1, aP_1, aP_2, aP_2]
  unfold IZ; push_cast; field_simp
theorem aP_norm (P v : ℕ) : ‖aP P v‖ = 1 := by
  have h1 := (nR_pos P v).ne'
  have e : IZ P v v = nZ P v * nZ P v := by
    have s : sZ P v ^ 2 = 1 := by rcases sZ_sq P v with h | h <;> rw [h] <;> norm_num
    have : IZ P v v = (2 ^ 57) ^ 2 * qZ P v + sZ P v ^ 2 * (2 ^ 112 - qZ P v) ^ 2 := by unfold IZ XZ YZ ZZ qZ; ring
    rw [this, s]; unfold nZ; ring
  have k : ‖aP P v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, aP_inner, e]; push_cast; field_simp
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, k, one_pow]
theorem aP_det (P i j k : ℕ) : det3 (aP P i) (aP P j) (aP P k) = (dZ P i j k : ℝ) / (nZ P i * nZ P j * nZ P k) := by
  have h1 := (nR_pos P i).ne'; have h2 := (nR_pos P j).ne'; have h3 := (nR_pos P k).ne'
  unfold det3; simp only [aP_0, aP_1, aP_2]
  unfold dZ; push_cast; field_simp; ring

/-! ## Class of an angle -/
open Classical in
/-- the class of a corner `(v, p, q)` -/
def kT (Y : ℕ → V) (T : Loc.K.T3) : ℕ :=
  if 0 < (⟪Y T.2.1, Y T.2.2⟫ - ⟪Y T.1, Y T.2.1⟫ * ⟪Y T.1, Y T.2.2⟫) / √((1 - ⟪Y T.1, Y T.2.1⟫ ^ 2) * (1 - ⟪Y T.1, Y T.2.2⟫ ^ 2)) then 3
  else if -(1 / 2) < (⟪Y T.2.1, Y T.2.2⟫ - ⟪Y T.1, Y T.2.1⟫ * ⟪Y T.1, Y T.2.2⟫) / √((1 - ⟪Y T.1, Y T.2.1⟫ ^ 2) * (1 - ⟪Y T.1, Y T.2.2⟫ ^ 2)) then 4 else 6
theorem kT_or (Y : ℕ → V) (T : Loc.K.T3) :
    (kT Y T = 3 ∧ 0 < (⟪Y T.2.1, Y T.2.2⟫ - ⟪Y T.1, Y T.2.1⟫ * ⟪Y T.1, Y T.2.2⟫) / √((1 - ⟪Y T.1, Y T.2.1⟫ ^ 2) * (1 - ⟪Y T.1, Y T.2.2⟫ ^ 2))) ∨
    (kT Y T = 4 ∧ -(1 / 2) < (⟪Y T.2.1, Y T.2.2⟫ - ⟪Y T.1, Y T.2.1⟫ * ⟪Y T.1, Y T.2.2⟫) / √((1 - ⟪Y T.1, Y T.2.1⟫ ^ 2) * (1 - ⟪Y T.1, Y T.2.2⟫ ^ 2))) ∨ kT Y T = 6 := by
  unfold kT; split
  · exact .inl ⟨rfl, by assumption⟩
  · split
    · exact .inr (.inl ⟨rfl, by assumption⟩)
    · exact .inr (.inr rfl)

theorem kC_le {A B C : ℕ} {a b c : ℝ} (hA : |2 ^ 56 * a - A| ≤ 1) (hB : |2 ^ 56 * b - B| ≤ 1) (hC : |2 ^ 56 * c - C| ≤ 1) (hy : 0 < (1 - b ^ 2) * (1 - c ^ 2)) :
    (0 < (a - b * c) / √((1 - b ^ 2) * (1 - c ^ 2)) ∧ 3 ≤ kC A B C) ∨ (-(1 / 2) < (a - b * c) / √((1 - b ^ 2) * (1 - c ^ 2)) ∧ 4 ≤ kC A B C) ∨ 6 ≤ kC A B C := by
  have E0 : (0:ℝ) < 2 ^ 56 := by positivity
  have sy := Real.sqrt_pos.mpr hy
  have sq := Real.sq_sqrt hy.le
  have B0 : (0:ℝ) ≤ B := Nat.cast_nonneg _
  have C0 : (0:ℝ) ≤ C := Nat.cast_nonneg _
  have b1 : |2 ^ 56 * b| ≤ (B:ℝ) + 1 := by rw [abs_le] at hB ⊢; constructor <;> linarith [hB.1, hB.2]
  have c1 : |2 ^ 56 * c| ≤ (C:ℝ) + 1 := by rw [abs_le] at hC ⊢; constructor <;> linarith [hC.1, hC.2]
  have bc : (2 ^ 56 * b) * (2 ^ 56 * c) ≤ ((B:ℝ) + 1) * (C + 1) := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul b1 c1 (abs_nonneg _) (by linarith))
  have a1 := (abs_le.mp hA).1
  have eB : cB B C = (B + 1) * (C + 1) + 2 ^ 56 := rfl
  have key : (2 ^ 56) ^ 2 * (b * c - a) ≤ (cB B C : ℝ) - 2 ^ 56 * A := by
    have eB' : (cB B C : ℝ) = (B + 1) * (C + 1) + 2 ^ 56 := by rw [eB, Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    have e1 : ((2:ℝ) ^ 56) ^ 2 * (b * c - a) = (2 ^ 56 * b) * (2 ^ 56 * c) - 2 ^ 56 * (2 ^ 56 * a) := by ring
    have e2 := mul_le_mul_of_nonneg_left a1 E0.le
    rw [eB', e1]; linarith
  unfold kC
  rcases k3_or (Nat.blt (cB B C) (Nat.mul (Nat.pow 2 56) A)) (Nat.blt (Nat.mul 4 (Nat.mul (cT A B C) (cT A B C))) (Nat.mul (cR' B) (cR' C))) with ⟨h1, k⟩ | ⟨h2, k⟩ | k
  · refine .inl ⟨div_pos ?_ sy, k.ge⟩
    have h1 : cB B C < 2 ^ 56 * A := Nat.le_of_ble_eq_true h1
    have h1' : (cB B C : ℝ) < 2 ^ 56 * A := by exact_mod_cast h1
    have : (0:ℝ) < (2 ^ 56) ^ 2 * (a - b * c) := by linarith
    exact pos_of_mul_pos_right this (by positivity)
  · refine .inr (.inl ⟨?_, k.ge⟩)
    clear k
    · skip
      have h2 : 4 * (cT A B C * cT A B C) < cR' B * cR' C := Nat.le_of_ble_eq_true h2
      have t0 : (cB B C : ℝ) - 2 ^ 56 * A ≤ cT A B C := by
        have : cB B C ≤ cT A B C + 2 ^ 56 * A := by rw [show cT A B C = cB B C - 2 ^ 56 * A from rfl]; exact Nat.le_add_of_sub_le (le_refl _)
        have : (cB B C : ℝ) ≤ cT A B C + 2 ^ 56 * A := by exact_mod_cast this
        linarith
      have r : ∀ {B : ℕ} {b : ℝ}, |2 ^ 56 * b| ≤ (B:ℝ) + 1 → 0 < cR' B → (cR' B : ℝ) ≤ (2 ^ 56) ^ 2 * (1 - b ^ 2) := fun {B b} h p => by
        have e : cR' B = 2 ^ 112 - (B + 1) * (B + 1) := rfl
        rw [e] at p ⊢
        have hs := mul_self_le_mul_self (abs_nonneg _) h
        rw [abs_mul_abs_self] at hs
        have e' : ((2:ℝ) ^ 56) ^ 2 * (1 - b ^ 2) = 2 ^ 112 - (2 ^ 56 * b) * (2 ^ 56 * b) := by ring
        rw [Nat.cast_sub (Nat.sub_pos_iff_lt.mp p).le, e', Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]; linarith
      have p : 0 < cR' B * cR' C := (Nat.zero_le _).trans_lt h2
      have pB := Nat.pos_of_mul_pos_right p
      have pC := Nat.pos_of_mul_pos_left p
      have rB := r b1 pB; have rC := r c1 pC
      have h2' : 4 * ((cT A B C : ℝ) * cT A B C) < cR' B * cR' C := by exact_mod_cast h2
      rw [lt_div_iff₀ sy]
      by_contra k; push Not at k
      have w0 : 0 < b * c - a := by linarith
      have m0 : √((1 - b ^ 2) * (1 - c ^ 2)) ≤ 2 * (b * c - a) := by linarith
      have F0 : (0:ℝ) < (2 ^ 56) ^ 2 := by positivity
      have w1 : (2 ^ 56) ^ 2 * (b * c - a) ≤ cT A B C := key.trans t0
      clear key h2 a1 eB t0 hA hB hC bc b1 c1 E0 r
      generalize ((2:ℝ) ^ 56) ^ 2 = F at *
      generalize b * c - a = w at *
      have m1 : (cR' B : ℝ) * cR' C ≤ (F * (1 - b ^ 2)) * (F * (1 - c ^ 2)) := mul_le_mul rB rC (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans rB)
      have m2 := mul_self_le_mul_self (mul_pos F0 w0).le w1
      have m3 : √((1 - b ^ 2) * (1 - c ^ 2)) ≤ 2 * w := m0
      have m4 := mul_self_le_mul_self sy.le m3
      have m5 := mul_le_mul_of_nonneg_left m4 (mul_pos F0 F0).le
      rw [← pow_two (√_), sq] at m5
      have i1 : F * F * ((1 - b ^ 2) * (1 - c ^ 2)) = (F * (1 - b ^ 2)) * (F * (1 - c ^ 2)) := by ring
      have i2 : F * F * (2 * w * (2 * w)) = 4 * (F * w * (F * w)) := by ring
      linarith
  · exact .inr (.inr k.ge)

theorem kT_le {Y : ℕ → V} (hY : ∀ i, ‖Y i‖ = 1) {A B C v p q : ℕ} (hd : det3 (Y v) (Y p) (Y q) ≠ 0) (hA : |2 ^ 56 * ⟪Y p, Y q⟫ - A| ≤ 1) (hB : |2 ^ 56 * ⟪Y v, Y p⟫ - B| ≤ 1) (hC : |2 ^ 56 * ⟪Y v, Y q⟫ - C| ≤ 1) :
    kT Y (v, p, q) ≤ kC A B C := by
  have ds : det3 (Y v) (Y p) (Y q) ^ 2 = 1 - ⟪Y v, Y p⟫ ^ 2 - ⟪Y v, Y q⟫ ^ 2 - ⟪Y p, Y q⟫ ^ 2 + 2 * ⟪Y v, Y p⟫ * ⟪Y v, Y q⟫ * ⟪Y p, Y q⟫ := PhysicalFace.oriented_sq _ _ _ (hY _) (hY _) (hY _)
  have dp := pow_pos (abs_pos.mpr hd) 2
  rw [sq_abs, ds] at dp
  have le : ∀ i j, ⟪Y i, Y j⟫ ^ 2 ≤ 1 := fun i j => by
    have := abs_real_inner_le_norm (Y i) (Y j)
    rw [hY, hY, one_mul] at this
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have hy : 0 < (1 - ⟪Y v, Y p⟫ ^ 2) * (1 - ⟪Y v, Y q⟫ ^ 2) := by nlinarith [sq_nonneg (⟪Y p, Y q⟫ - ⟪Y v, Y p⟫ * ⟪Y v, Y q⟫)]
  have k := kC_le hA hB hC hy
  unfold kT
  dsimp only
  rcases k with ⟨h, k⟩ | ⟨h, k⟩ | k
  · rw [if_pos h]; exact k
  · split
    · omega
    · first | exact k | (rw [if_pos h]; exact k)
  · split
    · omega
    · split <;> omega

/-! ## The map -/
/-- the three corners of a face -/
def cor (f : Fc) : List Loc.K.T3 := Loc.K.rot3 (f.v0, f.v1, f.v2)
/-- **static data for the anchors of a map**: edges, and for each vertex `v` one closed chain `(v, u, l)` of its neighbours -/
structure Ring (nv : ℕ) (fs : List Fc) (es : List (ℕ × ℕ)) (ch : List (ℕ × ℕ × List ℕ)) : Prop where
  e : Edg nv fs es
  l : ∀ f ∈ fs, ∀ o < 3, f.e o < es.length
  c : (ch.flatMap fun c => (arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : Loc.K.T3)).Perm (fs.flatMap cor)
  v : ch.map Prod.fst = List.range nv
  n : 18 * fs.length < 2 ^ 16

theorem fL_iff {P s : ℕ} : ∀ {fs : List Fc}, fL P s fs = true → ∀ f ∈ fs, tD P s f.v0 f.v1 f.v2 = true
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (tD P s a.v0 a.v1 a.v2) (fL P s l) = true from h)
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [h1, fL_iff h2 x hx]
theorem eL_iff {P an : ℕ} : ∀ {es : List (ℕ × ℕ)} {k : ℕ}, eL P an es k = true → ∀ i < es.length, tE P (es.getD i (0, 0)).1 (es.getD i (0, 0)).2 (f6e an (k + i)) = true
  | [], _, _, i, hi => by simp at hi
  | a :: l, k, h, i, hi => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (tE P a.1 a.2 (f6e an k)) (eL P an l (k + 1)) = true from h)
    rcases i with _ | i
    · exact h1
    · have := eL_iff h2 i (by simpa using hi)
      rw [show k + 1 + i = k + (i + 1) by ring] at this; exact this
theorem vL_iff {q : ℕ} : ∀ {nv : ℕ}, vL q nv = true → ∀ v < nv, dg 16 q v ≤ 24
  | 0, _, v, hv => by omega
  | n + 1, h, v, hv => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (Nat.ble (Nat.land (Nat.shiftRight q (Nat.mul 16 n)) 65535) 24) (vL q n) = true from h)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | rfl
    · exact vL_iff h2 v h
    · have h1 := Nat.le_of_ble_eq_true h1
      have e : Nat.land (Nat.shiftRight q (Nat.mul 16 v)) 65535 = dg 16 q v := by unfold dg; rw [← shr_eq]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
      rwa [e] at h1

theorem kC_6 (A B C : ℕ) : kC A B C ≤ 6 := by
  unfold kC; exact k3_6 _ _
/-- the classes of a face at the vertex `v` -/
def ccA (an : ℕ) (f : Fc) (v : ℕ) : ℕ := (if v = f.v0 then kC (f6e an f.a) (f6e an f.b) (f6e an f.c) else 0)
  + ((if v = f.v1 then kC (f6e an f.b) (f6e an f.c) (f6e an f.a) else 0) + (if v = f.v2 then kC (f6e an f.c) (f6e an f.a) (f6e an f.b) else 0))
theorem ccA_le (an : ℕ) (f : Fc) (v : ℕ) : ccA an f v ≤ 18 := by
  have h1 := kC_6 (f6e an f.a) (f6e an f.b) (f6e an f.c); have h2 := kC_6 (f6e an f.b) (f6e an f.c) (f6e an f.a); have h3 := kC_6 (f6e an f.c) (f6e an f.a) (f6e an f.b)
  unfold ccA; split_ifs <;> omega
theorem shl_P {nv k v0 : ℕ} (h : v0 < nv) : Nat.shiftLeft k (Nat.mul 16 v0) = TayK.P 16 nv fun v => if v = v0 then k else 0 := by
  rw [show Nat.shiftLeft k (Nat.mul 16 v0) = k * 2 ^ (16 * v0) from Nat.shiftLeft_eq _ _]
  unfold TayK.P; simp only [ite_mul, zero_mul]; rw [Finset.sum_ite_eq', if_pos (Finset.mem_range.mpr h)]
theorem cntL_P {nv an : ℕ} : ∀ {fs : List Fc}, (∀ f ∈ fs, f.v0 < nv ∧ f.v1 < nv ∧ f.v2 < nv) → cntL an fs = TayK.P 16 nv fun v => (fs.map fun f => ccA an f v).sum
  | [], _ => by simp [cntL, TayK.P]
  | f :: l, h => by
    obtain ⟨h0, h1, h2⟩ := h f List.mem_cons_self
    have e : cntL an (f :: l) = cnt1 an f + cntL an l := rfl
    have e1 : cnt1 an f = TayK.P 16 nv (ccA an f) := by
      unfold cnt1; rw [shl_P h0, shl_P h1, shl_P h2, Nat.add_eq, Nat.add_eq, P_add, P_add]; rfl
    rw [e, e1, cntL_P fun f hf => h f (List.mem_cons_of_mem _ hf), P_add]; rfl

theorem sum_flat {α β : Type*} (h : α → List β) (g : β → ℕ) : ∀ L : List α, ((L.flatMap h).map g).sum = (L.map fun c => ((h c).map g).sum).sum
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flat h g L, List.map_cons, List.sum_cons]
theorem sum_flatR {α β : Type*} (h : α → List β) (g : β → ℝ) : ∀ L : List α, ((L.flatMap h).map g).sum = (L.map fun c => ((h c).map g).sum).sum
  | [] => rfl
  | a :: L => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flatR h g L, List.map_cons, List.sum_cons]

theorem f6_lt {an i : ℕ} : f6e an i < 2 ^ 64 := Nat.lt_of_le_of_lt Nat.and_le_right (by norm_num)
theorem range_sum (g : ℕ → ℝ) : ∀ n : ℕ, ((List.range n).map g).sum = ∑ v ∈ Finset.range n, g v
  | 0 => rfl
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, range_sum g n, Finset.sum_range_succ]; simp

section
variable {nv : ℕ} {fs : List Fc} {es : List (ℕ × ℕ)} {ch : List (ℕ × ℕ × List ℕ)} (R : Ring nv fs es ch) {Y : ℕ → V} (nY : ∀ i, ‖Y i‖ = 1)
include R nY
/-- the classes at a vertex have the sum at most 24 -/
theorem ring_cnt {an : ℕ} (d : ∀ f ∈ fs, det3 (Y f.v0) (Y f.v1) (Y f.v2) ≠ 0)
    (pf : ∀ f ∈ fs, |2 ^ 56 * ⟪Y f.v1, Y f.v2⟫ - f6e an f.a| ≤ 1 ∧ |2 ^ 56 * ⟪Y f.v2, Y f.v0⟫ - f6e an f.b| ≤ 1 ∧ |2 ^ 56 * ⟪Y f.v0, Y f.v1⟫ - f6e an f.c| ≤ 1) (k4 : vL (cntL an fs) nv = true) :
    ∀ v < nv, ((fs.flatMap cor).map fun T => if T.1 = v then kT Y T else 0).sum ≤ 24 := by
  have rt : ∀ a b c : V, det3 b c a = det3 a b c := fun a b c => by unfold det3; ring
  intro v hv
  refine le_trans ?_ (vL_iff k4 v hv)
  have lt : ∀ v < nv, (fs.map fun f => ccA an f v).sum < 2 ^ 16 := fun v _ => lt_of_le_of_lt (by
    have := List.sum_le_card_nsmul (fs.map fun f => ccA an f v) 18 fun x hx => by obtain ⟨f, -, rfl⟩ := List.mem_map.mp hx; exact ccA_le an f v
    rw [List.length_map, smul_eq_mul, mul_comm] at this; exact this) R.n
  rw [cntL_P fun f hf => (R.e f hf).1, dg_P lt v hv, sum_flat]
  refine List.sum_le_sum fun f hf => ?_
  obtain ⟨pa, pb, pc⟩ := pf f hf
  have d0 := d f hf
  have d1 : det3 (Y f.v1) (Y f.v2) (Y f.v0) ≠ 0 := by rw [rt]; exact d0
  have d2 : det3 (Y f.v2) (Y f.v0) (Y f.v1) ≠ 0 := by rw [← rt]; exact d0
  have sw : ∀ {p q A : ℕ}, |2 ^ 56 * ⟪Y p, Y q⟫ - A| ≤ 1 → |2 ^ 56 * ⟪Y q, Y p⟫ - A| ≤ 1 := fun h => by rwa [real_inner_comm] at h
  have cm : ∀ A B C : ℕ, kC A B C = kC A C B := fun A B C => by
    have e1 : cB B C = cB C B := by show (B + 1) * (C + 1) + 2 ^ 56 = (C + 1) * (B + 1) + 2 ^ 56; rw [mul_comm]
    unfold kC cT; rw [e1, show Nat.mul (cR' B) (cR' C) = Nat.mul (cR' C) (cR' B) from Nat.mul_comm _ _]
  have q0 := kT_le nY d0 pa pc (sw pb)
  have q1 := kT_le nY d1 pb pa (sw pc)
  have q2 := kT_le nY d2 pc pb (sw pa)
  rw [cm] at q0 q1 q2
  unfold cor Loc.K.rot3 ccA
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have im : ∀ {a b x y : ℕ}, x ≤ y → (if a = b then x else 0) ≤ if b = a then y else 0 := fun {a b x y} h => by
    by_cases e : a = b
    · rw [if_pos e, if_pos e.symm]; exact h
    · rw [if_neg e]; exact Nat.zero_le _
  exact add_le_add (im q0) (add_le_add (im q1) (im q2))
/-- **the angle sums** -/
theorem ring_sum {e : ℝ} (he : e = 1 ∨ e = -1) (o : ∀ f ∈ fs, 0 < e * det3 (Y f.v0) (Y f.v1) (Y f.v2)) (cnt : ∀ v < nv, ((fs.flatMap cor).map fun T => if T.1 = v then kT Y T else 0).sum ≤ 24) :
    AngS nv fs (xe es Y) := by
  have rt : ∀ a b c : V, det3 b c a = det3 a b c := fun a b c => by unfold det3; ring
  have oT : ∀ T ∈ fs.flatMap cor, 0 < e * det3 (Y T.1) (Y T.2.1) (Y T.2.2) := fun T hT => by
    obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hT
    have := o f hf
    simp only [cor, Loc.K.rot3, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl
    · exact this
    · dsimp only; rw [rt]; exact this
    · dsimp only; rw [← rt]; exact this
  have vm : ∀ c ∈ ch, c.1 < nv := fun c hc => by
    have : c.1 ∈ ch.map Prod.fst := List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [R.v] at this; exact List.mem_range.mp this
  have ang : ∀ c ∈ ch, ((arcs c.2.1 c.2.1 c.2.2).map fun p => angle ⟪Y p.1, Y p.2⟫ ⟪Y c.1, Y p.1⟫ ⟪Y c.1, Y p.2⟫).sum = 2 * Real.pi := fun c hc => by
    refine angle_sum_w nY he c.1 c.2.1 c.2.2 (fun p => kT Y (c.1, p)) ?_ fun p hp => ?_
    · refine le_trans ?_ (cnt c.1 (vm c hc))
      rw [← (R.c.map _).sum_eq, sum_flat]
      refine le_trans (le_of_eq ?_) (List.single_le_sum (fun x _ => Nat.zero_le x) _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
      rw [List.map_map]
      exact congrArg List.sum (List.map_congr_left fun p _ => by simp)
    · have g : ((c.1, p) : Loc.K.T3) ∈ fs.flatMap cor := R.c.subset (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
      have h1 := oT _ g; have h2 := kT_or Y (c.1, p)
      dsimp only at h1 h2 ⊢; exact ⟨h1, h2⟩
  intro w
  have e1 : ∀ f ∈ fs, Om3 (fun r => w (f.v r)) (fun o => xe es Y (f.e o)) = ((cor f).map fun T => (w T.1 : ℝ) * angle ⟪Y T.2.1, Y T.2.2⟫ ⟪Y T.1, Y T.2.1⟫ ⟪Y T.1, Y T.2.2⟫).sum := fun f hf => by
    obtain ⟨xa, xb, xc⟩ := R.e.x Y hf
    unfold Om3 Tay.Om cor Loc.K.rot3
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fc.v, Fc.e, ed3]
    rw [xa, xb, xc, real_inner_comm (Y f.v2) (Y f.v0), real_inner_comm (Y f.v0) (Y f.v1), real_inner_comm (Y f.v1) (Y f.v2)]
    ring
  rw [List.map_congr_left e1, ← sum_flatR, ← (R.c.map _).sum_eq, sum_flatR]
  have e2 : ∀ c ∈ ch, (((arcs c.2.1 c.2.1 c.2.2).map fun p => ((c.1, p) : Loc.K.T3)).map fun T => (w T.1 : ℝ) * angle ⟪Y T.2.1, Y T.2.2⟫ ⟪Y T.1, Y T.2.1⟫ ⟪Y T.1, Y T.2.2⟫).sum = 2 * Real.pi * (w c.1 : ℝ) := fun c hc => by
    rw [List.map_map, mul_comm, ← ang c hc, ← List.sum_map_mul_left]; rfl
  rw [List.map_congr_left e2, List.sum_map_mul_left]
  congr 1
  rw [show (ch.map fun c => (w c.1 : ℝ)) = (ch.map Prod.fst).map fun v => (w v : ℝ) by rw [List.map_map]; rfl, R.v]
  exact range_sum _ _

end

/-- **The check of an anchor is correct.** -/
theorem anc_of {M : Map} {es : List (ℕ × ℕ)} {ch : List (ℕ × ℕ × List ℕ)} (R : Ring M.nv M.fs es ch) {P s an : ℕ} (k : ancB M.nv M.fs es P s an = true) : Anc M an := by
  obtain ⟨k1, k⟩ := nd_iff.mp k; obtain ⟨k2, k⟩ := nd_iff.mp k; obtain ⟨k3, k4⟩ := nd_iff.mp k
  have k1 : s ≤ 1 := Nat.le_of_ble_eq_true k1
  have nY := aP_norm P
  have he : (1 - 2 * (s:ℝ)) = 1 ∨ (1 - 2 * (s:ℝ)) = -1 := by interval_cases s <;> norm_num
  -- products
  have pr : ∀ i < es.length, |2 ^ 56 * xe es (aP P) i - f6e an i| ≤ 1 := fun i hi => by
    have t : |2 ^ 56 * IZ P (es.getD i (0, 0)).1 (es.getD i (0, 0)).2 - ((f6e an i : ℕ) : ℤ) * (nZ P (es.getD i (0, 0)).1 * nZ P (es.getD i (0, 0)).2)| ≤ nZ P (es.getD i (0, 0)).1 * nZ P (es.getD i (0, 0)).2 := tE_z f6_lt (by have := eL_iff k3 i hi; rwa [Nat.zero_add] at this)
    have n1 := nR_pos P (es.getD i (0, 0)).1; have n2 := nR_pos P (es.getD i (0, 0)).2
    unfold xe; rw [aP_inner]
    generalize (es.getD i (0, 0)).1 = p at *; generalize (es.getD i (0, 0)).2 = q at *
    have t' : |2 ^ 56 * (IZ P p q : ℝ) - ((f6e an i : ℕ) : ℝ) * ((nZ P p : ℝ) * (nZ P q : ℝ))| ≤ (nZ P p : ℝ) * (nZ P q : ℝ) := by exact_mod_cast t
    have n3 := mul_pos n1 n2
    have e : 2 ^ 56 * ((IZ P p q : ℝ) / ((nZ P p : ℝ) * (nZ P q : ℝ))) - ((f6e an i : ℕ) : ℝ) = (2 ^ 56 * (IZ P p q : ℝ) - ((f6e an i : ℕ) : ℝ) * ((nZ P p : ℝ) * (nZ P q : ℝ))) / ((nZ P p : ℝ) * (nZ P q : ℝ)) := by field_simp
    rw [e, abs_div, abs_of_pos n3, div_le_one n3]; exact t'
  have pf : ∀ f ∈ M.fs, |2 ^ 56 * ⟪aP P f.v1, aP P f.v2⟫ - f6e an f.a| ≤ 1 ∧ |2 ^ 56 * ⟪aP P f.v2, aP P f.v0⟫ - f6e an f.b| ≤ 1 ∧ |2 ^ 56 * ⟪aP P f.v0, aP P f.v1⟫ - f6e an f.c| ≤ 1 := fun f hf => by
    obtain ⟨xa, xb, xc⟩ := R.e.x (aP P) hf
    have a := pr f.a (R.l f hf 0 (by norm_num)); have b := pr f.b (R.l f hf 1 (by norm_num)); have c := pr f.c (R.l f hf 2 (by norm_num))
    rw [xa] at a; rw [xb] at b; rw [xc] at c; exact ⟨a, b, c⟩
  -- orientation
  have o : ∀ f ∈ M.fs, 0 < (1 - 2 * (s:ℝ)) * det3 (aP P f.v0) (aP P f.v1) (aP P f.v2) := fun f hf => by
    have t := tD_z k1 (fL_iff k2 f hf)
    have t' : (0:ℝ) < (1 - 2 * (s:ℝ)) * dZ P f.v0 f.v1 f.v2 := by exact_mod_cast t
    rw [aP_det, ← mul_div_assoc]; exact div_pos t' (mul_pos (mul_pos (nR_pos _ _) (nR_pos _ _)) (nR_pos _ _))
  have d0 : ∀ f ∈ M.fs, det3 (aP P f.v0) (aP P f.v1) (aP P f.v2) ≠ 0 := fun f hf h => by have := o f hf; rw [h, mul_zero] at this; exact lt_irrefl _ this
  exact ⟨xe es (aP P), ring_sum R nY he o (ring_cnt R nY d0 pf k4), fun f hf o ho => pr _ (R.l f hf o ho)⟩

end Tammes.Cub
