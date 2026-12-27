import Tammes.SlimF4

/-! # The known faces: the result (worker A) -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open scoped Classical
open Tammes.Packed
open Grid (ndv4)
open CertK (Small up lw up_eq lw_eq)
open Tammes.Cut (jd NN)

variable {g m nf r RR K S FL0 EN0 CC WL YS : ℕ} {J : Jn.Jc} {B : List (List ℕ)} {T0 : List T8} {k : ℕ → ℕ → Bool} {l : List ℕ}

theorem tf_le (sl : Small (m + 1) l) {r : ℕ} (hr : r ∈ l) {i : ℕ} (hi : i ≤ m) (c : ℕ) : tf c r i ≤ 524287 := by
  have hi : i < m + 1 := by omega
  unfold tf
  split
  all_goals first | exact (up_eq sl hr hi (by norm_num)).2 | exact (lw_eq sl hr hi (by norm_num)).2

/-- the values of the three sides of a face give the inequality of `Jn.jface_ok` -/
theorem face_val (sl : Small (m + 1) l) {D EM CC WL K M f e1 e2 e3 x y z : ℕ} (xy : x < y) (xz : x < z) {r : ℕ} (hr : r ∈ l) {i0 i1 i2 : ℕ} (hi : i0 + i1 + i2 = m)
    (b : Jn.jsv J.S J.q K (er D EM CC x y) (wt WL x) (wt WL y) f e1 true r i0 + Jn.jsv J.S J.q K (er D EM CC y z) (wt WL y) (wt WL z) f e2 (Nat.blt y z) r i1
        + Jn.jsv J.S J.q K (er D EM CC z x) (wt WL z) (wt WL x) f e3 false r i2 + 70368744177664
      ≤ M + J.b * f + 262144 * (Jn.jab J.S J.q K (er D EM CC x y) (wt WL x) (wt WL y) f e1 + Jn.jab J.S J.q K (er D EM CC y z) (wt WL y) (wt WL z) f e2 + Jn.jab J.S J.q K (er D EM CC z x) (wt WL z) (wt WL x) f e3)) :
    ndv4 r i0 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K f e1 x y) + ndv4 r i1 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K f e2 y z)
        + ndv4 r i2 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K f e3 z x) ≤ M + J.b * f - 70368744177664 := by
  have k1 : ef D EM CC x y = dr true (dec (er D EM CC x y)) := by unfold ef; rw [blt_iff.mpr xy]
  have k3 : ef D EM CC z x = dr false (dec (er D EM CC z x)) := by unfold ef; rw [(Bool.eq_false_iff.mpr fun h => by have := blt_iff.mp h; omega : Nat.blt z x = false)]
  have s1 := (Jn.jsv_val (Sc := J.S) (q := J.q) (K := K) (E := er D EM CC x y) (u := wt WL x) (v := wt WL y) (f := f) (e := e1) sl hr (show i0 < m + 1 by omega) true).1
  have s2 := (Jn.jsv_val (Sc := J.S) (q := J.q) (K := K) (E := er D EM CC y z) (u := wt WL y) (v := wt WL z) (f := f) (e := e2) sl hr (show i1 < m + 1 by omega) (Nat.blt y z)).1
  have s3 := (Jn.jsv_val (Sc := J.S) (q := J.q) (K := K) (E := er D EM CC z x) (u := wt WL z) (v := wt WL x) (f := f) (e := e3) sl hr (show i2 < m + 1 by omega) false).1
  rw [← k1] at s1
  rw [← k3] at s3
  rw [show dr (Nat.blt y z) (dec (er D EM CC y z)) = ef D EM CC y z from rfl] at s2
  unfold jd
  dsimp only
  zify at b
  rw [s1, s2, s3] at b
  linarith

/-- the check of a dart: `e` its record -/
theorem dart_nn {D EM CC u v e : ℕ} (uv : u < v) (he : er D EM CC u v = e % 2 ^ 107)
    (h : 3 * neg (rb (flp true e % 2 ^ 107)) ≤ 2 * ra (flp true e % 2 ^ 107) + 3 * pos (rb (flp true e % 2 ^ 107))
      ∧ 3 * neg (rb (flp true e % 2 ^ 107)) + 9 * neg (rc (flp true e % 2 ^ 107)) ≤ ra (flp true e % 2 ^ 107) + (3 * pos (rb (flp true e % 2 ^ 107)) + 9 * pos (rc (flp true e % 2 ^ 107)))) :
    NN (ef D EM CC u v) := by
  unfold ef; rw [blt_iff.mpr uv, he]
  obtain ⟨h1, h2, h3, -⟩ := flp_ok true e
  rw [h1, h2, h3] at h
  refine nneg_ok ?_
  unfold nneg
  exact an_iff.mpr ⟨ble_iff.mpr h.1, ble_iff.mpr h.2⟩

/-- **The check of the known faces is right**: order and codes of the faces, the numbers of the faces at the vertices, the sum of the bounds, and the inequality of each face. -/
theorem faces_ok (g3 : 3 ≤ g) (sl : Small (m + 1) l) (hBl : B.flatten = l) (hB : ∀ L ∈ B, L.length ≤ g) (hR : T0.length = B.length) (JS : J.S ≤ 1048576) (Jq : J.q ≤ 1048576) (Jb : J.b ≤ 2 ^ 60)
    (r8 : r ≤ 8) (hK : K ≤ 262144) (g32 : ∀ i < r, ∀ y ∈ (Jn.rr S RR i).marks, y < 32)
    (h : faces g J (core (tabs m B) T0) Q S FL0 nf EN0 CC WL YS r RR K k = true) :
    (∀ i < nf, (fc3 S FL0 i).1 < (fc3 S FL0 i).2.1 ∧ (fc3 S FL0 i).1 < (fc3 S FL0 i).2.2) ∧ (∀ i < nf, ∀ j < nf, cd FL0 58 i = cd FL0 58 j → i = j)
    ∧ k (cnt S FL0 58 nf) (∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655) = true
    ∧ ∃ EM, ∀ i < nf, NN (ef (drt S FL0 58 nf) EM CC (fc3 S FL0 i).1 (fc3 S FL0 i).2.1) ∧ ((fc3 S FL0 i).2.1 < (fc3 S FL0 i).2.2 → NN (ef (drt S FL0 58 nf) EM CC (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2))
      ∧ ∀ r' ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 = m →
        ndv4 r' i0 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef (drt S FL0 58 nf) EM CC) K (Jn.fl YS (Jn.rlm S RR r) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
            (Jn.el (drt S FL0 58 nf) YS (Jn.rlm S RR r) K (fc3 S FL0 i).1 (fc3 S FL0 i).2.1) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1)
          + ndv4 r' i1 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef (drt S FL0 58 nf) EM CC) K (Jn.fl YS (Jn.rlm S RR r) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
            (Jn.el (drt S FL0 58 nf) YS (Jn.rlm S RR r) K (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2) (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
          + ndv4 r' i2 (jd J.S J.q (fun v => -(wt WL v : ℤ)) (ef (drt S FL0 58 nf) EM CC) K (Jn.fl YS (Jn.rlm S RR r) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2)
            (Jn.el (drt S FL0 58 nf) YS (Jn.rlm S RR r) K (fc3 S FL0 i).2.2 (fc3 S FL0 i).1) (fc3 S FL0 i).2.2 (fc3 S FL0 i).1)
          ≤ (fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) + J.b * Jn.fl YS (Jn.rlm S RR r) (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2 - 70368744177664 := by
  unfold faces at h
  obtain ⟨h80, h⟩ := an_iff.mp h
  have h80 : nf ≤ 80 := ble_iff.mp h80
  obtain ⟨nc, hnc, h⟩ := Jn.force_ex h
  obtain ⟨du, hdu, h⟩ := Jn.force_ex h
  obtain ⟨FL, hFL, h⟩ := Jn.force_ex h
  rw [loop1_ok] at h
  obtain ⟨T, hT, h⟩ := Jn.force_ex h
  obtain ⟨Tt, hTt, h⟩ := Jn.force_ex h
  obtain ⟨Bt, hBt, h⟩ := Jn.force_ex h
  obtain ⟨B7, hB7, h⟩ := Jn.force_ex h
  obtain ⟨R0, hR0, h⟩ := Jn.force_ex h
  obtain ⟨RK, hRK, h⟩ := Jn.force_ex h
  obtain ⟨EN, hEN, h⟩ := Jn.force_ex h
  obtain ⟨hS, h⟩ := an_iff.mp h
  obtain ⟨hC, h⟩ := an_iff.mp h
  obtain ⟨h2, h⟩ := an_iff.mp h
  obtain ⟨h3, h⟩ := an_iff.mp h
  rw [loop2_ok] at h
  have hS : S &&& 248 = 0 := beq_iff.mp hS
  have hC : CC < 2 ^ 80 := blt_iff.mp hC
  have hnc : nc = (nf + 3) / 4 := by rw [← hnc]; exact Nat.shiftRight_eq_div_pow (nf + 3) 2
  have hdu : du = 4 * nc - nf := hdu.symm
  have hn : 4 * nc = nf + du := by omega
  have hFL : FL = FL0 % 2 ^ (58 * nf) := by rw [← hFL, pw_eq]; rfl
  -- the darts
  have t0 : T = ∑ i ∈ range nf, ds3 (fc3 S FL0 i) := by rw [← hT]; exact T_eq hFL hS hn
  have rT := T_rep S FL0 nf
  rw [← t0] at rT
  have c1 : ∀ p < 1024, cn S FL0 nf p ≤ 1 := by
    have q := rT.and (ob_rep.cst 254) (by omega) (by norm_num)
    have z : packSum 8 1024 (fun p => cn S FL0 nf p &&& 254) = packSum 8 1024 fun _ => 0 := by
      rw [← q.eq]; exact (beq_iff.mp h2).trans (by simp [packSum])
    intro p hp
    have := packSum_injective _ _ _ _ (q.lt (by norm_num)) (fun _ _ => by norm_num) z p hp
    have l := rT.le p hp
    have k : ∀ a ≤ 240, a &&& 254 = 0 → a ≤ 1 := by decide +kernel
    exact k _ (by omega) this
  have rT1 := rT.mono c1
  have hBt' : Bt = T &&& tr Q T := by rw [← hBt, ← hTt]; rfl
  obtain ⟨ka, rk, sy, kn⟩ := rk_ok rT1 (R0 := R0) (RK := RK) (Y := (Bt &&& Q.ut) * Q.ob) (by rw [← hR0, ← hB7, hBt']; rfl) (by rw [← hRK]; rfl) (by rw [← hBt']; exact beq_iff.mp h3)
  have hE : EN = CC ||| ((EN0 &&& Q.r107 ||| Q.r1) <<< 117) := by rw [← hEN]; rfl
  have le127 := rk.le
  have pl : ∀ i, p0 (gf S FL0 nf i) < 1024 ∧ p1 (gf S FL0 nf i) < 1024 ∧ p2 (gf S FL0 nf i) < 1024 := fun i => by have := gf_lt S FL0 nf i; unfold p0 p1 p2; omega
  -- the records of the sides and the data of the vertices
  have rr : ∀ {q q' : ℕ → ℕ}, (∀ i, q i = 8 * q' i) → (∀ i, q' i < 1024) → Rep (50 * g) (4 * nc) (packSum (50 * g) (4 * nc) fun i => ge RK EN (q i)) (fun i => rec1 ka EN (q' i)) (2 ^ 108 - 1) := fun {q q'} hq hl =>
    ⟨packSum_congr _ _ fun i _ => by rw [hq, ge_eq rk EN (hl i)], fun i _ => Nat.le_sub_one_of_lt rec_lt⟩
  have vv : ∀ {q q' : ℕ → ℕ}, (∀ i, q i = 8 * q' i) → (∀ i, q' i < 32) → Rep (50 * g) (4 * nc) (packSum (50 * g) (4 * nc) fun i => vt (vtab Q S WL YS r RR) (q i)) (fun i => vx S WL YS r RR (q' i)) (2 ^ 64 - 1) := fun {q q'} hq hl =>
    ⟨packSum_congr _ _ fun i _ => by rw [hq, vt_eq r8 g32 (hl i)], fun i _ => Nat.le_sub_one_of_lt (vx_lt r8 (hl i))⟩
  have code := gf_code (nf := nf) hFL hS
  have gl := gf_lt S FL0 nf
  let Mf : ℕ → ℕ := fun i => if i < nf then fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 else 0
  have Mle : ∀ i, Mf i ≤ 2 ^ 48 := fun i => by
    show (if i < nf then _ else 0) ≤ _
    split_ifs
    · exact (fd_lt 48 FL0 _).le
    · exact Nat.zero_le _
  have rM : Rep (50 * g) (4 * nc) (packSum (50 * g) (4 * nc) (bnd FL)) Mf (2 ^ 48) := ⟨packSum_congr _ _ fun i _ => bnd_eq hFL, fun i _ => Mle i⟩
  obtain ⟨k0, ord, ps, v, hv, hc⟩ := simd_ok g3 hB (fun L hL r hr i hi c => tf_le sl (hBl ▸ List.mem_flatten.mpr ⟨L, hL, hr⟩) hi c) hR JS Jq Jb r8 hK (by omega)
    (rr (fun i => (code i).2.2.2.1) fun i => (pl i).1) (rr (fun i => (code i).2.2.2.2.1) fun i => (pl i).2.1) (rr (fun i => (code i).2.2.2.2.2) fun i => (pl i).2.2)
    (fun i _ => (gl i).1) (fun i _ => (gl i).2.1) (fun i _ => (gl i).2.2)
    (vv (fun i => (code i).1) fun i => (gl i).1) (vv (fun i => (code i).2.1) fun i => (gl i).2.1) (vv (fun i => (code i).2.2.1) fun i => (gl i).2.2) rM h
  clear h
  have gi : ∀ i < nf, gf S FL0 nf i = fc3 S FL0 i := fun i hi => if_pos hi
  have ord : ∀ i < nf, (fc3 S FL0 i).1 < (fc3 S FL0 i).2.1 ∧ (fc3 S FL0 i).1 < (fc3 S FL0 i).2.2 := fun i hi => by have := ord i hi; rwa [gi i hi] at this
  refine ⟨ord, fun i hi j hj e => cd_inj c1 hi hj (by unfold p0 fc3 fac; rw [e]), ?_, EMt ka EN, fun i hi => ?_⟩
  · -- the numbers for the end
    have a : Nat.mod T 115792089237316195423570985008687907853269984665640564039457584007913129639935 = cnt S FL0 58 nf := by rw [t0]; exact cnt_mod h80
    have b : Nat.mod (packSum (Nat.mul 50 g) (4 * nc) (bnd FL)) (Nat.sub (pw (Nat.mul 50 g)) 1) = ∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 := by
      have s : ∑ i ∈ range (4 * nc), bnd FL i = ∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 := by
        rw [hn, sum_range_add, sum_congr rfl fun i hi => (bnd_eq (i := i) hFL).trans (if_pos (mem_range.mp hi)), sum_eq_zero fun i (_ : i ∈ range du) => (bnd_eq (i := nf + i) hFL).trans (if_neg (by omega)), add_zero]
      have b : ∑ i ∈ range nf, fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 ≤ 80 * 2 ^ 48 := by
        refine (sum_le_sum fun i _ => (fd_lt 48 FL0 _).le).trans ?_
        rw [sum_const, card_range, smul_eq_mul]; exact Nat.mul_le_mul_right _ h80
      have w : 2 ^ 150 ≤ 2 ^ (50 * g) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pw_eq]
      show packSum (50 * g) _ _ % (2 ^ (50 * g) - 1) = _
      rw [pack_mod, s]
      exact Nat.mod_eq_of_lt (by omega)
    rw [a, b] at k0; exact k0
  · -- one face
    have hx := (gl i).1; have hy := (gl i).2.1; have hz := (gl i).2.2
    obtain ⟨xy, xz⟩ := ord i hi
    have hin : i < 4 * nc := by omega
    have ps0 := ps i (by omega)
    have ps1 := ps (4 * nc + i) (by omega)
    have v0 := fun c => hv c i
    have v1 := fun c => hv c (4 * nc + i)
    have v2 := fun c => hv c (2 * (4 * nc) + i)
    have hc := hc i hi
    clear ps hv
    unfold eks at ps0 ps1 v0 v1 v2
    simp only [cat3_0 hin] at ps0 v0
    simp only [cat3_1 hin] at ps1 v1
    simp only [cat3_2 hin] at v2
    simp only [gi i hi] at ps0 ps1 v0 v1 v2 hc hx hy hz
    have d0 : Dt S FL0 nf (fc3 S FL0 i).1 (fc3 S FL0 i).2.1 := ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩
    have d1 : Dt S FL0 nf (fc3 S FL0 i).2.1 (fc3 S FL0 i).2.2 := ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
    have d2 : Dt S FL0 nf (fc3 S FL0 i).2.2 (fc3 S FL0 i).1 := ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
    have mf : Mf i = fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 := if_pos hi
    rw [mf] at hc
    generalize fc3 S FL0 i = f at *
    obtain ⟨x, y, z⟩ := f
    dsimp only at *
    have E0 := er_eq (EN := EN) hC hE sy kn hx hy d0
    have E1 := er_eq (EN := EN) hC hE sy kn hy hz d1
    have E2 := er_eq (EN := EN) hC hE sy kn hz hx d2
    have G0 := flag_eq (EN := EN) hC hE le127 kn hx hy d0
    have G1 := flag_eq (EN := EN) hC hE le127 kn hy hz d1
    have G2 := flag_eq (EN := EN) hC hE le127 kn hz hx d2
    have q0 : rec1 ka EN (p0 (x, y, z)) = flp true (rec1 ka EN (32 * y + x)) := by unfold flp p0; simp
    have q1 : rec1 ka EN (p1 (x, y, z)) ^^^ (if y < z then 0 else 2 ^ 106) = flp (Nat.blt y z) (rec1 ka EN (32 * z + y)) := by unfold flp p1; simp only [blt_iff]
    have q2 : rec1 ka EN (p2 (x, y, z)) ^^^ 2 ^ 106 = flp false (rec1 ka EN (32 * x + z)) := by unfold flp p2; simp
    rw [q0] at ps0 v0
    rw [q1] at ps1 v1
    rw [q2] at v2
    refine ⟨dart_nn xy E0 ps0, fun yz => dart_nn yz E1 (by rw [blt_iff.mpr yz] at ps1; exact ps1), fun r' hr' i0 i1 i2 him => ?_⟩
    refine face_val sl xy xz hr' him ?_
    obtain ⟨L, hL, hrL⟩ := List.mem_flatten.mp (hBl.symm ▸ hr')
    have hc := hc L hL r' hrL i0 i1 i2 him
    have ff : fF S YS r RR x y z = Jn.fl YS (Jn.rlm S RR r) x y z := fF_fl r8 g32 hx hy hz
    have f1 : fF S YS r RR y z x = Jn.fl YS (Jn.rlm S RR r) x y z := (fF_rot _ _ _).trans ff
    have f2 : fF S YS r RR z x y = Jn.fl YS (Jn.rlm S RR r) x y z := (fF_rot _ _ _).trans ((fF_rot _ _ _).trans ff)
    have e0 := fE_el (YS := YS) (K := K) r8 g32 hx hy d0 (((flp_ok true _).2.2.2.2.2).trans G0)
    have e1 := fE_el (YS := YS) (K := K) r8 g32 hy hz d1 (((flp_ok (Nat.blt y z) _).2.2.2.2.2).trans G1)
    have e2 := fE_el (YS := YS) (K := K) r8 g32 hz hx d2 (((flp_ok false _).2.2.2.2.2).trans G2)
    rw [ff, e0] at v0
    rw [f1, e1] at v1
    rw [f2, e2] at v2
    unfold cval at hc
    simp only [v0, v1, v2] at hc
    rw [(side_sum _ _ _ _ _ _ _ _ _ _ _).1, (side_sum _ _ _ _ _ _ _ _ _ _ _).1, (side_sum _ _ _ _ _ _ _ _ _ _ _).1, (side_sum _ _ _ _ _ _ _ _ true 0 0).2, (side_sum _ _ _ _ _ _ _ _ (Nat.blt y z) 0 0).2, (side_sum _ _ _ _ _ _ _ _ false 0 0).2, ff] at hc
    rw [E0, E1, E2]; exact hc
end Tammes.Big.C.Sl
