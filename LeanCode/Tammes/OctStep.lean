import Tammes.OctBytes
import Tammes.OctKernel
import Tammes.BiggRun

/-! # Soundness of the steps, for degrees 4 to 8

As `Tammes/BiggStep.lean` and `Tammes/BiggRun.lean` without the bank (written by work/e/oct/mk2.py). -/

noncomputable section
namespace Tammes.Bigg.Oct
open Tammes.Wide
open Tammes.Bigg.W (shr4 sum3' land496)
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ}
/-- the state with the numbers `w` and `hs` is a part of `T` (`b` is not used) -/
def St (T : Atlas nv) (s : Fin nv → ℕ) (w _b : ℕ) (hs : List ℕ) : Prop :=
  ∃ V φ Hs, Real T s V 0 (fun _ => False) Hs φ ∧ Enc w V ∧ hs = Hs.map hole

section
variable {T : Atlas nv} {s : Fin nv → ℕ} {V : View} {φ : ℕ → Fin nv} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d R l i M : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag} {m : List ℕ} {t : Fin nv}
  {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

theorem split_tail (hr : r.has G) : (split x w b hs r).has G := by
  have h7 : ∀ d, (split7 w x d b hs r).has G := fun d => opt_tail (opt_tail hr)
  have h6 : ∀ d, (split6 w x d b hs r).has G := fun d => opt_tail (h7 d)
  have h5 : ∀ d, (split5 w x d b hs r).has G := fun d => opt_tail (h6 d)
  exact has_sel (has_sel (Or.inr hr) (has_sel (opt_tail (h5 _)) (has_sel (h5 _) (has_sel (h6 _) (has_sel (h7 _) (opt_tail hr)))))) (Or.inr hr)
theorem kidN_tail (hr : r.has G) : (kidN M a v c R l os w b r).has G := has_sel (Or.inr hr) hr
theorem thrA_tail (hr : r.has G) : (thrA M a v R l os w b r).has G := kidN_tail (kidF_tail (mids_tail (kidL_tail hr) _ _))
theorem thr3_tail (hr : r.has G) : (thr3 M a v R l os w b r).has G :=
  has_sel (has_sel hr (kidF_tail hr)) (has_sel (kidL_tail hr) (thrA_tail hr))
theorem thr2_tail (hr : r.has G) (he : e.has G) : (thr2 M R l os w b r e).has G :=
  has_sel (thr3_tail hr) (has_sel (fill_tail hr he) he)
end

section
variable {T : Atlas nv} {s : Fin nv → ℕ} {V : View} {φ : ℕ → Fin nv} {P : ℕ → Prop} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {k : ℕ → Ag} {m l : List ℕ} {t : Fin nv}
  {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

/-- A vertex leaves a hole: the state goes on. -/
theorem cls_ok (X : Ctx T s) (R : Real T s V 0 P Hs φ) (E : Enc w V) (iv : V.id v) (pv : P v) (r : Ag) (k : ℕ → Ag) :
    ∃ w' V', cls (8 * v) w r k = k w' ∧ Enc w' V' ∧ Real T s V' 0 (fun y => P y ∧ y ≠ v) Hs φ ∧ V'.n = V.n ∧ V'.mark = V.mark := by
  obtain ⟨v1, vn⟩ := iv
  have n28 := E.n28
  have o := R.occ v (Or.inl pv)
  rw [if_pos pv] at o
  have eo : Nat.land (Nat.shiftRight w (Nat.add 9216 (8 * v))) 2040 = 8 * V.occ v := by
    rw [at_oc, fl_eq, E.occ v v1 (by omega), if_pos vn]
  have el : Nat.land (Nat.shiftRight w (8 * v)) 2040 = code (V.lab v) := by rw [fl_eq, E.lab v v1 (by omega)]
  have ek : Nat.land (Nat.shiftRight w (Nat.add 8448 (8 * v))) 2040 = 192 + 8 * V.kn v := by
    rw [at_kn, fl_eq, E.kn v v1 (by omega), if_pos vn]
  have er : Nat.land (Nat.shiftRight w (Nat.add 8704 (8 * v))) 2040 = 248 - 8 * V.rm v := by
    rw [at_rm, fl_eq, E.rm v v1 (by omega), if_pos vn]
  unfold cls
  rw [eo, sel_eq, nbeq]
  by_cases o1 : V.occ v = 1
  · obtain ⟨off, kd, rz⟩ := R.off X.ht ⟨v1, vn⟩ pv o1
    rw [if_pos (by simp [o1])]
    unfold cls1
    rw [el, sel_eq, nbeq, er, ek]
    by_cases l0 : V.lab v = 0
    · rw [if_pos (by simp [l0, code])]
      have d4 := X.reg (φ v) (R.free ⟨v1, vn⟩ l0)
      have d7 : deg T (φ v) ≤ 8 := min_le_right _ _
      obtain ⟨q1, R'⟩ := R.set X.ht d4 ⟨v1, vn⟩ l0
      have q28 := E.q28 (deg T (φ v))
      have eq : Nat.land (Nat.shiftRight w (8 * Bigg.cnt (deg T (φ v)))) 2040 = 504 - 8 * V.q (deg T (φ v)) := by rw [fl_eq, E.q _ d4 d7]
      have c0 : cls0 (8 * v) (192 + 8 * V.kn v) w r k = cls00 (8 * v) (192 + 8 * V.kn v) (8 * Bigg.cnt (deg T (φ v))) w r k := by
        unfold cls0
        rw [kd, sel_eq, nble]
        rw [if_pos (by simp; omega), cnt, show 8 * (1181 + deg T (φ v)) = Nat.add 9256 (192 + 8 * deg T (φ v)) by show _ = 9256 + _; ring]
      rw [c0]
      unfold cls00
      rw [eq, sel_eq, nbeq, if_neg (by simp; omega)]
      have E' := E.label v1 vn l0 d4 d7 q1 (le_refl (V.rm v))
      rw [Function.update_eq_self, Nat.sub_self, mul_zero, zero_mul, add_zero] at E'
      refine ⟨_, V.lbl v (deg T (φ v)), rfl, ?_, ?_⟩
      · convert E' using 1
        rw [kd]
        show w + Nat.shiftLeft _ _ + Nat.shiftLeft 8 _ = _
        rw [shl, shl]; rfl
      · refine ⟨{ (R'.drop off) with map := { R'.map with }, rm := ?_, labrm := ?_, bank := R'.bank }, rfl, rfl⟩
        · intro y hy
          exact R.rm y hy
        · intro y hy k l
          have yv : y ≠ v := by rcases k with k | k; exacts [k.2, fun e => off (e ▸ k)]
          have := R'.labrm y hy (k.imp_left And.left) l
          simp only [View.set, Function.update_of_ne yv] at this
          simp only [View.lbl, Function.update_of_ne yv]
          exact this
    · rw [if_neg (by simp [code, l0])]
      rw [rz l0, sel_eq, nbeq, if_pos (by simp)]
      exact ⟨w, V, rfl, E, R.drop off, rfl, rfl⟩
  · rw [if_neg (by simp; omega)]
    refine ⟨_, _, rfl, ?_, R.less pv o1, rfl, rfl⟩
    have := E.one_occ v1 vn (by omega)
    convert this using 1
    show w - Nat.shiftLeft 8 _ = _
    rw [at_oc, shl]

theorem kidF_ok {m : List ℕ} (X : Ctx T s) (E : Enc w V) (A : Apart V a v c) (t : V.τ a c = 0)
    (R : Real T s (V.face a v c 0 1 V.occ) 0 (· = v) ((a :: c :: m) :: Os) φ) (ra : 1 ≤ V.rm a) (rc : 1 ≤ V.rm c)
    (oc : V.occ c < 255) (r : Ag) :
    (kidF (8 * a) (8 * v) (8 * c) (enc (a :: v :: c :: m)) (16 * (m.length + 3)) (Os.map hole) w b r).has (St T s) := by
  have n28 := E.n28
  have a27 := A.ia.2; have v27 := A.ib.2
  have E' := E.next (o := 0) (e1 := 0) (e2 := 1) X A (by rw [add_zero, Function.update_eq_self]; exact R) ra (Nat.zero_le _) (by omega) (by omega)
  rw [add_zero (V.occ c), Function.update_eq_self] at E'
  unfold kidF
  rw [full_eq E A.ic, edge_eq E A.ia A.ic, t, sel_eq, nble, if_pos (by have := E.rm7 c A.ic.1 A.ic.2; simp; omega), sel_eq, nbeq, if_pos (by simp)]
  have ew : Nat.add (Nat.add (face w (8 * a) (8 * v) (8 * c)) (Nat.shiftLeft E1 (8 * a))) (Nat.shiftLeft E1 (8 * c)) =
      face w (8 * a) (8 * v) (8 * c)
        + (8 * 1) * 256 ^ (1056 + a) + (8 * 0) * 256 ^ (1056 + v) + (8 * (0 + 1)) * 256 ^ (1056 + c)
        + (8 * 1) * 256 ^ (1088 + a) + (8 * 0) * 256 ^ (1088 + v) + (8 * (0 + 1)) * 256 ^ (1088 + c)
        + 8 * 0 * 256 ^ (1152 + c) := by
    unfold E1; rw [two_eq, two_eq]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact sum1 _ _ _ _ _
  rw [ew]
  obtain ⟨w', V', e, E2, R2, hn, hm⟩ := cls_ok (v := v) X R E' A.ib rfl r _
  rw [e]
  refine Or.inl ⟨V', φ, _, R2.none (fun x h => h.2 h.1), E2, ?_⟩
  rw [List.map_cons]
  refine congrArg (· :: _) ?_
  show Nat.shiftLeft (Nat.shiftRight _ (16 * 2)) (16 * 2) + Nat.shiftLeft (8 * a) (16 * 1) + (16 * (m.length + 3) - 16) = _
  have := enc_div (l := [a, v]) (m := c :: m) (by simp; omega)
  rw [shr16, shl16, shl16, show a :: v :: c :: m = [a, v] ++ c :: m from rfl, show 65536 ^ 2 = 65536 ^ [a, v].length from rfl, this]
  simp only [hole, enc, List.length_cons, List.length_nil]
  omega

theorem kidL_ok {m : List ℕ} (X : Ctx T s) (E : Enc w V) (A : Apart V a v c) (t : V.τ c v = 0)
    (R : Real T s (V.face a v c 1 0 V.occ) 0 (· = a) ((v :: (m ++ [c])) :: Os) φ) (rb : 1 ≤ V.rm v) (rc : 1 ≤ V.rm c)
    (oc : V.occ c < 255) (r : Ag) :
    (kidL (8 * a) (8 * v) (8 * c) (enc (a :: v :: (m ++ [c]))) (16 * (m.length + 3)) (Os.map hole) w b r).has (St T s) := by
  have n28 := E.n28
  have a27 := A.ia.2; have v27 := A.ib.2
  have E' := E.next (o := 0) (e1 := 1) (e2 := 0) X A (by rw [add_zero, Function.update_eq_self]; exact R) (Nat.zero_le _) rb (by omega) (by omega)
  rw [add_zero (V.occ c), Function.update_eq_self] at E'
  unfold kidL
  rw [full_eq E A.ic, edge_eq E A.ic A.ib, t, sel_eq, nble, if_pos (by have := E.rm7 c A.ic.1 A.ic.2; simp; omega), sel_eq, nbeq, if_pos (by simp)]
  have ew : Nat.add (Nat.add (face w (8 * a) (8 * v) (8 * c)) (Nat.shiftLeft E1 (8 * v))) (Nat.shiftLeft E1 (8 * c)) =
      face w (8 * a) (8 * v) (8 * c)
        + (8 * 0) * 256 ^ (1056 + a) + (8 * 1) * 256 ^ (1056 + v) + (8 * (1 + 0)) * 256 ^ (1056 + c)
        + (8 * 0) * 256 ^ (1088 + a) + (8 * 1) * 256 ^ (1088 + v) + (8 * (1 + 0)) * 256 ^ (1088 + c)
        + 8 * 0 * 256 ^ (1152 + c) := by
    unfold E1; rw [two_eq, two_eq]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
    exact sum1 _ _ _ _ _
  rw [ew]
  obtain ⟨w', V', e, E2, R2, hn, hm⟩ := cls_ok (v := a) X R E' A.ia rfl r _
  rw [e]
  refine Or.inl ⟨V', φ, _, R2.none (fun x h => h.2 h.1), E2, ?_⟩
  rw [List.map_cons]
  refine congrArg (· :: _) ?_
  show Nat.shiftLeft (Nat.shiftRight _ (16 * 1)) (16 * 1) + (16 * (m.length + 3) - 16) = _
  have := enc_div (l := [a]) (m := v :: (m ++ [c])) (by simp; omega)
  rw [shr16, shl16, show a :: v :: (m ++ [c]) = [a] ++ v :: (m ++ [c]) from rfl, show 65536 ^ 1 = 65536 ^ [a].length from rfl, this]
  simp only [hole, enc, List.length_cons, List.length_nil, List.length_append]
  omega

theorem kidM_ok {m1 m2 : List ℕ} (X : Ctx T s) (E : Enc w V) (A : Apart V a v c) (t1 : V.τ c v = 0) (t2 : V.τ a c = 0)
    (R : Real T s (V.face a v c 1 1 (Function.update V.occ c (V.occ c + 1))) 0 (fun _ => False) ((v :: (m1 ++ [c])) :: (a :: c :: m2) :: Os) φ)
    (ra : 1 ≤ V.rm a) (rb : 1 ≤ V.rm v) (rc : 2 ≤ V.rm c) (oc : V.occ c < 255) (hm : ∀ x ∈ m1, x < 33) (r : Ag) :
    (kidM (8 * a) (8 * v) (8 * c) (16 * (m1.length + 2)) (enc (a :: v :: (m1 ++ c :: m2))) (16 * (m1.length + m2.length + 3)) (Os.map hole) w b r).has
      (St T s) := by
  have n28 := E.n28
  have a27 := A.ia.2; have v27 := A.ib.2; have c27 := A.ic.2
  have E' := E.next (o := 1) (e1 := 1) (e2 := 1) X A R ra rb rc (by omega)
  unfold kidM
  rw [full_eq E A.ic, edge_eq E A.ia A.ic, edge_eq E A.ic A.ib, t1, t2, sel_eq, nble, if_pos (by have := E.rm7 c A.ic.1 A.ic.2; simp; omega),
    sel_eq, nbeq, if_pos (by simp), sel_eq, if_pos (by simp)]
  have ew : Nat.add (Nat.add (Nat.add (face w (8 * a) (8 * v) (8 * c)) (Nat.shiftLeft E1 (8 * a))) (Nat.shiftLeft E1 (8 * v)))
      (Nat.shiftLeft E2 (8 * c)) =
      face w (8 * a) (8 * v) (8 * c)
        + (8 * 1) * 256 ^ (1056 + a) + (8 * 1) * 256 ^ (1056 + v) + (8 * (1 + 1)) * 256 ^ (1056 + c)
        + (8 * 1) * 256 ^ (1088 + a) + (8 * 1) * 256 ^ (1088 + v) + (8 * (1 + 1)) * 256 ^ (1088 + c)
        + 8 * 1 * 256 ^ (1152 + c) := by
    unfold E1 E2; rw [two_eq, two_eq, three_eq]
    simp only [mul_one]
    exact sum2 _ _ _ _ _ _ _ _
  rw [ew]
  refine Or.inl ⟨_, φ, _, R, E', ?_⟩
  rw [List.map_cons, List.map_cons, ← holeM1 (a := a) (v := v) (c := c) (m2 := m2) (by omega) (by omega) (by omega) hm, ← holeM2 (a := a) (v := v) (c := c) (m2 := m2) (by omega) (by omega) hm]

theorem kidN_ok (X : Ctx T s) (E : Enc w V) (R0 : Real T s V 0 (fun _ => False) Hs φ) (ia : V.id a) (ib : V.id d) (nlt : V.n < nv)
    (hv : ∀ x, V.id x → φ x ≠ t)
    (R : ∀ r, deg T t ≤ r → ∃ φ', Real T s ((V.new r).face a d (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1)) 0 (fun _ => False)
      ((a :: (V.n + 1) :: d :: m) :: Os) φ' ∧ ∀ x, V.id x → φ' x = φ x) (ab : a ≠ d) (t0 : V.τ a d = 0) (ra : 1 ≤ V.rm a) (rb : 1 ≤ V.rm d) (r : Ag) :
    (kidN (8 * nv) (8 * a) (8 * d) (Nat.add (Nat.land w 2040) 8) (enc (a :: d :: m)) (16 * (m.length + 2)) (Os.map hole) w b r).has (St T s) := by
  have en : Nat.add (Nat.land w 2040) 8 = 8 * (V.n + 1) := by
    have : Nat.land w 2040 = 8 * V.n := (fl_zero w).trans E.n
    rw [this]; show 8 * V.n + 8 = _; ring
  have a28 := ia.2; have b28 := ib.2; have n28 := X.n28
  have z := fun y => R0.zero (x := V.n + 1) (y := y) (by omega)
  obtain ⟨ρ, h1, h2, h3⟩ : ∃ ρ, deg T t ≤ ρ ∧ (6 ≤ ρ ∧ ρ ≤ 8) ∧ newE w =
      Nat.add (Nat.add (Nat.shiftLeft 208 8448) (Nat.shiftLeft (248 - 8 * ρ + 16) 8704)) (Nat.shiftLeft 8 9216) := by
    have e8 : Nat.land (Nat.shiftRight w 9512) 2040 = 504 - 8 * V.q 8 := (fl_eq w 1189).trans (E.q 8 (by norm_num) le_rfl)
    have e7 : Nat.land (Nat.shiftRight w 9504) 2040 = 504 - 8 * V.q 7 := (fl_eq w 1188).trans (E.q 7 (by norm_num) (by norm_num))
    have q8 := E.q28 8
    have q7 := E.q28 7
    have d4 := X.reg t (R0.free' hv)
    have d7 : deg T t ≤ 8 := min_le_right _ _
    have left := R0.left (v := t) d4 d7 fun x hx e => absurd e (hv x hx)
    unfold newE
    rw [sel_eq, nbeq, e8, sel_eq, nbeq, e7]
    by_cases k8 : V.q 8 = 0
    · rw [if_pos (by simp [k8])]
      by_cases k7 : V.q 7 = 0
      · refine ⟨6, ?_, by omega, by rw [if_pos (by simp [k7])]; rfl⟩
        by_contra k
        obtain h | h : deg T t = 7 ∨ deg T t = 8 := by omega
        all_goals rw [h] at left; omega
      · refine ⟨7, ?_, by omega, by rw [if_neg (by simp; omega)]; rfl⟩
        by_contra k
        have h : deg T t = 8 := by omega
        rw [h] at left; omega
    · exact ⟨8, d7, by omega, by rw [if_neg (by simp; omega)]; rfl⟩
  obtain ⟨φ', R, old⟩ := R ρ h1
  have E1' := E.new (r := ρ) (nlt.trans_le X.n28) h2.2
  set V' : View := { V.new ρ with occ := Function.update V.occ (V.n + 1) 0 } with hV'
  have A : Apart V' a d (V.n + 1) := ⟨⟨ia.1, Nat.le_succ_of_le ia.2⟩, ⟨ib.1, Nat.le_succ_of_le ib.2⟩, ⟨by omega, le_refl (V.n + 1)⟩, ab, by omega, by omega,
    t0, (z d).2, (z a).1⟩
  have ev : V'.face a d (V.n + 1) 1 1 (Function.update V'.occ (V.n + 1) (V'.occ (V.n + 1) + 1)) =
      (V.new ρ).face a d (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1) := by
    simp [hV', View.face]
  have ro : ∀ x, x ≠ V.n + 1 → V'.rm x = V.rm x := fun x hx => Function.update_of_ne hx _ _
  have rn : V'.rm (V.n + 1) = ρ := Function.update_self ..
  have on : V'.occ (V.n + 1) = 0 := Function.update_self ..
  have E2' := E1'.next (e1 := 1) (e2 := 1) (o := 1) X A (by rw [ev]; exact R) (by rw [ro a (by omega)]; exact ra) (by rw [ro d (by omega)]; exact rb)
    (by rw [rn]; omega) (by rw [on]; norm_num)
  have e0 : 8 * 256 ^ 0 = E0 := rfl
  rw [ev, face_eq, sum3', ← face_eq, ← two_eq, ← two_eq, ← three_eq, ← h3, e0] at E2'
  unfold kidN
  rw [en, sel_eq, nble, if_pos (by simp; omega)]
  refine Or.inl ⟨_, φ', _, R, E2', ?_⟩
  rw [List.map_cons, ← holeN (by omega)]

theorem thr3_ok (X : Ctx T s) (E : Enc w V) (R : Real T s V 0 (fun _ => False) ((a :: v :: m) :: Os) φ) (hm : 2 ≤ m.length) (r : Ag) :
    (thr3 (8 * nv) (8 * a) (8 * v) (enc (a :: v :: m)) (16 * (m.length + 2)) (Os.map hole) w b r).has (St T s) := by
  have n28 := E.n28
  obtain ⟨ids, sm, -⟩ := Real.small R E (l := a :: v :: m) (by simp)
  have ia := ids a (by simp); have iv := ids v (by simp)
  have ma := E.rm7 a ia.1 ia.2; have mv := E.rm7 v iv.1 iv.2
  have a32 := sm a (by simp); have v32 := sm v (by simp)
  have m32 : ∀ x ∈ m, x < 33 := fun x hx => sm x (by simp [hx])
  have oc : ∀ c ∈ m, V.occ c ≤ 8 := fun c hc => Real.occ_le R E X (by simp [hc])
  have cond : ∀ x, V.rm x ≤ 8 → ((decide (248 - 8 * V.rm x = 248)) = true ↔ V.rm x = 0) := fun x hx => by rw [decide_eq_true_iff]; omega
  unfold thr3
  rw [full_eq E ia, full_eq E iv, sel_eq, nbeq, nbeq, sel_eq, sel_eq]
  simp only [cond a ma, cond v mv]
  have eF : ∀ c m2, m = c :: m2 → Nat.land (Nat.shiftRight (enc (a :: v :: m)) 32) 65535 = 8 * c := by
    rintro c m2 rfl
    exact enc_at (l := [a, v]) (by simp; omega) (m32 c (by simp))
  have eL : ∀ c m1, m = m1 ++ [c] → Nat.shiftRight (enc (a :: v :: m)) (Nat.sub (16 * (m.length + 2)) 16) = 8 * c := by
    rintro c m1 rfl
    have := enc_div (l := a :: v :: m1) (m := [c]) (by simp; exact ⟨a32, v32, fun x hx => m32 x (by simp [hx])⟩)
    rw [show Nat.sub (16 * ((m1 ++ [c]).length + 2)) 16 = 16 * (a :: v :: m1).length by simp [Nat.mul_add], shr16]
    exact this
  rcases R.third X.ht X.pure (by rintro rfl; simp at hm) E.blank with ⟨t, hv, et, nn, -, -, hR⟩ | ⟨c, m2, rfl, h2, A, z, F, ra, rc⟩ |
    ⟨c, m1, rfl, h1, A, z, F, rb, rc⟩ | ⟨c, m1, m2, rfl, h1, h2, A, z1, z2, F, ra, rb, rc⟩ | ⟨c, rfl, -⟩
  · obtain ⟨-, -, ra, rb⟩ := hR _ le_rfl
    rw [if_neg (by omega), if_neg (by omega)]
    have hab : (a, v) ∈ ((a :: v :: m) :: Os).flatMap ring := by simp [ring_two]
    have nd := R.nd _ (List.mem_cons_self ..)
    exact kidN_ok X E R ia iv nn hv (fun r hr => third_new R X.ht X.pure E.blank hv et hr) (by rintro rfl; simp at nd)
      ((R.map.bd _ _).mp hab).1 ra rb _
  · have kF := fun r => kidF_ok (b := b) X E A z F ra rc (by have := oc c (by simp); omega) r
    rw [eF c m2 rfl]
    simp only [List.length_cons] at kF ⊢
    split_ifs with q1 q2
    · omega
    · exact kF r
    · omega
    · unfold thrA; rw [eF c m2 rfl]; exact kidN_tail (kF _)
  · have kL := fun r => kidL_ok (b := b) X E A z F rb rc (by have := oc c (by simp); omega) r
    have len : (m1 ++ [c]).length + 2 = m1.length + 3 := by simp
    have eL' := eL c m1 rfl
    rw [eL']
    rw [len] at eL' ⊢
    split_ifs with q1 q2
    · omega
    · omega
    · exact kL r
    · unfold thrA; rw [eL']; exact kidN_tail (kidF_tail (mids_tail (kL r) _ _))
  · rw [if_neg (by omega), if_neg (by omega)]
    unfold thrA
    refine kidN_tail (kidF_tail ?_)
    have l1 : 1 ≤ m1.length := List.length_pos_of_ne_nil h1
    have l2 : 1 ≤ m2.length := List.length_pos_of_ne_nil h2
    have len : (m1 ++ c :: m2).length + 2 = m1.length + m2.length + 3 := by simp; omega
    rw [shr4, len]
    refine mids_hit (j := m1.length - 1) (show m1.length - 1 < m1.length + m2.length + 3 - 4 by omega) 48 fun r' => ?_
    rw [show 48 + 16 * (m1.length - 1) = 16 * (m1.length + 2) by omega]
    have : Nat.land (Nat.shiftRight (enc (a :: v :: (m1 ++ c :: m2))) (16 * (m1.length + 2))) 65535 = 8 * c :=
      enc_at (l := a :: v :: m1) (by simp; exact ⟨a32, v32, fun x hx => m32 x (by simp [hx])⟩) (m32 c (by simp))
    rw [this]
    exact kidM_ok X E A z1 z2 F ra rb rc (by have := oc c (by simp); omega) (fun x hx => m32 x (by simp [hx])) r'
  · simp at hm

theorem fill_ok (X : Ctx T s) (E : Enc w V) (R : Real T s V 0 (fun _ => False) ([a, v, c] :: Os) φ) (r e : Ag) :
    fill (8 * a) (8 * v) (8 * c) (Os.map hole) w b r e = e ∨ (fill (8 * a) (8 * v) (8 * c) (Os.map hole) w b r e).has (St T s) := by
  obtain ⟨ids, sm, -⟩ := Real.small R E (l := [a, v, c]) (by simp)
  have ia := ids a (by simp); have iv := ids v (by simp)
  unfold fill
  rw [edge_eq E iv ia, sel_eq, nbeq]
  by_cases q : V.τ v a = c
  · left; rw [if_pos (by simp [q])]
  right
  rw [if_neg (by simp; omega)]
  have nd := R.nd _ (List.mem_cons_self ..)
  rcases R.third X.ht X.pure (by simp) E.blank with ⟨t, hv, et, -⟩ | ⟨c', m2, h, h2, -⟩ |
    ⟨c', m1, h, h1, -⟩ | ⟨c', m1, m2, h, h1, h2, -⟩ | ⟨c', h, A, F⟩
  · -- a new vertex inside a triangle of labels: not in a triangulation without separating triangles
    have ed : ∀ x y, (x, y) ∈ ([a, v, c] :: Os).flatMap ring → V.τ y x ≠ 0 ∧ T.edge (φ x) (φ y) := fun x y h => by
      have := ((R.map.bd _ _).mp h).2; exact ⟨this, X.ht.rev (R.map.edge _ _ this).1⟩
    obtain ⟨e1, f1⟩ := ed a v (by simp [ring_two])
    obtain ⟨-, f2⟩ := ed v c (by simp [ring_two, steps])
    obtain ⟨-, f3⟩ := ed c a (by simp [ring_two, steps])
    rcases X.clique _ _ _ (R.rim (by simp)) (R.rim (by simp)) (R.rim (by simp)) f1 f2 f3 with h | h
    · exact absurd (h.a.next.symm.trans et) (hv c (ids c (by simp)))
    · have := (R.map.edge _ _ e1).2.symm.trans h.b.next
      exact absurd (R.map.inj _ _ (R.map.dom _ _ e1).2.2 (ids c (by simp)) this) q
  · simp at h; exact absurd h.2 h2
  · have := congrArg List.length h; simp at this; exact absurd (by simpa using this) h1
  · have := congrArg List.length h; simp at this; exact absurd (List.length_eq_zero_iff.mp (by omega)) h1
  · obtain rfl : c = c' := by simpa using h
    have F := F q
    have oc := Real.occ_le R E X (x := c) (by simp)
    have E' := E.next (o := 0) (e1 := 0) (e2 := 0) X A (by rw [add_zero, Function.update_eq_self]; exact F) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega)
    rw [add_zero (V.occ c), Function.update_eq_self] at E'
    simp only [mul_zero, zero_mul, add_zero] at E'
    obtain ⟨w1, V1, e1, E1, R1, n1, k1⟩ := cls_ok (v := a) X F E' A.ia (Or.inl rfl) r _
    rw [e1]
    obtain ⟨w2, V2, e2, E2, R2, n2, k2⟩ := cls_ok (v := v) X R1 E1 (by rw [View.id, n1]; exact A.ib) ⟨Or.inr (Or.inl rfl), A.ab.symm⟩ r _
    rw [e2]
    obtain ⟨w3, V3, e3, E3, R3, n3, k3⟩ := cls_ok (v := c) X R2 E2 (by rw [View.id, n2, n1]; exact A.ic) ⟨⟨Or.inr (Or.inr rfl), A.ac.symm⟩, A.bc.symm⟩ r _
    rw [e3]
    exact Or.inl ⟨V3, φ, Os, R3.none (by rintro x ⟨⟨⟨h | h | h, h1⟩, h2⟩, h3⟩; exacts [h1 h, h2 h, h3 h]), E3, rfl⟩

theorem thr2_ok (X : Ctx T s) (E : Enc w V) (R : Real T s V 0 (fun _ => False) (l :: Os) φ) (r e : Ag) :
    thr2 (8 * nv) (enc l) (16 * l.length) (Os.map hole) w b r e = e ∨ (thr2 (8 * nv) (enc l) (16 * l.length) (Os.map hole) w b r e).has (St T s) := by
  obtain ⟨-, sm, -⟩ := Real.small R E (l := l) (by simp)
  unfold thr2
  rw [sel_eq, nble, sel_eq, nbeq]
  match l, R, sm with
  | [], _, _ => left; rfl
  | [_], _, _ => left; rfl
  | [_, _], _, _ => left; rfl
  | [a, v, c], R, sm =>
    have ha : Nat.land (enc [a, v, c]) 65535 = 8 * a := enc_hd (sm a (by simp))
    have hv : Nat.land (Nat.shiftRight (enc [a, v, c]) 16) 65535 = 8 * v :=
      enc_at (l := [a]) (by simpa using sm a (by simp)) (sm v (by simp))
    have hc : Nat.shiftRight (enc [a, v, c]) 32 = 8 * c :=
      (shr16 _ 2).trans (enc_div (l := [a, v]) (m := [c]) (by simpa using ⟨sm a (by simp), sm v (by simp)⟩))
    rw [ha, hv, hc]
    exact fill_ok X E R r e
  | a :: v :: c :: d :: m, R, sm =>
    right
    have ha : Nat.land (enc (a :: v :: c :: d :: m)) 65535 = 8 * a := enc_hd (sm a (by simp))
    have hv : Nat.land (Nat.shiftRight (enc (a :: v :: c :: d :: m)) 16) 65535 = 8 * v :=
      enc_at (l := [a]) (by simpa using sm a (by simp)) (sm v (by simp))
    rw [if_pos (by simp; omega), ha, hv]
    exact thr3_ok X E R (by simp) r

theorem St.keep (S : St T s w b hs) (r : Ag) : (Ag.cons w b hs r).has (St T s) := Or.inl S

theorem thr_ok (X : Ctx T s) (S : St T s w b hs) (i j : ℕ) (r : Ag) :
    (thr (8 * nv) (nth i hs) (16 * j) (del i hs) w b r (Ag.cons w b hs r)).has (St T s) := by
  have S' := S
  obtain ⟨V, φ, Hs, R, E, rfl⟩ := S'
  rcases nth_del (Hs.map hole) i with ⟨h0, -⟩ | ⟨p, q, h1, h2⟩
  · rw [h0]; exact St.keep S r
  obtain ⟨Hs1, Hs2, rfl, rfl, h4⟩ := List.map_eq_append_iff.mp h1
  obtain ⟨L, U, rfl, h5, rfl⟩ := List.map_eq_cons_iff.mp h4
  obtain ⟨-, sm, len⟩ := Real.small R E (l := L) (by simp)
  rw [h2, ← h5]
  unfold thr
  have e1 : Nat.land (hole L) 65535 = 16 * L.length := by rw [land16, hole_mod (by omega)]
  have e2 : Nat.shiftRight (hole L) 16 = enc L := (shr16 _ 1).trans (hole_div (by omega))
  rw [e1, e2, rot_eq sm]
  have nl := R.nd L (by simp)
  have R' : Real T s V 0 (fun _ => False) ((L.drop j ++ L.take j) :: (Hs1 ++ U)) φ := by
    refine R.holes (fun H hH => ?_) ?_
    · rcases List.mem_cons.mp hH with rfl | hH
      · have := nl; rw [← List.take_append_drop j L] at this
        exact (List.perm_append_comm.nodup_iff).mp this
      · exact R.nd H (by simp at hH ⊢; tauto)
    · simp only [List.flatMap_append, List.flatMap_cons]
      have p1 : (ring L).Perm (ring (L.drop j ++ L.take j)) := by
        conv_lhs => rw [← List.take_append_drop j L]
        exact ring_rot _ _
      exact (List.perm_append_comm_assoc _ _ _).trans (p1.append_right _)
  have e3 : 16 * L.length = 16 * (L.drop j ++ L.take j).length := by rw [List.length_append, List.length_drop, List.length_take]; omega
  rw [e3, ← List.map_append]
  rcases thr2_ok X E R' r (Ag.cons w b ((Hs1 ++ L :: U).map hole) r) with h | h
  · rw [h]; exact St.keep S r
  · exact h

theorem opt_ok (X : Ctx T s) (R : Real T s V 0 (fun _ => False) Hs φ) (E : Enc w V) (ix : V.id x) (l0 : V.lab x = 0) (r : Ag) :
    (opt w (8 * x) (192 + 8 * V.kn x) (192 + 8 * deg T (φ x)) (8 * Bigg.cnt (deg T (φ x))) b (Hs.map hole) r).has (St T s) := by
  have d4 := X.reg (φ x) (R.free ix l0)
  have d7 : deg T (φ x) ≤ 8 := min_le_right _ _
  obtain ⟨q1, R'⟩ := R.set X.ht d4 ix l0
  have q28 := E.q28 (deg T (φ x))
  have n28 := E.n28
  have x28 := ix.2
  have rm7 := E.rm7 x ix.1 ix.2
  have rle := R.rm x ix
  have kle := R.kn_le X.ht ix
  have eq : Nat.land (Nat.shiftRight w (8 * Bigg.cnt (deg T (φ x)))) 2040 = 504 - 8 * V.q (deg T (φ x)) := by
    rw [fl_eq, E.q _ d4 d7]
  unfold opt
  rw [eq, sel_eq, nbeq, if_neg (by simp; omega)]
  have E' := E.label (r := deg T (φ x) - V.kn x) ix.1 ix.2 l0 d4 d7 q1 (by omega)
  have ew : asg w (8 * x) (192 + 8 * deg T (φ x)) (8 * Bigg.cnt (deg T (φ x))) (192 + 8 * V.kn x) = w + (192 + 8 * deg T (φ x)) * 256 ^ x + 8 * 256 ^ Bigg.cnt (deg T (φ x)) +
      (8 * (V.rm x - (deg T (φ x) - V.kn x))) * 256 ^ (1088 + x) := by
    unfold asg
    rw [full_eq E ix]
    show w + Nat.shiftLeft _ _ + Nat.shiftLeft 8 _ + Nat.shiftLeft (248 + (192 + 8 * V.kn x) - (192 + 8 * deg T (φ x) + (248 - 8 * V.rm x))) (Nat.add 8704 (8 * x)) = _
    rw [at_rm, shl, shl, shl,
    show 248 + (192 + 8 * V.kn x) - (192 + 8 * deg T (φ x) + (248 - 8 * V.rm x)) = 8 * (V.rm x - (deg T (φ x) - V.kn x)) by omega]
  rw [ew]
  exact Or.inl ⟨_, φ, Hs, R', E', rfl⟩

theorem split_ok (X : Ctx T s) (S : St T s w b hs) (x1 : 1 ≤ x) (hx : x ≤ 32) (r : Ag) : (split (8 * x) w b hs r).has (St T s) := by
  have S' := S
  obtain ⟨V, φ, Hs, R, E, rfl⟩ := S'
  have n28 := E.n28
  unfold split
  rw [fl_eq, at_kn, fl_eq, sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : fld w x = 0
  swap
  · rw [if_neg (by simpa using h1)]; exact St.keep S r
  rw [if_pos (by simpa using h1)]
  by_cases h2 : fld w (1056 + x) = 0
  · rw [if_pos (by simpa using h2)]; exact St.keep S r
  rw [if_neg (by simpa using h2)]
  have x28 : x ≤ 32 := hx
  rw [E.kn x x1 x28] at h2 ⊢
  have ix : V.id x := ⟨x1, by by_contra k; rw [if_neg k] at h2; exact h2 rfl⟩
  rw [if_pos ix.2]
  have l0 : V.lab x = 0 := by
    rw [E.lab x x1 x28, code] at h1; by_contra k; rw [if_neg k] at h1; omega
  have go := fun r => opt_ok (b := b) X R E ix l0 r
  have d4 := X.reg (φ x) (R.free ix l0)
  have d7 : deg T (φ x) ≤ 8 := min_le_right _ _
  have kle := R.kn_le X.ht ix
  obtain hd | hd | hd | hd | hd : deg T (φ x) = 4 ∨ deg T (φ x) = 5 ∨ deg T (φ x) = 6 ∨ deg T (φ x) = 7 ∨ deg T (φ x) = 8 := by omega
  all_goals rw [hd] at go kle
  all_goals unfold split0; rw [sel_eq, nble, sel_eq, nble, sel_eq, nble, sel_eq, nble]
  · rw [if_pos (by simp; omega)]; exact go _
  · have h5 : (split5 w (8 * x) (192 + 8 * V.kn x) b (Hs.map hole) r).has (St T s) := go _
    split_ifs with q1 q2 <;> first | exact opt_tail h5 | exact h5 | (simp at *; omega)
  · have h6 : (split6 w (8 * x) (192 + 8 * V.kn x) b (Hs.map hole) r).has (St T s) := go _
    split_ifs with q1 q2 q3 <;> first | exact opt_tail (opt_tail h6) | exact opt_tail h6 | exact h6 | (simp at *; omega)
  · have h7 : (split7 w (8 * x) (192 + 8 * V.kn x) b (Hs.map hole) r).has (St T s) := go _
    split_ifs with q1 q2 q3 q4 <;> first | exact opt_tail (opt_tail (opt_tail h7)) | exact opt_tail (opt_tail h7) | exact opt_tail h7 | exact h7 | (simp at *; omega)
  · have h8 : (Bigg.opt w (8 * x) (192 + 8 * V.kn x) 256 9512 b (Hs.map hole) r).has (St T s) := go _
    split_ifs <;> first | exact opt_tail (opt_tail (opt_tail (opt_tail h8))) | exact opt_tail (opt_tail (opt_tail h8)) | exact opt_tail (opt_tail h8) | exact opt_tail h8 | exact h8

theorem fin_ok (X : Ctx T s) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (S : St T s w b hs) (i : ℕ) (r : Ag) :
    (fin (8 * nv) ok i w b hs r).has (St T s) := by
  unfold fin
  rw [sel_eq, if_neg fun h => hok _ _ _ _ h S]
  match hs, S with
  | [], S =>
    have S' := S
    obtain ⟨V, φ, Hs, R, E, h⟩ := S'
    obtain rfl : Hs = [] := by simpa using h.symm
    have := (R.done X.ht X.conn E.n1).1
    show (@Bool.rec (fun _ => Ag) _ _ _).has _
    rw [show Nat.land w 2040 = fld w 0 from fl_zero w, E.n, sel_eq, show Nat.blt (8 * V.n) (8 * nv) = false from Bool.eq_false_iff.mpr fun h => absurd (Nat.ble_eq.mp h) (by omega), if_neg (by simp)]
    exact St.keep S r
  | _ :: _, S => exact St.keep S r

theorem fin_tail {M : ℕ} (hr : r.has G) (i : ℕ) : (fin M ok i w b hs r).has G := by
  refine has_sel hr ?_
  cases hs with
  | nil => exact has_sel hr (Or.inr hr)
  | cons H hs => exact Or.inr hr

end

section
variable {T : Atlas nv} {s : Fin nv → ℕ} {u v : Fin nv} {N : ℕ → ℕ} {ds : List ℕ} {w : ℕ}

/-- The first state of a stage -/
theorem star_st (X : Ctx T s) (lone : Lone T s v) (hN : ∀ k, 4 ≤ k → k ≤ 8 → num T k = N k) (e : T.edge v u) (hd : T.word v u = ds)
    (hw : encB w (stV ds N) = true) (h28 : ∀ k, N k ≤ 32) : St T s w 0 [hole (List.range' 2 ds.length)] := by
  have R := star_real X lone hN e hd
  have len : ds.length = (T.nbr v).card := by rw [← hd]; simp [Atlas.word]
  have h4 := lone.four
  have h7 := lone.nine
  rw [← len] at h4 h7
  have dl : ∀ i < ds.length, 3 ≤ ds.getD i 0 ∧ ds.getD i 0 ≤ 8 := fun i hi => by
    have : i < (T.word v u).length := by rw [hd]; omega
    subst hd
    rw [List.getD_eq_getElem _ _ this]
    simp only [Atlas.word, List.getElem_map]
    exact ⟨X.ht.toRegular.degree _, lone.ring X.ht.toRegular e _⟩
  have out : ∀ i, ds.length ≤ i → ds.getD i 0 = 0 := fun i hi => List.getD_eq_default _ _ hi
  refine ⟨stV ds N, _, _, R, encB_ok hw (by show ds.length + 1 ≤ 32; omega) (by show 1 ≤ ds.length + 1; omega) ?_ ?_ ?_ ?_, rfl⟩
  · intro x hx
    have hx : ds.length + 1 < x := hx
    refine ⟨?_, ?_, if_neg (by omega)⟩
    · show (if x = 1 then _ else _) = 0; rw [if_neg (by omega)]; exact out _ (by omega)
    · show (if x = 1 then _ else if _ then _ else _) = 0; rw [if_neg (by omega), if_neg (by omega)]
  · intro x h1 h2
    show (if x = 1 then _ else _) = 0 ∨ 3 ≤ (if x = 1 then _ else _) ∧ (if x = 1 then _ else _) ≤ 8
    split_ifs with k
    · exact Or.inr ⟨by omega, by omega⟩
    · by_cases i : x - 2 < ds.length
      · exact Or.inr (dl _ i)
      · exact Or.inl (out _ (by omega))
  · intro k; exact (Nat.sub_le _ _).trans (h28 k)
  · intro x h1 h2
    show (if x = 1 then 0 else ds.getD (x - 2) 0 - 3) ≤ 8
    split_ifs with k
    · omega
    · by_cases i : x - 2 < ds.length
      · have := dl _ i; omega
      · rw [out _ (by omega)]; omega

end

/-! ## The loop -/
section
variable {T : Atlas nv} {s : Fin nv → ℕ} {G : ℕ → ℕ → List ℕ → Prop} {w b M : ℕ} {hs : List ℕ} {r : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

theorem step_ok (X : Ctx T s) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (S : St T s w b hs) (t : ℕ) (r : Ag) :
    (step (8 * nv) ok t w b hs r).has (St T s) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨p, e3⟩ := land496 (Nat.shiftRight t 4)
  have a8 : ∀ x, Nat.add (8 * x) 8 = 8 * (x + 1) := fun x => by show 8 * x + 8 = _; ring
  refine has_sel ?_ (has_sel ?_ (fin_ok X hok S _ _))
  · show (thr (8 * nv) (nth _ hs) (Nat.land (Nat.shiftRight t 4) 496) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e3]; exact thr_ok X S _ _ _
  · rw [e1, a8]; exact split_ok X S (by omega) (by omega) r

theorem step_tail (hr : r.has G) (t : ℕ) : (step M ok t w b hs r).has G :=
  has_sel (thr2_tail hr (Or.inr hr)) (has_sel (split_tail hr) (W.fin_tail hr _))

theorem go_ok (X : Ctx T s) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (f : ℕ) : ∀ t A, A.has (St T s) → (go (8 * nv) ok f t A).has (St T s) := by
  induction f with
  | zero => intro t A h; exact h
  | succ f ih =>
    intro t A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ _ (h.elim (fun S => step_ok X hok S t r) fun hr => step_tail hr t)

theorem runs_ok (X : Ctx T s) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) (L : List ℕ) : ∀ A, A.has (St T s) → (runs (8 * nv) ok L A).has (St T s) := by
  induction L with
  | nil => intro A h; exact h
  | cons t L ih =>
    intro A h
    cases A with
    | nil => exact h.elim
    | cons w b hs r => exact ih _ (go_ok X hok _ _ _ h)

/-- If the checker ends with an empty agenda, no state of the first agenda is a part of `T`. -/
theorem runs_sound (X : Ctx T s) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s w b hs) {L : List ℕ} {A : Ag} (h : (runs (8 * nv) ok L A).done = true) : ¬A.has (St T s) := by
  intro hA
  have := runs_ok X hok L A hA
  cases hr : runs (8 * nv) ok L A with
  | nil => rw [hr] at this; exact this
  | cons w b hs r => rw [hr] at h; exact Bool.false_ne_true h
end

end Tammes.Bigg.Oct
