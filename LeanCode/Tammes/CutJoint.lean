import Tammes.CutPack
import Tammes.JointPay

/-! # The step JOINT of the search (worker E; method of X1, cert/work/x1/turbo/cuts/JOINT.md)

PACK and ANGLE together: patches (stars, and closed stars with their second rings) get amounts; what they leave of the budget is added to the inequality of ANGLE before the maximum over the
shapes of a known face is taken. `loads`: the inequality of the patches. `joint`: the test for a part of the triangulation, in integers. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace Tammes.Cut
open Hull27 Hull27.Atlas
open _root_.Tammes.Star
open StarK (Vl Pm f64 f40 cod)
open FaceK (nd)
open Grid (ndv4)
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {Q : Pm}

/-- no pair -/
def Patch.solo : Patch nv → Prop
  | .two _ _ => False
  | _ => True

theorem touch_rot (p : Patch nv) {x u y : Fin nv} (t : T.Tri x u y) : p.touch T u y ↔ p.touch T x u := by
  unfold Patch.touch; rw [t.a.next, t.b.next]; tauto

section pay
variable (H : Hyp T c0 Y R g Q.q Q.e (mark T)) (e0 : Q.e = 0) (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 R g Q (fun _ => False) x u)
  (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
include H e0 hp cl

/-- **What a patch pays**: the faces that touch it, and the refunds of the edges with a marked end -/
theorem pay (p : Patch nv) (k : p.solo) : p.val T (pcI T c0 R g Q (p.marks T))
    ≤ ds T fun x u => (if p.touch T x u then ell c0 R g Q x u else 0) + if p.marks T x ∨ p.marks T u then rr c0 R g Q x u else 0 := by
  have a := patch_le H.r (cost_I H e0 hp (p.marks T)) cl p (by cases p <;> trivial)
  have b : ds T (fun x u => if p.touch T x u then pcI T c0 R g Q (p.marks T) x u else 0) = 3 * ds T fun x u => if p.touch T x u then shI c0 R g Q (p.marks T) x u else 0 := by
    rw [← ds_three H.r]
    refine ds_congr fun x u e => ?_
    have t := H.r.corner e
    have k1 := touch_rot p t
    have k2 := (touch_rot p t.rot).trans k1
    rw [pcI_eq e0]
    simp only [k1, k2]
    split_ifs <;> ring
  have c : ds T (fun x u => if p.touch T x u then shI c0 R g Q (p.marks T) x u else 0)
      = ds T (fun x u => if p.touch T x u then ell c0 R g Q x u else 0) + ds T fun x u => if p.marks T x ∨ p.marks T u then half c0 R g Q.q x u else 0 := by
    rw [← ds_add]
    refine ds_congr fun x u _ => ?_
    unfold shI
    by_cases i : p.marks T x ∨ p.marks T u
    · have : p.touch T x u := by unfold Patch.touch; tauto
      rw [if_pos i, if_pos this, if_pos this]
    · simp only [if_neg i, add_zero]
  have d : ds T (fun x u => if p.marks T x ∨ p.marks T u then half c0 R g Q.q x u else 0) = ds T fun x u => if p.marks T x ∨ p.marks T u then rr c0 R g Q x u else 0 := by
    convert ds_half H (fun x u => p.marks T x ∨ p.marks T u) fun _ _ => or_comm
  rw [d, ← ds_add] at c
  rw [b, c] at a
  linarith

/-- **The patches together.** `F'`: at least the load of a known face, `E'`: at least the load of an edge between two known faces; all other loads are at most `D`. -/
theorem loads {L : List (ℕ × Patch nv)} (ok : ∀ a ∈ L, a.2.solo) {D B : ℝ} (D0 : 0 ≤ D) (bud : ds T (pc T c0 R g Q) ≤ 3 * B) {K : Fin nv → Fin nv → Prop}
    (kr : ∀ x u y, T.Tri x u y → K x u → K u y) {F' E' : Fin nv → Fin nv → ℝ} (Fr : ∀ x u y, T.Tri x u y → F' u y = F' x u) (Es : ∀ x u, E' u x = E' x u)
    (f1 : ∀ x u, T.edge x u → K x u → (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum ≤ F' x u)
    (f0 : ∀ x u, T.edge x u → ¬K x u → (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum ≤ D)
    (e1 : ∀ x u, T.edge x u → K x u → K u x → (L.map fun a => if a.2.marks T x ∨ a.2.marks T u then (a.1 : ℝ) else 0).sum ≤ E' x u) :
    (L.map fun a => (a.1 : ℝ) * a.2.val T (pcI T c0 R g Q (a.2.marks T))).sum
      ≤ D * B + ds T fun x u => if K x u then (F' x u - D) * ell c0 R g Q x u + (if K u x then (E' x u - D) * rr c0 R g Q x u else 0) else 0 := by
  have r := H.r
  let Fh := fun x u => (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum
  let Eh := fun x u => (L.map fun a => if a.2.marks T x ∨ a.2.marks T u then (a.1 : ℝ) else 0).sum
  have s1 : (L.map fun a => (a.1 : ℝ) * a.2.val T (pcI T c0 R g Q (a.2.marks T))).sum ≤ ds T fun x u => Fh x u * ell c0 R g Q x u + Eh x u * rr c0 R g Q x u := by
    calc _ ≤ (L.map fun a => ds T fun x u => (a.1 : ℝ) * ((if a.2.touch T x u then ell c0 R g Q x u else 0) + if a.2.marks T x ∨ a.2.marks T u then rr c0 R g Q x u else 0)).sum := by
          refine List.sum_le_sum fun a ha => ?_
          rw [ds_mul]
          exact mul_le_mul_of_nonneg_left (pay H e0 hp cl a.2 (ok a ha)) (Nat.cast_nonneg _)
      _ = _ := by
          rw [← ds_list]
          refine ds_congr fun x u _ => ?_
          simp only [Fh, Eh]
          rw [← List.sum_map_mul_right, ← List.sum_map_mul_right, ← List.sum_map_add]
          exact congrArg _ (List.map_congr_left fun a _ => by split_ifs <;> ring)
  have s2 := ell_bud H e0 bud
  have FE : ∀ x u, Eh x u ≤ Fh x u := fun x u => List.sum_le_sum fun a _ => by
    by_cases i : a.2.marks T x ∨ a.2.marks T u
    · have : a.2.touch T x u := by unfold Patch.touch; tauto
      rw [if_pos i, if_pos this]
    · rw [if_neg i]; split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
  have Fhr : ∀ x u y, T.Tri x u y → Fh u y = Fh x u := fun x u y t => congrArg List.sum (List.map_congr_left fun a _ => if_congr (touch_rot a.2 t) rfl rfl)
  have Ehs : ∀ x u, Eh u x = Eh x u := fun x u => congrArg List.sum (List.map_congr_left fun a _ => if_congr or_comm rfl rfl)
  have s3 : ds T (fun x u => (Fh x u - D) * ell c0 R g Q x u) ≤ ds T fun x u => if K x u then (F' x u - D) * ell c0 R g Q x u else 0 := by
    refine r.sum_tiles _ _ fun x u y t => ?_
    have p := ell_pos e0 hp t
    have a1 := Fhr _ _ _ t
    have a2 := (Fhr _ _ _ t.rot).trans a1
    have b1 := Fr _ _ _ t
    have b2 := (Fr _ _ _ t.rot).trans b1
    simp only [a1, a2, b1, b2]
    by_cases i : K x u
    · have i1 := kr _ _ _ t i
      have i2 := kr _ _ _ t.rot i1
      rw [if_pos i, if_pos i1, if_pos i2]
      have := mul_le_mul_of_nonneg_right (f1 x u t.xu i) p
      simp only [Fh] at this ⊢
      linarith
    · have i1 : ¬K u y := fun h => i (kr _ _ _ t.rot.rot (kr _ _ _ t.rot h))
      have i2 : ¬K y x := fun h => i (kr _ _ _ t.rot.rot h)
      rw [if_neg i, if_neg i1, if_neg i2]
      have := mul_le_mul_of_nonneg_right (f0 x u t.xu i) p
      simp only [Fh] at this ⊢
      linarith
  have sym : ∀ F : Fin nv → Fin nv → ℝ, ds T F = ds T fun x u => 1 / 2 * F x u + 1 / 2 * F u x := fun F => by
    rw [ds_add, ds_mul, ds_mul, ds_rev r F]; ring
  have s4 : ds T (fun x u => (Eh x u - D) * rr c0 R g Q x u) ≤ ds T fun x u => if K x u then (if K u x then (E' x u - D) * rr c0 R g Q x u else 0) else 0 := by
    rw [sym fun x u => (Eh x u - D) * rr c0 R g Q x u, sym fun x u => if K x u then (if K u x then (E' x u - D) * rr c0 R g Q x u else 0) else 0]
    refine ds_le fun x u e => ?_
    have p : 0 ≤ rr c0 R g Q x u + rr c0 R g Q u x := by have := half_pos H e; rw [half_sym H e] at this; linarith
    rw [Ehs x u, Es x u]
    by_cases i : K x u
    · by_cases i' : K u x
      · rw [if_pos i, if_pos i', if_pos i', if_pos i]
        have := mul_le_mul_of_nonneg_right (e1 x u e i i') p
        simp only [Eh] at this ⊢
        linarith
      · rw [if_pos i, if_neg i', if_neg i']
        have := mul_le_mul_of_nonneg_right ((Ehs x u).symm.le.trans ((FE u x).trans (f0 u x (r.rev e) i'))) p
        linarith
    · have z : (if K u x then (if K x u then (E' x u - D) * rr c0 R g Q u x else 0) else 0) = 0 := by rw [if_neg i]; split_ifs <;> rfl
      rw [if_neg i, z]
      have := mul_le_mul_of_nonneg_right ((FE x u).trans (f0 x u e i)) p
      linarith
  have s5 : ds T (fun x u => Fh x u * ell c0 R g Q x u + Eh x u * rr c0 R g Q x u) = ds T (fun x u => (Fh x u - D) * ell c0 R g Q x u) + ds T (fun x u => (Eh x u - D) * rr c0 R g Q x u)
      + D * (ds T (ell c0 R g Q) + ds T (rr c0 R g Q)) := by
    rw [mul_add, ← ds_mul, ← ds_mul, ← ds_add, ← ds_add, ← ds_add]
    exact ds_congr fun x u _ => by ring
  have s6 : ds T (fun x u => if K x u then (F' x u - D) * ell c0 R g Q x u + (if K u x then (E' x u - D) * rr c0 R g Q x u else 0) else 0)
      = ds T (fun x u => if K x u then (F' x u - D) * ell c0 R g Q x u else 0) + ds T fun x u => if K x u then (if K u x then (E' x u - D) * rr c0 R g Q x u else 0) else 0 := by
    rw [← ds_add]; exact ds_congr fun x u _ => by split_ifs <;> ring
  have := mul_le_mul_of_nonneg_left s2 D0
  rw [s6]
  linarith
end pay
/-- the basic inequality for a part of the triangulation (`part`), the known faces as they are -/
theorem part0 {c0 : ℝ} {Y : Fin nv → V} {R g : Fin nv → Fin nv → ℝ} (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1)
    {F : List (Triple nv)} (tri : ∀ f ∈ F, T.Tri f.1 f.2.1 f.2.2) (nd : (F.flatMap dl).Nodup) (w lam : Fin nv → ℤ) (e : Fin nv → Fin nv → ℤ × ℤ × ℤ × ℤ)
    (sy : ∀ x u, T.edge x u → e u x = op (e x u)) (po : ∀ x u, T.edge x u → NN (e x u)) {H : ℤ}
    (out : ∀ x u y, T.Tri x u y → (x, u) ∉ F.flatMap dl → TileBound c0 (sd w e x u) (sd w e u y) (sd w e y x) (H + lam x + lam u + lam y)) :
    2 ^ 16 * (2 * Real.pi * ∑ x, (w x : ℝ)) ≤ ds T (fun x u => if (x, u) ∈ F.flatMap dl then 2 ^ 16 * side c0 (sd w e x u).1 (sd w e x u).2.1 (sd w e x u).2.2.1 (sd w e x u).2.2.2 (R x u) (g x u) else 0)
      + H * ((∑ x, ((T.nbr x).card : ℝ)) / 3 - F.length)
      + (∑ x, ((T.nbr x).card : ℝ) * lam x - (F.map fun f => (lam f.1 + lam f.2.1 + lam f.2.2 : ℝ)).sum) := by
  set D := F.flatMap dl with hD
  let xx := fun x u => xs c0 (R x u) (g x u)
  let G := fun x u => 2 ^ 16 * side c0 (sd w e x u).1 (sd w e x u).2.1 (sd w e x u).2.2.1 (sd w e x u).2.2.2 (R x u) (g x u)
  have ex : ∀ x u, T.edge x u → xx x u = (c0 - ⟪Y x, Y u⟫) / (1 - c0) := fun x u a => by simp only [xx, xs]; rw [M.prd_eq a]
  have x0 : ∀ x u, T.edge x u → 0 ≤ xx x u := fun x u a => by
    rw [ex x u a]; exact div_nonneg (sub_nonneg.mpr (s.2 _ _ (r.ne a))) (by linarith)
  have x3 : ∀ x u, T.edge x u → xx x u ≤ 3 := fun x u a => by rw [ex x u a]; exact CertK.edge_lt h0 h1 M a
  have xr : ∀ x u, T.edge x u → xx u x = xx x u := fun x u a => by rw [ex x u a, ex u x (r.rev a), real_inner_comm]
  have a := M.basic r (fun x => (w x : ℝ)) (fun x u => ((e x u).1 + (e x u).2.1 * xx x u + (e x u).2.2.1 * xx x u ^ 2) / 2) (fun x u => (e x u).2.2.2 * xx x u)
    (fun x u a => div_nonneg ((po x u a).pos (x0 x u a) (x3 x u a)) (by norm_num)) (fun x u a => by simp only [sy x u a, op, xr x u a])
    (fun x u a => by simp only [sy x u a, op, xr x u a]; push_cast; ring)
  have b : 2 ^ 16 * (2 * Real.pi * ∑ x, (w x : ℝ)) ≤ ds T G := by
    refine (mul_le_mul_of_nonneg_left a (by norm_num)).trans (le_of_eq ?_)
    show _ = ∑ x, ∑ u ∈ T.nbr x, G x u
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun u _ => ?_
    simp only [G, side, sd, xx]; push_cast; ring
  have sp : ds T G = ds T (fun x u => if (x, u) ∈ D then G x u else 0) + ds T fun x u => if (x, u) ∈ D then 0 else G x u := by
    rw [← ds_add]; exact Star.ds_congr fun x u _ => by split_ifs <;> ring
  -- one face
  have one {x u y : Fin nv} (t : T.Tri x u y) {B : ℤ} (h : TileBound c0 (sd w e x u) (sd w e u y) (sd w e y x) B) : G x u + G u y + G y x ≤ B := by
    have := h _ _ _ _ (M.tile r s t)
    have e1 : R u y = R x u := M.R_tri t
    have e2 : R y x = R x u := (M.R_tri t.rot).trans e1
    simp only [G, e1, e2]
    rw [le_div_iff₀ (by norm_num)] at this; linarith
  have o : ds T (fun x u => if (x, u) ∈ D then 0 else G x u) ≤ ds T fun x u => if (x, u) ∈ D then 0 else (H / 3 + lam x : ℝ) := by
    refine r.sum_tiles _ _ fun x u y t => ?_
    by_cases i : (x, u) ∈ D
    · have i1 := known_rot tri t i
      have i2 := known_rot tri t.rot i1
      simp only [← hD] at i1 i2
      rw [if_pos i, if_pos i1, if_pos i2, if_pos i, if_pos i1, if_pos i2]
    · have i1 : (u, y) ∉ D := fun h => i (known_rot tri t.rot.rot (known_rot tri t.rot h))
      have i2 : (y, x) ∉ D := fun h => i (known_rot tri t.rot.rot h)
      simp only [if_neg i, if_neg i1, if_neg i2]
      have := one t (out x u y t i)
      push_cast at this; linarith
  have c : ds T (fun x u => if (x, u) ∈ D then 0 else (H / 3 + lam x : ℝ)) = ds T (fun x _ => (H / 3 + lam x : ℝ))
      - ds T fun x u => if (x, u) ∈ D then (H / 3 + lam x : ℝ) else 0 := by
    rw [← ds_sub]; exact Star.ds_congr fun x u _ => by split_ifs <;> ring
  have c1 : ds T (fun x _ => (H / 3 + lam x : ℝ)) = H * ((∑ x, ((T.nbr x).card : ℝ)) / 3) + ∑ x, ((T.nbr x).card : ℝ) * lam x := by
    unfold ds
    simp only [sum_const, nsmul_eq_mul, mul_add, sum_add_distrib]
    rw [← sum_mul]; ring
  have c2 : ds T (fun x u => if (x, u) ∈ D then (H / 3 + lam x : ℝ) else 0) = H * F.length + (F.map fun f => (lam f.1 + lam f.2.1 + lam f.2.2 : ℝ)).sum := by
    rw [sum_known tri nd fun x _ => (H / 3 + lam x : ℝ)]
    clear * -
    induction F with
    | nil => simp
    | cons f L ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; push_cast; ring
  rw [c, c1, c2] at o
  show _ ≤ ds T (fun x u => if (x, u) ∈ D then G x u else 0) + _ + _
  linarith


/-! ### The test with labels -/
/-- a star with its second ring -/
def Row.isRing : Row → Prop
  | .ring _ _ _ => True
  | _ => False

/-- the load of a face: `ys` the amounts of the stars, `rg` the rings -/
def ldF (ys : ℕ → ℕ) (rg : List Row) (f : ℕ × ℕ × ℕ) : ℕ := ys f.1 + ys f.2.1 + ys f.2.2 + chg rg fun R => f.1 ∈ R.marks ∨ f.2.1 ∈ R.marks ∨ f.2.2 ∈ R.marks
/-- the load of an edge between two known faces -/
def ldE (ys : ℕ → ℕ) (rg : List Row) (x y : ℕ) : ℕ := ys x + ys y + chg rg fun R => x ∈ R.marks ∨ y ∈ R.marks
/-- the coefficients of the side `x y` of a known face with the load `f`: `S` times ANGLE and what the patches leave; `K`: the largest load, `E`: the load of the edge -/
def jd {α : Type} (S q1 : ℕ) (w : α → ℤ) (e : α → α → ℤ × ℤ × ℤ × ℤ) (K f E : ℕ) (x y : α) : ℤ × ℤ × ℤ × ℤ :=
  (S * (w x + w y + (e x y).1) + 2 * S * ((f : ℤ) - K), S * (e x y).2.1, S * (e x y).2.2.1 + q1 * ((E : ℤ) - f), S * (e x y).2.2.2)

theorem ldF_rot (ys : ℕ → ℕ) (rg : List Row) (a b c : ℕ) : ldF ys rg (b, c, a) = ldF ys rg (a, b, c) := by
  have : (fun R : Row => b ∈ R.marks ∨ c ∈ R.marks ∨ a ∈ R.marks) = fun R => a ∈ R.marks ∨ b ∈ R.marks ∨ c ∈ R.marks := by funext R; exact propext (by tauto)
  unfold ldF; simp only [this]; ring
theorem ldE_symm (ys : ℕ → ℕ) (rg : List Row) (a b : ℕ) : ldE ys rg b a = ldE ys rg a b := by
  have : (fun R : Row => b ∈ R.marks ∨ a ∈ R.marks) = fun R => a ∈ R.marks ∨ b ∈ R.marks := by funext R; exact propext or_comm
  unfold ldE; simp only [this]; ring

/-- the stars as rows -/
def sg (n : ℕ) (ys : ℕ → ℕ) : List Row := (Icc 1 n).toList.map fun i => Row.one (ys i) i
theorem chg_app (a b : List Row) (D : Row → Prop) : chg (a ++ b) D = chg a D + chg b D := by unfold chg; rw [List.map_append, List.sum_append]
theorem chg_sg (n : ℕ) (ys : ℕ → ℕ) (a : ℕ) : chg (sg n ys) (fun R => a ∈ R.marks) ≤ ys a := by
  unfold chg sg
  rw [List.map_map, sum_map_toList]
  calc _ = ∑ i ∈ Icc 1 n, if a = i then ys i else 0 := sum_congr rfl fun i _ => by simp [Function.comp, Row.marks, Row.amt]
    _ ≤ ys a := by rw [sum_ite_eq]; split_ifs <;> omega
theorem chg_F (n : ℕ) (ys : ℕ → ℕ) (rg : List Row) (f : ℕ × ℕ × ℕ) : chg (sg n ys ++ rg) (fun R => f.1 ∈ R.marks ∨ f.2.1 ∈ R.marks ∨ f.2.2 ∈ R.marks) ≤ ldF ys rg f := by
  have a := chg_or (sg n ys) (fun R => f.1 ∈ R.marks) fun R => f.2.1 ∈ R.marks ∨ f.2.2 ∈ R.marks
  have b := chg_or (sg n ys) (fun R => f.2.1 ∈ R.marks) fun R => f.2.2 ∈ R.marks
  have := chg_sg n ys f.1; have := chg_sg n ys f.2.1; have := chg_sg n ys f.2.2
  rw [chg_app]; unfold ldF; omega
theorem chg_E (n : ℕ) (ys : ℕ → ℕ) (rg : List Row) (x y : ℕ) : chg (sg n ys ++ rg) (fun R => x ∈ R.marks ∨ y ∈ R.marks) ≤ ldE ys rg x y := by
  have a := chg_or (sg n ys) (fun R => x ∈ R.marks) fun R => y ∈ R.marks
  have := chg_sg n ys x; have := chg_sg n ys y
  rw [chg_app]; unfold ldE; omega

section labels
variable {n : ℕ} {φ : ℕ → Fin nv} {F : List (ℕ × ℕ × ℕ)} {h q : ℕ → ℕ} {V : Vl} {ys : ℕ → ℕ} {rg : List Row} {k : ℕ}

/-- **The inequality of the patches for a part of the triangulation**: the prices of the stars (`k` for each unseen vertex) and of the rings -/
theorem rows_le (P : Part T n φ F h q) (H : Hyp T c0 Y R g Q.q Q.e (mark T)) (e0 : Q.e = 0) (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 R g Q (fun _ => False) x u)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (J : POk V T c0 R g Q) {B : ℕ} (hB : ds T (pc T c0 R g Q) ≤ 3 * B)
    (good : ∀ R ∈ rg, R.Good T n φ h ∧ R.isRing) (mv : ∀ i, 1 ≤ i → i ≤ n → ¬(h i ≠ 0 ∧ fc F i = h i) → ys i + chg rg (fun R => i ∈ R.marks) ≤ k) :
    ∑ i ∈ Icc 1 n, (ys i : ℝ) * (f64 V.L ((T.nbr (φ i)).card - 4) : ℕ) + ∑ v ∈ Part.un n φ, (k : ℝ) * (f64 V.L ((T.nbr v).card - 4) : ℕ) + ((rg.map fun R => R.amt * R.pr V h 0).sum : ℕ)
      ≤ (3 * k : ℕ) * B + ds T fun x u => if (x, u) ∈ (F.map (Part.mp φ)).flatMap dl then
          ((ldF ys rg (Part.lb n φ x, Part.lb n φ u, Part.lb n φ (T.turn x u)) : ℕ) - (3 * k : ℕ)) * ell c0 R g Q x u
            + (if (u, x) ∈ (F.map (Part.mp φ)).flatMap dl then ((ldE ys rg (Part.lb n φ x) (Part.lb n φ u) : ℕ) - (3 * k : ℕ)) * rr c0 R g Q x u else 0) else 0 := by
  have r := H.r
  set rows := sg n ys ++ rg with hrows
  have good' : ∀ R ∈ rows, R.Good T n φ h := fun R hR => by
    rcases List.mem_append.mp hR with hR | hR
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR
      exact mem_Icc.mp (mem_toList.mp hi)
    · exact (good R hR).1
  have mk : ∀ R ∈ rows, ∀ v, (R.patch φ).marks T v → ∃ i ∈ R.marks, 1 ≤ i ∧ i ≤ n ∧ φ i = v := by
    intro R hR v k
    have g := good' R hR
    cases R with
    | one a x => exact ⟨x, by simp [Row.marks], g.1, g.2, k.symm⟩
    | two a x y =>
      rcases k with k | k
      · exact ⟨x, by simp [Row.marks], g.1.1, g.1.2.1, k.symm⟩
      · exact ⟨y, by simp [Row.marks], g.2.1.1, g.2.1.2.1, k.symm⟩
    | ring a x L =>
      rcases k with k | k
      · exact ⟨x, by simp [Row.marks], g.1.1, g.1.2.1, k.symm⟩
      · obtain ⟨i, hi, e⟩ := ring_all P r g k
        have := g.2.1 i hi
        exact ⟨i, by simp [Row.marks, hi], this.1, this.2.1, e⟩
  let L : List (ℕ × Patch nv) := rows.map (fun R => (R.amt, R.patch φ)) ++ (Part.un n φ).toList.map fun v => (k, Patch.one v)
  have ph : ∀ {a b : Fin nv}, (a, b) ∈ (F.map (Part.mp φ)).flatMap dl → ∃ j, 1 ≤ j ∧ j ≤ n ∧ φ j = a := by
    intro a b k
    rw [Part.dl_mp] at k
    obtain ⟨d, hd, e⟩ := List.mem_map.mp k
    have := P.ids hd
    exact ⟨d.1, this.1.1, this.1.2, congrArg Prod.fst e⟩
  have s1 : ∀ x u, (L.map fun a => if a.2.touch T x u then (a.1 : ℝ) else 0).sum
      = (chg rows fun R => (R.patch φ).touch T x u : ℕ) + ∑ v ∈ Part.un n φ, if x = v ∨ u = v ∨ T.turn x u = v then (k : ℝ) else 0 := by
    intro x u
    simp only [L, List.map_append, List.sum_append, List.map_map]
    congr 1
    · unfold chg
      rw [Nat.cast_list_sum, List.map_map]
      exact congrArg _ (List.map_congr_left fun R _ => by simp only [Function.comp]; split_ifs <;> simp)
    · rw [← sum_map_toList]
      exact congrArg _ (List.map_congr_left fun v _ => if_congr Iff.rfl rfl rfl)
  have s2 : ∀ x u, (L.map fun a => if a.2.marks T x ∨ a.2.marks T u then (a.1 : ℝ) else 0).sum
      = (chg rows fun R => (R.patch φ).marks T x ∨ (R.patch φ).marks T u : ℕ) + ∑ v ∈ Part.un n φ, if x = v ∨ u = v then (k : ℝ) else 0 := by
    intro x u
    simp only [L, List.map_append, List.sum_append, List.map_map]
    congr 1
    · unfold chg
      rw [Nat.cast_list_sum, List.map_map]
      exact congrArg _ (List.map_congr_left fun R _ => by simp only [Function.comp]; split_ifs <;> simp)
    · rw [← sum_map_toList]
      exact congrArg _ (List.map_congr_left fun v _ => if_congr Iff.rfl rfl rfl)
  -- a marked known vertex
  have lm : ∀ R ∈ rows, ∀ j, 1 ≤ j → j ≤ n → (R.patch φ).marks T (φ j) → j ∈ R.marks := fun R hR j j1 j2 k => by
    obtain ⟨i, hi, i1, i2, e⟩ := mk R hR _ k
    exact P.inj _ _ i1 i2 j1 j2 e ▸ hi
  have key := loads H e0 hp cl (L := L) (fun a ha => by
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hR with hR | hR
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hR; trivial
      · have := (good R hR).2
        cases R <;> trivial
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha; trivial) (D := ((3 * k : ℕ) : ℝ)) (B := B) (Nat.cast_nonneg _) hB (K := fun x u => (x, u) ∈ (F.map (Part.mp φ)).flatMap dl)
    (fun x u y t i => known_rot P.tri' t i) (F' := fun x u => (ldF ys rg (Part.lb n φ x, Part.lb n φ u, Part.lb n φ (T.turn x u)) : ℕ))
    (E' := fun x u => (ldE ys rg (Part.lb n φ x) (Part.lb n φ u) : ℕ)) (fun x u y t => by simp only [t.a.next, t.b.next]; rw [ldF_rot]) (fun x u => by rw [ldE_symm])
    (fun x u e i => ?_) (fun x u e i => ?_) fun x u e i i' => ?_
  · -- the prices
    refine le_trans ?_ (key.trans (le_of_eq (by congr!)))
    have e1 : (L.map fun a => (a.1 : ℝ) * a.2.val T (pcI T c0 R g Q (a.2.marks T))).sum
        = ∑ i ∈ Icc 1 n, (ys i : ℝ) * st T (pcI T c0 R g Q fun y => y = φ i) (φ i) + (rg.map fun A => (A.amt : ℝ) * (A.patch φ).val T (pcI T c0 R g Q ((A.patch φ).marks T))).sum
          + ∑ v ∈ Part.un n φ, (k : ℝ) * st T (pcI T c0 R g Q fun y => y = v) v := by
      simp only [L, hrows, sg, List.map_append, List.sum_append, List.map_map]
      rw [← sum_map_toList, ← sum_map_toList]; rfl
    rw [e1]
    have a1 : ∑ i ∈ Icc 1 n, (ys i : ℝ) * (f64 V.L ((T.nbr (φ i)).card - 4) : ℕ) ≤ ∑ i ∈ Icc 1 n, (ys i : ℝ) * st T (pcI T c0 R g Q fun y => y = φ i) (φ i) :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (J.L (φ i)) (Nat.cast_nonneg _)
    have a2 : ∑ v ∈ Part.un n φ, (k : ℝ) * (f64 V.L ((T.nbr v).card - 4) : ℕ) ≤ ∑ v ∈ Part.un n φ, (k : ℝ) * st T (pcI T c0 R g Q fun y => y = v) v :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (J.L v) (Nat.cast_nonneg _)
    have a3 : (((rg.map fun R => R.amt * R.pr V h 0).sum : ℕ) : ℝ) ≤ (rg.map fun A => (A.amt : ℝ) * (A.patch φ).val T (pcI T c0 R g Q ((A.patch φ).marks T))).sum := by
      rw [Nat.cast_list_sum, List.map_map]
      refine List.sum_le_sum fun R hR => ?_
      obtain ⟨g, u⟩ := good R hR
      simp only [Function.comp]
      rw [Nat.cast_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      cases R with
      | one a x => exact absurd u id
      | two a x y => exact absurd u id
      | ring a x L =>
        have hx := P.deg x g.1.1 g.1.2.1 g.1.2.2
        have := J.R (φ x) (φ (L.getD 0 0)) (g.2.2.2.1 0 (by have := (P.reg (φ x)).1; omega))
        rw [ring_word P g, cd, hx] at this
        exact this
    linarith
  · -- a known face
    have i1 := known_rot P.tri' (r.corner e) i
    have i2 := known_rot P.tri' (r.corner e).rot i1
    obtain ⟨a, a1, a2, ea⟩ := ph i
    obtain ⟨b, b1, b2, eb⟩ := ph i1
    obtain ⟨c, c1, c2, ec⟩ := ph i2
    have z0 : ∑ v ∈ Part.un n φ, (if x = v ∨ u = v ∨ T.turn x u = v then (k : ℝ) else 0) = 0 := by
      refine sum_eq_zero fun v hv => if_neg ?_
      rintro (rfl | rfl | k)
      · exact Part.mem_un.mp hv a a1 a2 ea
      · exact Part.mem_un.mp hv b b1 b2 eb
      · exact Part.mem_un.mp hv c c1 c2 (ec.trans k)
    rw [s1, z0, add_zero, Nat.cast_le, ← ec, ← ea, ← eb, P.lb_eq a1 a2, P.lb_eq b1 b2, P.lb_eq c1 c2]
    refine le_trans (chg_mono fun R hR k' => ?_) (chg_F n ys rg (a, b, c))
    rw [ea, eb] at k'
    rcases k' with k' | k' | k'
    · exact .inl (lm R hR a a1 a2 (ea ▸ k'))
    · exact .inr (.inl (lm R hR b b1 b2 (eb ▸ k')))
    · exact .inr (.inr (lm R hR c c1 c2 (ec ▸ k')))
  · -- an unknown face
    have t := r.corner e
    rw [s1]
    set y := T.turn x u with hy
    have i1 : (u, y) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => i (known_rot P.tri' t.rot.rot (known_rot P.tri' t.rot h))
    have i2 : (y, x) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => i (known_rot P.tri' t.rot.rot h)
    have co : ∀ v w, T.edge v w → (v, w) ∉ (F.map (Part.mp φ)).flatMap dl → ((chg rows fun R => (R.patch φ).marks T v : ℕ) : ℝ) + (∑ v' ∈ Part.un n φ, if v = v' then (k : ℝ) else 0) ≤ k := by
      intro v w e no
      rw [sum_ite_eq]
      rcases Part.cases (n := n) (φ := φ) v with ⟨j, j1, j2, rfl⟩ | hv
      · rw [if_neg (Part.not_un j1 j2), add_zero, Nat.cast_le]
        refine le_trans (chg_mono fun R hR k => lm R hR j j1 j2 k) ?_
        refine le_trans ?_ (mv j j1 j2 fun c => no (P.full r j1 j2 c.1 c.2 e))
        rw [chg_app]; exact Nat.add_le_add_right (chg_sg n ys j) _
      · rw [if_pos hv, chg_zero fun R hR k => by obtain ⟨i, -, i1, i2, e⟩ := mk R hR _ k; exact Part.mem_un.mp hv i i1 i2 e]; simp
    have a := co x u t.xu i
    have b := co u y t.uy i1
    have d := co y x t.yx i2
    have ch : chg rows (fun R => (R.patch φ).touch T x u) ≤ chg rows (fun R => (R.patch φ).marks T x) + (chg rows (fun R => (R.patch φ).marks T u) + chg rows (fun R => (R.patch φ).marks T y)) :=
      (chg_or _ _ _).trans (Nat.add_le_add_left (chg_or _ _ _) _)
    have ch : ((chg rows fun R => (R.patch φ).touch T x u : ℕ) : ℝ) ≤ (chg rows fun R => (R.patch φ).marks T x : ℕ) + ((chg rows fun R => (R.patch φ).marks T u : ℕ) + (chg rows fun R => (R.patch φ).marks T y : ℕ)) := by
      exact_mod_cast ch
    have su : ∑ v ∈ Part.un n φ, (if x = v ∨ u = v ∨ y = v then (k : ℝ) else 0) ≤ (∑ v ∈ Part.un n φ, if x = v then (k : ℝ) else 0) + ((∑ v ∈ Part.un n φ, if u = v then (k : ℝ) else 0)
        + ∑ v ∈ Part.un n φ, if y = v then (k : ℝ) else 0) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      have m0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      exact sum_le_sum fun v _ => by split_ifs <;> first | linarith | tauto
    push_cast; linarith
  · -- an edge between two known faces
    obtain ⟨a, a1, a2, ea⟩ := ph i
    obtain ⟨b, b1, b2, eb⟩ := ph i'
    have z0 : ∑ v ∈ Part.un n φ, (if x = v ∨ u = v then (k : ℝ) else 0) = 0 := by
      refine sum_eq_zero fun v hv => if_neg ?_
      rintro (rfl | rfl)
      · exact Part.mem_un.mp hv a a1 a2 ea
      · exact Part.mem_un.mp hv b b1 b2 eb
    rw [s2, z0, add_zero, Nat.cast_le, ← ea, ← eb, P.lb_eq a1 a2, P.lb_eq b1 b2]
    refine le_trans (chg_mono fun R hR k' => ?_) (chg_E n ys rg a b)
    rcases k' with k' | k'
    · exact .inl (lm R hR a a1 a2 k')
    · exact .inr (lm R hR b b1 b2 k')
end labels

section final
variable {n : ℕ} {φ : ℕ → Fin nv} {F : List (ℕ × ℕ × ℕ)} {h q lo : ℕ → ℕ} {m : ℕ} {l : List ℕ} {V : Vl} {ys : ℕ → ℕ} {rg : List Row} {k : ℕ}
  {w lam : ℕ → ℤ} {wu lu eta pu : ℕ → ℤ} {C : ℤ × ℤ × ℤ} {e : ℕ → ℕ → ℤ × ℤ × ℤ × ℤ} {mx : ℕ × ℕ × ℕ → ℤ} {co : ℕ → ℕ → ℕ → ℤ} {Hh : ℤ} {b : ℕ → ℤ} {U pn : ℤ}

/-- the load of the edge `x y` as it counts: `K` if one of its faces is not known -/
def ldG (ys : ℕ → ℕ) (rg : List Row) (F : List (ℕ × ℕ × ℕ)) (K x y : ℕ) : ℕ := if (y, x) ∈ F.flatMap dl then ldE ys rg x y else K

/-- one dart: `S` times ANGLE and what the patches leave -/
theorem dart {o S q1 : ℕ} (oS : Q.S = o * S) (oq : Q.q = o * q1) (a : ℤ × ℤ × ℤ × ℤ) (f E K : ℕ) (x u : Fin nv) :
    Q.S * (2 ^ 16 * side c0 a.1 a.2.1 a.2.2.1 a.2.2.2 (R x u) (g x u)) + (((f : ℝ) - K) * ell c0 R g Q x u + ((E : ℝ) - K) * rr c0 R g Q x u)
      = o * (2 ^ 16 * side c0 (S * a.1 + 2 * S * ((f : ℤ) - K)) (S * a.2.1) (S * a.2.2.1 + q1 * ((E : ℤ) - f)) (S * a.2.2.2) (R x u) (g x u)) - ((f : ℝ) - K) * (Q.b / 3) := by
  unfold side ell rr oo xx
  rw [oS, oq]; push_cast; ring

/-- **The step JOINT.** No triangulation with the known part `Part T n φ F h q` belongs to a configuration.
As in `angle`; in addition amounts `ys i` of the stars of the known vertices, `rg` of rings around closed vertices, `k` of the unseen vertices, `3 k` the largest load of an unknown face;
`V`: the prices for the cost with the parameters `Q = o (S, q1, b1)`, `B`: the budget. The coefficients of the sides of the known faces are at the scale `S`, the terms of the vertices at the scale `Q.S`. -/
theorem joint (P : Part T n φ F h q) (H : Hyp T c0 Y R g Q.q Q.e (mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0) (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 R g Q (fun _ => False) x u)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (J : POk V T c0 R g Q) {B : ℕ} (hB : ds T (pc T c0 R g Q) ≤ 3 * B)
    (cov : Grid.Cov c0 m l) (m0 : 0 < m) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (low : ∀ i, 1 ≤ i → i ≤ n → h i = 0 → lo i ≤ (T.nbr (φ i)).card)
    {o S q1 b1 : ℕ} (oS : Q.S = o * S) (oq : Q.q = o * q1) (ob : Q.b = o * b1)
    (good : ∀ A ∈ rg, A.Good T n φ h ∧ A.isRing) (mv : ∀ i, 1 ≤ i → i ≤ n → ¬(h i ≠ 0 ∧ fc F i = h i) → ys i + chg rg (fun A => i ∈ A.marks) ≤ k)
    (cn : NN (com C)) (en : ∀ x y, (x, y) ∈ F.flatMap dl → (y, x) ∈ F.flatMap dl → NN (e x y) ∧ e y x = op (e x y))
    (eb : ∀ x y, (x, y) ∈ F.flatMap dl → (y, x) ∉ F.flatMap dl → e x y = com C)
    (known : ∀ f ∈ F, ∀ j < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD j 0) i0 (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) f.1 f.2.1) f.1 f.2.1)
        + ndv4 (l.getD j 0) i1 (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) f.2.1 f.2.2) f.2.1 f.2.2)
        + ndv4 (l.getD j 0) i2 (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) f.2.2 f.1) f.2.2 f.1) ≤ mx f + b1 * ((ldF ys rg f : ℤ) - (3 * k : ℕ)))
    (slot : ∀ i, 1 ≤ i → i ≤ n → ¬ (h i ≠ 0 ∧ fc F i = h i) → Slot l m co (w i) (lam i))
    (slotu : n < nv → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → Slot l m co (wu j) (lu j))
    (out : ∀ k < l.length, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 (l.getD k 0) i0 (com C) + ndv4 (l.getD k 0) i1 (com C) + ndv4 (l.getD k 0) i2 (com C) + co k i2 i0 + co k i0 i1 + co k i1 i2 ≤ Hh)
    (b1' : ∀ i, 1 ≤ i → i ≤ n → h i ≠ 0 → Q.S * (((h i : ℤ) - fc F i) * lam i) - ys i * f64 V.L (h i - 4) ≤ b i)
    (b2 : ∀ i, 1 ≤ i → i ≤ n → h i = 0 → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → lo i ≤ j → Q.S * (((j : ℤ) - fc F i) * lam i - eta j) - ys i * f64 V.L (j - 4) ≤ b i)
    (b3 : n < nv → ∀ j, 4 ≤ j → j ≤ 7 → q j ≠ 0 → (pu j : ℝ) ≤ 2 * Real.pi * 65536 * wu j ∧ Q.S * (j * lu j - eta j - pu j) - k * f64 V.L (j - 4) ≤ U)
    (pn1 : (pn : ℝ) ≤ 2 * Real.pi * 65536 * ∑ i ∈ Icc 1 n, (w i : ℝ))
    (fin : o * (F.map mx).sum + (3 * k : ℕ) * B + Q.S * (Hh * (2 * nv - 4 - F.length) + ∑ j ∈ Icc 4 7, (q j : ℤ) * eta j) + ∑ i ∈ Icc 1 n, b i + (nv - n) * U
      < Q.S * pn + (rg.map fun A => A.amt * A.pr V h 0).sum) : False := by
  have r := H.r
  set D := F.flatMap dl with hD
  let L := Part.lb n φ
  let wv : Fin nv → ℤ := fun v => if v ∈ Part.un n φ then wu (T.nbr v).card else w (L v)
  let lv : Fin nv → ℤ := fun v => if v ∈ Part.un n φ then lu (T.nbr v).card else lam (L v)
  let ev : Fin nv → Fin nv → ℤ × ℤ × ℤ × ℤ := fun x u => if (L x, L u) ∈ D ∧ (L u, L x) ∈ D then e (L x) (L u) else com C
  have wk : ∀ i, 1 ≤ i → i ≤ n → wv (φ i) = w i := fun i i1 i2 => by simp only [wv, if_neg (Part.not_un i1 i2), L, P.lb_eq i1 i2]
  have lk : ∀ i, 1 ≤ i → i ≤ n → lv (φ i) = lam i := fun i i1 i2 => by simp only [lv, if_neg (Part.not_un i1 i2), L, P.lb_eq i1 i2]
  have wn : ∀ v ∈ Part.un n φ, wv v = wu (T.nbr v).card := fun v hv => if_pos hv
  have ln : ∀ v ∈ Part.un n φ, lv v = lu (T.nbr v).card := fun v hv => if_pos hv
  have unN : ∀ v ∈ Part.un n φ, n < nv ∧ q (T.nbr v).card ≠ 0 := fun v hv => by
    refine ⟨?_, P.quota_pos fun i i1 i2 _ => Part.mem_un.mp hv i i1 i2⟩
    have c := P.card_un
    have : (0 : ℝ) < ((Part.un n φ).card : ℝ) := by exact_mod_cast card_pos.mpr ⟨v, hv⟩
    rw [c] at this
    exact_mod_cast sub_pos.mp this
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
  have a := part0 r H.M H.s h0 H.c1 P.tri' (P.nodup r) wv lv ev
    (fun x u _ => by
      simp only [ev]
      split_ifs with c d d
      · exact (en _ _ d.1 d.2).2
      · exact absurd ⟨c.2, c.1⟩ d
      · exact absurd ⟨d.2, d.1⟩ c
      · exact opc.symm)
    (fun x u _ => by simp only [ev]; split_ifs with c; exacts [(en _ _ c.1 c.2).1, cn])
    (H := Hh)
    (fun x u y t no => by
      have n1 : (u, y) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => no (known_rot P.tri' t.rot.rot (known_rot P.tri' t.rot h))
      have n2 : (y, x) ∉ (F.map (Part.mp φ)).flatMap dl := fun h => no (known_rot P.tri' t.rot.rot h)
      have ec : ∀ x u, (x, u) ∉ (F.map (Part.mp φ)).flatMap dl → ev x u = com C := fun x u no => if_neg fun k => no (back x u k.1)
      have sl : ∀ x u, T.edge x u → (x, u) ∉ (F.map (Part.mp φ)).flatMap dl → Slot l m co (wv x) (lv x) := fun x u k no => by
        rcases Part.cases (n := n) (φ := φ) x with ⟨i, i1, i2, rfl⟩ | hx
        · rw [wk i i1 i2, lk i i1 i2]
          exact slot i i1 i2 fun c => no (P.full r i1 i2 c.1 c.2 k)
        · rw [wn x hx, ln x hx]
          exact slotu (unN x hx).1 _ (P.reg x).1 (P.reg x).2 (unN x hx).2
      have := bound_out cov m0 (f := com C) (H := Hh) out (sl _ _ t.xu no) (sl _ _ t.uy n1) (sl _ _ t.yx n2)
      simpa only [sd, ec _ _ no, ec _ _ n1, ec _ _ n2] using this)
  have c := rows_le P H e0 hp cl J hB good mv
  -- the known faces
  have kn : ((Q.S : ℕ) : ℝ) * ds T (fun x u => if (x, u) ∈ (F.map (Part.mp φ)).flatMap dl then
          2 ^ 16 * side c0 (sd wv ev x u).1 (sd wv ev x u).2.1 (sd wv ev x u).2.2.1 (sd wv ev x u).2.2.2 (R x u) (g x u) else 0)
      + ds T (fun x u => if (x, u) ∈ (F.map (Part.mp φ)).flatMap dl then
          ((ldF ys rg (Part.lb n φ x, Part.lb n φ u, Part.lb n φ (T.turn x u)) : ℕ) - (3 * k : ℕ)) * ell c0 R g Q x u
            + (if (u, x) ∈ (F.map (Part.mp φ)).flatMap dl then ((ldE ys rg (Part.lb n φ x) (Part.lb n φ u) : ℕ) - (3 * k : ℕ)) * rr c0 R g Q x u else 0) else 0)
      ≤ o * ((F.map mx).sum : ℤ) := by
    let Z := fun x u => ((Q.S : ℕ) : ℝ) * (2 ^ 16 * side c0 (sd wv ev x u).1 (sd wv ev x u).2.1 (sd wv ev x u).2.2.1 (sd wv ev x u).2.2.2 (R x u) (g x u))
      + (((ldF ys rg (Part.lb n φ x, Part.lb n φ u, Part.lb n φ (T.turn x u)) : ℕ) - (3 * k : ℕ)) * ell c0 R g Q x u
            + (if (u, x) ∈ (F.map (Part.mp φ)).flatMap dl then ((ldE ys rg (Part.lb n φ x) (Part.lb n φ u) : ℕ) - (3 * k : ℕ)) * rr c0 R g Q x u else 0))
    rw [← ds_mul, ← ds_add]
    have e1 : ds T (fun x u => (((Q.S : ℕ) : ℝ) * if (x, u) ∈ (F.map (Part.mp φ)).flatMap dl then
          2 ^ 16 * side c0 (sd wv ev x u).1 (sd wv ev x u).2.1 (sd wv ev x u).2.2.1 (sd wv ev x u).2.2.2 (R x u) (g x u) else 0)
        + if (x, u) ∈ (F.map (Part.mp φ)).flatMap dl then
          ((ldF ys rg (Part.lb n φ x, Part.lb n φ u, Part.lb n φ (T.turn x u)) : ℕ) - (3 * k : ℕ)) * ell c0 R g Q x u
            + (if (u, x) ∈ (F.map (Part.mp φ)).flatMap dl then ((ldE ys rg (Part.lb n φ x) (Part.lb n φ u) : ℕ) - (3 * k : ℕ)) * rr c0 R g Q x u else 0) else 0)
        = ds T fun x u => if (x, u) ∈ (F.map (Part.mp φ)).flatMap dl then Z x u else 0 := ds_congr fun x u _ => by
      by_cases i : (x, u) ∈ (F.map (Part.mp φ)).flatMap dl
      · simp only [if_pos i, Z]
      · simp only [if_neg i, mul_zero, add_zero]
    rw [e1, sum_known P.tri' (P.nodup r) Z, List.map_map, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
    refine List.sum_le_sum fun f hf => ?_
    have x := P.lt f hf
    have y := P.lab f hf
    have t := P.tri f hf
    have d {p : ℕ × ℕ} (hp : p ∈ dl f) : p ∈ D := List.mem_flatMap.mpr ⟨f, hf, hp⟩
    have d1 : (f.1, f.2.1) ∈ D := d (by simp [dl])
    have d2 : (f.2.1, f.2.2) ∈ D := d (by simp [dl])
    have d3 : (f.2.2, f.1) ∈ D := d (by simp [dl])
    have zk : ∀ x y z, (x, y) ∈ D → 1 ≤ z → z ≤ n → T.turn (φ x) (φ y) = φ z → ldF ys rg (x, y, z) = ldF ys rg f →
        Z (φ x) (φ y) = o * (2 ^ 16 * side c0 (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) x y) x y).1 (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) x y) x y).2.1
          (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) x y) x y).2.2.1 (jd S q1 w e (3 * k) (ldF ys rg f) (ldG ys rg F (3 * k) x y) x y).2.2.2 (R (φ x) (φ y)) (g (φ x) (φ y)))
          - ((ldF ys rg f : ℕ) - (3 * k : ℕ)) * (Q.b / 3) := by
      intro x y z hx z1 z2 tz lf
      have i := P.ids hx
      have E : (if (φ y, φ x) ∈ (F.map (Part.mp φ)).flatMap dl then ((ldE ys rg (Part.lb n φ (φ x)) (Part.lb n φ (φ y)) : ℕ) - ((3 * k : ℕ) : ℝ)) * rr c0 R g Q (φ x) (φ y) else 0)
          = (((ldG ys rg F (3 * k) x y : ℕ) : ℝ) - ((3 * k : ℕ) : ℝ)) * rr c0 R g Q (φ x) (φ y) := by
        rw [P.lb_eq i.1.1 i.1.2, P.lb_eq i.2.1 i.2.2]
        unfold ldG
        by_cases j : (y, x) ∈ F.flatMap dl
        · rw [if_pos j, if_pos ((P.mem_dl i.2.1 i.2.2 i.1.1 i.1.2).mpr j)]
        · rw [if_neg j, if_neg fun h => j ((P.mem_dl i.2.1 i.2.2 i.1.1 i.1.2).mp h), sub_self, zero_mul]
      simp only [Z]
      rw [E, tz, P.lb_eq i.1.1 i.1.2, P.lb_eq i.2.1 i.2.2, P.lb_eq z1 z2, lf, sdk _ _ hx, dart oS oq]
      unfold jd sd
      rfl
    have tb := bound4 cov m0 (known f hf) _ _ _ _ (H.M.tile r H.s t)
    have R1 : R (φ f.2.1) (φ f.2.2) = R (φ f.1) (φ f.2.1) := H.M.R_tri t
    have R2 : R (φ f.2.2) (φ f.1) = R (φ f.1) (φ f.2.1) := (H.M.R_tri t.rot).trans R1
    simp only [Function.comp, Part.mp]
    rw [zk f.1 f.2.1 f.2.2 d1 (by omega) y.2.2 t.a.next rfl, zk f.2.1 f.2.2 f.1 d2 y.1 (by omega) t.b.next (ldF_rot ys rg f.1 f.2.1 f.2.2),
      zk f.2.2 f.1 f.2.1 d3 (by omega) y.2.1 t.c.next ((ldF_rot ys rg _ _ _).trans (ldF_rot ys rg f.1 f.2.1 f.2.2)), R1, R2]
    rw [le_div_iff₀ (by norm_num)] at tb
    have o0 : (0 : ℝ) ≤ o := Nat.cast_nonneg _
    have tb := mul_le_mul_of_nonneg_left tb o0
    rw [ob]
    push_cast at tb ⊢
    linarith
  -- the sums
  have dg : (∑ v, ((T.nbr v).card : ℝ)) = 6 * nv - 12 := by
    have : ((∑ v, (T.nbr v).card : ℕ) : ℝ) + 12 = 6 * nv := by exact_mod_cast deg
    push_cast at this; linarith
  have s2 : ((F.map (Part.mp φ)).map fun f : Triple nv => (lv f.1 + lv f.2.1 + lv f.2.2 : ℝ)).sum = ∑ i ∈ Icc 1 n, (fc F i : ℝ) * lam i := by
    rw [← P.sum_fc fun i => (lam i : ℝ), List.map_map]
    refine congrArg _ (List.map_congr_left fun f hf => ?_)
    have x := P.lt f hf
    have y := P.lab f hf
    simp only [Function.comp, Part.mp, lk _ y.1 (by omega : f.1 ≤ n), lk _ (by omega : 1 ≤ f.2.1) y.2.1, lk _ (by omega : 1 ≤ f.2.2) y.2.2]
  rw [s2, dg, List.length_map, P.split, P.split] at a
  have t1 : ∑ i ∈ Icc 1 n, ((wv (φ i) : ℤ) : ℝ) = ∑ i ∈ Icc 1 n, (w i : ℝ) := sum_congr rfl fun i hi => by rw [wk i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have t2 : ∑ v ∈ Part.un n φ, ((wv v : ℤ) : ℝ) = ∑ v ∈ Part.un n φ, (wu (T.nbr v).card : ℝ) := sum_congr rfl fun v hv => by rw [wn v hv]
  have t3 : ∑ i ∈ Icc 1 n, ((T.nbr (φ i)).card : ℝ) * lv (φ i) = ∑ i ∈ Icc 1 n, ((T.nbr (φ i)).card : ℝ) * lam i := sum_congr rfl fun i hi => by rw [lk i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2]
  have t4 : ∑ v ∈ Part.un n φ, ((T.nbr v).card : ℝ) * lv v = ∑ v ∈ Part.un n φ, ((T.nbr v).card : ℝ) * lu (T.nbr v).card := sum_congr rfl fun v hv => by rw [ln v hv]
  rw [t1, t2, t3, t4] at a
  have qu := P.quota fun j => (eta j : ℝ)
  -- the known vertices
  have k1 : ∑ i ∈ Icc 1 n, (((Q.S : ℕ) : ℝ) * (((T.nbr (φ i)).card : ℝ) * lam i - fc F i * lam i) - (ys i : ℝ) * (f64 V.L ((T.nbr (φ i)).card - 4) : ℕ))
      ≤ ∑ i ∈ Icc 1 n, ((b i : ℝ) + ((Q.S : ℕ) : ℝ) * if h i = 0 then (eta (T.nbr (φ i)).card : ℝ) else 0) := by
    refine sum_le_sum fun i hi => ?_
    obtain ⟨i1, i2⟩ := mem_Icc.mp hi
    split_ifs with z
    · have := b2 i i1 i2 z _ (P.reg (φ i)).1 (P.reg (φ i)).2 (P.quota_pos fun j j1 j2 nz e => nz (P.inj _ _ j1 j2 i1 i2 e ▸ z)) (low i i1 i2 z)
      have : ((Q.S : ℕ) : ℝ) * ((((T.nbr (φ i)).card : ℝ) - fc F i) * lam i - eta (T.nbr (φ i)).card) - ys i * (f64 V.L ((T.nbr (φ i)).card - 4) : ℕ) ≤ b i := by exact_mod_cast this
      linarith
    · have := b1' i i1 i2 z
      have : ((Q.S : ℕ) : ℝ) * (((h i : ℝ) - fc F i) * lam i) - ys i * (f64 V.L (h i - 4) : ℕ) ≤ b i := by exact_mod_cast this
      rw [P.deg i i1 i2 z]; linarith
  -- the unseen vertices
  have k2 : ∑ v ∈ Part.un n φ, (((Q.S : ℕ) : ℝ) * (((T.nbr v).card : ℝ) * lu (T.nbr v).card - 2 * Real.pi * 65536 * wu (T.nbr v).card) - (k : ℝ) * (f64 V.L ((T.nbr v).card - 4) : ℕ))
      ≤ ∑ v ∈ Part.un n φ, ((U : ℝ) + ((Q.S : ℕ) : ℝ) * eta (T.nbr v).card) := by
    refine sum_le_sum fun v hv => ?_
    obtain ⟨nN, qv⟩ := unN v hv
    obtain ⟨x, y⟩ := b3 nN _ (P.reg v).1 (P.reg v).2 qv
    have y : ((Q.S : ℕ) : ℝ) * (((T.nbr v).card : ℝ) * lu (T.nbr v).card - eta (T.nbr v).card - pu (T.nbr v).card) - k * (f64 V.L ((T.nbr v).card - 4) : ℕ) ≤ U := by exact_mod_cast y
    have x := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) Q.S)
    linarith
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, P.card_un, ← mul_sum] at k1 k2
  generalize (rg.map fun A => A.amt * A.pr V h 0).sum = W at fin c
  generalize (F.map mx).sum = Mx at fin kn
  have fin : (o : ℝ) * (Mx : ℝ) + (3 * k : ℕ) * B + ((Q.S : ℕ) : ℝ) * (Hh * (2 * nv - 4 - F.length) + ∑ j ∈ Icc 4 7, (q j : ℝ) * eta j) + ∑ i ∈ Icc 1 n, (b i : ℝ) + (nv - n) * U
      < ((Q.S : ℕ) : ℝ) * pn + (W : ℕ) := by exact_mod_cast fin
  have S0 : (0 : ℝ) ≤ ((Q.S : ℕ) : ℝ) := Nat.cast_nonneg _
  have a := mul_le_mul_of_nonneg_left a S0
  have pn1 := mul_le_mul_of_nonneg_left pn1 S0
  rw [qu] at fin
  rw [← mul_sum] at c
  generalize ds T _ = Z1 at a kn
  generalize ds T _ = Z2 at c kn
  linarith
end final

end Tammes.Cut
