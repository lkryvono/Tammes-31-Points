import Tammes.StarSlack

/-! # What the price of a star pays (worker E, interface of the cut JOINT, cert/work/x1/turbo/cuts/JOINT.md)

`I`: the marked vertices of a patch (one star, or a star with its second ring). The half refunds of the edges without a marked end are not needed for the price: `costI` is the cost of a face
without them. `POk`: the numbers of the table `V` are lower bounds with `costI`; this is statement (1) of JOINT.md, a little more than `VOk`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
variable {nv : ℕ}

/-- half the refund of the edge `x u` -/
def half (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (q : ℤ) (x u : Fin nv) : ℝ := q / 2 * (xx c0 R g x u ^ 2 * (oo R g x u + oo R g u x))
/-- half the refund, if no end of the edge is marked -/
def outI (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (q : ℤ) (I : Fin nv → Prop) (x u : Fin nv) : ℝ := if I x ∨ I u then 0 else half c0 R g q x u
/-- **the cost of a face without the half refunds of its edges that have no marked end** -/
def pcI (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (P : Pm) (I : Fin nv → Prop) (x u : Fin nv) : ℝ :=
  pc T c0 R g P x u - (outI c0 R g P.q I x u + outI c0 R g P.q I u (T.turn x u) + outI c0 R g P.q I (T.turn x u) x)

/-- **Statement (1)**: the numbers of the table are lower bounds of the stars and of the stars with their second rings, without the half refunds outside -/
structure POk (V : Vl) (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (P : Pm) : Prop where
  L : ∀ v, (f64 V.L (cd T v) : ℝ) ≤ st T (pcI T c0 R g P fun y => y = v) v
  R : ∀ v u, T.edge v u → (f40 (V.R (cd T v)) (cod (wd T v u)) : ℝ) ≤ Rs T (pcI T c0 R g P fun y => y = v ∨ T.edge v y) v

/-- the form of `RowsOk` for statement (1); a face without any refund has a nonnegative cost -/
def RowsJ (c0 : ℝ) (nv : ℕ) (P : Pm) (V : Vl) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → (∀ x u, T.edge x u → 0 ≤ pcI T c0 R g P (fun _ => False) x u) ∧ POk V T c0 R g P

/-! ### The shares of the sides without the correction for low degrees -/
section
variable {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm}
variable (c0 R g P) in
/-- the share of a side without refund -/
def ell (x u : Fin nv) : ℝ := 2 * P.S * oo R g x u - P.q * (xx c0 R g x u ^ 2 * oo R g x u) - P.b / 3
variable (c0 R g P) in
/-- the share of an end of an edge in the refund -/
def rr (x u : Fin nv) : ℝ := P.q * (xx c0 R g x u ^ 2 * oo R g x u)
variable (c0 R g P) in
def shI (I : Fin nv → Prop) (x u : Fin nv) : ℝ := ell c0 R g P x u + if I x ∨ I u then half c0 R g P.q x u else 0

theorem pcI_eq (e0 : P.e = 0) (I : Fin nv → Prop) (x u : Fin nv) : pcI T c0 R g P I x u = shI c0 R g P I x u + shI c0 R g P I u (T.turn x u) + shI c0 R g P I (T.turn x u) x := by
  unfold pcI pc cost shr outI shI ell half
  rw [e0]
  split_ifs <;> (push_cast; ring)
theorem pcI_all (x u : Fin nv) : pcI T c0 R g P (fun _ => True) x u = pc T c0 R g P x u := by simp [pcI, outI]

variable (H : Hyp T c0 Y R g P.q P.e (mark T))
include H
theorem half_sym {x u : Fin nv} (k : T.edge x u) : half c0 R g P.q x u = (rr c0 R g P x u + rr c0 R g P u x) / 2 := by
  unfold half rr; rw [H.xr k]; push_cast; ring
theorem half_pos {x u : Fin nv} (k : T.edge x u) : 0 ≤ half c0 R g P.q x u := by
  have := H.conv k
  unfold half; positivity
theorem ds_half (I : Fin nv → Fin nv → Prop) (s : ∀ x u, I x u ↔ I u x) : ds T (fun x u => if I x u then half c0 R g P.q x u else 0) = ds T fun x u => if I x u then rr c0 R g P x u else 0 := by
  have a := ds_rev H.r fun x u => if I x u then rr c0 R g P x u else 0
  have b : ds T (fun x u => if I x u then half c0 R g P.q x u else 0)
      = 1 / 2 * ds T (fun x u => if I x u then rr c0 R g P x u else 0) + 1 / 2 * ds T fun x u => if I u x then rr c0 R g P u x else 0 := by
    rw [← ds_mul, ← ds_mul, ← ds_add]
    refine ds_congr fun x u k => ?_
    rw [half_sym H k, if_congr (s u x) rfl rfl]
    split_ifs <;> ring
  rw [b, a]; ring

variable (e0 : P.e = 0) (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 R g P (fun _ => False) x u)
include e0 hp
omit H in
theorem ell_pos {x u y : Fin nv} (t : T.Tri x u y) : 0 ≤ ell c0 R g P x u + ell c0 R g P u y + ell c0 R g P y x := by
  have := hp x u t.xu
  rw [pcI_eq e0, t.a.next] at this
  simpa [shI] using this
theorem cost_I (I : Fin nv → Prop) : Cost T (pcI T c0 R g P I) where
  rot x u k := by
    rw [pcI_eq e0, pcI_eq e0, (H.r.corner k).b.next]; ring
  pos x u k := by
    have t := H.r.corner k
    have a := ell_pos e0 hp t
    have s : ∀ {x u}, T.edge x u → ell c0 R g P x u ≤ shI c0 R g P I x u := fun k => by
      have := half_pos H k
      unfold shI; split_ifs <;> linarith
    rw [pcI_eq e0]
    linarith [s t.xu, s t.uy, s t.yx]
omit hp in
/-- the budget in shares -/
theorem ell_bud {B : ℝ} (hB : ds T (pc T c0 R g P) ≤ 3 * B) : ds T (ell c0 R g P) + ds T (rr c0 R g P) ≤ B := by
  have a : ds T (pc T c0 R g P) = 3 * ds T (shI c0 R g P fun _ => True) := by
    rw [← ds_three H.r]
    exact ds_congr fun x u _ => by rw [← pcI_all, pcI_eq e0]
  have b := ds_half H (fun _ _ => True) fun _ _ => Iff.rfl
  simp only [if_true] at b
  have c : ds T (shI c0 R g P fun _ => True) = ds T (ell c0 R g P) + ds T (half c0 R g P.q) := by
    rw [← ds_add]; exact ds_congr fun x u _ => by simp [shI]
  have b : ds T (half c0 R g P.q) = ds T (rr c0 R g P) := b
  rw [a, c, b] at hB
  linarith
end

end Tammes.Star
