import Tammes.CubConf
import Tammes.CertSplit

/-! # The exit of the tree checker: an empty box of products closes a leaf

`tk`: the ticks `Lo, Hi` contain the box `X` of the tree checker (24 bits for each pair, units (1 - c0)/1024). `dead_of_emp`: then the leaf is empty. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset CertK Gen Hull27
open scoped RealInnerProductSpace

/-- the ticks of the edge `e = u v` contain the interval of the box `X` -/
def tk1 (cn cd X Lo Hi u v e : ℕ) : Bool :=
  nd (Nat.blt (Nat.div (CertK.fld X (CertK.ix u v)) 4096) 3072) (nd
    (Nat.ble (Nat.add (Nat.mul (fe Lo e) (Nat.mul 1024 cd)) (Nat.mul 4398046511104 (Nat.mul (Nat.sub cd cn) (Nat.div (CertK.fld X (CertK.ix u v)) 4096)))) (Nat.mul 4398046511104 (Nat.mul 1024 cn)))
    (nd (Nat.ble (Nat.mul 4398046511104 (Nat.mul 1024 cn)) (Nat.add (Nat.mul (fe Hi e) (Nat.mul 1024 cd)) (Nat.mul 4398046511104 (Nat.mul (Nat.sub cd cn) (Nat.mod (CertK.fld X (CertK.ix u v)) 4096)))))
      (Nat.ble (fe Lo e) (fe Hi e))))
def tk (cn cd X Lo Hi : ℕ) (fs : List Fc) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun f _ ih => nd (nd (tk1 cn cd X Lo Hi f.v1 f.v2 f.a) (nd (tk1 cn cd X Lo Hi f.v2 f.v0 f.b) (tk1 cn cd X Lo Hi f.v0 f.v1 f.c))) ih) fs
theorem tk_iff {cn cd X Lo Hi : ℕ} : ∀ {fs : List Fc}, tk cn cd X Lo Hi fs = true → ∀ f ∈ fs, tk1 cn cd X Lo Hi f.v1 f.v2 f.a = true ∧ tk1 cn cd X Lo Hi f.v2 f.v0 f.b = true ∧ tk1 cn cd X Lo Hi f.v0 f.v1 f.c = true
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (nd (tk1 cn cd X Lo Hi a.v1 a.v2 a.a) (nd (tk1 cn cd X Lo Hi a.v2 a.v0 a.b) (tk1 cn cd X Lo Hi a.v0 a.v1 a.c))) (tk cn cd X Lo Hi l) = true from h)
    obtain ⟨h3, h4⟩ := nd_iff.mp h1
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [⟨h3, nd_iff.mp h4⟩, tk_iff h2 x hx]

theorem tk1_sound {cn cd X Lo Hi u v e : ℕ} (h : tk1 cn cd X Lo Hi u v e = true) (c1 : cn < cd) {c0 : ℝ} (hc : c0 = (cn : ℝ) / cd) {t : ℝ} (i : InF (CertK.fld X (CertK.ix u v)) (xc c0 t)) :
    (fe Lo e : ℝ) ≤ 2 ^ 42 * t ∧ 2 ^ 42 * t ≤ fe Hi e ∧ fe Lo e ≤ fe Hi e := by
  obtain ⟨h1, h⟩ := nd_iff.mp h
  obtain ⟨h2, h⟩ := nd_iff.mp h
  obtain ⟨h3, h4⟩ := nd_iff.mp h
  have h1 : CertK.fld X (CertK.ix u v) / 4096 < 3072 := Nat.le_of_ble_eq_true h1
  have h2 : fe Lo e * (1024 * cd) + 4398046511104 * ((cd - cn) * (CertK.fld X (CertK.ix u v) / 4096)) ≤ 4398046511104 * (1024 * cn) := Nat.le_of_ble_eq_true h2
  have h3 : 4398046511104 * (1024 * cn) ≤ fe Hi e * (1024 * cd) + 4398046511104 * ((cd - cn) * (CertK.fld X (CertK.ix u v) % 4096)) := Nat.le_of_ble_eq_true h3
  obtain ⟨i1, i2⟩ := i
  have i2 := i2.resolve_left (by omega)
  have cd0 : (0:ℝ) < cd := by exact_mod_cast (Nat.zero_le _).trans_lt c1
  have dd : (0:ℝ) < cd - cn := by have : (cn : ℝ) < cd := by exact_mod_cast c1
                                  linarith
  have h2' : (fe Lo e : ℝ) * (1024 * cd) + 4398046511104 * ((cd - cn) * ((CertK.fld X (CertK.ix u v) / 4096 : ℕ) : ℝ)) ≤ 4398046511104 * (1024 * cn) := by
    rw [← Nat.cast_sub c1.le]; exact_mod_cast h2
  have h3' : 4398046511104 * (1024 * (cn : ℝ)) ≤ (fe Hi e : ℝ) * (1024 * cd) + 4398046511104 * ((cd - cn) * ((CertK.fld X (CertK.ix u v) % 4096 : ℕ) : ℝ)) := by
    rw [← Nat.cast_sub c1.le]; exact_mod_cast h3
  have ex : xc c0 t * (cd - cn) = cn - t * cd := by
    unfold xc; rw [hc]
    have : (1 : ℝ) - cn / cd ≠ 0 := by
      have : (cn : ℝ) / cd < 1 := by rw [div_lt_one cd0]; linarith
      linarith
    field_simp
  generalize ((CertK.fld X (CertK.ix u v) / 4096 : ℕ) : ℝ) = p at *
  generalize ((CertK.fld X (CertK.ix u v) % 4096 : ℕ) : ℝ) = q at *
  have j1 := mul_le_mul_of_nonneg_right i1 dd.le
  have j2 := mul_le_mul_of_nonneg_right i2 dd.le
  have e1 : 1024 * xc c0 t * (cd - cn) = 1024 * (cn - t * cd) := by rw [mul_assoc, ex]
  rw [e1] at j1 j2
  refine ⟨?_, ?_, Nat.le_of_ble_eq_true h4⟩
  · refine le_of_mul_le_mul_right ?_ (mul_pos (show (0:ℝ) < 1024 by norm_num) cd0)
    nlinarith
  · refine le_of_mul_le_mul_right ?_ (mul_pos (show (0:ℝ) < 1024 by norm_num) cd0)
    nlinarith

variable {N : ℕ} [NeZero N]

/-- **An empty box of products closes the leaf `X` of the tree checker.** `sz`: the numbers `Lo, Hi` have only the fields of the edges. -/
theorem dead_of_emp {M : Map} (hN : M.nv = N) (le : ∀ f ∈ M.fs, ∀ o < 3, f.e o < M.h) {es : List (ℕ × ℕ)} (E : Edg M.nv M.fs es) {cn cd : ℕ} (c1 : cn < cd) {c0 : ℝ} (hc : c0 = (cn : ℝ) / cd)
    {t : List (Triple N)} (ht : tris N M.fs = t) {X Lo Hi : ℕ} (sL : Lo < 2 ^ (48 * M.h)) (sH : Hi < 2 ^ (48 * M.h)) (box : (List.range M.h).all (fun e => Nat.ble (fe Lo e) (fe Hi e)) = true)
    (k : tk cn cd X Lo Hi M.fs = true) (emp : Emp M.h M.nv M.fs Lo Hi) : Dead c0 t X := by
  subst hN ht
  rintro Y σ - ⟨T, R, g, r, m, S, inx⟩
  set y : ℕ → V := fun i => Y (σ (fin M.nv i)) with hy
  have ang := ang_conf E r m S
  have bL : Bx M.h Lo (fe Lo) := ⟨by rw [lan_P]; exact TayK.eq_P sL |>.trans (TayK.P_congr fun i _ => by unfold TayK.dg fe; rw [← Nat.shiftRight_eq_div_pow]; exact (Nat.and_two_pow_sub_one_eq_mod _ 48).symm),
    fun e _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)⟩
  have bH : Bx M.h Hi (fe Hi) := ⟨by rw [lan_P]; exact TayK.eq_P sH |>.trans (TayK.P_congr fun i _ => by unfold TayK.dg fe; rw [← Nat.shiftRight_eq_div_pow]; exact (Nat.and_two_pow_sub_one_eq_mod _ 48).symm),
    fun e _ => lt_of_le_of_lt Nat.and_le_right (by norm_num)⟩
  refine emp _ ang ⟨_, _, bL, bH, fun e => max (fe Lo e : ℝ) (min (fe Hi e : ℝ) (2 ^ 42 * xe es y e)), fun e he => ⟨le_max_left _ _, max_le ?_ (min_le_left _ _)⟩, fun f hf => ?_⟩
  · have := List.all_eq_true.mp box e (List.mem_range.mpr he)
    exact_mod_cast Nat.le_of_ble_eq_true this
  · obtain ⟨⟨h0, h1, h2⟩, -⟩ := E f hf
    obtain ⟨xa, xb, xc'⟩ := E.x y hf
    obtain ⟨ka, kb, kc⟩ := tk_iff k f hf
    obtain ⟨i1, i2, i3⟩ := inx _ (List.mem_map.mpr ⟨f, hf, rfl⟩)
    have fv : ∀ {v : ℕ}, v < M.nv → ((fin M.nv v : Fin M.nv) : ℕ) = v := fun hv => Nat.mod_eq_of_lt hv
    dsimp only at i1 i2 i3
    rw [fv h0, fv h1] at i1; rw [fv h1, fv h2] at i2; rw [fv h2, fv h0] at i3
    have a1 := tk1_sound ka c1 hc i2
    have a2 := tk1_sound kb c1 hc i3
    have a3 := tk1_sound kc c1 hc i1
    have key : ∀ e : ℕ, ((fe Lo e : ℝ) ≤ 2 ^ 42 * xe es y e ∧ 2 ^ 42 * xe es y e ≤ fe Hi e) → max (fe Lo e : ℝ) (min (fe Hi e : ℝ) (2 ^ 42 * xe es y e)) = 2 ^ 42 * xe es y e := fun e h => by rw [min_eq_right h.2, max_eq_right h.1]
    intro o ho
    refine key _ ?_
    interval_cases o
    · show (fe Lo f.a : ℝ) ≤ 2 ^ 42 * xe es y f.a ∧ 2 ^ 42 * xe es y f.a ≤ (fe Hi f.a : ℝ); rw [xa]; exact ⟨a1.1, a1.2.1⟩
    · show (fe Lo f.b : ℝ) ≤ 2 ^ 42 * xe es y f.b ∧ 2 ^ 42 * xe es y f.b ≤ (fe Hi f.b : ℝ); rw [xb]; exact ⟨a2.1, a2.2.1⟩
    · show (fe Lo f.c : ℝ) ≤ 2 ^ 42 * xe es y f.c ∧ 2 ^ 42 * xe es y f.c ≤ (fe Hi f.c : ℝ); rw [xc']; exact ⟨a3.1, a3.2.1⟩
end Tammes.Cub
