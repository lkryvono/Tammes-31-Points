import Tammes.JointK
import Tammes.BigCutAng
import Tammes.BigCutPac
import Tammes.CutJoint

/-! # The kernel check JOINT is sound (worker E)

`Tammes.Big.C.Jn.joint … = true` gives all hypotheses of `Tammes.Cut.joint` for the known part of the triangulation, so this state of the search has no completion within the budget. -/

noncomputable section
namespace Tammes.Big.C.Jn
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part Row fc dl ve NN op com sd jd ldF ldE ldG chg Slot)
open Tammes.Star (ds pc pcI POk Hyp)
open StarK (Vl Pm f64 f40 cod)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

variable {nv : ℕ} {T : Atlas nv} {S RR r : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}

/-! ## The rings -/
def ri (S RR i : ℕ) : ℕ × ℕ × List ℕ := rng S RR i fun a x L => (a, x, L)
theorem rng_eq {α : Type} (S RR i : ℕ) (k : ℕ → ℕ → List ℕ → α) : rng S RR i k = k (ri S RR i).1 (ri S RR i).2.1 (ri S RR i).2.2 := by
  unfold ri rng; simp only [force_eq]
/-- the ring `i` as a row -/
def rr (S RR i : ℕ) : Row := .ring (ri S RR i).1 (ri S RR i).2.1 (ri S RR i).2.2
theorem amt16 (S RR i : ℕ) : (ri S RR i).1 < 2 ^ 16 := by
  unfold ri rng; simp only [force_eq]; exact fd_lt 16 _ _
theorem rng_good (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) {i : ℕ} (h : rngOK S V.n RR i = true) : (rr S RR i).Good T V.n φ V.lab := by
  have n31 := E.n28
  have ed : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ V.n → 1 ≤ y ∧ y ≤ V.n → 0 < th S x y → T.edge (φ x) (φ y) ∧ T.turn (φ x) (φ y) = φ (th S x y) := fun {x y} hx hy ht => by
    rw [th_ok E (by omega) hy.1 (by omega)] at ht ⊢
    exact Re.map.edge x y (by omega)
  have d0 : ∀ {x : ℕ}, 1 ≤ x ∧ x ≤ V.n → 0 < dg S x → V.lab x ≠ 0 := fun hx h => by rw [dg_ok E hx.1 (by omega)] at h; omega
  unfold rngOK at h
  rw [rng_eq] at h
  obtain ⟨y, hL⟩ : ∃ y, (ri S RR i).2.2 = ring S (ri S RR i).2.1 (dg S (ri S RR i).2.1) y := by
    unfold ri rng; simp only [force_eq]; exact ⟨_, rfl⟩
  unfold rr
  generalize (ri S RR i).2.2 = L at *
  generalize (ri S RR i).2.1 = x at *
  obtain ⟨h1, h2⟩ := an_iff.mp h
  obtain ⟨a1, a2⟩ := an_iff.mp h1
  have a1 := idk_iff.mp a1
  have h2 := rngK_iff.mp h2
  have ln : L.length = V.lab x := by rw [hL, ring_len, dg_ok E a1.1 (by omega)]
  have at' : ∀ i, i < V.lab x → L.getD i 0 ∈ L := fun i hi => by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  refine ⟨⟨a1.1, a1.2, d0 a1 (blt_iff.mp a2)⟩, fun y hy => ⟨(h2 y hy).1.1, (h2 y hy).1.2, d0 (h2 y hy).1 (h2 y hy).2.1⟩, ln, fun i hi => (ed a1 (h2 _ (at' i hi)).1 (h2 _ (at' i hi)).2.2).1, fun i hi => ?_⟩
  rw [(ed a1 (h2 _ (at' i (by omega))).1 (h2 _ (at' i (by omega))).2.2).2]
  congr 1
  rw [hL, ring_next S x _ y i (by rw [dg_ok E a1.1 (by omega)]; exact hi)]

/-! ## The loads -/
def rgs (S RR r : ℕ) : List Row := (List.range r).map (rr S RR)
theorem sum_rgs (f : Row → ℕ) : ((rgs S RR r).map f).sum = ∑ i ∈ range r, f (rr S RR i) := by
  unfold rgs
  induction r with
  | zero => rfl
  | succ r ih => rw [List.range_succ, List.map_append, List.map_append, List.sum_append, ih, sum_range_succ]; simp
/-- the amounts of the rings with a property -/
def lnr (S RR : ℕ) (D : Row → Prop) (i : ℕ) : ℕ := if D (rr S RR i) then (ri S RR i).1 else 0
theorem lnr_le (S RR : ℕ) (D : Row → Prop) (i : ℕ) : lnr S RR D i ≤ 65535 := by unfold lnr; have := amt16 S RR i; split_ifs <;> omega
theorem lnr_lt (S RR : ℕ) (D : Row → Prop) (i : ℕ) : lnr S RR D i < 2 ^ 24 := lt_of_le_of_lt (lnr_le S RR D i) (by norm_num)
theorem rlm_eq (g : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32) : rlm S RR r = packSum 192 32 fun x => packSum 24 r (lnr S RR fun R => x ∈ R.marks) := by
  have e1 : ∀ i < r, (rng S RR i fun a x L => Nat.shiftLeft (Nat.mul a (ms 192 (List.cons x L))) (Nat.mul 24 i)) = packSum 192 32 fun x => lnr S RR (fun R => x ∈ R.marks) i * 2 ^ (24 * i) := by
    intro i hi
    rw [rng_eq]
    show ((ri S RR i).1 * ms 192 (rr S RR i).marks) <<< (24 * i) = _
    rw [Nat.shiftLeft_eq, ms_eq (by norm_num) (g i hi), mul_assoc, mul_comm (packSum _ _ _), ← mul_assoc, ← packSum_mul]
    refine packSum_congr _ _ fun j _ => ?_
    unfold lnr rr Row.marks
    by_cases c : j ∈ (ri S RR i).2.1 :: (ri S RR i).2.2
    · rw [if_pos c, if_pos c]; ring
    · rw [if_neg c, if_neg c]; ring
  unfold rlm
  rw [sm_eq, sum_congr rfl fun i hi => e1 i (mem_range.mp hi), ← packSum_sum]
  exact packSum_congr _ _ fun x _ => rfl
theorem rl_eq (r8 : r ≤ 8) (g : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32) {x : ℕ} (hx : x < 32) : rl (rlm S RR r) x = packSum 24 r (lnr S RR fun R => x ∈ R.marks) := by
  rw [rlm_eq g]
  show fd _ (192 * x) (2 ^ 192 - 1) = _
  rw [fd_eq, ← slot_eq, slot_packSum _ _ _ (fun j _ => lt_of_lt_of_le (packSum_lt 24 r _ fun R _ => lnr_lt S RR _ R) (Nat.pow_le_pow_right (by norm_num) (by omega))) x hx]
theorem cast24 (r : ℕ) (f : ℕ → ℕ) : packSum 24 r f % 16777215 = (∑ j ∈ range r, f j) % 16777215 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : packSum 24 (r + 1) f = packSum 24 r f + f r * 2 ^ (24 * r) := by unfold packSum; rw [sum_range_succ]
    have p : 2 ^ (24 * r) % 16777215 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
    rw [e, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, p, mul_one, Nat.mod_mod, ← Nat.add_mod]
theorem su_ok (r8 : r ≤ 8) (D : Row → Prop) : su (packSum 24 r (lnr S RR D)) = chg (rgs S RR r) D := by
  have a : chg (rgs S RR r) D = ∑ i ∈ range r, lnr S RR D i := sum_rgs _
  have d : ∑ i ∈ range r, lnr S RR D i ≤ r * 65535 := by
    refine (sum_le_sum fun i _ => lnr_le S RR D i).trans ?_
    rw [sum_const, card_range, smul_eq_mul]
  show packSum 24 r (lnr S RR D) % 16777215 = _
  rw [cast24, a, Nat.mod_eq_of_lt (by omega)]
theorem lor_ok (D E' : Row → Prop) : packSum 24 r (lnr S RR D) ||| packSum 24 r (lnr S RR E') = packSum 24 r (lnr S RR fun R => D R ∨ E' R) := by
  rw [packSum_or _ _ _ _ (fun R _ => lnr_lt S RR _ R) fun R _ => lnr_lt S RR _ R]
  refine packSum_congr _ _ fun R _ => ?_
  unfold lnr
  by_cases c : D (rr S RR R) <;> by_cases d : E' (rr S RR R) <;> simp [c, d]

/-! ## One side -/
def av2 (p n u l : ℕ) : ℕ := if n ≤ p then (p - n) * u else (n - p) * l
theorem ad_pk {J : List Nd} {U L g : Nd → ℕ} (p n : ℕ) : ad p n (pk J U) (pk J L) (pk J g) = pk J fun x => g x + av2 p n (U x) (L x) := by
  unfold ad av2; rw [ite_eq]; simp only [ble_iff]
  split_ifs
  · show pk J g + (p - n) * pk J U = _; rw [pk_mul, pk_add]
  · show pk J g + (n - p) * pk J L = _; rw [pk_mul, pk_add]
theorem df_eq (p n : ℕ) : df p n = if n ≤ p then p - n else n - p := by
  show p - n + (n - p) = _; split_ifs <;> omega
theorem av2_val {p n u l : ℕ} {U L : ℤ} (hu : (u : ℤ) = 262144 + U) (hl : (l : ℤ) = 262144 - L) :
    ((av2 p n u l : ℕ) : ℤ) = (if 0 ≤ (p : ℤ) - n then ((p : ℤ) - n) * U else ((p : ℤ) - n) * L) + 262144 * (df p n : ℕ) := by
  rw [df_eq]; unfold av2
  by_cases h : n ≤ p
  · rw [if_pos h, if_pos h, if_pos (by omega)]; push_cast [Nat.cast_sub h]; rw [hu]; ring
  · rw [if_neg h, if_neg h, if_neg (by omega)]; push_cast [Nat.cast_sub (by omega : p ≤ n)]; rw [hl]; ring
theorem av2_le {p n u l : ℕ} (hu : u ≤ 524287) (hl : l ≤ 524287) : av2 p n u l ≤ 524287 * df p n := by
  rw [df_eq]; unfold av2
  split_ifs
  · rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ hu
  · rw [mul_comm 524287]; exact Nat.mul_le_mul_left _ hl

theorem flip_sgn (a v A B : ℤ) : (if 0 ≤ a * v then a * v * -B else a * v * -A) = if 0 ≤ a * -v then a * -v * A else a * -v * B := by
  rw [mul_neg a v]
  generalize a * v = z
  rcases lt_trichotomy z 0 with c | c | c
  · rw [if_neg (by omega), if_pos (by omega)]; ring
  · rw [c]; simp
  · rw [if_pos (by omega), if_neg (by omega)]; ring
section side
variable (Sc q K E u v f e : ℕ)
def jab : ℕ := df (Sc * (ra E + 2 * f)) (Sc * (u + v + 2 * K)) + (df (Sc * pos (rb E)) (Sc * neg (rb E))
  + (df (Sc * pos (rc E) + q * e) (Sc * neg (rc E) + q * f) + df (Sc * pos (rt E)) (Sc * neg (rt E))))
def jsv (o : Bool) (r i : ℕ) : ℕ := av2 (Sc * (ra E + 2 * f)) (Sc * (u + v + 2 * K)) (up 0 r i) (lw 1 r i) + av2 (Sc * pos (rb E)) (Sc * neg (rb E)) (up 4 r i) (lw 5 r i)
  + av2 (Sc * pos (rc E) + q * e) (Sc * neg (rc E) + q * f) (up 6 r i) (lw 7 r i)
  + av2 (Sc * pos (rt E)) (Sc * neg (rt E)) (if o = true then up 2 r i else lw 3 r i) (if o = true then lw 3 r i else up 2 r i)
variable {Sc q K E u v f e}
theorem jside_ok {J : List Nd} {p g : Nd → ℕ} {T : Sd} (H : SdOk J p T) {o : Bool} {s : ℕ} {k : ℕ → ℕ → Bool} (h : jside Sc q K T o E u v f e (pk J g) s k = true) :
    (o = true → nneg (ra E) (rb E) (rc E) = true) ∧ k (pk J fun x => g x + jsv Sc q K E u v f e o x.1 (p x)) (s + jab Sc q K E u v f e) = true := by
  unfold jside rec4 at h
  simp only [force_eq] at h
  obtain ⟨h1, h2⟩ := an_iff.mp h
  refine ⟨fun ho => ?_, ?_⟩
  · subst ho
    rcases oor_iff.mp h1 with h | h
    · exact absurd h (by decide)
    · exact h
  · have i1 : ite o T.XU T.XL = pk J fun x => if o = true then up 2 x.1 (p x) else lw 3 x.1 (p x) := by rw [ite_eq, H.XU, H.XL]; split_ifs <;> rfl
    have i2 : ite o T.XL T.XU = pk J fun x => if o = true then lw 3 x.1 (p x) else up 2 x.1 (p x) := by rw [ite_eq, H.XU, H.XL]; split_ifs <;> rfl
    rw [i1, i2, H.AU, H.AL, H.NU, H.NL, H.QU, H.QL, ad_pk, ad_pk, ad_pk, ad_pk] at h2
    have e' : (pk J fun x => g x + jsv Sc q K E u v f e o x.1 (p x)) = pk J fun x => g x + av2 (Sc * (ra E + 2 * f)) (Sc * (u + v + 2 * K)) (up 0 x.1 (p x)) (lw 1 x.1 (p x))
        + av2 (Sc * pos (rb E)) (Sc * neg (rb E)) (up 4 x.1 (p x)) (lw 5 x.1 (p x)) + av2 (Sc * pos (rc E) + q * e) (Sc * neg (rc E) + q * f) (up 6 x.1 (p x)) (lw 7 x.1 (p x))
        + av2 (Sc * pos (rt E)) (Sc * neg (rt E)) (if o = true then up 2 x.1 (p x) else lw 3 x.1 (p x)) (if o = true then lw 3 x.1 (p x) else up 2 x.1 (p x)) :=
      pk_congr fun x _ => by unfold jsv; ring
    rw [e']; exact h2
theorem jside_ok0 {J : List Nd} {p : Nd → ℕ} {T : Sd} (H : SdOk J p T) {o : Bool} {s : ℕ} {k : ℕ → ℕ → Bool} (h : jside Sc q K T o E u v f e 0 s k = true) :
    (o = true → nneg (ra E) (rb E) (rc E) = true) ∧ k (pk J fun x => 0 + jsv Sc q K E u v f e o x.1 (p x)) (s + jab Sc q K E u v f e) = true := by
  have e0 : (pk J fun _ => 0) = 0 := by unfold pk; simp [packSum]
  exact jside_ok (g := fun _ => 0) H (by rw [e0]; exact h)
theorem jsv_val {n : ℕ} {l : List ℕ} (h : Small n l) {r i : ℕ} (hr : r ∈ l) (hi : i < n) (o : Bool) :
    ((jsv Sc q K E u v f e o r i : ℕ) : ℤ) = ndv4 r i (Sc * (-(u : ℤ) + -(v : ℤ) + (dr o (dec E)).1) + 2 * Sc * ((f : ℤ) - K), Sc * (dr o (dec E)).2.1,
        Sc * (dr o (dec E)).2.2.1 + q * ((e : ℤ) - f), Sc * (dr o (dec E)).2.2.2) + 262144 * (jab Sc q K E u v f e : ℕ)
      ∧ jsv Sc q K E u v f e o r i ≤ 524287 * jab Sc q K E u v f e := by
  obtain ⟨u0, v0⟩ := up_eq h hr hi (c := 0) (by norm_num)
  obtain ⟨u1, v1⟩ := lw_eq h hr hi (c := 1) (by norm_num)
  obtain ⟨u2, v2⟩ := up_eq h hr hi (c := 2) (by norm_num)
  obtain ⟨u3, v3⟩ := lw_eq h hr hi (c := 3) (by norm_num)
  obtain ⟨u4, v4⟩ := up_eq h hr hi (c := 4) (by norm_num)
  obtain ⟨u5, v5⟩ := lw_eq h hr hi (c := 5) (by norm_num)
  obtain ⟨u6, v6⟩ := up_eq h hr hi (c := 6) (by norm_num)
  obtain ⟨u7, v7⟩ := lw_eq h hr hi (c := 7) (by norm_num)
  norm_num at u0 u1 u2 u3 u4 u5 u6 u7
  constructor
  · have k0 := av2_val (p := Sc * (ra E + 2 * f)) (n := Sc * (u + v + 2 * K)) u0 u1
    have k1 := av2_val (p := Sc * pos (rb E)) (n := Sc * neg (rb E)) u4 u5
    have k2 := av2_val (p := Sc * pos (rc E) + q * e) (n := Sc * neg (rc E) + q * f) u6 u7
    have e0 : ((Sc * (ra E + 2 * f) : ℕ) : ℤ) - (Sc * (u + v + 2 * K) : ℕ) = Sc * (-(u : ℤ) + -(v : ℤ) + ra E) + 2 * Sc * ((f : ℤ) - K) := by push_cast; ring
    have e1 : ((Sc * pos (rb E) : ℕ) : ℤ) - (Sc * neg (rb E) : ℕ) = Sc * val (rb E) := by rw [← pn_eq]; push_cast; ring
    have e2 : ((Sc * pos (rc E) + q * e : ℕ) : ℤ) - (Sc * neg (rc E) + q * f : ℕ) = Sc * val (rc E) + q * ((e : ℤ) - f) := by rw [← pn_eq]; push_cast; ring
    have e3 : ((Sc * pos (rt E) : ℕ) : ℤ) - (Sc * neg (rt E) : ℕ) = Sc * val (rt E) := by rw [← pn_eq]; push_cast; ring
    rw [e0] at k0; rw [e1] at k1; rw [e2] at k2
    cases o with
    | true =>
      have k3 := av2_val (p := Sc * pos (rt E)) (n := Sc * neg (rt E)) u2 u3
      rw [e3] at k3
      unfold jsv jab dr ndv4 dec
      simp only [if_true]
      push_cast at k0 k1 k2 k3 ⊢
      rw [k0, k1, k2, k3]; ring
    | false =>
      have k3 := av2_val (p := Sc * pos (rt E)) (n := Sc * neg (rt E)) (u := lw 3 r i) (l := up 2 r i) (U := -nd r i 8) (L := -nd r i 7) (by rw [u3]; ring) (by rw [u2]; ring)
      rw [e3] at k3
      have k4 := flip_sgn (Sc : ℤ) (val (rt E)) (nd r i 7) (nd r i 8)
      rw [k4] at k3
      unfold jsv jab dr ndv4 dec op
      simp only [Bool.false_eq_true, if_false]
      push_cast at k0 k1 k2 k3 ⊢
      rw [k0, k1, k2, k3]; ring
  · have b0 := av2_le (p := Sc * (ra E + 2 * f)) (n := Sc * (u + v + 2 * K)) v0 v1
    have b1 := av2_le (p := Sc * pos (rb E)) (n := Sc * neg (rb E)) v4 v5
    have b2 := av2_le (p := Sc * pos (rc E) + q * e) (n := Sc * neg (rc E) + q * f) v6 v7
    have b3 : av2 (Sc * pos (rt E)) (Sc * neg (rt E)) (if o = true then up 2 r i else lw 3 r i) (if o = true then lw 3 r i else up 2 r i) ≤ 524287 * df (Sc * pos (rt E)) (Sc * neg (rt E)) := by
      split_ifs
      · exact av2_le v2 v3
      · exact av2_le v3 v2
    unfold jsv jab; exact (add_le_add (add_le_add (add_le_add b0 b1) b2) b3).trans (le_of_eq (by ring))
end side

/-! ## One known face -/
section face
variable {G : Gr} {c0 : ℝ} {m : ℕ} {l : List ℕ} {J : List Nd} {Jj : Jc} {D EM CC WL YS RL K : ℕ}
/-- the load of the face `x y z` -/
def fl (YS RL x y z : ℕ) : ℕ := Nat.add (Nat.add (ya YS x) (Nat.add (ya YS y) (ya YS z))) (su (Nat.lor (rl RL x) (Nat.lor (rl RL y) (rl RL z))))
/-- the load of the edge `x y` -/
def el (D YS RL K x y : ℕ) : ℕ := ld D x y (ya YS x) (ya YS y) (rl RL x) (rl RL y) K
theorem force_ex {a : ℕ} {k : ℕ → Bool} (h : force a k = true) : ∃ u, a = u ∧ k u = true := ⟨a, rfl, by rwa [force_eq] at h⟩
theorem jface_core (O : GrOk G c0 m l J) {M x y z u v w f e1 e2 e3 : ℕ} (hu : wt WL x = u) (hv : wt WL y = v) (hw : wt WL z = w) (xy : x < y) (xz : x < z)
    (h : (jside Jj.S Jj.q K G.a true (er D EM CC x y) u v f e1 0 0 fun g s => jside Jj.S Jj.q K G.b (Nat.blt y z) (er D EM CC y z) v w f e2 g s fun g s =>
      jside Jj.S Jj.q K G.c false (er D EM CC z x) w u f e3 g s fun g s => force s fun s => le G.one (pk J fun _ => 2 ^ 47) g (Nat.add M (Nat.mul Jj.b f)) s) = true) :
    NN (ef D EM CC x y) ∧ (y < z → NN (ef D EM CC y z)) ∧ ∀ r ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 r i0 (jd Jj.S Jj.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K f e1 x y) + ndv4 r i1 (jd Jj.S Jj.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K f e2 y z)
        + ndv4 r i2 (jd Jj.S Jj.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K f e3 z x) ≤ M + Jj.b * f - 70368744177664 := by
  obtain ⟨n1, h⟩ := jside_ok0 O.a h
  try dsimp only at h
  obtain ⟨n2, h⟩ := jside_ok O.b h
  try dsimp only at h
  obtain ⟨-, h⟩ := jside_ok O.c h
  try dsimp only at h
  rw [force_eq, O.one] at h
  have a1 : Nat.blt x y = true := blt_iff.mpr xy
  have a3 : Nat.blt z x = false := Bool.eq_false_iff.mpr fun h => by have := blt_iff.mp h; omega
  have k1 : ef D EM CC x y = dr true (dec (er D EM CC x y)) := by unfold ef; rw [a1]
  have k3 : ef D EM CC z x = dr false (dec (er D EM CC z x)) := by unfold ef; rw [a3]
  refine ⟨?_, fun yz => ?_, fun r hr i0 i1 i2 hi => ?_⟩
  · rw [k1]; exact nneg_ok (n1 rfl)
  · have a2 : Nat.blt y z = true := blt_iff.mpr yz
    unfold ef; rw [a2]; exact nneg_ok (n2 a2)
  · have b := le_ok (fun q hq => ?_) h (r, i0, i1) (O.all r hr i0 i1 (by omega))
    · dsimp only at b
      rw [show m - i0 - i1 = i2 by omega] at b
      obtain ⟨s1, -⟩ := jsv_val (Sc := Jj.S) (q := Jj.q) (K := K) (E := er D EM CC x y) (u := u) (v := v) (f := f) (e := e1) O.sl hr (show i0 < m + 1 by omega) true
      obtain ⟨s2, -⟩ := jsv_val (Sc := Jj.S) (q := Jj.q) (K := K) (E := er D EM CC y z) (u := v) (v := w) (f := f) (e := e2) O.sl hr (show i1 < m + 1 by omega) (Nat.blt y z)
      obtain ⟨s3, -⟩ := jsv_val (Sc := Jj.S) (q := Jj.q) (K := K) (E := er D EM CC z x) (u := w) (v := u) (f := f) (e := e3) O.sl hr (show i2 < m + 1 by omega) false
      rw [← k1] at s1
      rw [← k3] at s3
      rw [show dr (Nat.blt y z) (dec (er D EM CC y z)) = ef D EM CC y z from rfl] at s2
      unfold jd
      dsimp only
      rw [hu, hv, hw]
      simp only [Nat.mul_eq, Nat.add_eq] at b
      zify at b
      rw [s1, s2, s3] at b
      push_cast at b ⊢
      linarith
    · obtain ⟨q1, q2⟩ := O.inl q hq
      obtain ⟨-, s1⟩ := jsv_val (Sc := Jj.S) (q := Jj.q) (K := K) (E := er D EM CC x y) (u := u) (v := v) (f := f) (e := e1) O.sl q1 (show q.2.1 < m + 1 by omega) true
      obtain ⟨-, s2⟩ := jsv_val (Sc := Jj.S) (q := Jj.q) (K := K) (E := er D EM CC y z) (u := v) (v := w) (f := f) (e := e2) O.sl q1 (show q.2.2 < m + 1 by omega) (Nat.blt y z)
      obtain ⟨-, s3⟩ := jsv_val (Sc := Jj.S) (q := Jj.q) (K := K) (E := er D EM CC z x) (u := w) (v := u) (f := f) (e := e3) O.sl q1 (show m - q.2.1 - q.2.2 < m + 1 by omega) false
      linarith
theorem jface_ok (O : GrOk G c0 m l J) {M x y z : ℕ} (xy : x < y) (xz : x < z) (h : jface Jj G (pk J fun _ => 2 ^ 47) D EM CC WL YS RL K M x y z = true) :
    NN (ef D EM CC x y) ∧ (y < z → NN (ef D EM CC y z)) ∧ ∀ r ∈ l, ∀ i0 i1 i2, i0 + i1 + i2 = m →
      ndv4 r i0 (jd Jj.S Jj.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K (fl YS RL x y z) (el D YS RL K x y) x y)
        + ndv4 r i1 (jd Jj.S Jj.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K (fl YS RL x y z) (el D YS RL K y z) y z)
        + ndv4 r i2 (jd Jj.S Jj.q (fun v => -(wt WL v : ℤ)) (ef D EM CC) K (fl YS RL x y z) (el D YS RL K z x) z x) ≤ M + Jj.b * fl YS RL x y z - 70368744177664 := by
  unfold jface at h
  obtain ⟨u, hu, h⟩ := force_ex h
  obtain ⟨v, hv, h⟩ := force_ex h
  obtain ⟨w, hw, h⟩ := force_ex h
  obtain ⟨p, hp, h⟩ := force_ex h
  obtain ⟨q, hq, h⟩ := force_ex h
  obtain ⟨r, hr, h⟩ := force_ex h
  obtain ⟨P, hP, h⟩ := force_ex h
  obtain ⟨Q, hQ, h⟩ := force_ex h
  obtain ⟨R, hR, h⟩ := force_ex h
  obtain ⟨f, hf, h⟩ := force_ex h
  obtain ⟨e1, h1, h⟩ := force_ex h
  obtain ⟨e2, h2, h⟩ := force_ex h
  obtain ⟨e3, h3, h⟩ := force_ex h
  obtain ⟨E1, g1, h⟩ := force_ex h
  obtain ⟨E2, g2, h⟩ := force_ex h
  obtain ⟨E3, g3, h⟩ := force_ex h
  have f' : fl YS RL x y z = f := by unfold fl; rw [hp, hq, hr, hP, hQ, hR]; exact hf
  have e1' : el D YS RL K x y = e1 := by unfold el; rw [hp, hq, hP, hQ]; exact h1
  have e2' : el D YS RL K y z = e2 := by unfold el; rw [hq, hr, hQ, hR]; exact h2
  have e3' : el D YS RL K z x = e3 := by unfold el; rw [hp, hr, hP, hR]; exact h3
  rw [f', e1', e2', e3']
  rw [← g1, ← g2, ← g3] at h
  exact jface_core O hu hv hw xy xz h
end face

/-! ## The vertices -/
theorem jvb_ok {U : Vl} {S0 c WL ET YS x d f k : ℕ} (h1 : dg S x = d) (h2 : bt c x = f) (h3 : kn S x = k) :
    (d ≠ 0 → S0 * tl (d - f) (lm WL x) 64 ≤ jvb U S0 S c WL ET YS x + ya YS x * f64 U.L (d - 4))
      ∧ (d = 0 → ∀ j < 4, qu S j ≠ 0 → k ≤ j + 4 → S0 * (tl (j + 4 - f) (lm WL x) 96 - et ET j) ≤ jvb U S0 S c WL ET YS x + ya YS x * f64 U.L j) := by
  unfold jvb
  simp only [force_eq]
  rw [h1, h2, h3, ite_eq]
  refine ⟨fun d0 => ?_, fun d0 j hj q0 kj => ?_⟩
  · rw [if_pos (blt_iff.mpr (by omega))]; 
    show S0 * tl (d - f) (lm WL x) 64 ≤ S0 * tl (d - f) (lm WL x) 64 - ya YS x * f64 U.L (d - 4) + ya YS x * f64 U.L (d - 4)
    omega
  · rw [if_neg (fun k => by have := blt_iff.mp k; omega)]
    have := mx4_le (f := fun j => ite (al S k j) (Nat.sub (Nat.mul S0 (Nat.sub (tl (Nat.sub (Nat.add j 4) f) (lm WL x) 96) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul (ya YS x) (f64 U.L j))) 0) hj
    try dsimp only at this
    rw [ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at this
    have this : S0 * (tl (j + 4 - f) (lm WL x) 96 - et ET j) - ya YS x * f64 U.L j ≤ _ := this
    omega
theorem jub_ok {U : Vl} {S0 UL ET m j : ℕ} (hj : j < 4) (q0 : qu S j ≠ 0) : S0 * (tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j) ≤ jub U S0 S UL ET m + m * f64 U.L j := by
  have := mx4_le (f := fun j => ite (Nat.blt 0 (qu S j))
    (Nat.sub (Nat.mul S0 (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655))) (Nat.mul m (f64 U.L j))) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (blt_iff.mpr (by omega))] at this
  have this : S0 * (tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j) - m * f64 U.L j ≤ jub U S0 S UL ET m := this
  omega
theorem rpr_eq (E : Enc S V) {U : Vl} (g : ∀ i < r, (rr S RR i).Good T V.n φ V.lab) : rpr U S RR r = ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum := by
  have n31 := E.n28
  rw [sum_rgs]
  unfold rpr
  rw [sm_eq]
  refine sum_congr rfl fun i hi => ?_
  have g := g i (mem_range.mp hi)
  rw [rng_eq]
  unfold rr at g ⊢
  simp only [Row.amt, Row.pr]
  rw [dg_ok E g.1.1 (by have := g.1.2.1; omega), codL_eq E fun y hy => ⟨(g.2.1 y hy).1, (g.2.1 y hy).2.1⟩]; rfl

/-! ## The assembly -/
theorem sub_cast (a b : ℕ) : (a : ℤ) - b ≤ ((a - b : ℕ) : ℤ) := by omega
variable {nf FL WL UL ET LN CC H EN YS m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

/-- **The check JOINT is sound**: a state of the search with an accepted certificate has no completion.
`Q`: the parameters of the prices, `o` times those of the check; `U`: the prices, with statement (1) (`POk`); `Jj.B`: the budget. -/
theorem joint_ok (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (Pk : POk U T c0 Rr g Q)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : joint U Jj G nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  unfold joint at h
  rw [force_eq, nn_ok E] at h
  obtain ⟨r8, h⟩ := an_iff.mp h
  obtain ⟨hr, h⟩ := an_iff.mp h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hl, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have hfin := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at hfin
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  generalize sm R _ = EM at hf
  have r8 : r ≤ 8 := ble_iff.mp r8
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  have P := part_ok E Re reg ho
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  -- the rings
  have good : ∀ i < r, (rr S RR i).Good T V.n φ V.lab := fun i hi => rng_good E Re (all_iff.mp hr i hi)
  have g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32 := fun i hi => good_lt n31 (good i hi)
  have rle := fun {x : ℕ} (hx : x < 32) => rl_eq r8 g32 hx
  rw [rpr_eq E good] at hfin
  set RL := rlm S RR r with hRL
  let K := 3 * k
  have hK : Nat.mul 3 k = K := rfl
  rw [hK] at hf hfin
  -- the loads
  have F0 : ∀ i < nf, fl YS RL (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = ldF (ya YS) (rgs S RR r) (fac S FL 58 i) := fun i hi => by
    have a := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have b := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    unfold fl ldF
    rw [rle (by omega), rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, lor_ok, su_ok r8]
    simp only [Nat.add_eq]; ring
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => jface_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P hx hy
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ x ≤ 31 ∧ y ≤ 31 := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact rg.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact rg.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact rg.ne t.c.edge (by rw [← k.1, ← k.2, e])
  have E0 : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → el (drt S FL 58 nf) YS RL K x y = ldG (ya YS) (rgs S RR r) (Fs S FL 58 nf) K x y := fun {x y} hx => by
    have i := ids hx
    unfold el ld ldG
    have c' : an (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y)) (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 y) x)) = true ↔ (y, x) ∈ (Fs S FL 58 nf).flatMap dl := by
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]; exact and_iff_right hx
    rw [ite_eq]
    by_cases c : (y, x) ∈ (Fs S FL 58 nf).flatMap dl
    · rw [if_pos (c'.mpr c), if_pos c]
      unfold ldE
      rw [rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, su_ok r8]; rfl
    · rw [if_neg fun h => c (c'.mp h), if_neg c]
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P rg x1 x2
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (by have := all_iff.mp hv (x - 1) (by omega); rwa [show Nat.add (x - 1) 1 = x from Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => jvb_ok (U := U) (S0 := Q.S) (WL := WL) (ET := ET) (YS := YS) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  rw [show Nat.mul Jj.o Jj.S = Q.S from oS.symm] at hfin
  refine Cut.joint P Hy h0 e0 hp clq Pk hB O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => dgT (φ i) ▸ Re.kn_le ht ⟨i1, i2⟩) oS oq ob (rg := rgs S RR r) (fun A hA => ?_) (k := k) (ys := ya YS)
    (fun i i1 i2 no => ?_) cn (e := ef (drt S FL 58 nf) EM CC) (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' j hj i0 i1 i2 hi => ?_)
    (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => ?_)
    (Hh := H - 13194139533312) hO (b := fun i => (jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) - 281474976710656 * (Q.S : ℕ)) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (jub U Q.S S UL ET k : ℕ) - 281474976710656 * (Q.S : ℕ)) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact ⟨good i (List.mem_range.mp hi), trivial⟩
  · have k := all_iff.mp hl (i - 1) (by omega)
    rw [show Nat.add (i - 1) 1 = i from Nat.sub_add_cancel i1] at k
    rcases oor_iff.mp k with k | k
    · exact absurd ((cl_ok E P rg i1 i2).mp k) no
    · have k := ble_iff.mp k
      rwa [rle (by omega), su_ok r8] at k
  · have i := ids hx
    have e2 : ef (drt S FL 58 nf) EM CC y x = op (ef (drt S FL 58 nf) EM CC x y) := by unfold ef; rw [er_symm i.1, dr_flip i.1]
    refine ⟨?_, e2⟩
    rcases Nat.lt_or_gt_of_ne i.1 with c | c
    · exact pos hx c
    · have := NN_op (pos hy c)
      rwa [e2, op_op] at this
  · have i := ids hx
    have e : er (drt S FL 58 nf) EM CC x y = CC := by
      unfold er
      rw [ite_eq, if_neg]
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]
      exact fun k => hy k.2
    unfold ef; rw [e, dec_com cc, dr_com]
  · obtain ⟨i, hi', rfl⟩ := mem_Fs.mp hf'
    have d {p : ℕ × ℕ} (hp : p ∈ dl (fac S FL 58 i)) : p ∈ (Fs S FL 58 nf).flatMap dl := List.mem_flatMap.mpr ⟨_, hf', hp⟩
    have a := (F1 i hi').2.2 (l.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj) i0 i1 i2 hi
    rw [F0 i hi', E0 (d (by simp [dl])), E0 (d (by simp [dl])), E0 (d (by simp [dl]))] at a
    rw [mfe i hi']
    refine a.trans (le_of_eq ?_)
    show _ = _ + _ * (_ - (K : ℤ))
    ring
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · refine slot_ok O hL ?_
    rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k (j - 4) (by omega)) with k | k
      · exact absurd ((quv j j4 j7).symm.trans (beq_iff.mp k)) q0
      · exact k
  · have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    have u := (VB i i1 i2).1 li
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
      · exact absurd li k.1
      · have := k.2.2 li (j - 4) (by omega) q0' (by omega); omega
    have u := (VB i i1 i2).2 li (j - 4) (by omega) q0' (by omega)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm WL i) (b := 96) (by omega : j - fc (Fs S FL 58 nf) i ≤ 96)
    have t := sub_cast (tl (j - fc (Fs S FL 58 nf) i) (lm WL i) 96) (et ET (j - 4))
    have t := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg Q.S)
    zify at u
    rw [v] at t
    push_cast [Nat.cast_sub fl] at u t
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := jub_ok (S := S) (U := U) (S0 := Q.S) (UL := UL) (ET := ET) (m := k) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    have t := sub_cast (tl j (lm UL (j - 4)) 96 + tp (wt UL (j - 4))) (et ET (j - 4))
    have t := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg Q.S)
    zify at u
    rw [Nat.cast_add, v] at t
    push_cast at u t
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf + nf * (Jj.b * K) := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K) mf mfe, sum_add_distrib, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ))
        = ((∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ) * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    rw [e1, e2, e3, e4]
    have hfin : Jj.o * (∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + nf * (Jj.b * K)) + (K * Jj.B
        + (Q.S * (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j)) + tp (∑ i ∈ range V.n, wt WL (i + 1))))
          + (∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) + (nv - V.n) * jub U Q.S S UL ET k)))
        < Jj.o * (70368744177664 * nf) + (Q.S * (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))
          + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum) := hfin
    rw [show ((3 * k : ℕ) : ℤ) = (K : ℤ) from rfl]
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    generalize ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum = W at *
    generalize ∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) = W1 at *
    generalize ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 = W2 at *
    generalize tp (∑ i ∈ range V.n, wt WL (i + 1)) = W3 at *
    generalize (sm4 fun j => Nat.mul (qu S j) (et ET j)) = W4 at *
    generalize (sm4 fun j => qu S j) = W5 at *
    generalize jub U Q.S S UL ET k = W6 at *
    zify at hfin
    push_cast at hfin ⊢
    linarith
end Tammes.Big.C.Jn
