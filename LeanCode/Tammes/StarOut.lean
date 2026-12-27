import Tammes.StarHub
import Tammes.StarOutK
import Tammes.DegMix

/-! # A vertex of high degree, its neighbours and the labels outside (worker D)

The hub `h` has the degree `D ≥ 4`, every 3-cycle is a tile. Weights, edges with transfers and bounds of the tiles for the hub and for each of its neighbours; the vertices outside have three
classes (degree at most 5, 6 and 7, one other vertex of degree 8) with weights and corner prices. `out_sum`: the sum over all tiles. `out_false`: with the numbers checked by `outOK`
(Tammes/StarOutK.lean) the word and the numbers of the vertices outside are impossible. This is the method of X4's file outer8.json (cert/work/x4/aux/NOTES.md). -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {nv : ℕ} {T : Atlas nv}

/-! ### The place of a neighbour -/
/-- the number of `v` among the neighbours of `a`, counted from `b` -/
def idx (T : Atlas nv) (a b v : Fin nv) : ℕ := if h : ∃ i, i < (T.nbr a).card ∧ lk T a b i = v then Nat.find h else 0
theorem idx_lk (r : T.Regular) {a b : Fin nv} (e : T.edge a b) {i : ℕ} (hi : i < (T.nbr a).card) : idx T a b (lk T a b i) = i := by
  have h : ∃ j, j < (T.nbr a).card ∧ lk T a b j = lk T a b i := ⟨i, hi, rfl⟩
  unfold idx; rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Nat.find_spec h
  exact lk_inj r e h1 hi h2
theorem lk_ex (r : T.Regular) {a b v : Fin nv} (e : T.edge a b) (hv : T.edge a v) : ∃ i < (T.nbr a).card, lk T a b i = v := by
  have hb : v ∈ (range (T.nbr a).card).image (lk T a b) := by
    rw [show (range (T.nbr a).card).image (lk T a b) = T.nbr a from ringAt_image (T := Wide.flip T) (Wide.flip_regular r r.pure) e]; exact mem_nbr.mpr hv
  obtain ⟨i, hi, q⟩ := mem_image.mp hb
  exact ⟨i, mem_range.mp hi, q⟩
theorem sum_lkZ (r : T.Regular) {a b : Fin nv} (e : T.edge a b) (F : Fin nv → ℤ) : ∑ x ∈ T.nbr a, F x = ∑ i ∈ range (T.nbr a).card, F (lk T a b i) := by
  have := sum_lk r e fun v => ((F v : ℤ) : ℝ)
  exact_mod_cast this

section rim
variable (r : T.Regular) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) {h : Fin nv}
include r cl
theorem rim_next {x y : Fin nv} (ex : T.edge h x) (ey : T.edge h y) (e : T.edge x y) : T.turn h x = y ∨ T.turn h y = x := by
  rcases cl x y h e (r.rev ey) ex with t | t
  · exact Or.inl t.rot.rot.a.next
  · exact Or.inr t.a.next
omit cl in
theorem rim_not {x y : Fin nv} (hD : 2 < (T.nbr h).card) (ex : T.edge h x) (a : T.turn h x = y) (b : T.turn h y = x) : False := by
  have q : lk T h x 2 = lk T h x 0 := by rw [lk_succ, lk_succ, lk_zero, a, b]
  have := lk_inj r ex hD (by omega) q
  omega
omit cl in
theorem rim_prev {x y : Fin nv} (ex : T.edge h x) (a : T.turn h x = y) : lk T y h 1 = x := by rw [← a]; exact lk_one r ex
omit cl in
theorem rim_last {x : Fin nv} (ex : T.edge h x) : lk T x h ((T.nbr x).card - 1) = T.turn h x := by rw [lk_last r ex, lk_succ]; rfl
theorem rim_mid {x : Fin nv} (ex : T.edge h x) {k : ℕ} (k2 : 2 ≤ k) (k3 : k + 2 ≤ (T.nbr x).card) : lk T x h k ≠ h ∧ ¬ T.edge h (lk T x h k) := by
  have e' := r.rev ex
  constructor
  · intro q
    have := lk_inj r e' (i := k) (j := 0) (by omega) (by omega) q
    omega
  · intro ez
    rcases rim_next r cl ex ez (lk_edge r e' k) with q | q
    · rw [← rim_last r ex] at q
      have := lk_inj r e' (by omega) (by omega) q
      omega
    · have := lk_inj r e' (i := 1) (j := k) (by omega) (by omega) (rim_prev r ez q)
      omega
end rim

/-! ### The sum over the tiles -/
/-- the bound of a tile with natural numbers as weights -/
def TB3 (c0 : ℝ) (a : ℕ) (E : ℕ) (a' : ℕ) (E' : ℕ) (a'' : ℕ) (E'' : ℕ) (M : ℤ) : Prop := TileBound c0 (-(a : ℤ), ed E) (-(a' : ℤ), ed E') (-(a'' : ℤ), ed E'') M

/-- weights, edges, bounds, prices -/
structure OutP where
  (m0 : ℕ) (m me W Z : ℕ → ℕ) (U X : ℕ → ℕ → ℕ) (MC MO : ℕ → ℤ) (MF : ℕ → ℕ → ℤ) (q : ℕ → ℤ)
/-- the class of a vertex outside -/
def ocl (T : Atlas nv) (v : Fin nv) : ℕ := if (T.nbr v).card ≤ 5 then 0 else if (T.nbr v).card ≤ 7 then 1 else 2

variable (T) (A : OutP) (h u : Fin nv)
def oE (x y : Fin nv) : Ed :=
  if x = h then ed (A.W (idx T h u y)) else if y = h then Ed.rev (ed (A.W (idx T h u x))) else
  if T.edge h x then (if T.edge h y then (if T.turn h x = y then ed (A.Z (idx T h u x)) else Ed.rev (ed (A.Z (idx T h u y)))) else ed (A.U (idx T h u x) (idx T x h y - 2))) else
  if T.edge h y then Ed.rev (ed (A.U (idx T h u y) (idx T y h x - 2))) else ed (A.X (ocl T x) (ocl T y))
def oW (v : Fin nv) : ℕ := if v = h then A.m0 else if T.edge h v then A.m (idx T h u v) else A.me (ocl T v)
def oK (x y : Fin nv) : ℤ :=
  if x = h then A.MC (idx T h u y) else if T.edge h x then
    (if idx T x h y < 2 ∨ idx T x h y = (T.nbr x).card - 1 then 0 else if idx T x h y = (T.nbr x).card - 2 then A.MO (idx T h u x) else A.MF (idx T h u x) (idx T x h y - 2))
  else -A.q (ocl T x)
/-- the bound of a tile -/
def oT (c0 : ℝ) (x v y : Fin nv) : Prop := TileBound c0 (-(oW T A h u x : ℤ) + -(oW T A h u v : ℤ), oE T A h u x v) (-(oW T A h u v : ℤ) + -(oW T A h u y : ℤ), oE T A h u v y)
  (-(oW T A h u y : ℤ) + -(oW T A h u x : ℤ), oE T A h u y x) (oK T A h u x v + oK T A h u v y + oK T A h u y x)
variable {T A h u} {c0 : ℝ}

theorem oT.rot {x v y : Fin nv} (t : oT T A h u c0 x v y) : oT T A h u c0 v y x := by
  have := TileBound.rot' t
  unfold oT
  rw [show oK T A h u v y + oK T A h u y x + oK T A h u x v = oK T A h u x v + oK T A h u v y + oK T A h u y x by ring]
  exact this
theorem oT.of {x v y : Fin nv} {a E a' E' a'' E'' : ℕ} {M : ℤ} (b : TB3 c0 a E a' E' a'' E'' M) (h1 : oW T A h u x + oW T A h u v = a) (h2 : oW T A h u v + oW T A h u y = a')
    (h3 : oW T A h u y + oW T A h u x = a'') (e1 : oE T A h u x v = ed E) (e2 : oE T A h u v y = ed E') (e3 : oE T A h u y x = ed E'')
    (k : oK T A h u x v + oK T A h u v y + oK T A h u y x = M) : oT T A h u c0 x v y := by
  unfold oT
  rw [e1, e2, e3, k, ← neg_add, ← neg_add, ← neg_add, ← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_add, h1, h2, h3]
  exact b

variable {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V}

/-- what the kernel checks, without lists -/
structure OutOK (c0 : ℝ) (A : OutP) (D k : ℕ) (n : ℕ → ℕ) : Prop where
  hC : ∀ i < D, TB3 c0 (A.m0 + A.m i) (A.W i) (A.m i + A.m ((i + 1) % D)) (A.Z i) (A.m ((i + 1) % D) + A.m0) (rv (A.W ((i + 1) % D))) (A.MC i)
  hO : ∀ i < D, ∀ c < k, TB3 c0 (A.m ((i + 1) % D) + A.m i) (rv (A.Z i)) (A.m i + A.me c) (A.U i (n i)) (A.me c + A.m ((i + 1) % D)) (rv (A.U ((i + 1) % D) 0)) (A.MO i - A.q c)
  hF : ∀ i < D, ∀ t < n i, ∀ a < k, ∀ b < k, a + b < 4 → TB3 c0 (A.m i + A.me a) (A.U i t) (A.me a + A.me b) (A.X a b) (A.me b + A.m i) (rv (A.U i (t + 1))) (A.MF i t - (A.q a + A.q b))
  hE : ∀ a < k, ∀ b < k, ∀ c < k, a + b < 4 → b + c < 4 → c + a < 4 → TB3 c0 (A.me a + A.me b) (A.X a b) (A.me b + A.me c) (A.X b c) (A.me c + A.me a) (A.X c a) (-(A.q a + (A.q b + A.q c)))
  xs : ∀ a < 3, ∀ b < 3, A.X a b = A.X b a ∧ (ed (A.X a b)).2.2 = 0

theorem ocl_lt (v : Fin nv) : ocl T v < 3 := by unfold ocl; split_ifs <;> omega

section sum
variable {D k : ℕ} {n : ℕ → ℕ} (K : OutOK c0 A D k n) (r : T.Regular) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
  (e : T.edge h u) (hD : (T.nbr h).card = D) (D4 : 4 ≤ D) (hn : ∀ i < D, (T.nbr (lk T h u i)).card = n i + 4)
  (ck : ∀ v, v ≠ h → ¬ T.edge h v → ocl T v < k) (one : ∀ v w, v ≠ h → w ≠ h → ¬ T.edge h v → ¬ T.edge h w → v ≠ w → ocl T v + ocl T w < 4)
include r e hD

omit hD in
theorem pos_next {i : ℕ} (hi : i < (T.nbr h).card) : idx T h u (T.turn h (lk T h u i)) = (i + 1) % (T.nbr h).card := by
  rw [← lk_succ, lk_mod r e, idx_lk r e (Nat.mod_lt _ (by omega))]

include K in
theorem oT_hub {v y : Fin nv} (t : T.Tri h v y) : oT T A h u c0 h v y := by
  obtain ⟨i, hi, rfl⟩ := lk_ex r e t.xu
  have ey : y = T.turn h (lk T h u i) := t.a.next.symm
  have ex := t.xu
  have ez : T.edge h y := r.rev t.yx
  have py := pos_next (T := T) r e hi
  rw [← ey] at py
  have v0 := (r.ne ex).symm
  have y0 := (r.ne ez).symm
  have wv : oW T A h u (lk T h u i) = A.m i := by unfold oW; rw [if_neg v0, if_pos ex, idx_lk r e hi]
  have wy : oW T A h u y = A.m ((i + 1) % D) := by unfold oW; rw [if_neg y0, if_pos ez, py, hD]
  have wh : oW T A h u h = A.m0 := if_pos rfl
  refine oT.of (K.hC i (by omega)) (by rw [wh, wv]) (by rw [wv, wy]) (by rw [wy, wh]) ?_ ?_ ?_ ?_
  · unfold oE; rw [if_pos rfl, idx_lk r e hi]
  · unfold oE; rw [if_neg v0, if_neg y0, if_pos ex, if_pos ez, if_pos ey.symm, idx_lk r e hi]
  · unfold oE; rw [if_neg y0, if_pos rfl, py, ed_rv, hD]
  · have a1 : oK T A h u h (lk T h u i) = A.MC i := by unfold oK; rw [if_pos rfl, idx_lk r e hi]
    have a2 : oK T A h u (lk T h u i) y = 0 := by
      have q : idx T (lk T h u i) h y = (T.nbr (lk T h u i)).card - 1 := by
        rw [ey, ← rim_last r ex]
        exact idx_lk r (r.rev ex) (by have := r.degree (lk T h u i); omega)
      unfold oK; rw [if_neg v0, if_pos ex, if_pos (Or.inr q)]
    have a3 : oK T A h u y h = 0 := by
      have q : idx T y h h = 0 := idx_lk r (r.rev ez) (i := 0) (by have := r.degree y; omega)
      unfold oK; rw [if_neg y0, if_pos ez, if_pos (Or.inl (by rw [q]; norm_num))]
    rw [a1, a2, a3]; ring

include K cl D4 hn ck one in
theorem oT_rim {x v y : Fin nv} (ex : T.edge h x) (vh : v ≠ h) (yh : y ≠ h) (nv' : ¬ T.edge h v) (t : T.Tri x v y) : oT T A h u c0 x v y := by
  obtain ⟨i, hi, rfl⟩ := lk_ex r e ex
  set x := lk T h u i with hx
  have e' := r.rev ex
  obtain ⟨m, hm, rfl⟩ := lk_ex r e' t.xu
  have ey : y = lk T x h (m + 1) := by rw [lk_succ]; exact t.a.next.symm
  have dx : (T.nbr x).card = n i + 4 := hn i (by omega)
  have m0 : m ≠ 0 := fun q => vh (by rw [q]; rfl)
  have m1 : m ≠ 1 := fun q => nv' (by rw [q, lk_succ]; exact (r.corner e').uy)
  have m2 : m ≠ (T.nbr x).card - 1 := fun q => nv' (by rw [q, rim_last r ex]; exact r.rev (r.corner ex).yx)
  have x0 := (r.ne ex).symm
  have ix : idx T x h (lk T x h m) = m := idx_lk r e' hm
  have wx : oW T A h u x = A.m i := by unfold oW; rw [if_neg x0, if_pos ex, idx_lk r e hi]
  have wv : oW T A h u (lk T x h m) = A.me (ocl T (lk T x h m)) := by unfold oW; rw [if_neg vh, if_neg nv']
  have Ex : oE T A h u x (lk T x h m) = ed (A.U i (m - 2)) := by unfold oE; rw [if_neg x0, if_neg vh, if_pos ex, if_neg nv', ix, idx_lk r e hi]
  have kv (w) : oK T A h u (lk T x h m) w = -A.q (ocl T (lk T x h m)) := by unfold oK; rw [if_neg vh, if_neg nv']
  have cv := ck _ vh nv'
  by_cases q : m = (T.nbr x).card - 2
  · -- the tile opposite to the hub
    have y1 : y = T.turn h x := by rw [ey, ← rim_last r ex]; congr 1; omega
    have ez : T.edge h y := by rw [y1]; exact r.rev (r.corner ex).yx
    have py := pos_next (T := T) r e hi
    rw [← hx, ← y1] at py
    have wy : oW T A h u y = A.m ((i + 1) % D) := by unfold oW; rw [if_neg yh, if_pos ez, py, hD]
    have b1 : lk T y h 1 = x := rim_prev r ex y1.symm
    have b2 : lk T y h 2 = lk T x h m := by rw [lk_succ, b1]; exact t.rot.rot.a.next
    have dy := hn _ (Nat.mod_lt (i + 1) (show 0 < D by omega))
    rw [← hD, ← lk_mod r e, lk_succ, ← hx, ← y1] at dy
    have iy1 : idx T y h x = 1 := by rw [← b1]; exact idx_lk r (r.rev ez) (by omega)
    have iy2 : idx T y h (lk T x h m) = 2 := by rw [← b2]; exact idx_lk r (r.rev ez) (by omega)
    refine oT.rot (oT.of (K.hO i (by omega) _ cv) (by rw [wy, wx]) (by rw [wx, wv]) (by rw [wv, wy]) ?_ ?_ ?_ ?_)
    · unfold oE; rw [if_neg yh, if_neg x0, if_pos ez, if_pos ex, if_neg fun a => rim_not r (by omega) ex y1.symm a, idx_lk r e hi, ed_rv]
    · rw [Ex, show m - 2 = n i by omega]
    · unfold oE; rw [if_neg vh, if_neg yh, if_neg nv', if_pos ez, iy2, py, ed_rv, hD]
    · have a1 : oK T A h u y x = 0 := by unfold oK; rw [if_neg yh, if_pos ez, if_pos (Or.inl (by rw [iy1]; norm_num))]
      have a2 : oK T A h u x (lk T x h m) = A.MO i := by unfold oK; rw [if_neg x0, if_pos ex, ix, if_neg (by omega), if_pos q, idx_lk r e hi]
      rw [a1, a2, kv]; ring
  · obtain ⟨-, ny⟩ := rim_mid r cl ex (k := m + 1) (by omega) (by omega)
    rw [← ey] at ny
    have wy : oW T A h u y = A.me (ocl T y) := by unfold oW; rw [if_neg yh, if_neg ny]
    have iy : idx T x h y = m + 1 := by rw [ey]; exact idx_lk r e' (by omega)
    refine oT.of (K.hF i (by omega) (m - 2) (by omega) _ cv _ (ck _ yh ny) (one _ _ vh yh nv' ny (r.ne t.uy))) (by rw [wx, wv]) (by rw [wv, wy]) (by rw [wy, wx]) Ex ?_ ?_ ?_
    · unfold oE; rw [if_neg vh, if_neg yh, if_neg nv', if_neg ny]
    · unfold oE; rw [if_neg yh, if_neg x0, if_neg ny, if_pos ex, iy, idx_lk r e hi, ed_rv, show m - 2 + 1 = m + 1 - 2 by omega]
    · have a2 : oK T A h u x (lk T x h m) = A.MF i (m - 2) := by unfold oK; rw [if_neg x0, if_pos ex, ix, if_neg (by omega), if_neg q, idx_lk r e hi]
      have a3 : oK T A h u y x = -A.q (ocl T y) := by unfold oK; rw [if_neg yh, if_neg ny]
      rw [a2, a3, kv]; ring

include K cl D4 hn ck one in
theorem oT_all {x v y : Fin nv} (t : T.Tri x v y) : oT T A h u c0 x v y := by
  by_cases xh : x = h
  · subst xh; exact oT_hub K r e hD t
  by_cases vh : v = h
  · subst vh; exact (oT_hub K r e hD t.rot).rot.rot
  by_cases yh : y = h
  · subst yh; exact (oT_hub K r e hD t.rot.rot).rot
  -- not three neighbours of the hub
  have two {a b c : Fin nv} (t : T.Tri a b c) (ch : c ≠ h) (ea : T.edge h a) (eb : T.edge h b) : T.turn h b = a := by
    refine (rim_next r cl ea eb t.xu).resolve_left fun q => ch ?_
    have := r.corner ea
    rw [q] at this
    exact t.a.next.symm.trans this.rot.a.next
  by_cases ex : T.edge h x
  · by_cases ev : T.edge h v
    · by_cases ey : T.edge h y
      · exfalso
        have a := two t yh ex ev
        have b := two t.rot xh ev ey
        have c := two t.rot.rot vh ey ex
        have q : lk T h x 3 = lk T h x 0 := by rw [lk_succ, lk_succ, lk_succ, lk_zero, c, b, a]
        have := lk_inj r ex (by omega) (by omega) q
        omega
      · exact (oT_rim K r cl e hD D4 hn ck one ev yh xh ey t.rot).rot.rot
    · exact oT_rim K r cl e hD D4 hn ck one ex vh yh ev t
  by_cases ey : T.edge h y
  · exact (oT_rim K r cl e hD D4 hn ck one ey xh vh ex t.rot.rot).rot
  by_cases ev : T.edge h v
  · exact (oT_rim K r cl e hD D4 hn ck one ev yh xh ey t.rot).rot.rot
  have w (a : Fin nv) (h1 : a ≠ h) (h2 : ¬ T.edge h a) : oW T A h u a = A.me (ocl T a) := by unfold oW; rw [if_neg h1, if_neg h2]
  have E (a b : Fin nv) (h1 : a ≠ h) (h2 : ¬ T.edge h a) (h3 : b ≠ h) (h4 : ¬ T.edge h b) : oE T A h u a b = ed (A.X (ocl T a) (ocl T b)) := by unfold oE; rw [if_neg h1, if_neg h3, if_neg h2, if_neg h4]
  have q (a b : Fin nv) (h1 : a ≠ h) (h2 : ¬ T.edge h a) : oK T A h u a b = -A.q (ocl T a) := by unfold oK; rw [if_neg h1, if_neg h2]
  refine oT.of (K.hE _ (ck _ xh ex) _ (ck _ vh ev) _ (ck _ yh ey) (one _ _ xh vh ex ev (r.ne t.xu)) (one _ _ vh yh ev ey (r.ne t.uy)) (one _ _ yh xh ey ex (r.ne t.yx)))
    (by rw [w _ xh ex, w _ vh ev]) (by rw [w _ vh ev, w _ yh ey]) (by rw [w _ yh ey, w _ xh ex]) (E _ _ xh ex vh ev) (E _ _ vh ev yh ey) (E _ _ yh ey xh ex) ?_
  rw [q _ _ xh ex, q _ _ vh ev, q _ _ yh ey]; ring

include K cl D4 in
theorem oE_rev {x y : Fin nv} (exy : T.edge x y) : oE T A h u y x = Ed.rev (oE T A h u x y) := by
  have rr (E : Ed) : E.rev.rev = E := by unfold Ed.rev; simp
  by_cases xh : x = h
  · subst xh; unfold oE; rw [if_neg (r.ne exy).symm, if_pos rfl, if_pos rfl]
  by_cases yh : y = h
  · subst yh; unfold oE; rw [if_pos rfl, if_neg xh, if_pos rfl, rr]
  unfold oE
  rw [if_neg xh, if_neg yh, if_neg xh, if_neg yh]
  by_cases ex : T.edge h x <;> by_cases ey : T.edge h y
  · rw [if_pos ex, if_pos ey, if_pos ex, if_pos ey]
    rcases rim_next r cl ex ey exy with a | a
    · rw [if_pos a, if_neg fun b => rim_not r (by omega) ex a b]
    · rw [if_pos a, if_neg fun b => rim_not r (by omega) ex b a, rr]
  · rw [if_neg ey, if_pos ex, if_pos ex, if_neg ey]
  · rw [if_pos ey, if_neg ex, if_neg ex, if_pos ey, rr]
  · rw [if_neg ey, if_neg ex, if_neg ex, if_neg ey]
    obtain ⟨a, b⟩ := K.xs _ (ocl_lt x) _ (ocl_lt y)
    rw [← a]; unfold Ed.rev; rw [b, neg_zero, ← b]
/-- the vertices outside -/
def Ou (T : Atlas nv) (h : Fin nv) : Finset (Fin nv) := univ.filter fun v => v ≠ h ∧ ¬ T.edge h v
omit e hD in
theorem split3 (F : Fin nv → ℤ) : ∑ v, F v = F h + (∑ v ∈ T.nbr h, F v + ∑ v ∈ Ou T h, F v) := by
  have d1 : Disjoint (T.nbr h) (Ou T h) := disjoint_left.mpr fun v a b => (mem_filter.mp b).2.2 (mem_nbr.mp a)
  have d2 : h ∉ T.nbr h ∪ Ou T h := fun q => by
    rcases mem_union.mp q with q | q
    · exact r.ne (mem_nbr.mp q) rfl
    · exact (mem_filter.mp q).2.1 rfl
  have w : (univ : Finset (Fin nv)) = insert h (T.nbr h ∪ Ou T h) := by
    ext v
    simp only [Ou, mem_univ, mem_insert, mem_union, mem_nbr, mem_filter, true_and, true_iff]
    tauto
  rw [w, sum_insert d2, sum_union d1]

/-- the corner prices of one neighbour of the hub -/
theorem sum_rim {i : ℕ} (hi : i < D) (dx : (T.nbr (lk T h u i)).card = n i + 4) :
    ∑ y ∈ T.nbr (lk T h u i), oK T A h u (lk T h u i) y = A.MO i + ∑ t ∈ range (n i), A.MF i t := by
  have ex := lk_edge r e i
  set x := lk T h u i with hx
  have e' := r.rev ex
  have x0 := (r.ne ex).symm
  have ix : idx T h u x = i := idx_lk r e (by rw [hD]; exact hi)
  rw [sum_lkZ r e', dx]
  let F : ℕ → ℤ := fun k => if k < 2 ∨ k = n i + 3 then 0 else if k = n i + 2 then A.MO i else A.MF i (k - 2)
  have q : ∀ k ∈ range (n i + 4), oK T A h u x (lk T x h k) = F k := fun k hk => by
    have hk := mem_range.mp hk
    unfold oK
    rw [if_neg x0, if_pos ex, idx_lk r e' (by rw [dx]; exact hk), ix, dx]
    rfl
  have f3 : F (n i + 3) = 0 := if_pos (Or.inr rfl)
  have f2 : F (n i + 2) = A.MO i := (if_neg (by omega)).trans (if_pos rfl)
  have f1 : F (0 + 1) = 0 := if_pos (Or.inl (by norm_num))
  have f0 : F 0 = 0 := if_pos (Or.inl (by norm_num))
  have fm : ∀ k ∈ range (n i), F (k + 1 + 1) = A.MF i k := fun k hk => by
    have hk := mem_range.mp hk
    simp only [F]; rw [if_neg (by omega), if_neg (by omega)]; rfl
  clear_value F
  rw [sum_congr rfl q, sum_range_succ, sum_range_succ, sum_range_succ', sum_range_succ', f3, f2, f1, f0, sum_congr rfl fm]; ring

include K cl D4 hn ck one in
/-- **The sum over all tiles** -/
theorem out_sum (M : Metric T c0 Y R g) (s : Sep c0 Y) (h1 : c0 < 1) :
    2 * Real.pi * 2 ^ 16 * ((-((A.m0 + (∑ i ∈ range D, A.m i + ∑ v ∈ Ou T h, A.me (ocl T v)) : ℕ) : ℤ) : ℤ) : ℝ) ≤
      ((∑ i ∈ range D, (A.MC i + A.MO i + ∑ t ∈ range (n i), A.MF i t) - ∑ v ∈ Ou T h, ((T.nbr v).card : ℤ) * A.q (ocl T v) : ℤ) : ℝ) := by
  have e0 (x y) : 0 ≤ (oE T A h u x y).1 ∧ 0 ≤ (oE T A h u x y).2.1 := by unfold oE; split_ifs <;> exact ed0 _
  have rv {x y : Fin nv} (q : T.edge x y) := oE_rev K r cl e hD D4 q
  have key := sum_corners r M s h1 (fun v => -(oW T A h u v : ℤ)) (fun x y => (oE T A h u x y).1) (fun x y => (oE T A h u x y).2.1) (fun x y => (oE T A h u x y).2.2) (oK T A h u) (fun _ _ => 0)
    (fun x y => (e0 x y).1) (fun x y => (e0 x y).2) (fun x y q => by rw [rv q]; rfl) (fun x y q => by rw [rv q]; rfl) (fun x y q => by rw [rv q]; rfl) (fun _ _ _ => by simp)
    (fun x v y t => by
      have a := oT_all K r cl e hD D4 hn ck one t
      unfold oT at a
      rw [show oK T A h u x v + oK T A h u v y + oK T A h u y x - (0 + 0 + 0) = oK T A h u x v + oK T A h u v y + oK T A h u y x by ring]
      exact a)
  have ld (F : Fin nv → ℤ) : ∑ v ∈ T.nbr h, F v = ∑ i ∈ range D, F (lk T h u i) := by rw [sum_lkZ r e, hD]
  have w1 : ∑ v, -(oW T A h u v : ℤ) = -((A.m0 + (∑ i ∈ range D, A.m i + ∑ v ∈ Ou T h, A.me (ocl T v)) : ℕ) : ℤ) := by
    rw [sum_neg_distrib, split3 r (h := h), ld]
    push_cast
    congr 2
    · unfold oW; rw [if_pos rfl]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have ex := lk_edge r e i
      unfold oW; rw [if_neg (r.ne ex).symm, if_pos ex, idx_lk r e (by have := mem_range.mp hi; omega)]
    · refine sum_congr rfl fun v hv => ?_
      obtain ⟨-, a, b⟩ := mem_filter.mp hv
      unfold oW; rw [if_neg a, if_neg b]
  have w2 : ∑ x, ∑ y ∈ T.nbr x, oK T A h u x y = ∑ i ∈ range D, (A.MC i + A.MO i + ∑ t ∈ range (n i), A.MF i t) - ∑ v ∈ Ou T h, ((T.nbr v).card : ℤ) * A.q (ocl T v) := by
    rw [split3 r (h := h) fun x => ∑ y ∈ T.nbr x, oK T A h u x y, ld, ld]
    have a : ∀ i ∈ range D, oK T A h u h (lk T h u i) = A.MC i := fun i hi => by unfold oK; rw [if_pos rfl, idx_lk r e (by have := mem_range.mp hi; omega)]
    have b : ∀ i ∈ range D, ∑ y ∈ T.nbr (lk T h u i), oK T A h u (lk T h u i) y = A.MO i + ∑ t ∈ range (n i), A.MF i t := fun i hi => sum_rim r e hD (mem_range.mp hi) (hn i (mem_range.mp hi))
    have c : ∀ v ∈ Ou T h, ∑ y ∈ T.nbr v, oK T A h u v y = -(((T.nbr v).card : ℤ) * A.q (ocl T v)) := fun v hv => by
      obtain ⟨-, a, b⟩ := mem_filter.mp hv
      have : ∀ y ∈ T.nbr v, oK T A h u v y = -A.q (ocl T v) := fun y _ => by unfold oK; rw [if_neg a, if_neg b]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    rw [sum_congr rfl a, sum_congr rfl b, sum_congr rfl c, sum_neg_distrib, ← sub_eq_add_neg, ← add_sub_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  rw [w1, w2] at key
  exact key
end sum

/-! ### From the kernel check -/
theorem fq_ok {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) {a0 E0 a1 E1 a2 E2 M q : ℕ} (h : fq L a0 E0 a1 E1 a2 E2 M q = true) : TB3 c0 a0 E0 a1 E1 a2 E2 ((M : ℤ) - 1099511627776 - q) := by
  unfold fq at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : q ≤ M := Nat.le_of_ble_eq_true h1
  have b := fc_ok G h2
  unfold TB3
  rwa [show ((Nat.sub M q : ℕ) : ℤ) - 1099511627776 = (M : ℤ) - 1099511627776 - q by rw [show Nat.sub M q = M - q from rfl, Nat.cast_sub h1]; ring] at b
theorem TB3.rot {a E a' E' a'' E'' : ℕ} {M : ℤ} (t : TB3 c0 a E a' E' a'' E'' M) : TB3 c0 a' E' a'' E'' a E M := TileBound.rot' t
theorem TB3.swap {a E a' E' a'' E'' : ℕ} {M : ℤ} (t : TB3 c0 a E a' E' a'' E'' M) : TB3 c0 a'' E'' a' E' a E M := TileBound.swap' t
/-- a symmetric statement on three numbers -/
theorem sorted3 {P : ℕ → ℕ → ℕ → Prop} (rot : ∀ a b c, P a b c → P b c a) (swap : ∀ a b c, P a b c → P c b a) (s : ∀ a b c, a ≤ b → b ≤ c → P a b c) (a b c : ℕ) : P a b c := by
  rcases le_total a b with a1 | a1 <;> rcases le_total b c with a2 | a2 <;> rcases le_total a c with a3 | a3
  · exact s a b c a1 a2
  · exact s a b c a1 a2
  · exact swap _ _ _ (rot _ _ _ (s a c b a3 a2))
  · exact rot _ _ _ (s c a b a3 a1)
  · exact swap _ _ _ (rot _ _ _ (rot _ _ _ (s b a c a1 a3)))
  · exact rot _ _ _ (rot _ _ _ (s b c a a2 a3))
  · exact swap _ _ _ (s c b a a2 a1)
  · exact swap _ _ _ (s c b a a2 a1)

/-- the numbers of a row as functions -/
def owP (r : Ow) : OutP := ⟨r.m0, nth r.m, nth r.me, nth r.W, nth r.Z, fun i t => nth (nthL r.U i) t, r.x, fun i => (nth r.MC i : ℤ) - 1099511627776, fun i => (nth r.MO i : ℤ) - 1099511627776,
  fun i t => (nth (nthL r.MF i) t : ℤ) - 1099511627776, fun c => nth r.q c⟩

theorem ow_ok {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) {r : Ow} (h : outOK L r = true) : OutOK c0 (owP r) (lng r.w) r.k (nth r.w) := by
  unfold outOK at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨⟨-, ⟨-, -, k3⟩, -⟩, ⟨sy, -⟩, fa, ex, -⟩ := h
  have k3 : r.k ≤ 3 := Nat.le_of_ble_eq_true k3
  have sy : ∀ a < 3, ∀ b < 3, r.x a b = r.x b a ∧ r.x a b < 4294967296 := fun a ha b hb => by
    have := all_iff.mp (all_iff.mp sy a ha) b hb
    obtain ⟨s1, s2⟩ := and2_iff.mp this
    exact ⟨Nat.eq_of_beq_eq_true s1, Nat.le_of_ble_eq_true s2⟩
  have F (i) (hi : i < lng r.w) := all_iff.mp fa i hi
  simp only [outFace, fast_force, and2_iff] at F
  constructor
  · intro i hi
    have := fq_ok G (F i hi).1
    rwa [Nat.cast_zero, sub_zero] at this
  · intro i hi c hc
    have := all_iff.mp (F i hi).2.1 c hc
    try simp only [fast_force] at this
    exact fq_ok G this
  · intro i hi t ht a ha b hb ab
    have := all_iff.mp (F i hi).2.2 t ht
    try simp only [fast_force] at this
    have := all_iff.mp (all_iff.mp this a ha) b hb
    try simp only [fast_force] at this
    rcases or2_iff.mp this with q | q
    · have : 4 ≤ a + b := Nat.le_of_ble_eq_true q
      omega
    have := fq_ok G q
    rwa [show ((Nat.add (nth r.q a) (nth r.q b) : ℕ) : ℤ) = (nth r.q a : ℤ) + nth r.q b from Nat.cast_add _ _] at this
  · have S : ∀ a b c, (a < r.k ∧ b < r.k ∧ c < r.k ∧ a + b < 4 ∧ b + c < 4 ∧ c + a < 4) → TB3 c0 (nth r.me a + nth r.me b) (r.x a b) (nth r.me b + nth r.me c) (r.x b c) (nth r.me c + nth r.me a) (r.x c a)
        (-((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c))) := by
      refine sorted3 (P := fun a b c => (a < r.k ∧ b < r.k ∧ c < r.k ∧ a + b < 4 ∧ b + c < 4 ∧ c + a < 4) → TB3 c0 (nth r.me a + nth r.me b) (r.x a b) (nth r.me b + nth r.me c) (r.x b c) (nth r.me c + nth r.me a)
        (r.x c a) (-((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)))) ?_ ?_ ?_
      · intro a b c h ⟨h1, h2, h3, h4, h5, h6⟩
        have := (h ⟨h3, h1, h2, h6, h4, h5⟩).rot
        rwa [show -((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)) = -((nth r.q b : ℤ) + ((nth r.q c : ℤ) + nth r.q a)) by ring] at this
      · intro a b c h ⟨h1, h2, h3, h4, h5, h6⟩
        have := (h ⟨h3, h2, h1, by omega, by omega, by omega⟩).swap.rot
        rw [(sy c (by omega) b (by omega)).1, (sy b (by omega) a (by omega)).1, (sy a (by omega) c (by omega)).1, add_comm (nth r.me c) (nth r.me b), add_comm (nth r.me b) (nth r.me a), add_comm (nth r.me a) (nth r.me c)]
        rwa [show -((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)) = -((nth r.q c : ℤ) + ((nth r.q b : ℤ) + nth r.q a)) by ring] at this
      · intro a b c ab bc ⟨h1, h2, h3, h4, h5, h6⟩
        have := all_iff.mp (all_iff.mp (all_iff.mp ex a h1) b h2) c h3
        try simp only [fast_force] at this
        rcases or2_iff.mp this with q | q
        · rcases or2_iff.mp q with q | q
          · have : b < a := Nat.le_of_ble_eq_true q
            omega
          · have : c < b := Nat.le_of_ble_eq_true q
            omega
        rcases or2_iff.mp q with q | q
        · have : 4 ≤ b + c := Nat.le_of_ble_eq_true q
          omega
        have := fq_ok G q
        rwa [show ((1099511627776 : ℕ) : ℤ) - 1099511627776 - ((Nat.add (nth r.q a) (Nat.add (nth r.q b) (nth r.q c)) : ℕ) : ℤ) = -((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)) by
          rw [show Nat.add (nth r.q a) (Nat.add (nth r.q b) (nth r.q c)) = nth r.q a + (nth r.q b + nth r.q c) from rfl]; push_cast; ring] at this
    intro a ha b hb c hc h1 h2 h3
    exact S a b c ⟨ha, hb, hc, h1, h2, h3⟩
  · intro a ha b hb
    obtain ⟨s1, s2⟩ := sy a ha b hb
    refine ⟨s1, ?_⟩
    show ((fE (r.x a b) 32 : ℤ) - (fE (r.x a b) 48 : ℤ)) = 0
    rw [fE_eq, fE_eq, Nat.div_eq_of_lt (lt_of_lt_of_le s2 (by norm_num)), Nat.div_eq_of_lt (lt_of_lt_of_le s2 (by norm_num))]; simp

/-- **The inequality for the numbers `c` of the vertices outside** (degrees 4 to 8) -/
theorem out_ge {A : OutP} {D k : ℕ} {n : ℕ → ℕ} (K : OutOK c0 A D k n) (h1 : c0 < 1) {h u : Fin nv} (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (e : T.edge h u) (hD : (T.nbr h).card = D) (D4 : 4 ≤ D) (hn : ∀ i < D, (T.nbr (lk T h u i)).card = n i + 4)
    {c : List ℕ} (k2 : 2 ≤ k) (g1 : nth c 4 ≤ 1) (g0 : nth c 4 = 0 ∨ k = 3)
    (reg : ∀ v ∈ Ou T h, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) (cnt : ∀ j < 5, ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card = nth c j) :
    0 ≤ 411774832291321479168 * ((A.m0 + (∑ i ∈ range D, A.m i + ((nth c 0 + nth c 1) * A.me 0 + ((nth c 2 + nth c 3) * A.me 1 + nth c 4 * A.me 2))) : ℕ) : ℤ) +
      1000000000000000 * (∑ i ∈ range D, (A.MC i + A.MO i + ∑ t ∈ range (n i), A.MF i t) - ((4 * nth c 0 + 5 * nth c 1 : ℕ) * A.q 0 + ((6 * nth c 2 + 7 * nth c 3 : ℕ) * A.q 1 + (8 * nth c 4 : ℕ) * A.q 2))) := by
  have mO {v : Fin nv} (a : v ≠ h) (b : ¬ T.edge h v) : v ∈ Ou T h := mem_filter.mpr ⟨mem_univ _, a, b⟩
  have two {v : Fin nv} (hv : v ∈ Ou T h) (q : ocl T v = 2) : v ∈ (Ou T h).filter fun v => (T.nbr v).card = 4 + 4 := mem_filter.mpr ⟨hv, by
    have := reg v hv
    unfold ocl at q
    split_ifs at q <;> omega⟩
  have ck : ∀ v, v ≠ h → ¬ T.edge h v → ocl T v < k := fun v a b => by
    have lt := ocl_lt (T := T) v
    rcases g0 with q | q
    · by_contra no
      have m := two (mO a b) (by omega)
      rw [card_eq_zero.mp ((cnt 4 (by norm_num)).trans q)] at m
      exact notMem_empty v m
    · rw [q]; exact lt
  have one : ∀ v z, v ≠ h → z ≠ h → ¬ T.edge h v → ¬ T.edge h z → v ≠ z → ocl T v + ocl T z < 4 := fun v z a b a' b' ne => by
    by_contra q
    have := ocl_lt (T := T) v
    have := ocl_lt (T := T) z
    refine ne (card_le_one.mp (show ((Ou T h).filter fun v => (T.nbr v).card = 4 + 4).card ≤ 1 by rw [cnt 4 (by norm_num)]; exact g1) _ (two (mO a a') (by omega)) _ (two (mO b b') (by omega)))
  have key := out_sum K r cl e hD D4 hn ck one M s h1
  have fib (F : ℕ → ℤ) : ∑ v ∈ Ou T h, F (T.nbr v).card = (nth c 0 : ℤ) * F 4 + nth c 1 * F 5 + nth c 2 * F 6 + nth c 3 * F 7 + nth c 4 * F 8 := by
    have m : ∀ v ∈ Ou T h, (T.nbr v).card - 4 ∈ range 5 := fun v hv => by have := reg v hv; exact mem_range.mpr (by omega)
    rw [← sum_fiberwise_of_maps_to m]
    have k (j : ℕ) (hj : j < 5) : ∑ v ∈ (Ou T h).filter (fun v => (T.nbr v).card - 4 = j), F (T.nbr v).card = (nth c j : ℤ) * F (j + 4) := by
      have q : ((Ou T h).filter fun v => (T.nbr v).card - 4 = j) = (Ou T h).filter fun v => (T.nbr v).card = j + 4 :=
        filter_congr fun v hv => by have := reg v hv; omega
      rw [q, ← cnt j hj, sum_congr rfl (fun v hv => by rw [(mem_filter.mp hv).2] : ∀ v ∈ (Ou T h).filter (fun v => (T.nbr v).card = j + 4), F (T.nbr v).card = F (j + 4)), sum_const, nsmul_eq_mul]
    rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one, k 0 (by norm_num), k 1 (by norm_num), k 2 (by norm_num), k 3 (by norm_num), k 4 (by norm_num)]
  have s1 : ((∑ v ∈ Ou T h, A.me (ocl T v) : ℕ) : ℤ) = (((nth c 0 + nth c 1) * A.me 0 + ((nth c 2 + nth c 3) * A.me 1 + nth c 4 * A.me 2) : ℕ) : ℤ) := by
    have := fib fun d => (A.me (if d ≤ 5 then 0 else if d ≤ 7 then 1 else 2) : ℤ)
    rw [Nat.cast_sum]
    refine this.trans ?_
    norm_num
    ring
  have s1 := Nat.cast_injective (R := ℤ) s1
  have s2 : ∑ v ∈ Ou T h, ((T.nbr v).card : ℤ) * A.q (ocl T v) = (4 * nth c 0 + 5 * nth c 1 : ℕ) * A.q 0 + ((6 * nth c 2 + 7 * nth c 3 : ℕ) * A.q 1 + (8 * nth c 4 : ℕ) * A.q 2) := by
    have := fib fun d => (d : ℤ) * A.q (if d ≤ 5 then 0 else if d ≤ 7 then 1 else 2)
    refine this.trans ?_
    norm_num
    ring
  rw [s1, s2] at key
  generalize A.m0 + (∑ i ∈ range D, A.m i + ((nth c 0 + nth c 1) * A.me 0 + ((nth c 2 + nth c 3) * A.me 1 + nth c 4 * A.me 2))) = B at key ⊢
  generalize ∑ i ∈ range D, (A.MC i + A.MO i + ∑ t ∈ range (n i), A.MF i t) - ((4 * nth c 0 + 5 * nth c 1 : ℕ) * A.q 0 + ((6 * nth c 2 + 7 * nth c 3 : ℕ) * A.q 1 + (8 * nth c 4 : ℕ) * A.q 2)) = S at key ⊢
  have p2 := Real.pi_lt_d20
  have k := mul_le_mul_of_nonneg_right (show 1000000000000000 * (2 * Real.pi * 2 ^ 16) ≤ (411774832291321479168 : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) B)
  have fin : (0 : ℝ) ≤ 411774832291321479168 * (B : ℝ) + 1000000000000000 * (S : ℝ) := by
    push_cast at key
    linarith
  exact_mod_cast fin

/-- **The word and the numbers of the vertices outside are impossible.** -/
theorem out_false' {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) (h1 : c0 < 1) {w : Ow} (ok : outOK L w = true) {h u : Fin nv} (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (e : T.edge h u) (wd : Word T h u w.w) {c : List ℕ} (su : outSum w (lng w.w) c = true)
    (reg : ∀ v ∈ Ou T h, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) (cnt : ∀ j < 5, ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card = nth c j) : False := by
  have K := ow_ok G ok
  unfold outOK at ok
  simp only [fast_force, and2_iff] at ok
  obtain ⟨⟨D4, ⟨lm, k2, -⟩, lC, lO, lF⟩, ⟨-, lf⟩, -, -, -⟩ := ok
  have k2 : 2 ≤ w.k := Nat.le_of_ble_eq_true k2
  have D4 : 4 ≤ lng w.w := Nat.le_of_ble_eq_true D4
  have lm : lng w.m = lng w.w := Nat.eq_of_beq_eq_true lm
  have lC : lng w.MC = lng w.w := Nat.eq_of_beq_eq_true lC
  have lO : lng w.MO = lng w.w := Nat.eq_of_beq_eq_true lO
  have lF : w.MF.length = lng w.w := by rw [← lenLL]; exact Nat.eq_of_beq_eq_true lF
  have lf : ∀ i < lng w.w, lng (nthL w.MF i) = nth w.w i := fun i hi => Nat.eq_of_beq_eq_true (all_iff.mp lf i hi)
  simp only [outSum, fast_force, and2_iff] at su
  obtain ⟨⟨g1, g0⟩, su⟩ := su
  have g1 : nth c 4 ≤ 1 := Nat.le_of_ble_eq_true g1
  have hD : (T.nbr h).card = lng w.w := by rw [wd.1, len_eq]
  have hn : ∀ i < lng w.w, (T.nbr (lk T h u i)).card = nth w.w i + 4 := fun i hi => by rw [nth_eq]; exact wd.2 i (by rwa [← len_eq])
  have g0 : nth c 4 = 0 ∨ w.k = 3 := (or2_iff.mp g0).imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
  have key := out_ge K h1 r M s cl e hD D4 hn k2 g1 g0 reg cnt
  have s3 : ∑ i ∈ range (lng w.w), (owP w).m i = sumL w.m := by rw [sumL_eq, lm]; rfl
  have s4 : ∑ i ∈ range (lng w.w), ((owP w).MC i + (owP w).MO i + ∑ t ∈ range (nth w.w i), (owP w).MF i t) =
      ((sumL w.MC + sumL w.MO + sumLL w.MF : ℕ) : ℤ) - ((1099511627776 * (2 * lng w.w + sumL w.w) : ℕ) : ℤ) := by
    have a : ∀ i ∈ range (lng w.w), (owP w).MC i + (owP w).MO i + ∑ t ∈ range (nth w.w i), (owP w).MF i t =
        ((nth w.MC i : ℤ) + nth w.MO i + sumL (nthL w.MF i)) - (1099511627776 * 2 + 1099511627776 * (nth w.w i : ℤ)) := fun i hi => by
      have b : ∑ t ∈ range (nth w.w i), (owP w).MF i t = (sumL (nthL w.MF i) : ℤ) - 1099511627776 * (nth w.w i : ℤ) := by
        show ∑ t ∈ range (nth w.w i), ((nth (nthL w.MF i) t : ℤ) - 1099511627776) = _
        rw [sum_sub_distrib, sum_const, card_range, sumL_eq, lf i (mem_range.mp hi), nsmul_eq_mul]
        push_cast; ring
      rw [b]
      show (nth w.MC i : ℤ) - 1099511627776 + ((nth w.MO i : ℤ) - 1099511627776) + _ = _
      ring
    rw [sum_congr rfl a, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range, ← mul_sum]
    rw [show sumL w.MC = ∑ i ∈ range (lng w.w), nth w.MC i by rw [sumL_eq, lC], show sumL w.MO = ∑ i ∈ range (lng w.w), nth w.MO i by rw [sumL_eq, lO],
      show sumLL w.MF = ∑ i ∈ range (lng w.w), sumL (nthL w.MF i) by rw [sumLL_eq, lF], show sumL w.w = ∑ i ∈ range (lng w.w), nth w.w i from sumL_eq _, nsmul_eq_mul]
    push_cast; ring
  rw [s3, s4] at key
  have su : 411774832291321479168 * (w.m0 + sumL w.m + ((nth c 0 + nth c 1) * nth w.me 0 + ((nth c 2 + nth c 3) * nth w.me 1 + nth c 4 * nth w.me 2))) + 1000000000000000 * (sumL w.MC + sumL w.MO + sumLL w.MF) <
      1000000000000000 * (1099511627776 * (2 * lng w.w + sumL w.w) + ((4 * nth c 0 + 5 * nth c 1) * nth w.q 0 + ((6 * nth c 2 + 7 * nth c 3) * nth w.q 1 + 8 * nth c 4 * nth w.q 2))) := Nat.le_of_ble_eq_true su
  have su := (Nat.cast_lt (α := ℤ)).mpr su
  have key : (0 : ℤ) ≤ 411774832291321479168 * ((w.m0 + (sumL w.m + ((nth c 0 + nth c 1) * nth w.me 0 + ((nth c 2 + nth c 3) * nth w.me 1 + nth c 4 * nth w.me 2))) : ℕ) : ℤ) +
      1000000000000000 * ((((sumL w.MC + sumL w.MO + sumLL w.MF : ℕ) : ℤ) - ((1099511627776 * (2 * lng w.w + sumL w.w) : ℕ) : ℤ)) -
        ((4 * nth c 0 + 5 * nth c 1 : ℕ) * (nth w.q 0 : ℤ) + ((6 * nth c 2 + 7 * nth c 3 : ℕ) * (nth w.q 1 : ℤ) + (8 * nth c 4 : ℕ) * (nth w.q 2 : ℤ)))) := key
  push_cast at su key
  linarith
/-- the same for the numbers in the list of the row -/
theorem out_false {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) (h1 : c0 < 1) {w : Ow} (ok : outOK L w = true) {h u : Fin nv} (r : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (e : T.edge h u) (wd : Word T h u w.w) {c : List ℕ} (hc : c ∈ w.C)
    (reg : ∀ v ∈ Ou T h, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) (cnt : ∀ j < 5, ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card = nth c j) : False := by
  refine out_false' G h1 ok r M s cl e wd ?_ reg cnt
  unfold outOK at ok
  simp only [fast_force, and2_iff] at ok
  exact allL_iff.mp ok.2.2.2.2 c hc
end Tammes.Star
#print axioms Tammes.Star.out_ge
#print axioms Tammes.Star.out_false
