import Tammes.LaneC4

/-! # One more triangle at an open dart: the true third vertex is possible

`filt_ok`: the third vertex of the triangle at the open dart `x y` is in the set of possible labels that the kernel computes. -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {a b c x y z d : ℕ} {H L : List ℕ}

/-! ## Closed labels -/
theorem off_iff (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (x : ℕ) : x ∉ Hs.flatten ↔ ∀ w, (V.τ x w ≠ 0 ↔ V.τ w x ≠ 0) := by
  constructor
  · intro h w
    constructor <;> intro k <;> by_contra l
    · exact h (flat_right ((R.map.bd w x).mpr ⟨l, k⟩))
    · exact h (flat_left ((R.map.bd x w).mpr ⟨l, k⟩))
  · intro h k
    obtain ⟨w, hw⟩ := Pre.mem_flat k
    obtain ⟨h1, h2⟩ := (R.map.bd x w).mp hw
    exact (h w).mpr h2 h1
theorem closed_deg (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (ht : T.Sphere) (hx : V.id x) (off : x ∉ Hs.flatten) : deg T (φ x) = V.kn x := by
  rw [R.kn x hx]; exact R.map.closed ht (R.cover x hx) fun y h => off (flat_right h)

/-! ## The new map -/
section
variable (S : Step T V φ Hs x y c L V' φ' Hs')
include S
theorem Step.id_c : V'.id c := by
  rcases S.n with ⟨h, n⟩ | ⟨h, n, -⟩
  · exact ⟨h.1, by rw [n]; exact h.2⟩
  · exact ⟨by omega, by omega⟩
theorem Step.id (z : ℕ) : V'.id z ↔ V.id z ∨ z = c := by
  rcases S.n with ⟨h, n⟩ | ⟨h, n, -⟩
  · unfold View.id at h ⊢; rw [n]
    constructor
    · exact Or.inl
    · rintro (k | rfl); exacts [k, h]
  · unfold View.id; rw [n, h]; omega
theorem Step.id_x (W : Wk T v0 V φ Hs) : V.id x := hole_id W.real S.old S.aL
theorem Step.id_y (W : Wk T v0 V φ Hs) : V.id y := hole_id W.real S.old S.bL
theorem Step.nz (W : Wk T v0 V φ Hs) (u w : ℕ) : V'.τ u w ≠ 0 ↔ (u = x ∧ w = y) ∨ (u = y ∧ w = c) ∨ (u = c ∧ w = x) ∨ V.τ u w ≠ 0 := by
  have hx := (S.id_x W).1; have hy := (S.id_y W).1; have hc := S.id_c.1
  rw [S.τ]; unfold Wide.tri
  split_ifs with h1 h2 h3
  · exact ⟨fun _ => Or.inl h1, fun _ => by omega⟩
  · exact ⟨fun _ => Or.inr (Or.inl h2), fun _ => by omega⟩
  · exact ⟨fun _ => Or.inr (Or.inr (Or.inl h3)), fun _ => by omega⟩
  · tauto
theorem Step.keep (h0 : V.τ x y = 0) {u w : ℕ} (h : V.τ u w ≠ 0) : V'.τ u w = V.τ u w := by
  rw [S.τ]; unfold Wide.tri
  split_ifs with h1 h2 h3
  · exact absurd (by rw [h1.1, h1.2]; exact h0) h
  · exact absurd (by rw [h2.1, h2.2]; exact S.t2) h
  · exact absurd (by rw [h3.1, h3.2]; exact S.t3) h
  · rfl
/-- there is room for the new edges -/
theorem Step.room (W : Wk T v0 V φ Hs) (ht : T.Sphere) (hz : V.id z) : V.kn z + inc x y c (e01 V c y) (e01 V x c) z ≤ deg T (φ z) := by
  have := Real.kn_le S.real ht ((S.id z).mpr (Or.inl hz))
  rw [S.kn, S.same z hz] at this; exact this
/-- a triangle of open darts is this triangle -/
theorem Step.only (W : Wk T v0 V φ Hs) (E : Env T K) (h1 : V.τ y x ≠ 0) (h0 : V.τ x y = 0) (q1 : V.τ x z ≠ 0) (q2 : V.τ z y ≠ 0) (q3 : V.τ y z = 0) (q4 : V.τ z x = 0) : z = c := by
  have R := W.real
  have e := R.map.edge
  have iz := (R.map.dom _ _ q1).2.1
  rcases E.clique _ _ _ (E.ht.rev (e _ _ h1).1) (E.ht.rev (e _ _ q2).1) (E.ht.rev (e _ _ q1).1) with t | t
  · have n : V'.τ x y ≠ 0 := (S.nz W x y).mpr (Or.inl ⟨rfl, rfl⟩)
    have v : V'.τ x y = c := by rw [S.τ]; simp [Wide.tri]
    have k := (S.real.map.edge x y n).2
    rw [v, S.same x (S.id_x W), S.same y (S.id_y W)] at k
    refine S.real.map.inj z c ((S.id z).mpr (Or.inl iz)) S.id_c ?_
    rw [S.same z iz, ← k]; exact t.a.next.symm
  · have k := (e _ _ h1).2.symm.trans t.b.next
    have k := R.map.inj _ _ (R.map.dom _ _ h1).2.2 iz k
    have r := W.rev y x h1
    rw [k] at r
    rcases r with r | r | r
    · exact absurd h0 r
    · exact absurd q4 r
    · exact absurd q3 r
end

/-! ## The parts of the filter for one lane -/
def fM (K : Cas) (s : St) (d : ℕ) : ℕ := Nat.lor (s.l d) (op 1 K s s.n d)
def f1 (K : Cas) (s : St) : ℕ := orN (fun d => Nat.land (fM K s d) (Nat.xor (Nat.mul F 1) (s.g (Nat.add d 4)))) 4
def f2 (K : Cas) (s : St) : ℕ := orN (fun d => Nat.land (fM K s d) (Nat.xor (Nat.mul F 1) (s.g (Nat.add d 3)))) 4
def f0 (K : Cas) (s : St) : ℕ := orN (fun d => Nat.land (fM K s d) (Nat.land (s.g (Nat.add d 4)) (Nat.xor (Nat.mul F 1) (s.g (Nat.add d 5))))) 4

theorem M_true (E : Env T K) (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (hz : V.id z) : ∃ d < 4, deg T (φ z) = d + 4 ∧ (fM K s d).testBit z = true := by
  by_cases h : V.lab z = 0
  · obtain ⟨d, hd, e, k⟩ := op_true E W R hz h
    exact ⟨d, hd, e, by unfold fM; rw [lor_eq, Nat.testBit_or, k, Bool.or_true]⟩
  · have e := W.real.lab z hz h
    obtain ⟨h4, h7⟩ := E.reg (φ z)
    have k := (R.l (deg T (φ z) - 4) (by omega) z).mpr ⟨hz, by omega⟩
    exact ⟨deg T (φ z) - 4, by omega, by omega, by unfold fM; rw [lor_eq, Nat.testBit_or, k, Bool.true_or]⟩
theorem g_not (R : Rep s V Hs) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ 8) (hz : V.id z) (h : V.kn z < k) : (Nat.xor (Nat.mul F 1) (s.g k)).testBit z = true := by
  rw [no_bit' _ (id_lt R hz), Bool.not_eq_true', Bool.eq_false_iff, ne_eq, R.g k h1 h2]; exact fun c => by omega
theorem f1_true (E : Env T K) (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (hz : V.id z) (h : V.kn z + 1 ≤ deg T (φ z)) : (f1 K s).testBit z = true := by
  obtain ⟨d, hd, e, k⟩ := M_true E W R hz
  refine (orN_bit _ _ _).mpr ⟨d, hd, ?_⟩
  rw [land_eq, Nat.testBit_and, k, Bool.true_and]; exact g_not R (by show 1 ≤ d + 4; omega) (by show d + 4 ≤ 8; omega) hz (by show _ < d + 4; omega)
theorem f2_true (E : Env T K) (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (hz : V.id z) (h : V.kn z + 2 ≤ deg T (φ z)) : (f2 K s).testBit z = true := by
  obtain ⟨d, hd, e, k⟩ := M_true E W R hz
  refine (orN_bit _ _ _).mpr ⟨d, hd, ?_⟩
  rw [land_eq, Nat.testBit_and, k, Bool.true_and]; exact g_not R (by show 1 ≤ d + 3; omega) (by show d + 3 ≤ 8; omega) hz (by show _ < d + 3; omega)
theorem f0_true (E : Env T K) (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (hz : V.id z) (h : deg T (φ z) = V.kn z) : (f0 K s).testBit z = true := by
  obtain ⟨d, hd, e, k⟩ := M_true E W R hz
  refine (orN_bit _ _ _).mpr ⟨d, hd, ?_⟩
  rw [land_eq, Nat.testBit_and, k, Bool.true_and, land_eq, Nat.testBit_and, Bool.and_eq_true]
  exact ⟨(R.g _ (by show 1 ≤ d + 4; omega) (by show d + 4 ≤ 8; omega) z).mpr ⟨hz, by show d + 4 ≤ _; omega⟩, g_not R (by show 1 ≤ d + 5; omega) (by show d + 5 ≤ 8; omega) hz (by show _ < d + 5; omega)⟩

/-- the filter as one term -/
def fA (K : Cas) (s : St) (X Y qx tx qy ty H : ℕ) : ℕ :=
  let no := fun X => Nat.xor (Nat.mul F 1) X
  let nz := fun X => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW 1)) 31) 1)
  let nx := Nat.lor qx tx
  let ny := Nat.lor qy ty
  let rx := nz (Nat.land (f1 K s) X)
  let ry := nz (Nat.land (f1 K s) Y)
  let old := Nat.land (Nat.land s.u H) (no (Nat.lor (Nat.lor s.c (Nat.lor X Y)) (Nat.lor qy tx)))
  let c1 := Nat.lor (Nat.land nx (Nat.lor ny (Nat.land (f1 K s) ry))) (Nat.land (no nx) (Nat.lor (Nat.land ny (Nat.land (f1 K s) rx)) (Nat.land (no ny) (Nat.land (f2 K s) (Nat.land rx ry)))))
  let y1 := Nat.land (Nat.xor qy ty) (no X)
  let x1 := Nat.land (Nat.xor qx tx) (no Y)
  let xy := Nat.lor (Nat.land y1 (no (Nat.lor (two 1 y1) (nz (Nat.land (f0 K s) Y))))) (Nat.land x1 (no (Nat.lor (two 1 x1) (nz (Nat.land (f0 K s) X)))))
  let t3 := Nat.land (Nat.land (Nat.land ty qx) H) (no (Nat.lor qy tx))
  let z3 := nz t3
  let new := Nat.land (Nat.land (Nat.land (Nat.shiftLeft s.u 1) (Nat.mul K.all 1)) (no s.u)) (Nat.land rx ry)
  Nat.lor (Nat.land (Nat.land (Nat.land old c1) (no xy)) (Nat.lor t3 (no z3))) (Nat.land new (no z3))
theorem filt_eq (K : Cas) (s : St) (X Y : ℕ) : filt F 1 K s X Y =
    ⟨hset 1 s (Nat.lor X Y), selU F 1 s.q X K.n, selU F 1 s.t X K.n, selU F 1 s.q Y K.n, selU F 1 s.t Y K.n,
      fA K s X Y (selU F 1 s.q X K.n) (selU F 1 s.t X K.n) (selU F 1 s.q Y K.n) (selU F 1 s.t Y K.n) (hset 1 s (Nat.lor X Y))⟩ := rfl

theorem q_lt (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (x : ℕ) : Lt (s.q x) := lt_of_bit fun y h => id_lt R (W.real.map.dom _ _ ((R.q x y).mp h)).2.1
theorem t_lt (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (x : ℕ) : Lt (s.t x) := lt_of_bit fun y h => id_lt R (W.real.map.dom _ _ ((R.t x y).mp h)).1
theorem sel_x (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (hx : x < 32) : selU F 1 s.q (bt x) 32 = s.q x ∧ selU F 1 s.t (bt x) 32 = s.t x :=
  ⟨selU_one hx (by rw [F_bit]; simpa) (q_lt W R x), selU_one hx (by rw [F_bit]; simpa) (t_lt W R x)⟩
theorem all_bit (m i : ℕ) : (2 ^ (m + 1) - 2).testBit i = true ↔ 1 ≤ i ∧ i ≤ m := by
  cases i with
  | zero => rw [Nat.testBit_zero]; have := Nat.one_le_two_pow (n := m); simp only [pow_succ, decide_eq_true_eq]; omega
  | succ i =>
    rw [Nat.testBit_succ, show (2 ^ (m + 1) - 2) / 2 = 2 ^ m - 1 by rw [pow_succ]; omega, Nat.testBit_two_pow_sub_one, decide_eq_true_iff]; omega
theorem bt_dec (x y : ℕ) : (bt x).testBit y = decide (x = y) := by rw [bt, Nat.testBit_two_pow]
theorem nz_bt {X : ℕ} (hx : 1 ≤ x) (hX : X.testBit x = true) :
    Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight (Nat.land X (bt x)) 1) (Nat.mul LOW 1)) 31) 1) = F ∨ 32 ≤ x := by
  by_cases h : x < 32
  · left
    have : Lt (bt x) := lt_of_bit fun y hy => by rw [bt_bit] at hy; omega
    rw [nz_eq (land_lt' this X)]
    exact if_pos ⟨x, hx, by rw [land_eq, Nat.testBit_and, hX, bt_dec]; simp⟩
  · right; omega
theorem hset_xy (R : Rep s V Hs) (hx : V.id x) (hy : V.id y) (xy : x ≠ y) (hL : L ∈ Hs) (hid : ∀ z ∈ L, V.id z) (xL : x ∈ L) (yL : y ∈ L) (hz : z ∈ L) :
    (hset 1 s (Nat.lor (bt x) (bt y))).testBit z = true := by
  have hP : Lt (Nat.lor (bt x) (bt y)) := lt_of_bit fun w h => by
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, bt_bit, bt_bit] at h
    rcases h with rfl | rfl; exacts [id_lt R hx, id_lt R hy]
  have px : (Nat.lor (bt x) (bt y)).testBit x = true := by rw [lor_eq, Nat.testBit_or, bt_dec]; simp
  have py : (Nat.lor (bt x) (bt y)).testBit y = true := by rw [lor_eq, Nat.testBit_or, bt_dec, bt_dec]; simp
  have hb := hset_bit hP R.h31 (u_lt R)
  rcases hset_fits R hid hL hP with h | h
  · exact h z hz
  · exact absurd (h x xL y yL ((hb x).mpr ⟨(R.u x).mpr hx, fun j _ i => i x hx.1 px⟩) ((hb y).mpr ⟨(R.u y).mpr hy, fun j _ i => i y hy.1 py⟩)) xy

theorem Step.last_y (S : Step T V φ Hs x y c L V' φ' Hs') (W : Wk T v0 V φ Hs) (h1 : V.τ y x ≠ 0) (h : V.τ c y ≠ 0) (k : ∀ w, w ≠ c → w ≠ x → (V.τ y w ≠ 0 ↔ V.τ w y ≠ 0)) (w : ℕ) :
    V'.τ y w ≠ 0 ↔ V'.τ w y ≠ 0 := by
  rw [S.nz W, S.nz W]
  by_cases wc : w = c
  · rw [wc]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr h)), fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  · by_cases wx : w = x
    · rw [wx]; exact ⟨fun _ => Or.inl ⟨rfl, rfl⟩, fun _ => Or.inr (Or.inr (Or.inr h1))⟩
    · have := k w wc wx; have := S.ab; have := S.bc; clear S W h h1 k; tauto
theorem Step.last_x (S : Step T V φ Hs x y c L V' φ' Hs') (W : Wk T v0 V φ Hs) (h1 : V.τ y x ≠ 0) (h : V.τ x c ≠ 0) (k : ∀ w, w ≠ c → w ≠ y → (V.τ x w ≠ 0 ↔ V.τ w x ≠ 0)) (w : ℕ) :
    V'.τ x w ≠ 0 ↔ V'.τ w x ≠ 0 := by
  rw [S.nz W, S.nz W]
  by_cases wc : w = c
  · rw [wc]; exact ⟨fun _ => Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), fun _ => Or.inr (Or.inr (Or.inr h))⟩
  · by_cases wx : w = y
    · rw [wx]; exact ⟨fun _ => Or.inr (Or.inr (Or.inr h1)), fun _ => Or.inl ⟨rfl, rfl⟩⟩
    · have := k w wc wx; have := S.ab; have := S.ac; clear S W h h1 k; tauto

set_option maxHeartbeats 1000000 in
theorem filt_ok (E : Env T K) (hK : K.n = 32) (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (S : Step T V φ Hs x y c L V' φ' Hs') (h0 : V.τ x y = 0) (h1 : V.τ y x ≠ 0) :
    (filt F 1 K s (bt x) (bt y)).a.testBit c = true := by
  have M := W.real
  have ix := S.id_x W; have iy := S.id_y W
  have x32 := id_lt R ix; have y32 := id_lt R iy
  have c32 : c < 32 := by
    rcases S.n with ⟨h, -⟩ | ⟨h, -, k⟩
    · exact id_lt R h
    · have := E.n31; omega
  have xy := S.ab; have xc := S.ac; have yc := S.bc
  rw [filt_eq, hK, (sel_x W R x32).1, (sel_x W R x32).2, (sel_x W R y32).1, (sel_x W R y32).2]
  show (fA K s _ _ _ _ _ _ _).testBit c = true
  have qb := R.q; have tb := R.t
  -- no other triangle of open darts
  set t3 := Nat.land (Nat.land (Nat.land (s.t y) (s.q x)) (hset 1 s (Nat.lor (bt x) (bt y)))) (Nat.xor (Nat.mul F 1) (Nat.lor (s.q y) (s.t x))) with ht3
  have t3b : ∀ z, t3.testBit z = true ↔ (V.τ z y ≠ 0 ∧ V.τ x z ≠ 0) ∧ (hset 1 s (Nat.lor (bt x) (bt y))).testBit z = true ∧ V.τ y z = 0 ∧ V.τ z x = 0 := fun z => by
    have l := lor_lt (q_lt W R y) (t_lt W R x)
    rw [ht3, land_eq, Nat.testBit_and, Bool.and_eq_true, no_bit l]
    simp only [land_eq, Nat.testBit_and, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lor_eq, Nat.testBit_or, Bool.or_eq_true, qb, tb, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨h, k⟩, -, m⟩; exact ⟨h, k, by tauto, by tauto⟩
    · rintro ⟨h, k, m, n⟩; exact ⟨⟨h, k⟩, id_lt R (M.map.dom _ _ h.2).2.1, by tauto⟩
  have t3l : Lt t3 := land_lt (land_lt (land_lt (t_lt W R y) _) _) _
  have z3 : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight t3 1) (Nat.mul LOW 1)) 31) 1) = flag (∃ z, 1 ≤ z ∧ t3.testBit z = true) := nz_eq t3l
  have only : ∀ z, t3.testBit z = true → z = c := fun z h => by
    obtain ⟨⟨k1, k2⟩, -, k3, k4⟩ := (t3b z).mp h
    exact S.only W E h1 h0 k2 k1 k3 k4
  have rx := fun h => (nz_bt (X := f1 K s) ix.1 (f1_true E W R ix h)).resolve_right (by omega)
  have ry := fun h => (nz_bt (X := f1 K s) iy.1 (f1_true E W R iy h)).resolve_right (by omega)
  have roomx := S.room W E.ht ix; have roomy := S.room W E.ht iy
  have incx : inc x y c (e01 V c y) (e01 V x c) x = e01 V x c := by simp [inc, xy, xc]
  have incy : inc x y c (e01 V c y) (e01 V x c) y = e01 V c y := by simp [inc, xy.symm, yc]
  have incc : inc x y c (e01 V c y) (e01 V x c) c = e01 V c y + e01 V x c := by simp [inc, xc.symm, yc.symm]
  rw [incx] at roomx; rw [incy] at roomy
  have FF : F.testBit c = true := by rw [F_bit]; simpa
  unfold fA
  simp only []
  rw [← ht3, z3]
  rcases S.n with ⟨ic, -⟩ | ⟨ec, -, nn⟩
  · -- an old label
    have cL := S.cL ic
    have roomc := S.room W E.ht ic
    rw [incc] at roomc
    refine (?_ : Nat.testBit (Nat.lor (Nat.land _ _) _) c = true)
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true]; left
    rw [land_eq, Nat.testBit_and, Bool.and_eq_true, land_eq, Nat.testBit_and, Bool.and_eq_true, land_eq, Nat.testBit_and, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · -- the label is on the hole
      have hh := hset_xy R ix iy xy S.old (fun z hz => hole_id M S.old hz) S.aL S.bL cL
      have cc : ¬s.c.testBit c = true := fun h => ((R.c c).mp h).2 (List.mem_flatten.mpr ⟨L, S.old, cL⟩)
      simp only [land_eq, Nat.testBit_and, Bool.and_eq_true, no_bit' _ c32, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lor_eq, Nat.testBit_or, Bool.or_eq_true, qb, tb, bt_bit, R.u]
      refine ⟨⟨ic, hh⟩, ?_⟩
      rintro ((h | h | h) | h | h)
      · exact cc h
      · exact xc h
      · exact yc h
      · exact h S.t2
      · exact h S.t3
    · -- the edges
      have nx : (Nat.lor (s.q x) (s.t x)).testBit c = true ↔ V.τ x c ≠ 0 := by
        rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, qb, tb]; have := S.t3; tauto
      have ny : (Nat.lor (s.q y) (s.t y)).testBit c = true ↔ V.τ c y ≠ 0 := by
        rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, qb, tb]; have := S.t2; tauto
      have nx0 : (Nat.xor (Nat.mul F 1) (Nat.lor (s.q x) (s.t x))).testBit c = true ↔ V.τ x c = 0 := by
        rw [no_bit' _ c32, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, nx, not_not]
      have ny0 : (Nat.xor (Nat.mul F 1) (Nat.lor (s.q y) (s.t y))).testBit c = true ↔ V.τ c y = 0 := by
        rw [no_bit' _ c32, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ny, not_not]
      have o2 : ∀ A B : ℕ, (Nat.lor A B).testBit c = true ↔ A.testBit c = true ∨ B.testBit c = true := fun A B => by rw [lor_eq, Nat.testBit_or, Bool.or_eq_true]
      have a2 : ∀ A B : ℕ, (Nat.land A B).testBit c = true ↔ A.testBit c = true ∧ B.testBit c = true := fun A B => by rw [land_eq, Nat.testBit_and, Bool.and_eq_true]
      rw [o2]
      by_cases k1 : V.τ x c = 0 <;> by_cases k2 : V.τ c y = 0
      · right
        have e1 : e01 V x c = 1 := if_pos k1
        have e2 : e01 V c y = 1 := if_pos k2
        rw [e1] at roomx roomc; rw [e2] at roomy roomc
        rw [rx roomx, ry roomy]
        exact (a2 _ _).mpr ⟨nx0.mpr k1, (o2 _ _).mpr (Or.inr ((a2 _ _).mpr ⟨ny0.mpr k2, (a2 _ _).mpr ⟨f2_true E W R ic (by omega), (a2 _ _).mpr ⟨FF, FF⟩⟩⟩))⟩
      · right
        have e1 : e01 V x c = 1 := if_pos k1
        have e2 : e01 V c y = 0 := if_neg k2
        rw [e1] at roomx roomc; rw [e2] at roomc
        rw [rx roomx]
        exact (a2 _ _).mpr ⟨nx0.mpr k1, (o2 _ _).mpr (Or.inl ((a2 _ _).mpr ⟨ny.mpr k2, (a2 _ _).mpr ⟨f1_true E W R ic (by omega), FF⟩⟩))⟩
      · left
        have e1 : e01 V x c = 0 := if_neg k1
        have e2 : e01 V c y = 1 := if_pos k2
        rw [e1] at roomc; rw [e2] at roomy roomc
        rw [ry roomy]
        exact (a2 _ _).mpr ⟨nx.mpr k1, (o2 _ _).mpr (Or.inr ((a2 _ _).mpr ⟨f1_true E W R ic (by omega), FF⟩))⟩
      · left
        exact (a2 _ _).mpr ⟨nx.mpr k1, (o2 _ _).mpr (Or.inl (ny.mpr k2))⟩
    · -- a label with its last open edges has its final degree
      rw [no_bit' _ c32, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lor_eq, Nat.testBit_or, Bool.or_eq_true]
      have w0 : ∀ u w, V.τ u w ≠ 0 → 1 ≤ u ∧ 1 ≤ w := fun u w h => ⟨(M.map.dom _ _ h).1.1, (M.map.dom _ _ h).2.1.1⟩
      have opb : ∀ (p q w : ℕ), q < 32 → ((Nat.land (Nat.xor (s.q p) (s.t p)) (Nat.xor (Nat.mul F 1) (bt q))).testBit w = true ↔ ((V.τ p w ≠ 0) ≠ (V.τ w p ≠ 0)) ∧ q ≠ w) := fun p q w hq => by
        have bl : Lt (bt q) := lt_of_bit fun y hy => by rw [bt_bit] at hy; omega
        rw [land_eq, Nat.testBit_and, Bool.and_eq_true, no_bit bl, bt_dec, xor_eq, Nat.testBit_xor, bne_iff_ne, ne_eq, Bool.eq_iff_iff, qb, tb]
        simp only [ne_eq, eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        constructor
        · rintro ⟨h, -, k⟩; exact ⟨h, k⟩
        · rintro ⟨h, k⟩
          refine ⟨h, ?_, k⟩
          by_cases l : V.τ p w = 0
          · have l' : V.τ w p ≠ 0 := fun l' => h (by simp [l, l'])
            exact id_lt R (M.map.dom _ _ l').1
          · exact id_lt R (M.map.dom _ _ l).2.1
      have opl : ∀ p q, Lt (Nat.land (Nat.xor (s.q p) (s.t p)) (Nat.xor (Nat.mul F 1) (bt q))) := fun p q => land_lt (xor_lt (q_lt W R p) (t_lt W R p)) _
      have fin : ∀ p q, V.id p → q < 32 → (Nat.land (Nat.land (Nat.xor (s.q p) (s.t p)) (Nat.xor (Nat.mul F 1) (bt q))) (Nat.xor (Nat.mul F 1) (Nat.lor (two 1 (Nat.land (Nat.xor (s.q p) (s.t p)) (Nat.xor (Nat.mul F 1) (bt q)))) (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight (Nat.land (f0 K s) (bt p)) 1) (Nat.mul LOW 1)) 31) 1))))).testBit c = true →
          ((V.τ p c ≠ 0) ≠ (V.τ c p ≠ 0)) ∧ (∀ w, w ≠ c → w ≠ q → (V.τ p w ≠ 0 ↔ V.τ w p ≠ 0)) ∧ deg T (φ p) ≠ V.kn p := fun p q ip hq h => by
        rw [land_eq, Nat.testBit_and, Bool.and_eq_true, no_bit' _ c32, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lor_eq, Nat.testBit_or, Bool.or_eq_true, not_or, two_eq (opl p q), flag_bit, opb p q c hq] at h
        obtain ⟨⟨k1, k2⟩, k3, k4⟩ := h
        refine ⟨k1, fun w wc wq => ?_, fun e => ?_⟩
        · by_contra l
          have b1 := (opb p q w hq).mpr ⟨fun e => l (by rw [eq_iff_iff] at e; exact e), wq.symm⟩
          have b2 := (opb p q c hq).mpr ⟨k1, k2⟩
          have w1 : 1 ≤ w := by
            by_cases j : V.τ p w = 0
            · have j' : V.τ w p ≠ 0 := fun j' => l (by simp [j, j'])
              exact (w0 _ _ j').1
            · exact (w0 _ _ j).2
          refine k3 ?_
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine ⟨?_, c32⟩
          rcases lt_or_gt_of_ne wc with g | g
          · exact ⟨w, c, w1, g, b1, b2⟩
          · exact ⟨c, w, ic.1, g, b2, b1⟩
        · exact k4 (by rw [(nz_bt (X := f0 K s) ip.1 (f0_true E W R ip e)).resolve_right (by have := id_lt R ip; omega)]; exact FF)
      rintro (h | h)
      · obtain ⟨k1, k2, k3⟩ := fin y x iy x32 h
        have cy : V.τ c y ≠ 0 := fun e => k1 (by rw [S.t2, e])
        refine k3 ?_
        have := closed_deg S.real E.ht ((S.id y).mpr (Or.inl iy)) ((off_iff S.real y).mpr (S.last_y W h1 cy k2))
        rw [S.same y iy, S.kn, incy, show e01 V c y = 0 from if_neg cy] at this; exact this
      · obtain ⟨k1, k2, k3⟩ := fin x y ix y32 h
        have cx : V.τ x c ≠ 0 := fun e => k1 (by rw [S.t3, e])
        refine k3 ?_
        have := closed_deg S.real E.ht ((S.id x).mpr (Or.inl ix)) ((off_iff S.real x).mpr (S.last_x W h1 cx k2))
        rw [S.same x ix, S.kn, incx, show e01 V x c = 0 from if_neg cx] at this; exact this
    · -- a triangle of open darts
      rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, no_flag, flag_bit]
      by_cases h : ∃ z, 1 ≤ z ∧ t3.testBit z = true
      · obtain ⟨z, -, k⟩ := h
        left; rw [← only z k]; exact k
      · right; simp [h, c32]
  · -- a new label
    have no3 : ¬∃ z, 1 ≤ z ∧ t3.testBit z = true := fun ⟨z, _, k⟩ => by
      have e := only z k
      have := (M.map.dom _ _ ((t3b z).mp k).1.2).2.1.2
      omega
    have z := fun w => M.zero (x := c) (y := w) (by omega)
    rw [show e01 V x c = 1 from if_pos (z x).2] at roomx
    rw [show e01 V c y = 1 from if_pos (z y).1] at roomy
    rw [lor_eq, Nat.testBit_or, Bool.or_eq_true]; right
    rw [no_flag, rx roomx, ry roomy]
    simp only [land_eq, Nat.testBit_and, Bool.and_eq_true, flag_bit, FF, no3, not_false_eq_true, decide_true, c32, and_true, no_bit' _ c32, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, R.u]
    refine ⟨⟨?_, ?_⟩, fun h => by have := h.2; omega⟩
    · rw [shl_eq, Nat.testBit_shiftLeft, ec, Nat.add_sub_cancel, (R.u V.n).mpr ⟨le_trans ix.1 ix.2, le_rfl⟩]; simp
    · rw [show Nat.mul K.all 1 = K.all from Nat.mul_one _, E.all]; exact (all_bit _ _).mpr ⟨by omega, by omega⟩
end Tammes.Lane
