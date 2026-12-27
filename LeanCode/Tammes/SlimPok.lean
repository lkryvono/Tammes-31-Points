import Tammes.SlimPK
import Tammes.SlimCore

/-! # The check PACK without a list of faces is sound (worker A)

`Tammes.Big.C.Sl.packS Pc … = true` (Tammes/SlimPK.lean) gives the hypotheses of `Tammes.Cut.pack` (Tammes/CutPack.lean) for the list of all known faces of the state. -/

set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl.Pk
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Packed
open Tammes.Wide (View byt)
open Tammes.StarK (Vl f64 f40 cod)
open Tammes.Star (Cost VOk ds)
open Tammes.Cut (Part Row fc dl ve chg)

/-! ## Constants and single bytes -/
theorem fldS {W n Y c d p : ℕ} (W0 : 0 < W) (S : ℕ) (q : Rep W n Y (fun _ => c) d) (hc : c < 2 ^ W) : Rep W n ((S >>> p) &&& Y) (fun j => (S >>> (W * j + p)) &&& c) c := by
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, fun j _ => Nat.and_le_right⟩
  rw [testBit_pack W0 (fun j _ => lt_of_le_of_lt Nat.and_le_right hc), Nat.testBit_land, q.eq, testBit_pack W0 (fun _ _ => hc), Nat.testBit_shiftRight, Nat.testBit_land, Nat.testBit_shiftRight,
    show W * (i / W) + p + i % W = p + i by have := Nat.div_add_mod i W; omega]
  by_cases hi : i < W * n
  · simp [hi]
  · simp [hi]
theorem ro1 : Rep 8 1024 Pc.o1 (fun _ => 1) 1 := by rw [Pc_eq]; exact rep_on (by norm_num) _
theorem ro32 : Rep 8 32 Pc.o32 (fun _ => 1) 1 := by rw [Pc_eq]; exact rep_on (by norm_num) _
theorem roc : Rep 256 32 Pc.oc (fun _ => 1) 1 := by rw [Pc_eq]; exact rep_on (by norm_num) _
theorem t31_sm : Pc.t31 = sm 1024 fun i => Nat.mul (ite (an (Nat.blt 0 (Nat.mod i 32)) (Nat.blt 0 (Nat.div i 32))) 31 0) (pw (Nat.mul 8 i)) := by decide +kernel
theorem rt31 : Rep 8 1024 Pc.t31 (fun i => if 0 < i % 32 ∧ 0 < i / 32 then 31 else 0) 31 := by
  refine ⟨?_, fun j _ => by split_ifs <;> omega⟩
  rw [t31_sm, sm_eq]
  unfold packSum
  refine sum_congr rfl fun i _ => ?_
  rw [ite_eq, pw_eq]
  show (if _ then 31 else 0) * _ = _
  congr 1
  exact if_congr (by rw [an_iff, blt_iff, blt_iff]; rfl) rfl rfl
theorem one_bit (G p : ℕ) : (G >>> p) &&& 1 = if G.testBit p = true then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega
theorem low_and {S Y N : ℕ} (h : Y < 2 ^ N) : S &&& Y = (S % 2 ^ N) &&& Y := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc, Nat.and_comm (2 ^ N - 1), Nat.and_two_pow_sub_one_of_lt_two_pow h]

/-! ## Lists of labels -/
theorem lor8_eq (f : ℕ → ℕ) (a b c d e g h i : ℕ) : lor8 f a b c d e g h i = f a ||| (f b ||| (f c ||| (f d ||| (f e ||| (f g ||| (f h ||| f i)))))) := by
  unfold lor8
  simp only [show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.lor_assoc]
theorem ms_cons (w y : ℕ) (L : List ℕ) : ms w (y :: L) = pw (Nat.mul w y) ||| ms w L := rfl
theorem ms_nil (w : ℕ) : ms w [] = 0 := rfl
theorem ms_rep {w : ℕ} (W0 : 0 < w) {L : List ℕ} (h : ∀ y ∈ L, y < 32) : Rep w 32 (ms w L) (fun u => if u ∈ L then 1 else 0) 1 := ⟨ms_eq W0 h, fun j _ => by split_ifs <;> omega⟩
theorem ms_bit {L : List ℕ} (h : ∀ y ∈ L, y < 32) {u : ℕ} (hu : u < 32) : (ms 8 L).testBit (8 * u) = decide (u ∈ L) := by
  rw [ms_eq (by norm_num) h, testBit_pack (by norm_num) fun j _ => by split_ifs <;> norm_num]
  rw [Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right, decide_eq_true (show 8 * u < 8 * 32 by omega), Bool.true_and]
  by_cases c : u ∈ L <;> simp [c]

theorem land5 : (all 32 fun a => all 32 fun b => Nat.beq (Nat.land (Nat.shiftRight (Nat.sub 32 (Nat.xor a b)) 5) 1) (ite (Nat.beq a b) 1 0)) = true := by decide +kernel
/-- the bit 5 of a lane of `zz` -/
theorem zz_bit {t : ℕ} {τ : ℕ → ℕ} (rt : Rep 8 1024 t τ 31) {y i : ℕ} (hy : y < 32) (hi : i < 1024) : (zz Pc.o1 t y).testBit (8 * i + 5) = decide (τ i = y) := by
  have le : ∀ j < 1024, τ j ^^^ y ≤ 31 := fun j hj => Nat.le_of_lt_succ (Nat.xor_lt_two_pow (n := 5) (Nat.lt_succ_of_le (rt.le j hj)) hy)
  have r : Rep 8 1024 (zz Pc.o1 t y) (fun j => 32 - (τ j ^^^ y)) 32 := (ro1.cst 32).sub (rt.xor (by norm_num) (ro1.cst y) 5 (by norm_num) hy (by norm_num)) fun j hj => (le j hj).trans (by norm_num)
  rw [r.eq, testBit_pack (by norm_num) fun j _ => lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num), show (8 * i + 5) / 8 = i by omega, show (8 * i + 5) % 8 = 5 by omega, decide_eq_true (show 8 * i + 5 < 8 * 1024 by omega), Bool.true_and]
  have k := beq_iff.mp (all_iff.mp (all_iff.mp land5 (τ i) (Nat.lt_succ_of_le (rt.le i hi))) y hy)
  rw [ite_eq] at k
  have k : ((32 - (τ i ^^^ y)) >>> 5) &&& 1 = _ := k
  rw [one_bit] at k
  by_cases c : τ i = y
  · rw [if_pos (beq_iff.mpr c)] at k
    rw [decide_eq_true c]; by_contra h; rw [if_neg h] at k; omega
  · rw [if_neg fun h => c (beq_iff.mp h)] at k
    rw [decide_eq_false c]; by_contra h; rw [if_pos (by simpa using h)] at k; omega

/-- the darts touched by a row -/
theorem dm_rep {τ : ℕ → ℕ} {LM LH : List ℕ} (hM : ∀ y ∈ LM, y < 32) (hH : ∀ y ∈ LH, y < 32) {G : ℕ} (hG : ∀ i < 1024, G.testBit (8 * i + 5) = decide (τ i ∈ LH)) :
    Rep 8 1024 (dm Pc (ms 8 LM) (ms 256 LH) G) (fun i => if i % 32 ∈ LM ∨ i / 32 ∈ LH ∨ τ i ∈ LH then 1 else 0) 1 := by
  have a : Rep 8 1024 ((G >>> 5) &&& Pc.o1) (fun i => if τ i ∈ LH then 1 else 0) 1 := (fldS (by norm_num) G ro1 (by norm_num)).congr fun j hj => by
    rw [one_bit, hG j hj]; simp only [decide_eq_true_eq]
  have b : Rep 8 1024 (Pc.oc * ms 8 LM) (fun i => if i % 32 ∈ LM then 1 else 0) 1 := by
    refine ⟨?_, fun j _ => by split_ifs <;> omega⟩
    rw [roc.eq, (ms_rep (by norm_num) hM).eq, show (256 : ℕ) = 8 * 32 from rfl, pack_mul 8 32 32 (by norm_num)]
    exact packSum_congr _ _ fun i _ => by rw [one_mul]
  have c : Rep 8 1024 (Pc.o32 * ms 256 LH) (fun i => if i / 32 ∈ LH then 1 else 0) 1 := by
    refine ⟨?_, fun j _ => by split_ifs <;> omega⟩
    rw [ro32.eq, (ms_rep (by norm_num) hH).eq, mul_comm, show (256 : ℕ) = 8 * 32 from rfl, pack_mul 8 32 32 (by norm_num)]
    exact packSum_congr _ _ fun i _ => by rw [mul_one]
  refine ((a.or (b.or c 1 (by norm_num) (by norm_num) (by norm_num)) 1 (by norm_num) (by norm_num) (by norm_num)).congr fun i _ => ?_).mono fun i _ => by split_ifs <;> omega
  by_cases x : i % 32 ∈ LM <;> by_cases y : i / 32 ∈ LH <;> by_cases z : τ i ∈ LH <;> simp [x, y, z]

/-! ## Reading the state -/
section state
variable {S : ℕ} {V : View}
/-- the bytes 1 to 31 of the state -/
def s0 (S : ℕ) : ℕ := Nat.land S 115792089237316195423570985008687907853269984665640564039457584007913129639680
def km (S : ℕ) : ℕ := Nat.land (Nat.shiftRight (s0 S) 7) Pc.o32
def tv (S : ℕ) : ℕ := Nat.land (Nat.shiftRight S 3) Pc.t31
theorem land6 : (all 32 fun x => Nat.beq (Nat.land (Nat.shiftRight 115792089237316195423570985008687907853269984665640564039457584007913129639680 (Nat.mul 8 x)) 255) (ite (Nat.beq x 0) 0 255)) = true := by decide +kernel
theorem s0_bt (S : ℕ) {x : ℕ} (hx : x < 32) : bt (s0 S) x = if x = 0 then 0 else bt S x := by
  have k := beq_iff.mp (all_iff.mp land6 x hx)
  rw [ite_eq] at k
  have e : bt (s0 S) x = bt S x &&& ((115792089237316195423570985008687907853269984665640564039457584007913129639680 >>> (8 * x)) &&& 255) := by
    show ((S &&& _) >>> (8 * x)) &&& 255 = ((S >>> (8 * x)) &&& 255) &&& _
    rw [Nat.shiftRight_and_distrib]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_land]
    cases (S >>> (8 * x)).testBit i <;> cases Nat.testBit 255 i <;> simp
  rw [e, show (115792089237316195423570985008687907853269984665640564039457584007913129639680 >>> (8 * x)) &&& 255 = _ from k]
  by_cases c : x = 0
  · rw [if_pos (beq_iff.mpr c), if_pos c, Nat.and_zero]
  · rw [if_neg fun h => c (beq_iff.mp h), if_neg c]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow (n := 8) (Nat.and_lt_two_pow _ (by norm_num))
theorem s0_dg (S : ℕ) {x : ℕ} (h1 : 1 ≤ x) (hx : x < 32) : dg (s0 S) x = dg S x := by unfold dg; rw [s0_bt S hx, if_neg (by omega)]
variable (E : Enc S V)
include E
theorem bt_lab {x : ℕ} (h1 : 1 ≤ x) (hx : x < 32) : V.lab x = 0 ∧ bt S x = 0 ∨ (4 ≤ V.lab x ∧ V.lab x ≤ 7) ∧ bt S x = 192 + 8 * V.lab x := by
  rw [bt_eq, E.lab x h1 (by omega)]
  unfold Wide.code
  rcases E.lab7 x h1 (by omega) with h | h
  · exact Or.inl ⟨h, if_pos h⟩
  · exact Or.inr ⟨h, if_neg (by omega)⟩
theorem km_rep : Rep 8 32 (km S) (fun x => if 1 ≤ x ∧ V.lab x ≠ 0 then 1 else 0) 1 := by
  refine (fldS (by norm_num) (s0 S) ro32 (by norm_num)).congr fun x hx => ?_
  have e : ((s0 S) >>> (8 * x + 7)) &&& 1 = (bt (s0 S) x >>> 7) &&& 1 := by
    show _ = ((((s0 S) >>> (8 * x)) &&& 255) >>> 7) &&& 1
    rw [Nat.shiftRight_and_distrib, ← Nat.shiftRight_add, Nat.and_assoc]; rfl
  rw [e, s0_bt S hx]
  by_cases c : x = 0
  · rw [if_pos c, if_neg (by omega)]; rfl
  · rw [if_neg c]
    rcases bt_lab E (by omega) hx with h | ⟨⟨h1, h2⟩, h⟩
    · rw [h.2, if_neg fun k => k.2 h.1]; rfl
    · rw [h, if_pos ⟨by omega, by omega⟩]
      have : V.lab x = 4 ∨ V.lab x = 5 ∨ V.lab x = 6 ∨ V.lab x = 7 := by omega
      rcases this with k | k | k | k <;> rw [k] <;> rfl
theorem sub_ok {L : List ℕ} (h : ∀ y ∈ L, y < 32) (k : ms 8 L &&& km S = ms 8 L) : ∀ y ∈ L, (1 ≤ y ∧ y ≤ V.n) ∧ 0 < dg S y := by
  intro y hy
  have b : (ms 8 L).testBit (8 * y) = true := by rw [ms_bit h (h y hy)]; exact decide_eq_true hy
  rw [← k, Nat.testBit_land, Bool.and_eq_true] at b
  have b := b.2
  rw [(km_rep E).eq, testBit_pack (by norm_num) fun j _ => by split_ifs <;> norm_num, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_mod_right, Bool.and_eq_true] at b
  have b := b.2
  have c : 1 ≤ y ∧ V.lab y ≠ 0 := by by_contra c; rw [if_neg c] at b; simp at b
  refine ⟨⟨c.1, ?_⟩, ?_⟩
  · by_contra d; exact c.2 (E.blank y (by omega)).1
  · rw [dg_ok E c.1 (Nat.le_of_lt_succ (h y hy))]; omega
/-- the third vertices -/
def tl' (V : View) (i : ℕ) : ℕ := if 0 < i % 32 ∧ 0 < i / 32 then V.τ (i % 32) (i / 32) else 0
omit E in
theorem tau_lt (E : Enc S V) {x y : ℕ} (hx : x ≤ 31) (h1 : 1 ≤ y) (h2 : y ≤ 31) : V.τ x y < 32 := by
  rw [← th_ok E hx h1 h2]
  show (((S >>> _) &&& 255) >>> 3) < 32
  have := Nat.and_lt_two_pow (S >>> (Nat.mul 8 (Nat.add (Nat.mul 32 y) x))) (show 255 < 2 ^ 8 by norm_num)
  rw [Nat.shiftRight_eq_div_pow]; omega
theorem tv_rep : Rep 8 1024 (tv S) (tl' V) 31 := by
  have m : Pc.t31 = (Pc.o1 * 31) &&& Pc.t31 := by decide +kernel
  have e : tv S = ((S >>> 3) &&& (Pc.o1 * 31)) &&& Pc.t31 := by
    show (S >>> 3) &&& Pc.t31 = _
    rw [Nat.and_assoc, ← m]
  rw [e]
  refine ((fldS (by norm_num) S (ro1.cst 31) (by norm_num)).and rt31 (by norm_num) (by norm_num)).congr fun i hi => ?_
  unfold tl'
  by_cases c : 0 < i % 32 ∧ 0 < i / 32
  · rw [if_pos c, if_pos c, Nat.and_assoc, Nat.and_self, ← th_ok E (by omega) c.2 (by omega)]
    show _ = ((S >>> (8 * (32 * (i / 32) + i % 32))) &&& 255) >>> 3
    rw [Nat.shiftRight_and_distrib, ← Nat.shiftRight_add, show 32 * (i / 32) + i % 32 = i by omega]; rfl
  · rw [if_neg c, if_neg c, Nat.and_zero]
omit E in
theorem nx_eq (S : ℕ) (x y : ℕ) : nx (Nat.shiftRight S (Nat.add (Nat.mul 8 x) 3)) y = th S x y := by
  show ((S >>> (8 * x + 3)) >>> (256 * y)) &&& 31 = ((S >>> (8 * (32 * y + x))) &&& 255) >>> 3
  rw [Nat.shiftRight_and_distrib, ← Nat.shiftRight_add, ← Nat.shiftRight_add, show 8 * x + 3 + 256 * y = 8 * (32 * y + x) + 3 by ring]; rfl
theorem cd8_eq {y : ℕ} (h1 : 1 ≤ y) (hy : y < 32) (h0 : 0 < dg S y) (i : ℕ) : cd8 (s0 S) y i = 8 * ((dg S y - 4) * 4 ^ i) ∧ dg S y - 4 ≤ 3 := by
  have e : cd8 (s0 S) y i = (bt S y &&& 24) * 4 ^ i := by
    show (((s0 S) >>> (8 * y)) &&& 24) <<< (2 * i) = _
    rw [Nat.shiftLeft_eq, pow_mul]
    congr 1
    have := s0_bt S hy
    rw [if_neg (by omega)] at this
    rw [← this]
    show _ = (((s0 S) >>> (8 * y)) &&& 255) &&& 24
    rw [Nat.and_assoc]; rfl
  rw [dg_ok E h1 (by omega)] at h0 ⊢
  rcases bt_lab E h1 hy with h | ⟨⟨h1, h2⟩, h⟩
  · omega
  · have q : (192 + 8 * V.lab y) &&& 24 = 8 * (V.lab y - 4) := by
      have : V.lab y = 4 ∨ V.lab y = 5 ∨ V.lab y = 6 ∨ V.lab y = 7 := by omega
      rcases this with k | k | k | k <;> rw [k] <;> rfl
    rw [e, h, q, mul_assoc]; exact ⟨rfl, by omega⟩
omit E in
/-- the code of the degrees around a vertex: seven places, cut off at the degree -/
theorem cod7 {d a0 a1 a2 a3 a4 a5 a6 : ℕ} (h4 : 4 ≤ d) (h7 : d ≤ 7) (l0 : a0 ≤ 3) (l1 : a1 ≤ 3) (l2 : a2 ≤ 3) (l3 : a3 ≤ 3) (l4 : a4 ≤ 3) (l5 : a5 ≤ 3) (l6 : a6 ≤ 3) :
    ((8 * (a0 * 4 ^ 0) + 8 * (a1 * 4 ^ 1) + (8 * (a2 * 4 ^ 2) + 8 * (a3 * 4 ^ 3)) + (8 * (a4 * 4 ^ 4) + 8 * (a5 * 4 ^ 5) + 8 * (a6 * 4 ^ 6))) >>> 3) &&& (2 ^ (2 * d) - 1)
      = (List.range d).foldr (fun i s => [a0, a1, a2, a3, a4, a5, a6].getD i 0 * 4 ^ i + s) 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> simp [List.range_succ] <;> omega
end state

/-! ## The rows -/
section loop
theorem th_lt (S x y : ℕ) : th S x y < 32 := by
  show (((S >>> _) &&& 255) >>> 3) < 32
  have := Nat.and_lt_two_pow (S >>> (Nat.mul 8 (Nat.add (Nat.mul 32 y) x))) (show 255 < 2 ^ 8 by norm_num)
  rw [Nat.shiftRight_eq_div_pow]; omega
variable {nv : ℕ} {S RW : ℕ} {V : View} {U : Vl}
/-- what a row gives: `d`, `m` are 1 at the touched darts and the marked vertices -/
structure RowOk (S n RW : ℕ) (τ : ℕ → ℕ) (R : ℕ) (d m : ℕ → ℕ) : Prop where
  ok : rowOK S n RW R = true
  d1 : ∀ i, d i ≤ 1
  m1 : ∀ i, m i ≤ 1
  dm : ∀ i < 1024, (i % 32 ∈ (rowL S RW R).marks ∨ i / 32 ∈ (rowL S RW R).marks ∨ τ i ∈ (rowL S RW R).marks) → d i = 1
  mm : ∀ u < 32, u ∈ (rowL S RW R).marks → m u = 1
def ind (L : List ℕ) (u : ℕ) : ℕ := if u ∈ L then 1 else 0
def dnd (τ : ℕ → ℕ) (LM LH : List ℕ) (i : ℕ) : ℕ := if i % 32 ∈ LM ∨ i / 32 ∈ LH ∨ τ i ∈ LH then 1 else 0
theorem RowOk.mk' {n R : ℕ} {τ : ℕ → ℕ} {LM LH : List ℕ} (h : rowOK S n RW R = true) (a : ∀ y ∈ (rowL S RW R).marks, y ∈ LM ∧ y ∈ LH) : RowOk S n RW τ R (dnd τ LM LH) (ind LM) where
  ok := h
  d1 i := by unfold dnd; split_ifs <;> omega
  m1 i := by unfold ind; split_ifs <;> omega
  dm i _ k := if_pos (k.imp (fun k => (a _ k).1) (Or.imp (fun k => (a _ k).2) fun k => (a _ k).2))
  mm u _ k := if_pos (a _ k).1
set_option maxHeartbeats 1000000 in
theorem step_ok (E : Enc S V) {z R L W P : ℕ} {ih : ℕ → ℕ → ℕ → Bool}
    (h : (lz (fd RW (Nat.mul 24 R) 16777215) fun e => lz (fd e 2 31) fun x => lz (fd e 7 31) fun y => lz (Nat.shiftRight e 12) fun a =>
    (fun put : Nat → Nat → Nat → Nat → Bool =>
      Nat.rec (motive := fun _ => Bool)
        (an (idk V.n x) (put (m8 x) (m256 x) (zz Pc.o1 (tv S) x) (lz (dg (s0 S) x) fun d => ite (Nat.blt 0 d) (f64 U.L (Nat.sub d 4)) z)))
        (fun k _ => Nat.rec (motive := fun _ => Bool)
          (an (Nat.blt 0 (Nat.add (th S x y) (th S y x))) (lz (Nat.lor (m8 x) (m8 y)) fun M => an (Nat.beq (Nat.land M (km S)) M)
            (put M (Nat.lor (m256 x) (m256 y)) (Nat.lor (zz Pc.o1 (tv S) x) (zz Pc.o1 (tv S) y)) (f64 U.D (Nat.add (Nat.mul 4 (Nat.sub (dg (s0 S) x) 4)) (Nat.sub (dg (s0 S) y) 4))))))
          (fun _ _ => lz (Nat.shiftRight S (Nat.add (Nat.mul 8 x) 3)) fun T =>
            lz (nx T y) fun y1 => lz (nx T y1) fun y2 => lz (nx T y2) fun y3 => lz (nx T y3) fun y4 => lz (nx T y4) fun y5 => lz (nx T y5) fun y6 =>
            lz (Nat.lor (lor8 m8 x y y1 y2 y3 y4 y5 y6) (m8 (nx T y6))) fun M => an (Nat.beq (Nat.land M (km S)) M)
              (put M (lor8 m256 x y y1 y2 y3 y4 y5 y6) (lor8 (zz Pc.o1 (tv S)) x y y1 y2 y3 y4 y5 y6)
                (lz (dg (s0 S) x) fun d => f40 (U.R (Nat.sub d 4)) (Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.add (cd8 (s0 S) y 0) (cd8 (s0 S) y1 1)) (Nat.add (cd8 (s0 S) y2 2) (cd8 (s0 S) y3 3)))
                  (Nat.add (Nat.add (cd8 (s0 S) y4 4) (cd8 (s0 S) y5 5)) (cd8 (s0 S) y6 6))) 3) (Nat.sub (pw (Nat.mul 2 d)) 1)))))
          k) (Nat.land e 3)) fun M H G p =>
      ih (Nat.add L (Nat.mul a (dm Pc M H G))) (Nat.add W (Nat.mul a (Nat.add M 115792089237316195423570985008687907853269984665640564039457584007913129639936))) (Nat.add P (Nat.mul a p))) = true) :
    ∃ d m, RowOk S V.n RW (tl' V) R d m ∧ ih (L + (rowL S RW R).amt * packSum 8 1024 d) (W + (rowL S RW R).amt * (packSum 8 32 m + 2 ^ 256)) (P + prK U S z RW R) = true := by
  have n31 := E.n28
  dsimp only [lz] at h
  have x32 : fd (fd RW (Nat.mul 24 R) 16777215) 2 31 < 32 := fd_lt 5 _ _
  have y32 : fd (fd RW (Nat.mul 24 R) 16777215) 7 31 < 32 := fd_lt 5 _ _
  have hrow : ∀ {α : Type} (one : ℕ → ℕ → α) (two : ℕ → ℕ → ℕ → α) (rng : ℕ → ℕ → List ℕ → α), row S RW R one two rng =
      Nat.rec (motive := fun _ => α) (one (Nat.shiftRight (fd RW (Nat.mul 24 R) 16777215) 12) (fd (fd RW (Nat.mul 24 R) 16777215) 2 31))
        (fun k _ => Nat.rec (motive := fun _ => α) (two (Nat.shiftRight (fd RW (Nat.mul 24 R) 16777215) 12) (fd (fd RW (Nat.mul 24 R) 16777215) 2 31) (fd (fd RW (Nat.mul 24 R) 16777215) 7 31))
          (fun _ _ => rng (Nat.shiftRight (fd RW (Nat.mul 24 R) 16777215) 12) (fd (fd RW (Nat.mul 24 R) 16777215) 2 31)
            (ring S (fd (fd RW (Nat.mul 24 R) 16777215) 2 31) (dg S (fd (fd RW (Nat.mul 24 R) 16777215) 2 31)) (fd (fd RW (Nat.mul 24 R) 16777215) 7 31))) k)
        (Nat.land (fd RW (Nat.mul 24 R) 16777215) 3) := fun _ _ _ => rfl
  generalize fd (fd RW (Nat.mul 24 R) 16777215) 2 31 = x at *
  generalize fd (fd RW (Nat.mul 24 R) 16777215) 7 31 = y at *
  generalize Nat.shiftRight (fd RW (Nat.mul 24 R) 16777215) 12 = a at *
  generalize Nat.land (fd RW (Nat.mul 24 R) 16777215) 3 = k at *
  have rt := tv_rep E
  rcases k with _ | _ | k
  · -- one star
    obtain ⟨h1, h2⟩ := an_iff.mp h
    have rl : rowL S RW R = .one a x := by unfold rowL; exact hrow _ _ _
    have i1 := idk_iff.mp h1
    refine ⟨_, _, RowOk.mk' (LM := [x]) (LH := [x]) (by unfold rowOK; rw [hrow]; exact h1) (by rw [rl]; simp [Row.marks]), ?_⟩
    have l32 : ∀ y ∈ [x], y < 32 := by simpa using x32
    have D := (dm_rep (τ := tl' V) l32 l32 (G := zz Pc.o1 (tv S) x) fun i hi => by rw [zz_bit rt x32 hi]; simp).eq
    have M := (ms_rep (w := 8) (by norm_num) l32).eq
    have e1 : ms 8 [x] = m8 x := by rw [ms_cons, ms_nil, Nat.or_zero]; rfl
    have e2 : ms 256 [x] = m256 x := by rw [ms_cons, ms_nil, Nat.or_zero]; rfl
    rw [e1, e2] at D
    rw [e1] at M
    rw [rl]
    have p : prK U S z RW R = a * ite (Nat.blt 0 (dg (s0 S) x)) (f64 U.L (Nat.sub (dg (s0 S) x) 4)) z := by unfold prK; rw [hrow, s0_dg S i1.1 x32]; rfl
    rw [p]
    unfold dnd ind
    rw [← D, ← M]
    exact h2
  · -- a pair
    obtain ⟨h1, h2⟩ := an_iff.mp h
    obtain ⟨h2, h3⟩ := an_iff.mp h2
    have h2 := beq_iff.mp h2
    have rl : rowL S RW R = .two a x y := by unfold rowL; exact hrow _ _ _
    have l32 : ∀ u ∈ [x, y], u < 32 := by simpa using ⟨x32, y32⟩
    have e1 : ms 8 [x, y] = m8 x ||| m8 y := by rw [ms_cons, ms_cons, ms_nil, Nat.or_zero]; rfl
    have e2 : ms 256 [x, y] = m256 x ||| m256 y := by rw [ms_cons, ms_cons, ms_nil, Nat.or_zero]; rfl
    have g := sub_ok E l32 (by rw [e1]; exact h2)
    have gx := g x (by simp)
    have gy := g y (by simp)
    refine ⟨_, _, RowOk.mk' (LM := [x, y]) (LH := [x, y]) (by unfold rowOK; rw [hrow]; exact an_iff.mpr ⟨an_iff.mpr ⟨idk_iff.mpr gx.1, blt_iff.mpr gx.2⟩, an_iff.mpr ⟨an_iff.mpr ⟨idk_iff.mpr gy.1, blt_iff.mpr gy.2⟩, h1⟩⟩)
      (by rw [rl]; simp [Row.marks]), ?_⟩
    have D := (dm_rep (τ := tl' V) l32 l32 (G := zz Pc.o1 (tv S) x ||| zz Pc.o1 (tv S) y) fun i hi => by rw [Nat.testBit_lor, zz_bit rt x32 hi, zz_bit rt y32 hi]; simp).eq
    have M := (ms_rep (w := 8) (by norm_num) l32).eq
    rw [e1, e2] at D
    rw [e1] at M
    rw [rl]
    have p : prK U S z RW R = a * f64 U.D (Nat.add (Nat.mul 4 (Nat.sub (dg (s0 S) x) 4)) (Nat.sub (dg (s0 S) y) 4)) := by unfold prK; rw [hrow, s0_dg S gx.1.1 x32, s0_dg S gy.1.1 y32]; rfl
    rw [p]
    unfold dnd ind
    rw [← D, ← M]
    exact h3
  · -- a ring
    obtain ⟨h2, h3⟩ := an_iff.mp h
    have h2 := beq_iff.mp h2
    simp only [nx_eq] at h2 h3
    have t1 := th_lt S x y
    generalize hy1 : th S x y = y1 at *
    have t2 := th_lt S x y1
    generalize hy2 : th S x y1 = y2 at *
    have t3 := th_lt S x y2
    generalize hy3 : th S x y2 = y3 at *
    have t4 := th_lt S x y3
    generalize hy4 : th S x y3 = y4 at *
    have t5 := th_lt S x y4
    generalize hy5 : th S x y4 = y5 at *
    have t6 := th_lt S x y5
    generalize hy6 : th S x y5 = y6 at *
    have t7 := th_lt S x y6
    generalize hy7 : th S x y6 = y7 at *
    have l32 : ∀ u ∈ [x, y, y1, y2, y3, y4, y5, y6, y7], u < 32 := by simp only [List.forall_mem_cons]; exact ⟨x32, y32, t1, t2, t3, t4, t5, t6, t7, by simp⟩
    have l32' : ∀ u ∈ [x, y, y1, y2, y3, y4, y5, y6], u < 32 := fun u hu => l32 u (List.mem_append_left [y7] hu)
    have e1 : ms 8 [x, y, y1, y2, y3, y4, y5, y6, y7] = Nat.lor (lor8 m8 x y y1 y2 y3 y4 y5 y6) (m8 y7) := by
      show _ = lor8 m8 x y y1 y2 y3 y4 y5 y6 ||| m8 y7
      rw [lor8_eq]; simp only [ms_cons, ms_nil, Nat.or_zero, Nat.lor_assoc]; rfl
    have e2 : ms 256 [x, y, y1, y2, y3, y4, y5, y6] = lor8 m256 x y y1 y2 y3 y4 y5 y6 := by rw [lor8_eq]; simp only [ms_cons, ms_nil, Nat.or_zero]; rfl
    have g := sub_ok E l32 (by rw [e1]; exact h2)
    simp only [List.forall_mem_cons] at g
    obtain ⟨gx, g0, g1, g2, g3, g4, g5, g6, g7, -⟩ := g
    have rl : rowL S RW R = .ring a x (ring S x (dg S x) y) := by unfold rowL; exact hrow _ _ _
    have dx : 4 ≤ dg S x ∧ dg S x ≤ 7 := by
      have := gx.2
      rw [dg_ok E gx.1.1 (by omega)] at this ⊢
      rcases E.lab7 x gx.1.1 (by omega) with h | h <;> omega
    have dd : dg S x = 4 ∨ dg S x = 5 ∨ dg S x = 6 ∨ dg S x = 7 := by omega
    have r7 : ring S x 7 y = [y, y1, y2, y3, y4, y5, y6] := by
      have : ring S x 7 y = [y, th S x y, th S x (th S x y), th S x (th S x (th S x y)), th S x (th S x (th S x (th S x y))), th S x (th S x (th S x (th S x (th S x y)))), th S x (th S x (th S x (th S x (th S x (th S x y)))))] := rfl
      rw [this, hy1, hy2, hy3, hy4, hy5, hy6]
    have rt' : ∀ d ≤ 7, ring S x d y = [y, y1, y2, y3, y4, y5, y6].take d := by
      intro d hd
      rw [← r7]
      have : ∀ m d y, d ≤ m → ring S x d y = (ring S x m y).take d := by
        intro m
        induction m with
        | zero =>
          intro d y h
          obtain rfl : d = 0 := by omega
          rfl
        | succ m ih => intro d y h; cases d with
          | zero => rfl
          | succ d => rw [ring_succ, ring_succ, List.take_succ_cons, ih d _ (by omega)]
      exact this 7 d y hd
    have rg := rt' _ dx.2
    refine ⟨_, _, RowOk.mk' (LM := [x, y, y1, y2, y3, y4, y5, y6, y7]) (LH := [x, y, y1, y2, y3, y4, y5, y6]) (by
      unfold rowOK; rw [hrow]
      refine an_iff.mpr ⟨an_iff.mpr ⟨idk_iff.mpr gx.1, blt_iff.mpr gx.2⟩, rngK_iff.mpr fun u hu => ?_⟩
      rw [rg] at hu
      have hu := List.mem_of_mem_take hu
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨g0.1, g0.2, by rw [hy1]; exact g1.1.1⟩
      · exact ⟨g1.1, g1.2, by rw [hy2]; exact g2.1.1⟩
      · exact ⟨g2.1, g2.2, by rw [hy3]; exact g3.1.1⟩
      · exact ⟨g3.1, g3.2, by rw [hy4]; exact g4.1.1⟩
      · exact ⟨g4.1, g4.2, by rw [hy5]; exact g5.1.1⟩
      · exact ⟨g5.1, g5.2, by rw [hy6]; exact g6.1.1⟩
      · exact ⟨g6.1, g6.2, by rw [hy7]; exact g7.1.1⟩)
      (by
        rw [rl]; intro u hu
        simp only [Row.marks, List.mem_cons] at hu
        rcases hu with rfl | hu
        · simp
        · rw [rg] at hu
          have hu := List.mem_of_mem_take hu
          exact ⟨List.mem_cons_of_mem _ (List.mem_append_left [y7] hu), List.mem_cons_of_mem _ hu⟩), ?_⟩
    have D := (dm_rep (τ := tl' V) l32 l32' (G := lor8 (zz Pc.o1 (tv S)) x y y1 y2 y3 y4 y5 y6) fun i hi => by
      rw [lor8_eq]
      simp only [Nat.testBit_lor]
      rw [zz_bit rt x32 hi, zz_bit rt y32 hi, zz_bit rt t1 hi, zz_bit rt t2 hi, zz_bit rt t3 hi, zz_bit rt t4 hi, zz_bit rt t5 hi, zz_bit rt t6 hi]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Bool.decide_or]).eq
    have M := (ms_rep (w := 8) (by norm_num) l32).eq
    rw [e1, e2] at D
    rw [e1] at M
    have c0 := cd8_eq E g0.1.1 y32 g0.2
    have c1 := cd8_eq E g1.1.1 t1 g1.2
    have c2 := cd8_eq E g2.1.1 t2 g2.2
    have c3 := cd8_eq E g3.1.1 t3 g3.2
    have c4 := cd8_eq E g4.1.1 t4 g4.2
    have c5 := cd8_eq E g5.1.1 t5 g5.2
    have c6 := cd8_eq E g6.1.1 t6 g6.2
    have cc := cod7 dx.1 dx.2 (c0 0).2 (c1 0).2 (c2 0).2 (c3 0).2 (c4 0).2 (c5 0).2 (c6 0).2
    have lc : codL S (ring S x (dg S x) y) = (List.range (dg S x)).foldr (fun i s => [dg S y - 4, dg S y1 - 4, dg S y2 - 4, dg S y3 - 4, dg S y4 - 4, dg S y5 - 4, dg S y6 - 4].getD i 0 * 4 ^ i + s) 0 := by
      have cs : ∀ u L, codL S (u :: L) = (dg S u - 4) + 4 * codL S L := fun _ _ => rfl
      have cn : codL S [] = 0 := rfl
      rw [rg]
      rcases dd with e | e | e | e <;> rw [e] <;> simp [cs, cn, List.range_succ] <;> ring
    rw [rl]
    have p : prK U S z RW R = a * f40 (U.R (Nat.sub (dg (s0 S) x) 4)) (Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.add (cd8 (s0 S) y 0) (cd8 (s0 S) y1 1)) (Nat.add (cd8 (s0 S) y2 2) (cd8 (s0 S) y3 3)))
                  (Nat.add (Nat.add (cd8 (s0 S) y4 4) (cd8 (s0 S) y5 5)) (cd8 (s0 S) y6 6))) 3) (Nat.sub (pw (Nat.mul 2 (dg (s0 S) x))) 1)) := by
      unfold prK
      rw [hrow, s0_dg S gx.1.1 x32, (c0 0).1, (c1 1).1, (c2 2).1, (c3 3).1, (c4 4).1, (c5 5).1, (c6 6).1, pw_eq]
      show Nat.mul a (f40 _ (codL S _)) = a * f40 _ _
      rw [lc, ← cc]; rfl
    rw [p]
    unfold dnd ind
    rw [← D, ← M]
    exact h3
end loop
end Tammes.Big.C.Sl.Pk
