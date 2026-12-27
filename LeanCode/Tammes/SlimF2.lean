import Tammes.SlimF1
import Tammes.JointOk

/-! # The known faces: the records of the edges, the data of the vertices (worker A) -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open scoped Classical
open Tammes.Packed
open Jn (rng)

/-! ## The number of the record of an edge -/
theorem land3 : (all 128 fun a => Nat.beq (Nat.land (Nat.add a 127) 128) (ite (Nat.beq a 0) 0 128)) = true := by decide +kernel
/-- `ka`: number of the record, the same for both darts of an edge, and not 0 exactly if both are known -/
theorem rk_ok {T : ℕ} {c : ℕ → ℕ} (r : Rep 8 1024 T c 1) {R0 RK Y : ℕ} (hR : R0 = Y &&& ((T &&& tr Q T) * 127 &&& Q.ut * 127)) (hK : RK = R0 ||| tr Q R0)
    (h : (RK + Q.ob * 127) &&& (Q.ob * 128) = (T &&& tr Q T) * 128) :
    ∃ ka : ℕ → ℕ, Rep 8 1024 RK ka 127 ∧ (∀ p < 1024, ka (sg p) = ka p) ∧ ∀ p < 1024, (ka p ≠ 0 ↔ c p ≠ 0 ∧ c (sg p) ≠ 0) := by
  have rB := r.and (tr_rep r (by norm_num)) (by norm_num) (by norm_num)
  have rU := ut_rep.mulr 127
  have rI : R0 &&& (Q.ut * 127) = R0 := by rw [hR]; refine Nat.eq_of_testBit_eq fun i => ?_; simp only [Nat.testBit_and]; cases Y.testBit i <;> cases (Q.ut * 127).testBit i <;> simp
  have lt0 : R0 < 2 ^ (8 * 1024) := by
    rw [← rI]; exact lt_of_le_of_lt Nat.and_le_right (by rw [rU.eq]; exact packSum_lt _ _ _ (rU.lt (by norm_num)))
  have e0 := packSum_slot 8 1024 R0 lt0
  have r0 : Rep 8 1024 R0 (slot 8 R0) 127 := ⟨e0.symm, fun p hp => by
    have e : packSum 8 1024 (fun p => slot 8 R0 p &&& (127 * if p % 32 < p / 32 then 1 else 0)) = packSum 8 1024 (slot 8 R0) := by
      rw [← packSum_and _ _ _ _ (fun p _ => slot_lt 8 R0 p) (rU.lt (by norm_num)), ← rU.eq, e0]; exact rI
    have := packSum_injective _ _ _ _ (fun p _ => lt_of_le_of_lt Nat.and_le_left (slot_lt 8 R0 p)) (fun p _ => slot_lt 8 R0 p) e p hp
    rw [← this]; exact Nat.and_le_right.trans (rU.le p hp)⟩
  have rK := r0.or (tr_rep r0 (by norm_num)) 7 (by norm_num) (by norm_num) (by norm_num)
  rw [← hK] at rK
  refine ⟨_, rK, fun p hp => by rw [sg_sg hp, Nat.lor_comm], fun p hp => ?_⟩
  have rs := (rK.add (ob_rep.cst 127)).and (ob_rep.cst 128) (by norm_num) (by norm_num)
  have e := rs.eq.symm.trans (h.trans (rB.mulr 128).eq)
  have e := packSum_injective _ _ _ _ (rs.lt (by norm_num)) ((rB.mulr 128).lt (by norm_num)) e p hp
  have l := rK.le p hp
  generalize slot 8 R0 p ||| slot 8 R0 (sg p) = k at *
  have t := beq_iff.mp (all_iff.mp land3 k (by omega))
  rw [ite_eq] at t
  have c1 := r.le p hp
  have c2 := r.le (sg p) (sg_lt hp)
  have e' : Nat.land (Nat.add k 127) 128 = 128 * (c p &&& c (sg p)) := e
  rw [t] at e'
  have k0 : Nat.beq k 0 = true ↔ k = 0 := beq_iff
  have q : ∀ a ≤ 1, ∀ b ≤ 1, (a &&& b ≠ 0 ↔ a ≠ 0 ∧ b ≠ 0) := by decide
  rw [← q _ c1 _ c2]
  by_cases z : k = 0
  · rw [if_pos (k0.mpr z)] at e'; omega
  · rw [if_neg fun h => z (k0.mp h)] at e'; omega

/-! ## The records -/
/-- the record of the dart at the place `p` -/
def rec1 (ka : ℕ → ℕ) (EN p : ℕ) : ℕ := (EN >>> (117 * ka p)) &&& (2 ^ 108 - 1)
theorem ge_eq {RK : ℕ} {ka : ℕ → ℕ} (r : Rep 8 1024 RK ka 127) (EN : ℕ) {p : ℕ} (hp : p < 1024) : ge RK EN (8 * p) = rec1 ka EN p := by
  show (EN >>> (117 * ((RK >>> (8 * p)) &&& 127))) &&& (2 ^ 108 - 1) = _
  have : (RK >>> (8 * p)) &&& (2 ^ 7 - 1) = ka p := by
    have s := slot_packSum 8 1024 ka (r.lt (by norm_num)) p hp
    rw [← r.eq, slot_eq] at s
    have := r.le p hp
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    omega
  rw [show (127 : ℕ) = 2 ^ 7 - 1 by norm_num, this]; rfl
variable {ka : ℕ → ℕ} {CC EN EN0 p : ℕ}
theorem rec_0 (hC : CC < 2 ^ 80) (hE : EN = CC ||| ((EN0 &&& Q.r107 ||| Q.r1) <<< 117)) (h : ka p = 0) : rec1 ka EN p = CC := by
  unfold rec1; rw [h, hE]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, mul_zero, zero_add]
  by_cases c : i < 108
  · simp [c, show ¬(i ≥ 117) by omega]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hC (Nat.pow_le_pow_right (by norm_num) (by omega : 80 ≤ i)))]; simp [c]
theorem rec_1 (hE : EN = CC ||| ((EN0 &&& Q.r107 ||| Q.r1) <<< 117)) (h : ka p ≠ 0) (l : ka p ≤ 127) : (rec1 ka EN p).testBit 107 = true := by
  unfold rec1; rw [hE]
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.testBit_or, show 117 * ka p + 107 - 117 = 117 * (ka p - 1) + 107 by omega, r1_bit (by omega)]
  simp; omega
theorem rec_lt : rec1 ka EN p < 2 ^ 108 := Nat.and_lt_two_pow _ (by norm_num)
theorem bit107 {e : ℕ} (h : e < 2 ^ 108) : e = e % 2 ^ 107 + 2 ^ 107 * (e >>> 107 &&& 1) := by
  rw [show e >>> 107 &&& 1 = e / 2 ^ 107 % 2 by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]]; omega
/-- the table of the records for the present check -/
def EMt (ka : ℕ → ℕ) (EN : ℕ) : ℕ := packSum 107 1024 fun p => rec1 ka EN p % 2 ^ 107
variable {S FL0 nf : ℕ}
/-- `er` of Tammes/BigCutK.lean gives the same record -/
theorem er_eq (hC : CC < 2 ^ 80) (hE : EN = CC ||| ((EN0 &&& Q.r107 ||| Q.r1) <<< 117)) (sy : ∀ p < 1024, ka (sg p) = ka p) (kn : ∀ p < 1024, (ka p ≠ 0 ↔ cn S FL0 nf p ≠ 0 ∧ cn S FL0 nf (sg p) ≠ 0))
    {u v : ℕ} (hu : u < 32) (hv : v < 32) (h : Dt S FL0 nf u v) :
    er (drt S FL0 58 nf) (EMt ka EN) CC u v = rec1 ka EN (32 * v + u) % 2 ^ 107 := by
  have k := kn (32 * v + u) (by omega)
  rw [sg_eq hu, cn_dt hu, cn_dt hv] at k
  unfold er
  rw [ite_eq]
  by_cases c : Dt S FL0 nf v u
  · rw [if_pos (an_iff.mpr ⟨(drt_dt hv).mpr h, (drt_dt hu).mpr c⟩)]
    have s : ∀ p < 1024, fd (EMt ka EN) (Nat.mul 107 p) 162259276829213363391578010288127 = rec1 ka EN p % 2 ^ 107 := fun p hp => by
      show fd _ (107 * p) (2 ^ 107 - 1) = _
      rw [fd_eq, ← slot_eq]; exact slot_packSum 107 1024 _ (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) p hp
    rw [ite_eq]
    split_ifs
    · exact s _ (show 32 * v + u < 1024 by omega)
    · refine (s (32 * u + v) (by omega)).trans ?_
      show rec1 ka EN (32 * u + v) % _ = _
      unfold rec1; rw [← sg_eq hu, sy _ (by omega)]
  · rw [if_neg fun a => c ((drt_dt hu).mp (an_iff.mp a).2), rec_0 hC hE (by by_contra a; exact c (k.mp a).2)]
    exact (Nat.mod_eq_of_lt (hC.trans (by norm_num))).symm
theorem flag_eq (hC : CC < 2 ^ 80) (hE : EN = CC ||| ((EN0 &&& Q.r107 ||| Q.r1) <<< 117)) (le : ∀ p < 1024, ka p ≤ 127) (kn : ∀ p < 1024, (ka p ≠ 0 ↔ cn S FL0 nf p ≠ 0 ∧ cn S FL0 nf (sg p) ≠ 0))
    {u v : ℕ} (hu : u < 32) (hv : v < 32) (h : Dt S FL0 nf u v) : rec1 ka EN (32 * v + u) >>> 107 &&& 1 = if Dt S FL0 nf v u then 1 else 0 := by
  have k := kn (32 * v + u) (by omega)
  rw [sg_eq hu, cn_dt hu, cn_dt hv] at k
  have b : rec1 ka EN (32 * v + u) >>> 107 &&& 1 = ((rec1 ka EN (32 * v + u)).testBit 107).toNat := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  rw [b]
  split_ifs with c
  · rw [rec_1 hE (k.mpr ⟨h, c⟩) (le _ (by omega))]; rfl
  · rw [rec_0 hC hE (by by_contra a; exact c (k.mp a).2), Nat.testBit_lt_two_pow (hC.trans (by norm_num))]; rfl

/-! ## The vertices -/
variable {RR r : ℕ}
/-- the rings with the vertex `x`, bit `i` for the ring `i` -/
def rgx (S RR r x : ℕ) : ℕ := packSum 1 r fun i => if x ∈ (Jn.rr S RR i).marks then 1 else 0
theorem rgx_bit (x : ℕ) {i : ℕ} (hi : i < r) : (rgx S RR r x).testBit i = decide (x ∈ (Jn.rr S RR i).marks) := by
  unfold rgx
  rw [testBit_pack (by norm_num) (fun j _ => by split_ifs <;> norm_num), Nat.div_one, Nat.mod_one]
  split_ifs with c <;> simp [c, hi]
theorem rgx_lt (r8 : r ≤ 8) (x : ℕ) : rgx S RR r x < 256 :=
  lt_of_lt_of_le (packSum_lt 1 r _ fun j _ => by split_ifs <;> norm_num) (by rw [one_mul]; exact Nat.pow_le_pow_right (by norm_num) r8)
variable {WL YS : ℕ}
def vx (S WL YS r RR x : ℕ) : ℕ := wt WL x + 2 ^ 26 * Jn.ya YS x + 2 ^ 46 * rgx S RR r x + 2 ^ 56 * x
theorem wt_lt (x : ℕ) : wt WL x < 2 ^ 23 := Nat.and_lt_two_pow _ (by norm_num)
theorem ya_lt (x : ℕ) : Jn.ya YS x < 2 ^ 16 := Nat.and_lt_two_pow _ (by norm_num)
theorem vx_lt (r8 : r ≤ 8) {x : ℕ} (hx : x < 32) : vx S WL YS r RR x < 2 ^ 64 := by
  have := wt_lt (WL := WL) x; have := ya_lt (YS := YS) x; have := rgx_lt (S := S) (RR := RR) r8 x; unfold vx; omega
theorem vtab_a (g32 : ∀ i < r, ∀ y ∈ (Jn.rr S RR i).marks, y < 32) {i : ℕ} (hi : i < r) :
    (rng S RR i fun _ x L => Nat.shiftLeft (ms 64 (List.cons x L)) (Nat.add 46 i)) = packSum 64 32 fun x => 2 ^ 46 * ((if x ∈ (Jn.rr S RR i).marks then 1 else 0) * 2 ^ (1 * i)) := by
  rw [Jn.rng_eq]
  have e : ms 64 (List.cons (Jn.ri S RR i).2.1 (Jn.ri S RR i).2.2) = packSum 64 32 fun y => if y ∈ (Jn.rr S RR i).marks then 1 else 0 := ms_eq (by norm_num) (g32 i hi)
  rw [e]
  have f : ∀ a b : ℕ, Nat.shiftLeft a b = 2 ^ b * a := fun a b => (Nat.shiftLeft_eq a b).trans (mul_comm _ _)
  rw [f, ← packSum_mul]
  refine packSum_congr _ _ fun x _ => ?_
  rw [show Nat.add 46 i = 46 + 1 * i by rw [one_mul]; rfl, pow_add]; ring
theorem vtab_b (g32 : ∀ i < r, ∀ y ∈ (Jn.rr S RR i).marks, y < 32) :
    (sm r fun i => rng S RR i fun _ x L => Nat.shiftLeft (ms 64 (List.cons x L)) (Nat.add 46 i)) = packSum 64 32 fun x => 2 ^ 46 * rgx S RR r x := by
  rw [sm_eq, sum_congr rfl fun i hi => vtab_a g32 (mem_range.mp hi), ← packSum_sum]
  refine packSum_congr _ _ fun x _ => ?_
  unfold rgx packSum; rw [mul_sum]
theorem vtab_c : (sm 32 fun x => Nat.add (Nat.shiftLeft (Nat.land (Nat.shiftRight WL (Nat.mul 66 x)) 8388607) (Nat.mul 64 x)) (Nat.shiftLeft (Nat.land (Nat.shiftRight YS (Nat.mul 16 x)) 65535) (Nat.add (Nat.mul 64 x) 26)))
    = packSum 64 32 fun x => wt WL x + 2 ^ 26 * Jn.ya YS x := by
  rw [sm_eq]
  refine sum_congr rfl fun x _ => ?_
  have e : ∀ a b : ℕ, Nat.add (Nat.shiftLeft a (Nat.mul 64 x)) (Nat.shiftLeft b (Nat.add (Nat.mul 64 x) 26)) = (a + 2 ^ 26 * b) * 2 ^ (64 * x) := fun a b => by
    show a <<< (64 * x) + b <<< (64 * x + 26) = _
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_add]; ring
  exact e _ _
theorem vtab_eq (g32 : ∀ i < r, ∀ y ∈ (Jn.rr S RR i).marks, y < 32) : vtab Q S WL YS r RR = packSum 64 32 (vx S WL YS r RR) := by
  unfold vtab
  rw [vtab_b g32, vtab_c, num_eq]
  simp only [Nat.add_eq]
  rw [← packSum_add, ← packSum_add]
  exact packSum_congr _ _ fun x _ => by unfold vx; ring
theorem vt_eq (r8 : r ≤ 8) (g32 : ∀ i < r, ∀ y ∈ (Jn.rr S RR i).marks, y < 32) {x : ℕ} (hx : x < 32) : vt (vtab Q S WL YS r RR) (8 * x) = vx S WL YS r RR x := by
  rw [vtab_eq g32]
  show (_ >>> (8 * (8 * x))) &&& (2 ^ 64 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, show 8 * (8 * x) = 64 * x by ring, ← slot_eq]
  exact slot_packSum 64 32 _ (fun x hx => vx_lt r8 hx) x hx
/-- the amounts of the rings that meet a set of vertices -/
def rsum (S RR r : ℕ) (D : Cut.Row → Prop) : ℕ := ∑ i ∈ range r, Jn.lnr S RR D i
theorem rsum_le (r8 : r ≤ 8) (D : Cut.Row → Prop) : rsum S RR r D ≤ 524280 := by
  refine (sum_le_sum fun i _ => Jn.lnr_le S RR D i).trans ?_
  rw [sum_const, card_range, smul_eq_mul]; omega
theorem su_rsum (r8 : r ≤ 8) (D : Cut.Row → Prop) : Jn.su (packSum 24 r (Jn.lnr S RR D)) = rsum S RR r D := by
  rw [Jn.su_ok r8]; exact Jn.sum_rgs _
/-- the lanes of `rgs` -/
theorem rgs_rep {W n o O b : ℕ} {f : ℕ → ℕ} (W0 : 64 ≤ W) (r8 : r ≤ 8) (ro : Rep W n o (fun _ => 1) 1) (rO : Rep W n O f b) (hb : b < 2 ^ W) (D : ℕ → Cut.Row → Prop)
    (h : ∀ k < n, ∀ i < r, (f k).testBit (46 + i) = true ↔ D k (Jn.rr S RR i)) : Rep W n (rgs o O r RR) (fun k => rsum S RR r (D k)) 524280 := by
  refine ⟨?_, fun k _ => rsum_le r8 _⟩
  unfold rgs rsum
  rw [sm_eq, packSum_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  have q := rO.fld (p := 46 + i) (c := 1) (by omega) ro hb (by rw [one_mul]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
  have am : Nat.land (Nat.shiftRight RR (Nat.add (Nat.mul 32 i) 10)) 65535 = (Jn.ri S RR i).1 := by
    unfold Jn.ri rng; simp only [force_eq]
    show (RR >>> (32 * i + 10)) &&& (2 ^ 16 - 1) = (((RR >>> (32 * i)) &&& (2 ^ 32 - 1)) >>> 10) &&& (2 ^ 16 - 1)
    refine Nat.eq_of_testBit_eq fun j => ?_
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
    by_cases c : j < 16
    · rw [show 32 * i + (10 + j) = 32 * i + 10 + j by ring]; simp [c, show 10 + j < 32 by omega]
    · simp [c]
  rw [am]
  refine ((q.mul (Jn.ri S RR i).1).eq).trans (packSum_congr _ _ fun k hk => ?_)
  have e : f k >>> (46 + i) &&& 1 = ((f k).testBit (46 + i)).toNat := by rw [Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, Nat.toNat_testBit]
  rw [e]; unfold Jn.lnr
  by_cases c : D k (Jn.rr S RR i)
  · rw [(h k hk i hi).mpr c, if_pos c]; exact mul_one _
  · rw [Bool.eq_false_iff.mpr fun a => c ((h k hk i hi).mp a), if_neg c]; exact mul_zero _
theorem vx_bit (r8 : r ≤ 8) (x : ℕ) {i : ℕ} (hi : i < r) : (vx S WL YS r RR x).testBit (46 + i) = true ↔ x ∈ (Jn.rr S RR i).marks := by
  have h1 := wt_lt (WL := WL) x
  have h2 := ya_lt (YS := YS) x
  have e : vx S WL YS r RR x / 2 ^ 46 = rgx S RR r x + 2 ^ 10 * x := by unfold vx; omega
  have b := rgx_lt (S := S) (RR := RR) r8 x
  rw [add_comm 46 i, ← Nat.testBit_div_two_pow, e]
  have : (rgx S RR r x + 2 ^ 10 * x).testBit i = (rgx S RR r x).testBit i := by
    have h := Nat.testBit_mod_two_pow (rgx S RR r x + 2 ^ 10 * x) 10 i
    rw [show (rgx S RR r x + 2 ^ 10 * x) % 2 ^ 10 = rgx S RR r x by omega] at h
    rw [h]; simp [show i < 10 by omega]
  rw [this, rgx_bit x hi, decide_eq_true_iff]
end Tammes.Big.C.Sl
