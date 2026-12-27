import Tammes.SlimQK
import Tammes.SlimCore

/-! # The exchange of rows and columns of 32 times 32 bytes (worker A) -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open Tammes.Packed Tammes.WriteOut

/-! ## The exchange -/
/-- the place from which `tr1 d m` takes the bit `i` -/
def sw (d m i : Nat) : Nat := ite (bit m i) (Nat.add i d) (ite (an (Nat.ble d i) (bit m (Nat.sub i d))) (Nat.sub i d) i)
def dis (d m i : Nat) : Bool := an (oor (ite (bit m i) false true) (ite (an (Nat.ble d i) (bit m (Nat.sub i d))) false true)) true
theorem tr1_bit {d m A i : ℕ} (h : dis d m i = true) : (tr1 d m A).testBit i = A.testBit (sw d m i) := by
  have e : tr1 d m A = A ^^^ (((A ^^^ (A >>> d)) &&& m) ^^^ (((A ^^^ (A >>> d)) &&& m) <<< d)) := rfl
  rw [e]
  unfold dis at h
  unfold sw
  rw [ite_eq, ite_eq] at h
  rw [ite_eq, ite_eq]
  have h := oor_iff.mp (an_iff.mp h).1
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, bit_iff, an_iff, ble_iff, Nat.sub_eq, Nat.add_eq] at h ⊢
  by_cases a : m.testBit i = true
  · rw [if_pos a] at h ⊢
    have b : ¬(d ≤ i ∧ m.testBit (i - d) = true) := fun b => by rw [if_pos b] at h; simp at h
    have b' : (decide (i ≥ d) && ((A.testBit (i - d) ^^ A.testBit (d + (i - d))) && m.testBit (i - d))) = false := by
      by_cases c : d ≤ i
      · have : m.testBit (i - d) = false := by simpa [c] using b
        rw [this]; simp
      · simp [c]
    rw [b', a, Nat.add_comm i d]
    show _ = A.testBit (d + i)
    cases A.testBit i <;> cases A.testBit (d + i) <;> rfl
  · rw [if_neg a]
    have a' : m.testBit i = false := by simpa using a
    rw [a']
    by_cases b : d ≤ i ∧ m.testBit (i - d) = true
    · rw [if_pos b, b.2, show d + (i - d) = i by omega]
      show _ = A.testBit (i - d)
      simp only [ge_iff_le, b.1, decide_true]
      cases A.testBit i <;> cases A.testBit (i - d) <;> cases A.testBit (d + i) <;> rfl
    · rw [if_neg b]
      have b' : (decide (i ≥ d) && ((A.testBit (i - d) ^^ A.testBit (d + (i - d))) && m.testBit (i - d))) = false := by
        by_cases c : d ≤ i
        · have : m.testBit (i - d) = false := by simpa [c] using b
          rw [this]; simp
        · simp [c]
      rw [b']; simp
def step (i : Nat) (k : Nat → Bool) : Bool :=
  force (sw 3968 Q.m4 i) fun a => force (sw 1984 Q.m3 a) fun b => force (sw 992 Q.m2 b) fun c => force (sw 496 Q.m1 c) fun d => force (sw 248 Q.m0 d) fun e =>
    an (an (dis 3968 Q.m4 i) (an (dis 1984 Q.m3 a) (an (dis 992 Q.m2 b) (an (dis 496 Q.m1 c) (dis 248 Q.m0 d))))) (k e)
theorem step_ok {i : ℕ} {k : ℕ → Bool} (h : step i k = true) (A : ℕ) : ∃ e, (tr Q A).testBit i = A.testBit e ∧ k e = true := by
  unfold step at h
  simp only [force_eq] at h
  obtain ⟨h, h6⟩ := an_iff.mp h
  obtain ⟨h1, h⟩ := an_iff.mp h
  obtain ⟨h2, h⟩ := an_iff.mp h
  obtain ⟨h3, h⟩ := an_iff.mp h
  obtain ⟨h4, h5⟩ := an_iff.mp h
  exact ⟨_, by unfold tr; rw [tr1_bit h1, tr1_bit h2, tr1_bit h3, tr1_bit h4, tr1_bit h5], h6⟩
theorem steps : (all 32 fun v => all 32 fun u => all 8 fun b => step (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 32 v) u)) b) fun e => Nat.beq e (Nat.add (Nat.mul 8 (Nat.add (Nat.mul 32 u) v)) b)) = true := by
  decide +kernel
/-- the place of the dart in the other direction -/
def sg (p : ℕ) : ℕ := 32 * (p % 32) + p / 32
theorem sg_lt {p : ℕ} (h : p < 1024) : sg p < 1024 := by unfold sg; omega
theorem sg_sg {p : ℕ} (h : p < 1024) : sg (sg p) = p := by unfold sg; omega
theorem sg_eq {u v : ℕ} (hu : u < 32) : sg (32 * v + u) = 32 * u + v := by unfold sg; omega
theorem tr_bit (A : ℕ) {p b : ℕ} (hp : p < 1024) (hb : b < 8) : (tr Q A).testBit (8 * p + b) = A.testBit (8 * sg p + b) := by
  have h := all_iff.mp (all_iff.mp (all_iff.mp steps (p / 32) (by omega)) (p % 32) (by omega)) b hb
  obtain ⟨e, h1, h2⟩ := step_ok h A
  rw [show Nat.add (Nat.mul 8 (Nat.add (Nat.mul 32 (p / 32)) (p % 32))) b = 8 * p + b by show 8 * (32 * (p / 32) + p % 32) + b = _; omega] at h1
  rw [h1, beq_iff.mp h2]; rfl
theorem tr1_lt {d m A : ℕ} (hd : d ≤ 8192) (hm : m < 2 ^ (8192 - d)) (hA : A < 2 ^ 8192) : tr1 d m A < 2 ^ 8192 := by
  have t : ((A ^^^ (A >>> d)) &&& m) < 2 ^ (8192 - d) := lt_of_le_of_lt Nat.and_le_right hm
  refine Nat.xor_lt_two_pow hA (Nat.xor_lt_two_pow (t.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))) ?_)
  show ((A ^^^ (A >>> d)) &&& m) <<< d < _
  rw [Nat.shiftLeft_eq]
  calc _ < 2 ^ (8192 - d) * 2 ^ d := Nat.mul_lt_mul_of_pos_right t (Nat.two_pow_pos d)
    _ = 2 ^ 8192 := by rw [← pow_add, Nat.sub_add_cancel hd]
theorem small : an (Nat.beq (Nat.shiftRight Q.m4 (Nat.sub 8192 3968)) 0) (an (Nat.beq (Nat.shiftRight Q.m3 (Nat.sub 8192 1984)) 0) (an (Nat.beq (Nat.shiftRight Q.m2 (Nat.sub 8192 992)) 0)
    (an (Nat.beq (Nat.shiftRight Q.m1 (Nat.sub 8192 496)) 0) (Nat.beq (Nat.shiftRight Q.m0 (Nat.sub 8192 248)) 0)))) = true := by decide +kernel
theorem tr_lt {A : ℕ} (hA : A < 2 ^ 8192) : tr Q A < 2 ^ 8192 := by
  have h := small
  obtain ⟨h4, h⟩ := an_iff.mp h
  obtain ⟨h3, h⟩ := an_iff.mp h
  obtain ⟨h2, h⟩ := an_iff.mp h
  obtain ⟨h1, h0⟩ := an_iff.mp h
  have k : ∀ {m d : ℕ}, Nat.beq (Nat.shiftRight m (Nat.sub 8192 d)) 0 = true → m < 2 ^ (8192 - d) := fun h => lt_of_shiftRight_eq_zero (beq_iff.mp h)
  exact tr1_lt (by norm_num) (k h4) (tr1_lt (by norm_num) (k h3) (tr1_lt (by norm_num) (k h2) (tr1_lt (by norm_num) (k h1) (tr1_lt (by norm_num) (k h0) hA))))
theorem tr_rep {A b : ℕ} {f : ℕ → ℕ} (r : Rep 8 1024 A f b) (hb : b < 256) : Rep 8 1024 (tr Q A) (fun p => f (sg p)) b := by
  have l := r.lt (W := 8) (by norm_num; exact hb)
  have hA : A < 2 ^ 8192 := by rw [r.eq]; exact packSum_lt 8 1024 f l
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, fun p hp => r.le _ (sg_lt hp)⟩
  rw [testBit_pack (by norm_num) fun j hj => l _ (sg_lt hj)]
  by_cases c : i < 8 * 1024
  · have e : i = 8 * (i / 8) + i % 8 := (Nat.div_add_mod i 8).symm
    have q : i / 8 < 1024 := by omega
    conv_lhs => rw [e]
    rw [tr_bit A q (Nat.mod_lt _ (by norm_num)), r.eq, testBit_pack (by norm_num) l]
    have := sg_lt q
    rw [show (8 * sg (i / 8) + i % 8) / 8 = sg (i / 8) by omega, show (8 * sg (i / 8) + i % 8) % 8 = i % 8 by omega]
    simp [c]; intro _; omega
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (tr_lt hA) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [c]

/-! ## The other constants -/
theorem sm_pack (n w : ℕ) (f : ℕ → ℕ) : (sm n fun p => Nat.mul (f p) (pw (Nat.mul w p))) = packSum w n f := by
  rw [sm_eq]; exact sum_congr rfl fun p _ => by rw [pw_eq]; rfl
theorem ob_rep : Rep 8 1024 Q.ob (fun _ => 1) 1 := by rw [Q_eq]; exact rep_on (by norm_num) 1024
theorem ut_rep : Rep 8 1024 Q.ut (fun p => if p % 32 < p / 32 then 1 else 0) 1 := by
  refine ⟨?_, fun p _ => by split_ifs <;> omega⟩
  have e : Q0.ut = sm 1024 fun p => Nat.mul (ite (Nat.blt (Nat.land p 31) (Nat.shiftRight p 5)) 1 0) (pw (Nat.mul 8 p)) := rfl
  rw [Q_eq, e, sm_pack]
  refine packSum_congr _ _ fun p _ => ?_
  rw [ite_eq]
  have : Nat.blt (Nat.land p 31) (Nat.shiftRight p 5) = true ↔ p % 32 < p / 32 := by
    rw [blt_iff, show Nat.land p 31 = p % 32 from Nat.and_two_pow_sub_one_eq_mod p 5, show Nat.shiftRight p 5 = p / 32 from Nat.shiftRight_eq_div_pow p 5]
  by_cases c : p % 32 < p / 32
  · rw [if_pos (this.mpr c), if_pos c]
  · rw [if_neg fun h => c (this.mp h), if_neg c]
theorem r1_bit {k : ℕ} (hk : k < 127) : Q.r1.testBit (117 * k + 107) = true := by
  have r := (rep_on (W := 117) (by norm_num) 127).shl 107
  rw [Q_eq]
  show (on 117 127 <<< 107).testBit _ = true
  rw [r.eq, testBit_pack (by norm_num) (r.lt (by norm_num)), show (117 * k + 107) % 117 = 107 by omega, mul_one, Nat.testBit_two_pow_self]
  simp; omega
theorem num_eq : Q.num = packSum 64 32 fun x => x * 2 ^ 56 := by
  have e : Q0.num = sm 32 fun x => Nat.mul x (pw (Nat.add (Nat.mul 64 x) 56)) := rfl
  rw [Q_eq, e, sm_eq]
  refine sum_congr rfl fun x _ => ?_
  rw [pw_eq]
  show x * 2 ^ (64 * x + 56) = _
  rw [pow_add]; ring
end Tammes.Big.C.Sl
