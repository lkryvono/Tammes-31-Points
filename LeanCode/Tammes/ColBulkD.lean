import Tammes.ColBulkC

/-! # The colour test of a finished map: the sum over the faces -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.ColB
open Finset
open Tammes.Packed Tammes.WriteOut Tammes.Big.C
open Tammes.Big.C.Sl (Rep testBit_pack rep_on)

variable {W n X Y P b c nf F : ℕ} {f g : ℕ → ℕ}

/-- the place number `i` of the list -/
def pl (F i : ℕ) : ℕ := (F >>> (16 * i)) &&& 65535
theorem pl_bit (F i k : ℕ) : (pl F i).testBit k = (F.testBit (16 * i + k) && decide (k < 16)) := by
  unfold pl
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (65535 : ℕ) = 2 ^ 16 - 1 from rfl, Nat.testBit_two_pow_sub_one]
theorem pl_rep (F : ℕ) {N : ℕ} (h : F < 2 ^ (16 * N)) : Rep 16 N F (pl F) 65535 :=
  rep_bits (by norm_num) h (fun _ _ => Nat.and_le_right) (by norm_num) fun j _ i hi => by rw [pl_bit]; simp [hi]
/-- more lanes -/
theorem _root_.Tammes.Big.C.Sl.Rep.ext (r : Rep W n X f b) (W0 : 0 < W) (hb : b < 2 ^ W) {N : ℕ} (h : n ≤ N) : Rep W N X (fun j => if j < n then f j else 0) b := by
  have u := r.up hb 0 (m := N) (by omega)
  rw [Nat.mul_zero, Nat.shiftLeft_zero] at u
  exact u.congr fun j _ => by simp

theorem incr_ok (h : incr (ct n (nf + 1)) (nf + 1) F = true) : (∀ i ≤ nf, pl F i % 16 = 0 ∧ pl F i < 16384) ∧ ∀ i < nf, pl F i < pl F (i + 1) := by
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  have h1 : F &&& 49167 * on 16 (nf + 1) = 0 := Nat.eq_of_beq_eq_true h1
  have h2 : (((F >>> 16) ||| 32768 * on 16 nf) - (F &&& (1 <<< (16 * nf) - 1)) - on 16 nf) &&& 32768 * on 16 nf = 32768 * on 16 nf := Nat.eq_of_beq_eq_true h2
  have o := (rep_on (W := 16) (by norm_num) (nf + 1)).mul 49167
  have a : ∀ i ≤ nf, pl F i % 16 = 0 ∧ pl F i < 16384 := by
    intro i hi
    have z : ∀ k < 16, (49167 : ℕ).testBit k = true → (pl F i).testBit k = false := by
      intro k hk t
      have := congrArg (fun x => x.testBit (16 * i + k)) h1
      try dsimp only at this
      rw [Nat.testBit_and, Nat.zero_testBit] at this
      rw [pl_bit]
      rw [show (49167 * on 16 (nf + 1)).testBit (16 * i + k) = (49167 : ℕ).testBit k from o.bit (by norm_num) (by omega) hk, t] at this
      simpa [hk] using this
    constructor
    · refine Nat.eq_of_testBit_eq fun k => ?_
      rw [show (16 : ℕ) = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases k4 : k < 4
      · rw [z k (by omega) (by interval_cases k <;> decide)]; simp
      · simp [k4]
    · refine Nat.lt_pow_two_of_testBit (n := 14) _ fun k hk => ?_
      by_cases k16 : k < 16
      · exact z k k16 (by interval_cases k <;> decide)
      · rw [pl_bit]; simp [k16]
  refine ⟨a, fun i hi => ?_⟩
  set N := F + nf + 1 with hN
  have FN : F < 2 ^ (16 * N) := lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have rs : Rep 16 N (F >>> 16) (fun j => pl F (j + 1)) 65535 :=
    rep_bits (by norm_num) (lt_of_le_of_lt (Nat.shiftRight_le _ _) FN) (fun _ _ => Nat.and_le_right) (by norm_num) fun j _ i hi => by
      rw [pl_bit, Nat.testBit_shiftRight, show 16 + (16 * j + i) = 16 * (j + 1) + i by ring]; simp [hi]
  have o1 := (rep_on (W := 16) (by norm_num) nf).ext (by norm_num) (by norm_num) (show nf ≤ N by omega)
  have oh := ((rep_on (W := 16) (by norm_num) nf).mul 32768).ext (by norm_num) (by norm_num) (show nf ≤ N by omega)
  have rl : Rep 16 N (F &&& (1 <<< (16 * nf) - 1)) (fun j => if j < nf then pl F j else 0) 65535 := by
    refine rep_bits (by norm_num) (lt_of_le_of_lt Nat.and_le_left FN) (fun j _ => ?_) (by norm_num) fun j _ i hi => ?_
    · split_ifs
      · exact Nat.and_le_right
      · exact Nat.zero_le _
    · rw [Nat.one_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      split_ifs with c
      · rw [pl_bit]; simp only [hi, decide_true, Bool.and_true]; rw [show decide (16 * j + i < 16 * nf) = true from decide_eq_true (by omega), Bool.and_true]
      · rw [show decide (16 * j + i < 16 * nf) = false from decide_eq_false (by omega)]; simp
  have rA := rs.or oh 16 (by norm_num) (by norm_num) le_rfl
  have ho : ∀ j < nf, pl F (j + 1) ||| 32768 = pl F (j + 1) + 32768 := by
    intro j hj
    have := (a (j + 1) (by omega)).2
    rw [Nat.or_comm, show (32768 : ℕ) = 2 ^ 15 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega), add_comm]
  have rB := rA.sub rl fun j _ => by
    split_ifs with c
    · rw [show 32768 * 1 = 32768 from rfl, ho j c]; have := (a j (by omega)).2; omega
    · exact Nat.zero_le _
  have rC := rB.sub o1 fun j _ => by
    split_ifs with c
    · rw [show 32768 * 1 = 32768 from rfl, ho j c]; have := (a j (by omega)).2; omega
    · exact Nat.zero_le _
  have t := congrArg (fun x => x.testBit (16 * i + 15)) h2
  try dsimp only at t
  have t2 : (32768 * on 16 nf).testBit (16 * i + 15) = true := by
    refine (oh.bit (by norm_num) (show i < N by omega) (by norm_num)).trans ?_
    rw [if_pos hi]; decide
  rw [Nat.testBit_and, t2, Bool.and_true] at t
  have t := (rC.bit (by norm_num) (show i < N by omega) (show 15 < 16 by norm_num)).symm.trans t
  rw [if_pos hi, if_pos hi, if_pos hi, show 32768 * 1 = 32768 from rfl, ho i hi] at t
  have := Nat.ge_two_pow_of_testBit t
  have := (a i (by omega)).2
  omega

theorem mono_all (h : ∀ i < nf, pl F i < pl F (i + 1)) {i j : ℕ} (hij : i < j) (hj : j ≤ nf) : pl F i < pl F j := by
  induction j, hij using Nat.le_induction with
  | base => exact h i (by omega)
  | succ j hij ih => exact (ih (by omega)).trans (h j (by omega))

/-- an entry of the table -/
def ent (Q k : ℕ) : ℕ := (Q >>> (32 * k)) &&& 4294967295

theorem place {T q : ℕ} {v : ℕ → ℕ} (r : Rep 16 1024 T v 8191) (hq : q < 1024) : ((T <<< 5) >>> (16 * q)) &&& 262112 = 32 * v q := by
  have l : v q < 2 ^ 13 := lt_of_le_of_lt (r.le q hq) (by norm_num)
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [show (262112 : ℕ) = 2 ^ 5 * (2 ^ 13 - 1) from rfl, show 32 * v q = 2 ^ 5 * v q from rfl, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : 5 ≤ i
  · by_cases k : i - 5 < 13
    · rw [show 16 * q + i - 5 = 16 * q + (i - 5) by omega, r.bit (by norm_num) hq (by omega)]; simp [h, k]; intro _; omega
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le l (Nat.pow_le_pow_right (by norm_num) (by omega : 13 ≤ i - 5)))]; simp [k]
  · simp [h]

/-- **The faces of the list are different**, so their sum is at most the sum over all places. -/
theorem tsum_le {T Q : ℕ} {v : ℕ → ℕ} (r : Rep 16 1024 T v 8191) (h : incr (ct n (nf + 1)) (nf + 1) F = true) : tsum (nf + 1) Q F (Nat.shiftLeft T 5) ≤ ∑ q ∈ range 1024, ent Q (v q) := by
  obtain ⟨a, m⟩ := incr_ok h
  have e : ∀ k ≤ nf + 1, tsum k Q F (Nat.shiftLeft T 5) = ∑ i ∈ range k, ent Q (v (pl F i / 16)) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sum_range_succ, ← ih (by omega), Nat.add_comm (tsum k Q F (Nat.shiftLeft T 5))]
      have := a k (by omega)
      have p := place r (q := pl F k / 16) (by omega)
      rw [show 16 * (pl F k / 16) = pl F k by omega] at p
      show ((Q >>> (((T <<< 5) >>> pl F k) &&& 262112)) &&& 4294967295) + _ = _
      rw [p]; rfl
  rw [e _ le_rfl]
  have inj : ∀ i ∈ range (nf + 1), ∀ j ∈ range (nf + 1), pl F i / 16 = pl F j / 16 → i = j := by
    intro i hi j hj e
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    have := a i (by omega)
    have := a j (by omega)
    rcases Nat.lt_trichotomy i j with l | l | l
    · have := mono_all m l (by omega); omega
    · exact l
    · have := mono_all m l (by omega); omega
  rw [← sum_image (f := fun q => ent Q (v q)) inj]
  refine sum_le_sum_of_subset fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hq
  have := a i (by have := mem_range.mp hi; omega)
  exact mem_range.mpr (by omega)
end Tammes.ColB
