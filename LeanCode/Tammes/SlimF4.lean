import Tammes.SlimF3

/-! # The known faces: the check is right (worker A)

`faces … = true` gives for each known face the inequality that `Jn.jface_ok` (Tammes/JointOk.lean) gives for the check of one face. -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open scoped Classical
open Tammes.Packed
open Grid (ndv4)
open CertK (Small up lw up_eq lw_eq)
open Tammes.Cut (jd NN)

/-! ## One side -/
theorem av2_eq (p n u l : ℕ) : Jn.av2 p n u l = (p - n) * u + (n - p) * l := by
  unfold Jn.av2; split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h]; ring
  · rw [Nat.sub_eq_zero_of_le (by omega : p ≤ n)]; ring
theorem pn0 (x : ℕ) : pos x = 0 ∨ neg x = 0 := by unfold pos neg; rw [ite_eq, ite_eq]; split_ifs <;> simp
theorem pn_sub (x : ℕ) : pos x - neg x = pos x ∧ neg x - pos x = neg x := by rcases pn0 x with h | h <;> rw [h] <;> simp
theorem xor26a {x : ℕ} (h : x < 2 ^ 26) : x ^^^ 2 ^ 26 = x + 2 ^ 26 := by
  have e : x + 2 ^ 26 = 2 ^ 26 * 1 ||| x := by rw [← Nat.two_pow_add_eq_or_of_lt h]; ring
  rw [e]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_or, mul_one, Nat.testBit_two_pow]
  by_cases c : 26 = i
  · subst c; rw [Nat.testBit_lt_two_pow h]; simp
  · simp [c]
theorem xor26b {x : ℕ} (h : 2 ^ 26 ≤ x) (h' : x < 2 ^ 27) : x ^^^ 2 ^ 26 = x - 2 ^ 26 := by
  have e := xor26a (x := x - 2 ^ 26) (by omega)
  rw [Nat.sub_add_cancel h] at e
  rw [← e, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, e]
theorem sgn_def (x : ℕ) : pos x = (if 67108864 ≤ x then 0 else x) ∧ neg x = if 67108864 ≤ x then x - 67108864 else 0 := by
  unfold pos neg; rw [ite_eq, ite_eq]; simp only [ble_iff]
  exact ⟨trivial, rfl⟩
theorem sgn_shift (M x y : ℕ) (h : (x < M ∧ y = x + M) ∨ (M ≤ x ∧ y = x - M ∧ y < M)) : (if M ≤ y then 0 else y) = (if M ≤ x then x - M else 0) ∧ (if M ≤ y then y - M else 0) = if M ≤ x then 0 else x := by
  split_ifs <;> omega
theorem xor26 {x : ℕ} (h : x < 2 ^ 27) : pos (x ^^^ 2 ^ 26) = neg x ∧ neg (x ^^^ 2 ^ 26) = pos x := by
  have e : (67108864 : ℕ) = 2 ^ 26 := by norm_num
  rw [(sgn_def _).1, (sgn_def _).2, (sgn_def _).1, (sgn_def _).2, e]
  refine sgn_shift _ _ _ ?_
  rcases Nat.lt_or_ge x (2 ^ 26) with c | c
  · exact Or.inl ⟨c, xor26a c⟩
  · refine Or.inr ⟨c, xor26b c h, ?_⟩
    rw [xor26b c h]; omega
/-- the record with the sign of the transfer changed for the direction to the smaller label -/
def flp (o : Bool) (e : ℕ) : ℕ := e ^^^ (if o = true then 0 else 2 ^ 106)
theorem fld_flip {e p w : ℕ} (h : p + w ≤ 106) : ((e ^^^ 2 ^ 106) >>> p) &&& (2 ^ w - 1) = (e >>> p) &&& (2 ^ w - 1) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases c : i < w
  · simp [show ¬106 = p + i by omega]
  · simp [c]
theorem fld_flip26 (e : ℕ) : ((e ^^^ 2 ^ 106) >>> 80) &&& (2 ^ 27 - 1) = ((e >>> 80) &&& (2 ^ 27 - 1)) ^^^ 2 ^ 26 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases c : 26 = i
  · subst c; simp
  · by_cases d : i < 27
    · simp [show ¬106 = 80 + i by omega, c]
    · simp [c, d]
theorem fld_flip107 (e : ℕ) : ((e ^^^ 2 ^ 106) >>> 107) &&& 1 = (e >>> 107) &&& 1 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_two_pow]
  simp [show ¬106 = 107 + i by omega]
theorem flp_ok (o : Bool) (e : ℕ) : ra (flp o e % 2 ^ 107) = ra (e % 2 ^ 107) ∧ rb (flp o e % 2 ^ 107) = rb (e % 2 ^ 107) ∧ rc (flp o e % 2 ^ 107) = rc (e % 2 ^ 107)
    ∧ pos (rt (flp o e % 2 ^ 107)) = (if o = true then pos (rt (e % 2 ^ 107)) else neg (rt (e % 2 ^ 107))) ∧ neg (rt (flp o e % 2 ^ 107)) = (if o = true then neg (rt (e % 2 ^ 107)) else pos (rt (e % 2 ^ 107)))
    ∧ flp o e >>> 107 &&& 1 = e >>> 107 &&& 1 := by
  cases o with
  | true => unfold flp; simp
  | false =>
    obtain ⟨a1, a2, a3, a4⟩ := fields e
    obtain ⟨b1, b2, b3, b4⟩ := fields (e ^^^ 2 ^ 106)
    have h : (e >>> 80) &&& (2 ^ 27 - 1) < 2 ^ 27 := Nat.and_lt_two_pow _ (by norm_num)
    unfold flp
    simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, ?_, ?_, ?_, ?_, fld_flip107 e⟩
    · rw [← a1, ← b1]; exact fld_flip (p := 0) (w := 26) (by norm_num)
    · rw [← a2, ← b2]; exact fld_flip (w := 27) (by norm_num)
    · rw [← a3, ← b3]; exact fld_flip (w := 27) (by norm_num)
    · rw [← a4, ← b4]; rw [show (134217727 : ℕ) = 2 ^ 27 - 1 by norm_num, fld_flip26]; exact (xor26 h).1
    · rw [← a4, ← b4]; rw [show (134217727 : ℕ) = 2 ^ 27 - 1 by norm_num, fld_flip26]; exact (xor26 h).2
theorem side_sum (Sc q K u v f ev e : ℕ) (o : Bool) (r i : ℕ) :
    (∑ c ∈ range 8, lvv Sc q K (flp o e % 2 ^ 107) (u + v) f ev c * tf c r i) = Jn.jsv Sc q K (e % 2 ^ 107) u v f ev o r i
      ∧ ∑ c ∈ range 8, lvv Sc q K (flp o e % 2 ^ 107) (u + v) f ev c = Jn.jab Sc q K (e % 2 ^ 107) u v f ev := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := flp_ok o e
  have df : ∀ p n : ℕ, Jn.df p n = (p - n) + (n - p) := fun _ _ => rfl
  have s1 : ∀ x, Sc * pos x - Sc * neg x = Sc * pos x := fun x => by rw [← Nat.mul_sub, (pn_sub x).1]
  have s2 : ∀ x, Sc * neg x - Sc * pos x = Sc * neg x := fun x => by rw [← Nat.mul_sub, (pn_sub x).2]
  constructor
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, lvv, tf]
    rw [h1, h2, h3, h4, h5]
    unfold Jn.jsv
    rw [av2_eq, av2_eq, av2_eq, av2_eq, s1, s2, s1, s2]
    cases o <;> simp <;> ring
  · simp only [sum_range_succ, range_zero, sum_empty, zero_add, lvv]
    rw [h1, h2, h3, h4, h5]
    unfold Jn.jab
    rw [df, df, df, df, s1, s2, s1, s2]
    cases o <;> simp <;> ring

/-! ## The loads -/
section loads
variable {S FL0 nf YS r RR K : ℕ} (r8 : r ≤ 8) (g32 : ∀ i < r, ∀ y ∈ (Jn.rr S RR i).marks, y < 32)
include r8 g32
theorem fF_fl {x y z : ℕ} (hx : x < 32) (hy : y < 32) (hz : z < 32) : fF S YS r RR x y z = Jn.fl YS (Jn.rlm S RR r) x y z := by
  unfold fF Jn.fl
  rw [Jn.rl_eq r8 g32 hx, Jn.rl_eq r8 g32 hy, Jn.rl_eq r8 g32 hz, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Jn.lor_ok, Jn.lor_ok, su_rsum r8,
    show (fun R : Cut.Row => (x ∈ R.marks ∨ y ∈ R.marks) ∨ z ∈ R.marks) = fun R => x ∈ R.marks ∨ y ∈ R.marks ∨ z ∈ R.marks by funext R; exact propext or_assoc]
  simp only [Nat.add_eq]; ring
theorem fE_el {u v e : ℕ} (hu : u < 32) (hv : v < 32) (h : Dt S FL0 nf u v) (hf : e >>> 107 &&& 1 = if Dt S FL0 nf v u then 1 else 0) :
    fE S YS r RR K e u v = Jn.el (drt S FL0 58 nf) YS (Jn.rlm S RR r) K u v := by
  have c : an (bit (drt S FL0 58 nf) (Nat.add (Nat.mul 32 u) v)) (bit (drt S FL0 58 nf) (Nat.add (Nat.mul 32 v) u)) = true ↔ Dt S FL0 nf v u := by
    rw [an_iff, drt_dt hv, drt_dt hu]; exact and_iff_right h
  unfold fE Jn.el Jn.ld
  rw [ite_eq, hf]
  by_cases d : Dt S FL0 nf v u
  · rw [if_pos (by rw [if_pos d]), if_pos (c.mpr d), Jn.rl_eq r8 g32 hu, Jn.rl_eq r8 g32 hv, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Jn.lor_ok, su_rsum r8]; rfl
  · rw [if_neg (by rw [if_neg d]; norm_num), if_neg fun h => d (c.mp h)]
end loads

/-! ## The lanes that are not filled -/
def gf (S FL0 nf i : ℕ) : ℕ × ℕ × ℕ := if i < nf then fc3 S FL0 i else (0, 0, 0)
theorem gf_lt (S FL0 nf i : ℕ) : (gf S FL0 nf i).1 < 32 ∧ (gf S FL0 nf i).2.1 < 32 ∧ (gf S FL0 nf i).2.2 < 32 := by
  unfold gf; split_ifs
  · exact fac_lt S FL0 i
  · norm_num
theorem gf_code {S FL FL0 nf : ℕ} (e : FL = FL0 % 2 ^ (58 * nf)) (hS : S &&& 248 = 0) (i : ℕ) : x8 FL i = 8 * (gf S FL0 nf i).1 ∧ y8 FL i = 8 * (gf S FL0 nf i).2.1 ∧ z8 S FL i = 8 * (gf S FL0 nf i).2.2
    ∧ c8 FL i = 8 * p0 (gf S FL0 nf i) ∧ d1 S FL i = 8 * p1 (gf S FL0 nf i) ∧ d2 S FL i = 8 * p2 (gf S FL0 nf i) := by
  by_cases hi : i < nf
  · unfold gf; rw [if_pos hi]; exact code_eq e hi
  · unfold gf; rw [if_neg hi]
    have c : cd4 FL i = 0 := (cd4_eq e).trans (if_neg hi)
    have h0 : c8 FL i = 0 := by unfold c8; rw [c]
    have hx : x8 FL i = 0 := by unfold x8; rw [h0]; rfl
    have hy : y8 FL i = 0 := by unfold y8; rw [c]; rfl
    have hz : z8 S FL i = 0 := by unfold z8; rw [h0]; exact hS
    refine ⟨hx, hy, hz, h0, ?_, ?_⟩
    · unfold d1; rw [hz, hy]; rfl
    · unfold d2; rw [hz, hx]; rfl
theorem pack_mod (W n : ℕ) (f : ℕ → ℕ) : packSum W n f % (2 ^ W - 1) = (∑ i ∈ range n, f i) % (2 ^ W - 1) := by
  have h : 2 ^ W ≡ 1 [MOD 2 ^ W - 1] := ((Nat.modEq_iff_dvd' Nat.one_le_two_pow).mpr dvd_rfl).symm
  have k : packSum W n f ≡ ∑ i ∈ range n, f i [MOD 2 ^ W - 1] := by
    unfold packSum
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ]
      refine ih.add ?_
      have := (h.pow n).mul_left (f n)
      rwa [one_pow, mul_one, ← pow_mul] at this
  exact k
end Tammes.Big.C.Sl
