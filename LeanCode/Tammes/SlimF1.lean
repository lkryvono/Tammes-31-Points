import Tammes.SlimQ

/-! # The known faces: loops, codes, darts (worker A) -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open Tammes.Packed

/-! ## The loops -/
theorem quad_eq (W : ℕ) (h : ℕ → ℕ) : quad W h = packSum W 4 h := by
  show h 0 + (h 1 <<< W + (h 2 <<< (2 * W) + h 3 <<< (3 * W))) = _
  simp only [packSum, sum_range_succ, range_zero, sum_empty, Nat.shiftLeft_eq]
  rw [mul_comm W 0, mul_comm W 1, mul_comm W 2, mul_comm W 3, zero_mul, one_mul, pow_zero]; ring
theorem acc_ok (W q M : ℕ) (h : ℕ → ℕ) : (Nat.add (Nat.shiftLeft M (Nat.mul 4 W)) (quad W fun j => h (4 * q + j))) * 2 ^ (W * (4 * q)) + packSum W (4 * q) h = M * 2 ^ (W * (4 * (q + 1))) + packSum W (4 * (q + 1)) h := by
  rw [quad_eq, packSum_split W (4 * q) (4 * (q + 1)) h (by omega), show 4 * (q + 1) - 4 * q = 4 by omega]
  show (M <<< (4 * W) + _) * _ + _ = _
  rw [Nat.shiftLeft_eq, show W * (4 * (q + 1)) = 4 * W + W * (4 * q) by ring, pow_add, packSum_congr W 4 (f := fun j => h (4 * q + j)) (g := fun j => h (j + 4 * q)) fun j _ => by rw [add_comm]]
  ring
theorem cd4_sh (FL q j : ℕ) : cd4 (Nat.shiftRight FL (Nat.mul 232 q)) j = cd4 FL (4 * q + j) := by
  show ((FL >>> (232 * q)) >>> (58 * j)) &&& 1023 = (FL >>> (58 * (4 * q + j))) &&& 1023
  rw [← Nat.shiftRight_add]; congr 2; ring
theorem c8_sh (FL q j : ℕ) : c8 (Nat.shiftRight FL (Nat.mul 232 q)) j = c8 FL (4 * q + j) := by unfold c8; rw [cd4_sh]
theorem x8_sh (FL q j : ℕ) : x8 (Nat.shiftRight FL (Nat.mul 232 q)) j = x8 FL (4 * q + j) := by unfold x8; rw [c8_sh]
theorem y8_sh (FL q j : ℕ) : y8 (Nat.shiftRight FL (Nat.mul 232 q)) j = y8 FL (4 * q + j) := by unfold y8; rw [cd4_sh]
theorem z8_sh (S FL q j : ℕ) : z8 S (Nat.shiftRight FL (Nat.mul 232 q)) j = z8 S FL (4 * q + j) := by unfold z8; rw [c8_sh]
theorem d1_sh (S FL q j : ℕ) : d1 S (Nat.shiftRight FL (Nat.mul 232 q)) j = d1 S FL (4 * q + j) := by unfold d1; rw [z8_sh, y8_sh]
theorem d2_sh (S FL q j : ℕ) : d2 S (Nat.shiftRight FL (Nat.mul 232 q)) j = d2 S FL (4 * q + j) := by unfold d2; rw [z8_sh, x8_sh]
theorem dart_sh (S FL q j : ℕ) : dart S (Nat.shiftRight FL (Nat.mul 232 q)) j = dart S FL (4 * q + j) := by unfold dart; rw [c8_sh, d1_sh, d2_sh]
theorem bnd_sh (FL q j : ℕ) : bnd (Nat.shiftRight FL (Nat.mul 232 q)) j = bnd FL (4 * q + j) := by
  show ((FL >>> (232 * q)) >>> (58 * j + 10)) &&& _ = (FL >>> (58 * (4 * q + j) + 10)) &&& _
  rw [← Nat.shiftRight_add]; congr 2; ring
theorem loop1_ok (W S FL nc : ℕ) (k : ℕ → ℕ → Bool) : loop1 W S FL nc k = k (∑ i ∈ range (4 * nc), dart S FL i) (packSum W (4 * nc) (bnd FL)) := by
  have key : ∀ nc T M, (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun T M => k T M) (fun q ih T M => (fun F =>
      ih (Nat.add T (Nat.add (Nat.add (dart S F 0) (dart S F 1)) (Nat.add (dart S F 2) (dart S F 3)))) (Nat.add (Nat.shiftLeft M (Nat.mul 4 W)) (quad W fun j => bnd F j)))
      (Nat.shiftRight FL (Nat.mul 232 q))) nc T M : Bool) = k (T + ∑ i ∈ range (4 * nc), dart S FL i) (M * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) (bnd FL)) := by
    intro nc
    induction nc with
    | zero => intro T M; simp
    | succ q ih =>
      intro T M
      dsimp only
      rw [ih]
      simp only [dart_sh, bnd_sh]
      rw [acc_ok]
      congr 1
      rw [show 4 * (q + 1) = 4 * q + 1 + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
      simp only [Nat.add_eq]; ring_nf
  have := key nc 0 0
  rw [zero_add, zero_mul, zero_add] at this
  exact this
theorem loop2_ok (W S FL nc RK EN VT : ℕ) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool) : loop2 W S FL nc RK EN VT k = k (packSum W (4 * nc) fun i => ge RK EN (c8 FL i)) (packSum W (4 * nc) fun i => ge RK EN (d1 S FL i))
    (packSum W (4 * nc) fun i => ge RK EN (d2 S FL i)) (packSum W (4 * nc) fun i => vt VT (x8 FL i)) (packSum W (4 * nc) fun i => vt VT (y8 FL i)) (packSum W (4 * nc) fun i => vt VT (z8 S FL i)) := by
  have key : ∀ nc A B C X Y Z, (Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → Nat → Bool) (fun A B C X Y Z => k A B C X Y Z) (fun q ih A B C X Y Z => (fun F =>
      ih (Nat.add (Nat.shiftLeft A (Nat.mul 4 W)) (quad W fun j => ge RK EN (c8 F j))) (Nat.add (Nat.shiftLeft B (Nat.mul 4 W)) (quad W fun j => ge RK EN (d1 S F j)))
        (Nat.add (Nat.shiftLeft C (Nat.mul 4 W)) (quad W fun j => ge RK EN (d2 S F j))) (Nat.add (Nat.shiftLeft X (Nat.mul 4 W)) (quad W fun j => vt VT (x8 F j)))
        (Nat.add (Nat.shiftLeft Y (Nat.mul 4 W)) (quad W fun j => vt VT (y8 F j))) (Nat.add (Nat.shiftLeft Z (Nat.mul 4 W)) (quad W fun j => vt VT (z8 S F j)))) (Nat.shiftRight FL (Nat.mul 232 q))) nc A B C X Y Z : Bool)
      = k (A * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) fun i => ge RK EN (c8 FL i)) (B * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) fun i => ge RK EN (d1 S FL i))
        (C * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) fun i => ge RK EN (d2 S FL i)) (X * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) fun i => vt VT (x8 FL i))
        (Y * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) fun i => vt VT (y8 FL i)) (Z * 2 ^ (W * (4 * nc)) + packSum W (4 * nc) fun i => vt VT (z8 S FL i)) := by
    intro nc
    induction nc with
    | zero => intro A B C X Y Z; simp
    | succ q ih =>
      intro A B C X Y Z
      dsimp only
      rw [ih]
      simp only [c8_sh, d1_sh, d2_sh, x8_sh, y8_sh, z8_sh]
      rw [acc_ok W q A fun i => ge RK EN (c8 FL i), acc_ok W q B fun i => ge RK EN (d1 S FL i), acc_ok W q C fun i => ge RK EN (d2 S FL i), acc_ok W q X fun i => vt VT (x8 FL i),
        acc_ok W q Y fun i => vt VT (y8 FL i), acc_ok W q Z fun i => vt VT (z8 S FL i)]
  have := key nc 0 0 0 0 0 0
  simp only [zero_mul, zero_add] at this
  exact this

/-! ## The codes -/
theorem cut_fd {A n p w : ℕ} (h : p + w ≤ n) : ((A % 2 ^ n) >>> p) &&& (2 ^ w - 1) = (A >>> p) &&& (2 ^ w - 1) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases c : i < w
  · simp [show p + i < n by omega]
  · simp [c]
theorem cut_fd0 {A n p : ℕ} (h : n ≤ p) (m : ℕ) : ((A % 2 ^ n) >>> p) &&& m = 0 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by norm_num) h)), Nat.zero_and]
variable {S FL FL0 nf i : ℕ}
theorem cd4_eq (e : FL = FL0 % 2 ^ (58 * nf)) : cd4 FL i = if i < nf then cd FL0 58 i else 0 := by
  show (FL >>> (58 * i)) &&& (2 ^ 10 - 1) = _
  rw [e]
  split_ifs with h
  · exact cut_fd (by omega)
  · exact cut_fd0 (by omega) _
theorem bnd_eq (e : FL = FL0 % 2 ^ (58 * nf)) : bnd FL i = if i < nf then fd FL0 (Nat.add (Nat.mul 58 i) 10) 281474976710655 else 0 := by
  show (FL >>> (58 * i + 10)) &&& (2 ^ 48 - 1) = _
  rw [e]
  split_ifs with h
  · exact cut_fd (by omega)
  · exact cut_fd0 (by omega) _
theorem land1 : (all 32 fun a => all 32 fun b => an (Nat.beq (Nat.land (Nat.mul 8 (Nat.add (Nat.mul 32 a) b)) 248) (Nat.mul 8 b)) (Nat.beq (Nat.land (Nat.shiftRight (Nat.add (Nat.mul 32 a) b) 2) 248) (Nat.mul 8 a))) = true := by decide +kernel
theorem land2 : (all 256 fun a => Nat.beq (Nat.land a 248) (Nat.mul 8 (Nat.shiftRight a 3))) = true := by decide +kernel
theorem l248 {c : ℕ} (h : c < 1024) : Nat.land (Nat.mul 8 c) 248 = 8 * (c % 32) ∧ Nat.land (Nat.shiftRight c 2) 248 = 8 * (c / 32) := by
  have := an_iff.mp (all_iff.mp (all_iff.mp land1 (c / 32) (by omega)) (c % 32) (by omega))
  have e : Nat.add (Nat.mul 32 (c / 32)) (c % 32) = c := by show 32 * (c / 32) + c % 32 = c; omega
  rw [e] at this
  exact ⟨beq_iff.mp this.1, beq_iff.mp this.2⟩
theorem l248' (a : ℕ) : a &&& 248 = 8 * ((a &&& 255) >>> 3) := by
  have h : a &&& 255 < 256 := Nat.and_lt_two_pow a (n := 8) (by norm_num)
  have := beq_iff.mp (all_iff.mp land2 (a &&& 255) h)
  show _ = Nat.mul 8 (Nat.shiftRight _ 3)
  rw [← this]
  show _ = (a &&& 255) &&& 248
  rw [Nat.and_assoc]; rfl
/-- the face `i` -/
abbrev fc3 (S FL0 i : ℕ) : ℕ × ℕ × ℕ := fac S FL0 58 i
theorem fac_lt (S FL0 i : ℕ) : (fc3 S FL0 i).1 < 32 ∧ (fc3 S FL0 i).2.1 < 32 ∧ (fc3 S FL0 i).2.2 < 32 := by
  have h := cd_lt FL0 58 i
  refine ⟨show cd FL0 58 i % 32 < 32 by omega, show cd FL0 58 i / 32 < 32 by omega, ?_⟩
  show Nat.shiftRight (bt S _) 3 < 32
  have : ∀ k, bt S k < 256 := fun k => Nat.and_lt_two_pow _ (n := 8) (by norm_num)
  rw [show ∀ a : ℕ, Nat.shiftRight a 3 = a / 8 from fun a => Nat.shiftRight_eq_div_pow a 3]
  have := this (Nat.add (Nat.mul 32 (cd FL0 58 i / 32)) (cd FL0 58 i % 32))
  omega
/-- the places of the three darts of a face -/
def p0 (f : ℕ × ℕ × ℕ) : ℕ := 32 * f.2.1 + f.1
def p1 (f : ℕ × ℕ × ℕ) : ℕ := 32 * f.2.2 + f.2.1
def p2 (f : ℕ × ℕ × ℕ) : ℕ := 32 * f.1 + f.2.2
theorem code_eq (e : FL = FL0 % 2 ^ (58 * nf)) (hi : i < nf) : x8 FL i = 8 * (fc3 S FL0 i).1 ∧ y8 FL i = 8 * (fc3 S FL0 i).2.1 ∧ z8 S FL i = 8 * (fc3 S FL0 i).2.2
    ∧ c8 FL i = 8 * p0 (fc3 S FL0 i) ∧ d1 S FL i = 8 * p1 (fc3 S FL0 i) ∧ d2 S FL i = 8 * p2 (fc3 S FL0 i) := by
  have c : cd4 FL i = cd FL0 58 i := (cd4_eq e).trans (if_pos hi)
  have h := cd_lt FL0 58 i
  obtain ⟨a, b⟩ := l248 h
  have hx : x8 FL i = 8 * (fc3 S FL0 i).1 := by unfold x8 c8; rw [c]; exact a
  have hy : y8 FL i = 8 * (fc3 S FL0 i).2.1 := by unfold y8; rw [c]; exact b
  have h0 : c8 FL i = 8 * p0 (fc3 S FL0 i) := by unfold c8 p0; rw [c]; show 8 * cd FL0 58 i = 8 * (32 * (cd FL0 58 i / 32) + cd FL0 58 i % 32); omega
  have hz : z8 S FL i = 8 * (fc3 S FL0 i).2.2 := by
    unfold z8; rw [h0]
    show (S >>> _) &&& 248 = _
    rw [l248']; rfl
  refine ⟨hx, hy, hz, h0, ?_, ?_⟩
  · unfold d1 p1; rw [hz, hy]; show 32 * (8 * _) + 8 * _ = _; ring
  · unfold d2 p2; rw [hz, hx]; show 32 * (8 * _) + 8 * _ = _; ring
theorem code_0 (e : FL = FL0 % 2 ^ (58 * nf)) (hi : ¬i < nf) (hS : S &&& 248 = 0) : dart S FL i = 3 := by
  have c : cd4 FL i = 0 := (cd4_eq e).trans (if_neg hi)
  have h0 : c8 FL i = 0 := by unfold c8; rw [c]
  have hx : x8 FL i = 0 := by unfold x8; rw [h0]; rfl
  have hy : y8 FL i = 0 := by unfold y8; rw [c]; rfl
  have hz : z8 S FL i = 0 := by unfold z8; rw [h0]; exact hS
  unfold dart d1 d2; rw [h0, hx, hy, hz]; rfl

/-! ## The darts -/
def dl1 (p a : ℕ) : ℕ := if p = a then 1 else 0
/-- how often the dart at the place `p` occurs -/
def cn (S FL0 nf p : ℕ) : ℕ := ∑ i ∈ range nf, (dl1 p (p0 (fc3 S FL0 i)) + (dl1 p (p1 (fc3 S FL0 i)) + dl1 p (p2 (fc3 S FL0 i))))
def ds3 (f : ℕ × ℕ × ℕ) : ℕ := 2 ^ (8 * p0 f) + (2 ^ (8 * p1 f) + 2 ^ (8 * p2 f))
theorem p_lt (S FL0 i : ℕ) : p0 (fc3 S FL0 i) < 1024 ∧ p1 (fc3 S FL0 i) < 1024 ∧ p2 (fc3 S FL0 i) < 1024 := by
  have := fac_lt S FL0 i; unfold p0 p1 p2; omega
theorem T_eq (e : FL = FL0 % 2 ^ (58 * nf)) (hS : S &&& 248 = 0) {nc du : ℕ} (hd : 4 * nc = nf + du) : (∑ i ∈ range (4 * nc), dart S FL i) - 3 * du = ∑ i ∈ range nf, ds3 (fc3 S FL0 i) := by
  rw [hd, sum_range_add]
  have a : ∑ i ∈ range nf, dart S FL i = ∑ i ∈ range nf, ds3 (fc3 S FL0 i) := sum_congr rfl fun i hi => by
    obtain ⟨-, -, -, h0, h1, h2⟩ := code_eq (S := S) e (mem_range.mp hi)
    unfold dart ds3; rw [h0, h1, h2, pw_eq, pw_eq, pw_eq]; rfl
  have b : ∑ i ∈ range du, dart S FL (nf + i) = 3 * du := by
    rw [sum_congr rfl fun i _ => code_0 e (by omega : ¬nf + i < nf) hS, sum_const, card_range, smul_eq_mul, mul_comm]
  rw [a, b, Nat.add_sub_cancel]
theorem two_pack {a : ℕ} (h : a < 1024) : 2 ^ (8 * a) = packSum 8 1024 fun p => dl1 p a := by
  unfold packSum dl1
  rw [sum_eq_single a (fun b _ hb => by dsimp only; rw [if_neg hb, zero_mul]) fun h' => absurd (mem_range.mpr h) h']
  dsimp only; rw [if_pos rfl, one_mul]
theorem dl1_le (p a : ℕ) : dl1 p a ≤ 1 := by unfold dl1; split_ifs <;> omega
theorem T_rep (S FL0 nf : ℕ) : Rep 8 1024 (∑ i ∈ range nf, ds3 (fc3 S FL0 i)) (cn S FL0 nf) (3 * nf) := by
  refine ⟨?_, fun p _ => ?_⟩
  · unfold cn; rw [packSum_sum]
    refine sum_congr rfl fun i _ => ?_
    have := p_lt S FL0 i
    unfold ds3; rw [two_pack this.1, two_pack this.2.1, two_pack this.2.2, ← packSum_add, ← packSum_add]
  · refine (sum_le_sum fun i _ => (show _ ≤ 3 from ?_)).trans (by simp [mul_comm])
    have := dl1_le p (p0 (fc3 S FL0 i)); have := dl1_le p (p1 (fc3 S FL0 i)); have := dl1_le p (p2 (fc3 S FL0 i)); omega
/-- a dart of the list -/
def Dt (S FL0 nf u v : ℕ) : Prop := ∃ i < nf, ((fc3 S FL0 i).1 = u ∧ (fc3 S FL0 i).2.1 = v) ∨ ((fc3 S FL0 i).2.1 = u ∧ (fc3 S FL0 i).2.2 = v) ∨ ((fc3 S FL0 i).2.2 = u ∧ (fc3 S FL0 i).1 = v)
theorem cn_dt {u v : ℕ} (hu : u < 32) : cn S FL0 nf (32 * v + u) ≠ 0 ↔ Dt S FL0 nf u v := by
  have k : ∀ {a b : ℕ}, b < 32 → (32 * v + u = 32 * a + b ↔ b = u ∧ a = v) := fun h => by omega
  unfold cn Dt
  rw [Ne, sum_eq_zero_iff]
  push Not
  refine exists_congr fun i => ?_
  have := fac_lt S FL0 i
  rw [mem_range]
  refine and_congr_right fun _ => ?_
  have z : ∀ p a : ℕ, dl1 p a ≠ 0 ↔ p = a := fun p a => by unfold dl1; split_ifs <;> simp_all
  have z3 : ∀ a b c : ℕ, a + (b + c) ≠ 0 ↔ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := fun a b c => by omega
  rw [z3, z, z, z]
  unfold p0 p1 p2
  rw [k this.1, k this.2.1, k this.2.2]
theorem drt_dt {u v : ℕ} (hv : v < 32) : bit (drt S FL0 58 nf) (Nat.add (Nat.mul 32 u) v) = true ↔ Dt S FL0 nf u v := by
  have k : ∀ {a b : ℕ}, b < 32 → (32 * a + b = 32 * u + v ↔ a = u ∧ b = v) := fun h => by omega
  rw [bit_iff]
  unfold drt Dt
  rw [orr_bit]
  refine exists_congr fun i => and_congr_right fun _ => ?_
  have := fac_lt S FL0 i
  rw [fa_eq]
  show (_ ||| (_ ||| _) : ℕ).testBit (32 * u + v) = true ↔ _
  rw [Nat.testBit_or, Nat.testBit_or, pw_eq, pw_eq, pw_eq, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  show (32 * _ + _ = _ ∨ 32 * _ + _ = _ ∨ 32 * _ + _ = _) ↔ _
  rw [k this.2.1, k this.2.2, k this.1]
/-- the numbers of the faces at the vertices -/
theorem cnt_mod (h80 : nf ≤ 80) : (∑ i ∈ range nf, ds3 (fc3 S FL0 i)) % 115792089237316195423570985008687907853269984665640564039457584007913129639935 = cnt S FL0 58 nf := by
  have e : ∀ a b : ℕ, 2 ^ (8 * (32 * a + b)) ≡ 2 ^ (8 * b) [MOD 115792089237316195423570985008687907853269984665640564039457584007913129639935] := fun a b => by
    have h1 : 2 ^ 256 ≡ 1 [MOD 115792089237316195423570985008687907853269984665640564039457584007913129639935] := by decide +kernel
    have := (h1.pow a).mul_right (2 ^ (8 * b))
    rw [one_pow, one_mul, ← pow_mul, ← pow_add] at this
    rwa [show 256 * a + 8 * b = 8 * (32 * a + b) by ring] at this
  have c : cnt S FL0 58 nf = ∑ i ∈ range nf, (2 ^ (8 * (fc3 S FL0 i).1) + (2 ^ (8 * (fc3 S FL0 i).2.1) + 2 ^ (8 * (fc3 S FL0 i).2.2))) := by
    unfold cnt; rw [sm_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [fa_eq, pw_eq, pw_eq, pw_eq]; rfl
  have m : ∀ n, (∑ i ∈ range n, ds3 (fc3 S FL0 i)) ≡ ∑ i ∈ range n, (2 ^ (8 * (fc3 S FL0 i).1) + (2 ^ (8 * (fc3 S FL0 i).2.1) + 2 ^ (8 * (fc3 S FL0 i).2.2)))
      [MOD 115792089237316195423570985008687907853269984665640564039457584007913129639935] := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, sum_range_succ]; exact ih.add ((e _ _).add ((e _ _).add (e _ _)))
  have l : cnt S FL0 58 nf ≤ nf * (3 * 2 ^ 248) := by
    rw [c]
    refine (sum_le_sum fun i _ => (show _ ≤ 3 * 2 ^ 248 from ?_)).trans (by simp)
    have := fac_lt S FL0 i
    have t : ∀ {a : ℕ}, a < 32 → 2 ^ (8 * a) ≤ 2 ^ 248 := fun h => Nat.pow_le_pow_right (by norm_num) (by omega)
    have := t this.1; have := t (fac_lt S FL0 i).2.1; have := t (fac_lt S FL0 i).2.2; omega
  have l' : nf * (3 * 2 ^ 248) ≤ 80 * (3 * 2 ^ 248) := Nat.mul_le_mul_right _ h80
  rw [m nf, ← c]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (l.trans l') (by norm_num))
/-- no dart twice: different faces have different codes -/
theorem cd_inj (h1 : ∀ p < 1024, cn S FL0 nf p ≤ 1) {i j : ℕ} (hi : i < nf) (hj : j < nf) (e : p0 (fc3 S FL0 i) = p0 (fc3 S FL0 j)) : i = j := by
  by_contra ne
  have := h1 _ (p_lt S FL0 i).1
  have s : ∑ k ∈ ({i, j} : Finset ℕ), 1 ≤ cn S FL0 nf (p0 (fc3 S FL0 i)) := by
    refine (sum_le_sum fun k hk => ?_).trans (sum_le_sum_of_subset (fun k hk => ?_))
    · rcases mem_insert.mp hk with rfl | hk
      · unfold dl1; rw [if_pos rfl]; omega
      · rw [mem_singleton.mp hk, e]; unfold dl1; rw [if_pos rfl]; omega
    · rcases mem_insert.mp hk with rfl | hk
      · exact mem_range.mpr hi
      · rw [mem_singleton.mp hk]; exact mem_range.mpr hj
  rw [sum_const, card_pair ne] at s
  simp at s; omega
end Tammes.Big.C.Sl
