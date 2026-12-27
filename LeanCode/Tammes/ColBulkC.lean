import Tammes.ColBulkA

/-! # The colour test of a finished map: the sum over the vertices and the sum over the faces

`vtest_ok`: the test counts the colours of the labels with sums of bits; if it says `true`, the sum of the weights of the vertices is below `r`. `tsum_le`: the places in the list `F` are different (`incr`), so
the sum of the entries is at most the sum over all 1024 darts. -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.ColB
open Finset
open Tammes.Packed Tammes.WriteOut Tammes.Big.C
open Tammes.Big.C.Sl (Rep testBit_pack rep_on cat3 cat3_0 cat3_1 cat3_2)

variable {W n X Y P b c nf : ℕ} {f g : ℕ → ℕ}

theorem _root_.Tammes.Big.C.Sl.Rep.get (r : Rep W n X f b) (hb : b < 2 ^ W) {j : ℕ} (hj : j < n) : (X >>> (W * j)) &&& (2 ^ W - 1) = f j := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h : i < W
  · rw [r.bit hb hj h]; simp [h]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (r.lt hb j hj) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [h]
/-- two neighbouring lanes are one lane -/
theorem _root_.Tammes.Big.C.Sl.Rep.two (r : Rep W (2 * n) X f b) : Rep (2 * W) n X (fun j => f (2 * j) + 2 ^ W * f (2 * j + 1)) (b + 2 ^ W * b) := by
  refine ⟨?_, fun j hj => add_le_add (r.le _ (by omega)) (Nat.mul_le_mul_left _ (r.le _ (by omega)))⟩
  rw [r.eq]
  clear r
  unfold packSum
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, ih, show W * (2 * n + 1) = 2 * W * n + W by ring, show W * (2 * n) = 2 * W * n by ring, pow_add]; ring
/-- the lanes moved up -/
theorem _root_.Tammes.Big.C.Sl.Rep.up (r : Rep W n X f b) (hb : b < 2 ^ W) (i : ℕ) {m : ℕ} (hm : n + i ≤ m) : Rep W m (X <<< (W * i)) (fun j => if i ≤ j ∧ j - i < n then f (j - i) else 0) b := by
  rcases Nat.eq_zero_or_pos W with w0 | W0
  · subst w0
    refine ⟨?_, fun j _ => ?_⟩
    · have z : ∀ j < n, f j = 0 := fun j hj => by have := r.lt hb j hj; omega
      rw [r.eq]; unfold packSum
      rw [sum_eq_zero fun j hj => by rw [z j (mem_range.mp hj), zero_mul], Nat.zero_shiftLeft]
      refine (sum_eq_zero fun j _ => ?_).symm
      (try dsimp only)
      split_ifs with h
      · rw [z _ h.2, zero_mul]
      · rw [zero_mul]
    · (try dsimp only); split_ifs with h
      · exact r.le _ h.2
      · exact Nat.zero_le _
  refine rep_bits W0 ?_ (fun j _ => ?_) hb fun j hj k hk => ?_
  · rw [Nat.shiftLeft_eq]
    calc _ < 2 ^ (W * n) * 2 ^ (W * i) := Nat.mul_lt_mul_of_pos_right (r.small hb) (Nat.two_pow_pos _)
      _ = 2 ^ (W * (n + i)) := by rw [← pow_add, Nat.mul_add]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hm)
  · (try dsimp only); split_ifs with h
    · exact r.le _ h.2
    · exact Nat.zero_le _
  · rw [Nat.testBit_shiftLeft]
    (try dsimp only)
    by_cases h : i ≤ j
    · have e : W * j + k = W * i + (W * (j - i) + k) := by rw [← Nat.add_assoc, ← Nat.mul_add, Nat.add_sub_cancel' h]
      rw [e, Nat.add_sub_cancel_left]
      by_cases l : j - i < n
      · rw [if_pos ⟨h, l⟩, r.bit hb l hk]; simp
      · rw [if_neg fun h => l h.2, Nat.testBit_lt_two_pow (lt_of_lt_of_le (r.small hb) (Nat.pow_le_pow_right (by norm_num) (by have : W * n ≤ W * (j - i) := Nat.mul_le_mul_left _ (by omega); omega)))]; simp
    · have : ¬(W * j + k ≥ W * i) := by have : W * (j + 1) ≤ W * i := Nat.mul_le_mul_left _ (by omega); rw [Nat.mul_add] at this; omega
      rw [if_neg fun h' => h h'.1]; simp [this]

/-! ## The vertices -/
theorem x55_rep (h : n ≤ 31) : Rep 2 32 (sm n fun v => pw (Nat.mul 2 (Nat.add v 1))) (fun i => if 1 ≤ i ∧ i ≤ n then 1 else 0) 1 := by
  refine ⟨?_, fun i _ => by (try dsimp only); split_ifs <;> omega⟩
  rw [sm_sum]
  unfold packSum
  simp only [ite_mul, one_mul, zero_mul]
  rw [← sum_filter, show (range 32).filter (fun i => 1 ≤ i ∧ i ≤ n) = Ico 1 (n + 1) by ext i; simp only [mem_filter, mem_range, mem_Ico]; omega, sum_Ico_eq_sum_range]
  refine sum_congr (by simp) fun v _ => ?_
  show 1 <<< (2 * (v + 1)) = _
  rw [Nat.one_shiftLeft, add_comm v 1]
theorem pick (h : n ≤ 31) (C : ℕ) : Rep 2 32 (Nat.land C (ct n nf).x55) (fun i => if 1 ≤ i ∧ i ≤ n then (C.testBit (2 * i)).toNat else 0) 1 := by
  have r := x55_rep h
  have l : ∀ i, (if 1 ≤ i ∧ i ≤ n then (C.testBit (2 * i)).toNat else 0) ≤ 1 := fun i => by split_ifs; exacts [Bool.toNat_le _, Nat.zero_le _]
  refine rep_bits (by norm_num) (lt_of_le_of_lt Nat.and_le_right (r.small (by norm_num))) (fun i _ => l i) (by norm_num) fun j hj i hi => ?_
  show (C &&& _).testBit _ = _
  rw [Nat.testBit_and]
  refine (congrArg _ (r.bit (by norm_num) hj hi)).trans ?_
  (try dsimp only)
  split_ifs
  · interval_cases i
    · rw [Nat.add_zero]; cases C.testBit (2 * j) <;> rfl
    · cases C.testBit (2 * j) <;> cases C.testBit (2 * j + 1) <;> rfl
  · simp

theorem sums (u : ℕ → ℕ) : ∑ i ∈ range 32, u i = ∑ j ∈ range 8, ((u (2 * (2 * j)) + u (2 * (2 * j) + 1)) + (u (2 * (2 * j + 1)) + u (2 * (2 * j + 1) + 1))) := by
  simp only [sum_range_succ, sum_range_zero]; norm_num; ring

/-- not a definitional rewriting: the kernel would unfold a product with a large number -/
theorem force_ne {α : Type} (e : ℕ) (f : ℕ → α) : force e f = f e := (force_eq e f).trans (Eq.refl (f e))
def y1f (K : Ct) (Y : ℕ) : ℕ := Nat.add (Nat.land Y K.y33) (Nat.land (Nat.shiftRight Y 2) K.y33)
def zf (K : Ct) (Y : ℕ) : ℕ := Nat.mul (Nat.land (Nat.add (y1f K Y) (Nat.shiftRight (y1f K Y) 4)) K.y0f) 72340172838076673
theorem pop (r : Rep 2 96 Y f 1) : (zf (ct n nf) Y >>> 56) &&& 255 = ∑ i ∈ range 32, f i ∧ (zf (ct n nf) Y >>> 120) &&& 255 = ∑ i ∈ range 32, f (32 + i) ∧ (zf (ct n nf) Y >>> 184) &&& 255 = ∑ i ∈ range 32, f (64 + i) := by
  have t4 := (rep_on (W := 4) (by norm_num) 48).mul 3
  have r2 : Rep 4 48 Y _ 5 := r.two (n := 48)
  have y1 : Rep 4 48 (y1f (ct n nf) Y) (fun j => f (2 * j) + f (2 * j + 1)) 2 := by
    show Rep 4 48 ((Y &&& 3 * on 4 48) + ((Y >>> 2) &&& 3 * on 4 48)) _ _
    refine (((r2.and t4 (by norm_num) (by norm_num)).add (r2.fld (p := 2) (by norm_num) t4 (by norm_num) (by norm_num))).congr fun j hj => ?_).mono fun j hj => ?_
    · have a := r.le (2 * j) (by omega)
      have b := r.le (2 * j + 1) (by omega)
      generalize f (2 * j) = u at *; generalize f (2 * j + 1) = v at *
      interval_cases u <;> interval_cases v <;> rfl
    · have a := r.le (2 * j) (by omega)
      have b := r.le (2 * j + 1) (by omega)
      omega
  set g : ℕ → ℕ := fun j => f (2 * j) + f (2 * j + 1) with hg
  set Y1 := y1f (ct n nf) Y with hY1
  have y1' : Rep 4 48 (Y1 >>> 4) (fun j => if j < 47 then g (j + 1) else 0) 2 := by
    refine rep_bits (by norm_num) (lt_of_le_of_lt (Nat.shiftRight_le _ _) (y1.small (by norm_num))) (fun j hj => ?_) (by norm_num) fun j hj i hi => ?_
    · (try dsimp only); split_ifs
      · exact y1.le _ (by omega)
      · omega
    · rw [Nat.testBit_shiftRight]; (try dsimp only); split_ifs with c
      · rw [show 4 + (4 * j + i) = 4 * (j + 1) + i by ring, y1.bit (by norm_num) (by omega) hi]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (y1.small (by norm_num)) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
  have t8 := (rep_on (W := 8) (by norm_num) 24).mul 15
  have y2 : Rep 8 24 ((Y1 + Y1 >>> 4) &&& 15 * on 8 24) (fun j => g (2 * j) + g (2 * j + 1)) 4 := by
    have s : Rep 8 24 _ _ 68 := (y1.add y1').two (n := 24)
    refine ((s.and t8 (by norm_num) (by norm_num)).congr fun j hj => ?_).mono fun j hj => ?_
    · have a := y1.le (2 * j) (by omega)
      have b := y1.le (2 * j + 1) (by omega)
      (try dsimp only)
      rw [if_pos (by omega : 2 * j < 47), show 15 * 1 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · have a := y1.le (2 * j) (by omega)
      have b := y1.le (2 * j + 1) (by omega)
      show g (2 * j) + g (2 * j + 1) ≤ 4
      omega
  set u : ℕ → ℕ := fun j => g (2 * j) + g (2 * j + 1) with hu
  have up := fun i (hi : 24 + i ≤ 31) => y2.up (by norm_num) i hi
  set Y2 := (Y1 + Y1 >>> 4) &&& 15 * on 8 24
  set F : ℕ → ℕ → ℕ := fun i j => if i ≤ j ∧ j - i < 24 then u (j - i) else 0 with hF
  have z : Rep 8 31 (zf (ct n nf) Y) (fun j => F 0 j + F 1 j + F 2 j + F 3 j + F 4 j + F 5 j + F 6 j + F 7 j) 32 := by
    have q := (((((((up 0 (by norm_num)).add (up 1 (by norm_num))).add (up 2 (by norm_num))).add (up 3 (by norm_num))).add (up 4 (by norm_num))).add (up 5 (by norm_num))).add (up 6 (by norm_num))).add (up 7 (by norm_num))
    refine ⟨Eq.trans ?_ q.eq, q.le⟩
    show Y2 * 72340172838076673 = _
    simp only [Nat.shiftLeft_eq]; norm_num; ring
  have g7 := z.get (by norm_num) (j := 7) (by norm_num)
  have g15 := z.get (by norm_num) (j := 15) (by norm_num)
  have g23 := z.get (by norm_num) (j := 23) (by norm_num)
  norm_num at g7 g15 g23
  refine ⟨g7.trans ?_, g15.trans ?_, g23.trans ?_⟩
  · rw [sums]; simp only [sum_range_succ, sum_range_zero, hF, hu, hg]; norm_num; ring
  · rw [sums]; simp only [sum_range_succ, sum_range_zero, hF, hu, hg]; norm_num; ring
  · rw [sums]; simp only [sum_range_succ, sum_range_zero, hF, hu, hg]; norm_num; ring

theorem restr (h : n ≤ 31) (u : ℕ → ℕ) : ∑ i ∈ range 32, (if 1 ≤ i ∧ i ≤ n then u i else 0) = ∑ i ∈ Icc 1 n, u i := by
  rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
  ext i; simp only [mem_filter, mem_range, mem_Icc]; omega

/-- **The vertices**: `w` are the weights of the four colours -/
theorem vtest_ok {V0 a b c d C r : ℕ} {w : ℕ → ℕ} (h31 : n ≤ 31) (w0 : w 0 = V0) (w1 : w 1 = a + V0) (w2 : w 2 = b + V0) (w3 : c = w 3 + V0) (hd : d = w 1 + w 2) (h : vtest (ct n nf) n V0 a b c d C r = true) :
    ∑ x ∈ Icc 1 n, w (co C x) < r := by
  unfold vtest at h
  simp only [force_ne] at h
  have rl := pick (nf := nf) h31 C
  have rh := pick (nf := nf) h31 (Nat.shiftRight C 1)
  set l := Nat.land C (ct n nf).x55
  set k := Nat.land (Nat.shiftRight C 1) (ct n nf).x55
  have rb := rl.and rh (by norm_num) (by norm_num)
  have ry := rl.cat rh rb 1 le_rfl le_rfl le_rfl
  obtain ⟨p1, p2, p3⟩ := pop (n := n) (nf := nf) (Y := Nat.add l (Nat.add (Nat.shiftLeft k 64) (Nat.shiftLeft (Nat.land l k) 128))) ry
  set Y := Nat.add l (Nat.add (Nat.shiftLeft k 64) (Nat.shiftLeft (Nat.land l k) 128))
  have h : Nat.blt (Nat.add (Nat.mul n V0) (Nat.add (Nat.mul a (Nat.land (Nat.shiftRight (zf (ct n nf) Y) 56) 255)) (Nat.add (Nat.mul b (Nat.land (Nat.shiftRight (zf (ct n nf) Y) 120) 255))
      (Nat.mul c (Nat.land (Nat.shiftRight (zf (ct n nf) Y) 184) 255))))) (Nat.add r (Nat.mul d (Nat.land (Nat.shiftRight (zf (ct n nf) Y) 184) 255))) = true := h
  have c2 : ∀ {f g h : ℕ → ℕ}, ∀ i < 32, cat3 32 f g h (64 + i) = h i := fun i hi => cat3_2 (n := 32) hi
  rw [sum_congr rfl fun i hi => cat3_0 (mem_range.mp hi)] at p1
  rw [sum_congr rfl fun i hi => cat3_1 (mem_range.mp hi)] at p2
  rw [sum_congr rfl fun i hi => c2 i (mem_range.mp hi)] at p3
  generalize zf (ct n nf) Y = Z at p1 p2 p3 h
  have p1 : Nat.land (Nat.shiftRight Z 56) 255 = _ := p1
  have p2 : Nat.land (Nat.shiftRight Z 120) 255 = _ := p2
  have p3 : Nat.land (Nat.shiftRight Z 184) 255 = _ := p3
  rw [p1, p2, p3] at h
  have h := Nat.ble_eq.mp h
  simp only [Nat.succ_eq_add_one, Nat.add_eq, Nat.mul_eq] at h
  have q3 : ∀ i, ((if 1 ≤ i ∧ i ≤ n then (C.testBit (2 * i)).toNat else 0) &&& if 1 ≤ i ∧ i ≤ n then ((Nat.shiftRight C 1).testBit (2 * i)).toNat else 0) = if 1 ≤ i ∧ i ≤ n then (C.testBit (2 * i)).toNat * ((Nat.shiftRight C 1).testBit (2 * i)).toNat else 0 := by
    intro i; split_ifs
    · cases C.testBit (2 * i) <;> cases (Nat.shiftRight C 1).testBit (2 * i) <;> rfl
    · rfl
  simp only [q3] at h
  rw [restr h31, restr h31, restr h31] at h
  have s : ∑ x ∈ Icc 1 n, w (co C x) + d * ∑ x ∈ Icc 1 n, (C.testBit (2 * x)).toNat * ((Nat.shiftRight C 1).testBit (2 * x)).toNat = n * V0 + (a * ∑ x ∈ Icc 1 n, (C.testBit (2 * x)).toNat +
      (b * ∑ x ∈ Icc 1 n, ((Nat.shiftRight C 1).testBit (2 * x)).toNat + c * ∑ x ∈ Icc 1 n, (C.testBit (2 * x)).toNat * ((Nat.shiftRight C 1).testBit (2 * x)).toNat)) := by
    have e0 : n * V0 = ∑ x ∈ Icc 1 n, V0 := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel]; rfl
    rw [e0]
    simp only [mul_sum]
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have e : co C x = (C.testBit (2 * x)).toNat + 2 * ((Nat.shiftRight C 1).testBit (2 * x)).toNat := by
      refine Nat.eq_of_testBit_eq fun i => ?_
      rw [co_bit, show Nat.shiftRight C 1 = C >>> 1 from rfl, Nat.testBit_shiftRight, add_comm 1 (2 * x)]
      rcases i with _ | _ | i
      · rw [Nat.add_zero]; cases C.testBit (2 * x) <;> cases C.testBit (2 * x + 1) <;> rfl
      · cases C.testBit (2 * x) <;> cases C.testBit (2 * x + 1) <;> rfl
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show (C.testBit (2 * x)).toNat + 2 * (C.testBit (2 * x + 1)).toNat < 2 ^ 2 by cases C.testBit (2 * x) <;> cases C.testBit (2 * x + 1) <;> decide) (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
    rw [e]
    cases C.testBit (2 * x) <;> cases (Nat.shiftRight C 1).testBit (2 * x) <;> simp [w0, w1, w2, w3, hd] <;> ring
  omega
end Tammes.ColB
