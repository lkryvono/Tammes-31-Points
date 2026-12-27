import Tammes.SlimK
import Tammes.BigCutPac

/-! # Lanes: numbers in fields of a fixed width, and the operations of Tammes/SlimK.lean on them (worker A)

`Rep W n X f b`: the number `X` has the lanes `f 0, …, f (n - 1)` of `W` bits, each at most `b`. -/

noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open Tammes.Packed

theorem testBit_pack {W n : ℕ} (W0 : 0 < W) {f : ℕ → ℕ} (h : ∀ j < n, f j < 2 ^ W) (i : ℕ) :
    (packSum W n f).testBit i = (decide (i < W * n) && (f (i / W)).testBit (i % W)) := by
  by_cases c : i < W * n
  · have q : i / W < n := Nat.div_lt_of_lt_mul c
    rw [← slot_packSum W n f h _ q, slot_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.mod_add_div]
    simp [c, Nat.mod_lt _ W0]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (packSum_lt W n f h) (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [c]

structure Rep (W n X : ℕ) (f : ℕ → ℕ) (b : ℕ) : Prop where
  eq : X = packSum W n f
  le : ∀ j < n, f j ≤ b

variable {W n X Y Z b c d p s : ℕ} {f g h : ℕ → ℕ}
theorem Rep.congr (r : Rep W n X f b) (e : ∀ j < n, f j = g j) : Rep W n X g b := ⟨r.eq.trans (packSum_congr _ _ e), fun j hj => e j hj ▸ r.le j hj⟩
theorem Rep.mono (r : Rep W n X f b) (e : ∀ j < n, f j ≤ c) : Rep W n X f c := ⟨r.eq, e⟩
theorem Rep.lt (r : Rep W n X f b) (hb : b < 2 ^ W) : ∀ j < n, f j < 2 ^ W := fun j hj => lt_of_le_of_lt (r.le j hj) hb
theorem Rep.add (r : Rep W n X f b) (q : Rep W n Y g c) : Rep W n (X + Y) (fun j => f j + g j) (b + c) :=
  ⟨by rw [packSum_add, r.eq, q.eq], fun j hj => add_le_add (r.le j hj) (q.le j hj)⟩
theorem Rep.mul (k : ℕ) (r : Rep W n X f b) : Rep W n (k * X) (fun j => k * f j) (k * b) := ⟨by rw [packSum_mul, r.eq], fun j hj => Nat.mul_le_mul_left _ (r.le j hj)⟩
theorem Rep.mulr (k : ℕ) (r : Rep W n X f b) : Rep W n (X * k) (fun j => k * f j) (k * b) := mul_comm k X ▸ r.mul k
theorem Rep.sub (r : Rep W n X f b) (q : Rep W n Y g c) (e : ∀ j < n, g j ≤ f j) : Rep W n (X - Y) (fun j => f j - g j) b :=
  ⟨by rw [← packSum_sub _ _ _ _ e, r.eq, q.eq], fun j hj => (Nat.sub_le _ _).trans (r.le j hj)⟩
theorem Rep.and (r : Rep W n X f b) (q : Rep W n Y g c) (hb : b < 2 ^ W) (hc : c < 2 ^ W) : Rep W n (X &&& Y) (fun j => f j &&& g j) c :=
  ⟨by rw [← packSum_and _ _ _ _ (r.lt hb) (q.lt hc), r.eq, q.eq], fun j hj => Nat.and_le_right.trans (q.le j hj)⟩
theorem Rep.or (r : Rep W n X f b) (q : Rep W n Y g c) (k : ℕ) (hb : b < 2 ^ k) (hc : c < 2 ^ k) (hk : k ≤ W) : Rep W n (X ||| Y) (fun j => f j ||| g j) (2 ^ k - 1) :=
  have k2 : 2 ^ k ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hk
  ⟨by rw [← packSum_or _ _ _ _ (r.lt (hb.trans_le k2)) (q.lt (hc.trans_le k2)), r.eq, q.eq],
    fun j hj => Nat.le_sub_one_of_lt (Nat.or_lt_two_pow (lt_of_le_of_lt (r.le j hj) hb) (lt_of_le_of_lt (q.le j hj) hc))⟩
theorem Rep.xor (W0 : 0 < W) (r : Rep W n X f b) (q : Rep W n Y g c) (k : ℕ) (hb : b < 2 ^ k) (hc : c < 2 ^ k) (hk : k ≤ W) : Rep W n (X ^^^ Y) (fun j => f j ^^^ g j) (2 ^ k - 1) := by
  have k2 : 2 ^ k ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hk
  have t : ∀ j < n, f j ^^^ g j < 2 ^ k := fun j hj => Nat.xor_lt_two_pow (lt_of_le_of_lt (r.le j hj) hb) (lt_of_le_of_lt (q.le j hj) hc)
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, fun j hj => Nat.le_sub_one_of_lt (t j hj)⟩
  rw [Nat.testBit_xor, r.eq, q.eq, testBit_pack W0 (r.lt (hb.trans_le k2)), testBit_pack W0 (q.lt (hc.trans_le k2)), testBit_pack W0 fun j hj => (t j hj).trans_le k2, Nat.testBit_xor]
  cases decide (i < W * n) <;> simp
theorem Rep.shl (k : ℕ) (r : Rep W n X f b) : Rep W n (X <<< k) (fun j => 2 ^ k * f j) (2 ^ k * b) := by rw [Nat.shiftLeft_eq]; exact r.mulr _
/-- a field of the lanes -/
theorem Rep.fld (W0 : 0 < W) (r : Rep W n X f b) (q : Rep W n Y (fun _ => c) d) (hb : b < 2 ^ W) (hc : c * 2 ^ p < 2 ^ W) : Rep W n ((X >>> p) &&& Y) (fun j => (f j >>> p) &&& c) c := by
  have c1 : c < 2 ^ W := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos p)) hc
  refine ⟨Nat.eq_of_testBit_eq fun i => ?_, fun j _ => Nat.and_le_right⟩
  rw [Nat.testBit_and, Nat.testBit_shiftRight, r.eq, q.eq, testBit_pack W0 (r.lt hb), testBit_pack W0 fun _ _ => c1, testBit_pack W0 fun j _ => lt_of_le_of_lt Nat.and_le_right c1, Nat.testBit_and,
    Nat.testBit_shiftRight]
  by_cases a : i < W * n
  · by_cases e : c.testBit (i % W) = true
    · have l : i % W + p < W := by
        by_contra l
        have t : (c * 2 ^ p).testBit (i % W + p) = true := by rw [Nat.testBit_mul_two_pow]; simp [e]
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by norm_num) (by omega)))] at t
        exact absurd t (by decide)
      have e1 : (p + i) / W = i / W := by
        rw [show p + i = (i % W + p) + W * (i / W) by have := Nat.mod_add_div i W; omega, Nat.add_mul_div_left _ _ W0, Nat.div_eq_of_lt l, zero_add]
      have e2 : (p + i) % W = p + i % W := by
        rw [show p + i = (i % W + p) + W * (i / W) by have := Nat.mod_add_div i W; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, add_comm]
      have e3 : p + i < W * n := by
        have := Nat.div_lt_of_lt_mul a
        have : W * (i / W + 1) ≤ W * n := Nat.mul_le_mul_left _ this
        have := Nat.mod_add_div i W
        rw [Nat.mul_add] at *; omega
      rw [e1, e2]; simp [e, a, e3]
    · simp [Bool.eq_false_iff.mpr e]
  · simp [a]
theorem Rep.cst (q : Rep W n X (fun _ => 1) 1) (c : ℕ) : Rep W n (X * c) (fun _ => c) c := ⟨by rw [packSum_const, q.eq, mul_comm], fun _ _ => le_rfl⟩

/-! ## Ones -/
theorem on_eq (W0 : 0 < W) (n : ℕ) : on W n = packSum W n fun _ => 1 := by
  have e : packSum W n (fun _ => 1) * (2 ^ W - 1) = 2 ^ (W * n) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have a : packSum W (n + 1) (fun _ => 1) = packSum W n (fun _ => 1) + 2 ^ (W * n) := by unfold packSum; rw [sum_range_succ, one_mul]
      have h1 := Nat.two_pow_pos W
      have h2 := Nat.two_pow_pos (W * n)
      rw [a, add_mul, ih, Nat.mul_sub, mul_one, ← pow_add, Nat.mul_succ]
      have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show W * n ≤ W * n + W by omega)
      omega
  show (1 <<< (W * n) - 1) / (1 <<< W - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, ← e]
  exact Nat.mul_div_cancel _ (by have := Nat.one_lt_two_pow (n := W) (by omega); omega)
theorem rep_on (W0 : 0 < W) (n : ℕ) : Rep W n (on W n) (fun _ => 1) 1 := ⟨on_eq W0 n, fun _ _ => le_rfl⟩

/-! ## Three sides -/
def cat3 (n : ℕ) (f g h : ℕ → ℕ) (k : ℕ) : ℕ := if k < n then f k else if k < 2 * n then g (k - n) else h (k - 2 * n)
theorem cat3_0 {i : ℕ} (hi : i < n) : cat3 n f g h i = f i := if_pos hi
theorem cat3_1 {i : ℕ} (hi : i < n) : cat3 n f g h (n + i) = g i := by unfold cat3; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
theorem cat3_2 {i : ℕ} (_ : i < n) : cat3 n f g h (2 * n + i) = h i := by unfold cat3; rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
theorem lane3 {k : ℕ} (hk : k < 3 * n) : ∃ i < n, k = i ∨ k = n + i ∨ k = 2 * n + i := by
  rcases Nat.lt_or_ge k n with a | a
  · exact ⟨k, a, .inl rfl⟩
  · rcases Nat.lt_or_ge k (2 * n) with b | b
    · exact ⟨k - n, by omega, .inr (.inl (by omega))⟩
    · exact ⟨k - 2 * n, by omega, .inr (.inr (by omega))⟩
theorem pack3 (F : ℕ → ℕ) : packSum W (3 * n) F = packSum W n F + 2 ^ (W * n) * (packSum W n fun j => F (n + j)) + 2 ^ (2 * (W * n)) * packSum W n fun j => F (2 * n + j) := by
  rw [packSum_split W n (3 * n) F (by omega), packSum_split W n (3 * n - n) _ (by omega), show 3 * n - n - n = n by omega, Nat.mul_add, ← mul_assoc, ← pow_add, ← add_assoc, two_mul]
  congr 2
  · congr 1; exact packSum_congr _ _ fun j _ => by rw [add_comm]
  · exact packSum_congr _ _ fun j _ => by congr 1; omega
theorem Rep.cat (r : Rep W n X f b) (q : Rep W n Y g c) (t : Rep W n Z h d) (m : ℕ) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m) :
    Rep W (3 * n) (X + (Y <<< (W * n) + Z <<< (2 * (W * n)))) (cat3 n f g h) m := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [pack3, r.eq, q.eq, t.eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, mul_comm _ (2 ^ (W * n)), mul_comm _ (2 ^ (2 * (W * n))), ← add_assoc]
    congr 2
    · exact packSum_congr _ _ fun j hj => (cat3_0 hj).symm
    · congr 1; exact packSum_congr _ _ fun j hj => (cat3_1 hj).symm
    · exact packSum_congr _ _ fun j hj => (cat3_2 hj).symm
  · obtain ⟨i, hi, rfl | rfl | rfl⟩ := lane3 hk
    · rw [cat3_0 hi]; exact (r.le _ hi).trans hb
    · rw [cat3_1 hi]; exact (q.le _ hi).trans hc
    · rw [cat3_2 hi]; exact (t.le _ hi).trans hd
theorem Rep.cat1 (r : Rep W n X (fun _ => 1) 1) : Rep W (3 * n) (X + (X <<< (W * n) + X <<< (2 * (W * n)))) (fun _ => 1) 1 :=
  (r.cat r r 1 le_rfl le_rfl le_rfl).congr fun k hk => by obtain ⟨i, hi, rfl | rfl | rfl⟩ := lane3 hk <;> first | exact cat3_0 hi | exact cat3_1 hi | exact cat3_2 hi
/-- the three sides of a number -/
theorem Rep.side (r : Rep W (3 * n) X f b) (hb : b < 2 ^ W) : Rep W n (X &&& (2 ^ (W * n) - 1)) f b ∧ Rep W n ((X >>> (W * n)) &&& (2 ^ (W * n) - 1)) (fun j => f (n + j)) b
    ∧ Rep W n (X >>> (2 * (W * n))) (fun j => f (2 * n + j)) b := by
  have l := r.lt hb
  have e2 : X >>> (2 * (W * n)) = packSum W n fun j => f (2 * n + j) := by
    rw [Nat.shiftRight_eq_div_pow, r.eq, show 2 * (W * n) = W * (2 * n) by ring, packSum_div W (2 * n) (3 * n) f (by omega) fun j hj => l j (by omega), show 3 * n - 2 * n = n by omega]
    exact packSum_congr _ _ fun j _ => by rw [add_comm]
  refine ⟨⟨?_, fun j hj => r.le j (by omega)⟩, ⟨?_, fun j hj => r.le _ (by omega)⟩, ⟨e2, fun j hj => r.le _ (by omega)⟩⟩
  · rw [Nat.and_two_pow_sub_one_eq_mod, r.eq, packSum_mod W n (3 * n) f (by omega) fun j hj => l j (by omega)]
  · rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, r.eq, packSum_div W n (3 * n) f (by omega) fun j hj => l j (by omega), packSum_mod W n (3 * n - n) _ (by omega) fun j hj => l _ (by omega)]
    exact packSum_congr _ _ fun j _ => by rw [add_comm]

/-! ## Tests -/
theorem has_bit {A H i : ℕ} (e : has A H = true) (t : H.testBit i = true) : A.testBit i = true := by
  have e : A &&& H = H := beq_iff.mp e
  rw [← e, Nat.testBit_and] at t
  exact (Bool.and_eq_true_iff.mp t).1
theorem has_and {A B H : ℕ} (e : has (A &&& B) H = true) : has A H = true ∧ has B H = true := by
  have e : A &&& B &&& H = H := beq_iff.mp e
  constructor <;> refine beq_iff.mpr (Nat.eq_of_testBit_eq fun i => ?_) <;>
    · have := congrArg (fun x => x.testBit i) e
      simp only [Nat.testBit_and] at this
      show (_ &&& _ : ℕ).testBit i = _
      rw [Nat.testBit_and]
      revert this
      cases A.testBit i <;> cases B.testBit i <;> cases H.testBit i <;> simp
/-- the bit `t` in the first `m` lanes -/
theorem Rep.has {m t : ℕ} {H : ℕ} (W0 : 0 < W) (r : Rep W n X f b) (hb : b < 2 ^ W) (q : Rep W m H (fun _ => 2 ^ t) c) (ht : t < W) (mn : m ≤ n) (e : has X H = true) : ∀ j < m, (f j).testBit t = true := by
  intro j hj
  have i1 : W * j + t < W * m := by have : W * (j + 1) ≤ W * m := Nat.mul_le_mul_left _ hj; rw [Nat.mul_add] at this; omega
  have d1 : (W * j + t) / W = j := by rw [Nat.mul_add_div W0, Nat.div_eq_of_lt ht, add_zero]
  have d2 : (W * j + t) % W = t := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  have h1 := has_bit (i := W * j + t) e (by
    rw [q.eq, testBit_pack W0 (fun _ _ => Nat.pow_lt_pow_right (by norm_num) ht), d2]; simp [i1])
  rw [r.eq, testBit_pack W0 (r.lt hb), d1, d2] at h1
  exact (Bool.and_eq_true_iff.mp h1).2
/-- all lanes are below `2^t` -/
theorem Rep.below {t H : ℕ} (W0 : 0 < W) (r : Rep W n X f b) (hb : b < 2 ^ W) (q : Rep W n H (fun _ => 2 ^ W - 2 ^ t) c) (ht : t ≤ W) (e : X &&& H = 0) : ∀ j < n, f j < 2 ^ t := by
  intro j hj
  have p1 := Nat.two_pow_pos t
  have p2 : 2 ^ t ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) ht
  rw [r.eq, q.eq, packSum_and _ _ _ _ (r.lt hb) fun _ _ => by omega] at e
  have z := packSum_injective W n _ (fun _ => 0) (fun j hj => lt_of_le_of_lt Nat.and_le_left (r.lt hb j hj)) (fun _ _ => Nat.two_pow_pos W) (e.trans (by simp [packSum])) j hj
  by_contra k
  obtain ⟨i, hi, hb'⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (Nat.le_of_not_lt k)
  have iw : i < W := by
    by_contra iw
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (r.lt hb j hj) (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hb'
    exact absurd hb' (by decide)
  have m1 : (2 ^ W - 2 ^ t).testBit i = true := by
    rw [show 2 ^ W - 2 ^ t = 2 ^ W - (2 ^ t - 1 + 1) by omega, Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one]; simp [iw, hi]
  have := congrArg (fun x => x.testBit i) z
  simp only [Nat.testBit_and, hb', m1, Nat.zero_testBit] at this
  exact absurd this (by decide)

/-! ## The operations of one lane -/
theorem ngt_ln {g : ℕ} (hg : g < 2 ^ 27) : g &&& ((g &&& 67108864) - (g &&& 67108864) >>> 26) = neg g ∧ g - (g &&& 67108864) - neg g = pos g := by
  have e : g &&& 67108864 = if 67108864 ≤ g then 67108864 else 0 := by
    have := Nat.and_two_pow g 26
    rw [show (67108864 : ℕ) = 2 ^ 26 by norm_num, this, Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with h
    · rw [show g / 2 ^ 26 = 1 by omega]; simp
    · rw [show g / 2 ^ 26 = 0 by omega]; simp
  unfold neg pos
  rw [ite_eq, ite_eq, e]
  simp only [ble_iff]
  split_ifs with h
  · have : g &&& (67108864 - 67108864 >>> 26) = g - 67108864 := by
      rw [show 67108864 - 67108864 >>> 26 = 2 ^ 26 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
    exact ⟨this, by show g - 67108864 - (g - 67108864) = 0; omega⟩
  · simp
theorem Rep.sgn {o G : ℕ} (W0 : 27 ≤ W) (O : Rep W n o (fun _ => 1) 1) (r : Rep W n G f b) (hb : b < 2 ^ 27) : Rep W n (ngt o G) (fun j => neg (f j)) 67108863 ∧ Rep W n (pst o G) (fun j => pos (f j)) 67108863 := by
  have k : 2 ^ 27 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) W0
  have h1 := r.and (O.cst 67108864) (by omega) (by norm_num at k ⊢; omega)
  have h2 := h1.fld (p := 26) (by omega) (O.cst (67108864 >>> 26)) (by norm_num at k ⊢; omega) (by norm_num at k ⊢; omega)
  have lo : ∀ x, neg x ≤ x := fun x => by unfold neg; rw [ite_eq]; split_ifs <;> [exact Nat.sub_le _ _; exact Nat.zero_le _]
  have lp : ∀ x < 2 ^ 27, neg x ≤ 67108863 ∧ pos x ≤ 67108863 := fun x hx => by
    unfold neg pos; rw [ite_eq, ite_eq]; simp only [ble_iff]
    split_ifs
    · exact ⟨by show x - 67108864 ≤ _; omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  have a1 : Rep W n (ngt o G) (fun j => neg (f j)) 67108863 := by
    refine ⟨?_, fun j hj => (lp _ (lt_of_le_of_lt (r.le j hj) hb)).1⟩
    have h3 : Rep W n ((G &&& o * 67108864) - (G &&& o * 67108864) >>> 26) (fun j => (f j &&& 67108864) - (f j &&& 67108864) >>> 26) 67108864 := by
      have e : (G &&& o * 67108864) >>> 26 = packSum W n fun j => (f j &&& 67108864) >>> 26 := by
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [Nat.testBit_shiftRight, h1.eq, testBit_pack (by omega) (h1.lt (by norm_num at k ⊢; omega)), testBit_pack (by omega) fun j _ => lt_of_le_of_lt (Nat.shiftRight_le _ _) (h1.lt (by norm_num at k ⊢; omega) j ‹_›), Nat.testBit_shiftRight]
        by_cases a : i < W * n
        · by_cases l : i % W + 26 < W
          · have e1 : (26 + i) / W = i / W := by
              rw [show 26 + i = (i % W + 26) + W * (i / W) by have := Nat.mod_add_div i W; omega, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt l, zero_add]
            have e2 : (26 + i) % W = 26 + i % W := by
              rw [show 26 + i = (i % W + 26) + W * (i / W) by have := Nat.mod_add_div i W; omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l, add_comm]
            have e3 : 26 + i < W * n := by
              have := Nat.div_lt_of_lt_mul a
              have : W * (i / W + 1) ≤ W * n := Nat.mul_le_mul_left _ this
              have := Nat.mod_add_div i W
              rw [Nat.mul_add] at *; omega
            rw [e1, e2]; simp [a, e3]
          · have z1 : ∀ x : ℕ, (x &&& 67108864).testBit (26 + i % W) = false := fun x =>
              Nat.testBit_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (lt_of_lt_of_le (by norm_num : 67108864 < 2 ^ 27) (Nat.pow_le_pow_right (by norm_num) (by omega))))
            have z2 : ∀ x : ℕ, (x &&& 67108864).testBit ((26 + i) % W) = false := fun x => by
              have im := Nat.mod_lt i (show 0 < W by omega)
              have : (26 + i) % W < 26 := by
                have e : 26 + i = (i % W + 26 - W) + W * (i / W + 1) := by have := Nat.mod_add_div i W; rw [Nat.mul_add]; omega
                rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]; omega
              rw [Nat.testBit_and, show (67108864 : ℕ) = 2 ^ 26 by norm_num, Nat.testBit_two_pow_of_ne (by omega)]; simp
            rw [z1, z2]; simp
        · simp [a]; intro h; omega
      exact h1.sub ⟨e, fun j hj => (Nat.shiftRight_le _ _).trans (h1.le j hj)⟩ fun j _ => Nat.shiftRight_le _ _
    have h4 := r.and h3 (by omega) (by norm_num at k ⊢; omega)
    show Nat.land G _ = _
    exact h4.eq.trans (packSum_congr _ _ fun j hj => (ngt_ln (lt_of_le_of_lt (r.le j hj) hb)).1)
  refine ⟨a1, ?_⟩
  have h5 := (r.sub h1 fun j _ => Nat.and_le_left).sub a1 fun j hj => by
    have := (ngt_ln (lt_of_le_of_lt (r.le j hj) hb)).1
    have e : f j &&& 67108864 = if 67108864 ≤ f j then 67108864 else 0 := by
      rw [show (67108864 : ℕ) = 2 ^ 26 by norm_num, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
      have := lt_of_le_of_lt (r.le j hj) hb
      split_ifs with h
      · rw [show f j / 2 ^ 26 = 1 by omega]; simp
      · rw [show f j / 2 ^ 26 = 0 by omega]; simp
    show neg (f j) ≤ f j - (f j &&& 67108864)
    rw [e]; unfold neg; rw [ite_eq]; simp only [ble_iff]
    show (if _ then f j - 67108864 else 0) ≤ _
    split_ifs <;> omega
  exact ⟨h5.eq.trans (packSum_congr _ _ fun j hj => (ngt_ln (lt_of_le_of_lt (r.le j hj) hb)).2), fun j hj => (lp _ (lt_of_le_of_lt (r.le j hj) hb)).2⟩

end Tammes.Big.C.Sl
