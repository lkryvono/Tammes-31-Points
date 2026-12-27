import Tammes.LaneR8

/-! # One slot, a run of slots -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

/-! ## Lanes above the last one -/
theorem ln_high {X : ℕ} (h : X < 2 ^ (32 * L)) {k : ℕ} (hk : L ≤ k) : ln k X = 0 := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.zero_testBit]
  show ((X >>> (32 * k)) &&& F).testBit i = false
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))), Bool.false_and]
theorem mulF_low (Z : ℕ) (L : ℕ) : Nat.mul F (Nat.land Z (ones L)) < 2 ^ (32 * L) := by
  have h1 : Nat.mul F (Nat.land Z (ones L)) ≤ Nat.mul F (ones L) := Nat.mul_le_mul_left F Nat.and_le_right
  exact lt_of_le_of_lt h1 (con_lt (by decide) L)
theorem ln_top {X : ℕ} (h : ∀ k, L ≤ k → ln k X = 0) (hL : 0 < L) : top L X = ln (L - 1) X := by
  apply Nat.eq_of_testBit_eq; intro i
  show (X >>> (32 * (L - 1))).testBit i = ((X >>> (32 * (L - 1))) &&& F).testBit i
  rw [Nat.testBit_and, F_bit]
  by_cases hi : i < 32
  · simp [hi]
  · simp only [hi, decide_false, Bool.and_false]
    have h1 := congrArg (fun z => z.testBit (i % 32)) (h (L - 1 + i / 32) (by omega))
    simp only [Nat.zero_testBit] at h1
    have h2 : ((X >>> (32 * (L - 1 + i / 32))) &&& F).testBit (i % 32) = false := h1
    rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight, decide_eq_true (Nat.mod_lt _ (by decide)), Bool.and_true] at h2
    rw [Nat.testBit_shiftRight, show 32 * (L - 1) + i = 32 * (L - 1 + i / 32) + i % 32 by omega]; exact h2
theorem ln_0 (X : ℕ) : Nat.land X F = ln 0 X := rfl

/-! ## The words of a path as one number, 48 bits for each slot -/
def dcd (N e : ℕ) : ℕ := if e % 2 = 0 then N / 2 ^ (48 * (e / 2) + 16) % 2 ^ 32 else Nat.land (N / 2 ^ (48 * (e / 2)) % 2 ^ 16) 0xfffe
structure Wd (i N : ℕ) (a : ℕ → ℕ) : Prop where
  lt : N < 2 ^ (48 * i)
  eq : ∀ e, a e = dcd N e

theorem Wd.step {i N t e : ℕ} {a : ℕ → ℕ} (h : Wd i N a) (ht : t < 2 ^ 16) (he : e < 2 ^ 32) :
    Wd (i + 1) (Nat.lor (Nat.lor N (Nat.shiftLeft t (Nat.mul 48 i))) (Nat.shiftLeft e (Nat.add 16 (Nat.mul 48 i)))) (fun d => if d = 2 * i + 1 then Nat.land t 0xfffe else if d = 2 * i then e else a d) := by
  have hN : Nat.lor (Nat.lor N (Nat.shiftLeft t (Nat.mul 48 i))) (Nat.shiftLeft e (Nat.add 16 (Nat.mul 48 i))) = N + 2 ^ (48 * i) * (t + 2 ^ 16 * e) := by
    have h1 : Nat.lor N (Nat.shiftLeft t (Nat.mul 48 i)) = N + 2 ^ (48 * i) * t := by
      show N ||| t <<< (48 * i) = _
      rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt h.lt, Nat.shiftLeft_eq]; ring
    have h2 : N + 2 ^ (48 * i) * t < 2 ^ (16 + 48 * i) := by
      have h3 : 2 ^ (16 + 48 * i) = 2 ^ (48 * i) * 2 ^ 16 := by rw [Nat.add_comm, pow_add]
      have h4 : 2 ^ (48 * i) * (t + 1) ≤ 2 ^ (48 * i) * 2 ^ 16 := Nat.mul_le_mul_left _ ht
      have h5 := h.lt
      rw [h3]; rw [Nat.mul_add, Nat.mul_one] at h4; omega
    rw [h1]
    show (N + 2 ^ (48 * i) * t) ||| e <<< (16 + 48 * i) = _
    rw [Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt h2, Nat.shiftLeft_eq, pow_add]; ring
  rw [hN]
  have hte : t + 2 ^ 16 * e < 2 ^ 48 := by omega
  refine ⟨?_, fun d => ?_⟩
  · have h3 : 2 ^ (48 * (i + 1)) = 2 ^ (48 * i) * 2 ^ 48 := by rw [Nat.mul_add, pow_add]
    have h4 : 2 ^ (48 * i) * (t + 2 ^ 16 * e + 1) ≤ 2 ^ (48 * i) * 2 ^ 48 := Nat.mul_le_mul_left _ hte
    have h5 := h.lt
    rw [h3]; rw [Nat.mul_add, Nat.mul_one] at h4; omega
  · generalize hM : t + 2 ^ 16 * e = M at *
    have key : ∀ j, (N + 2 ^ (48 * i) * M) / 2 ^ (48 * j) % 2 ^ 48 = if j = i then M else N / 2 ^ (48 * j) % 2 ^ 48 := fun j => by
      rcases lt_trichotomy j i with hj | hj | hj
      · rw [if_neg (by omega)]
        have h6 : 2 ^ (48 * i) = 2 ^ (48 * j) * (2 ^ 48 * 2 ^ (48 * (i - j - 1))) := by rw [← pow_add, ← pow_add]; congr 1; omega
        rw [h6, Nat.mul_assoc, Nat.add_mul_div_left _ _ (by positivity), Nat.mul_assoc, Nat.add_mul_mod_self_left]
      · rw [if_pos hj, hj, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h.lt, Nat.zero_add, Nat.mod_eq_of_lt hte]
      · rw [if_neg (by omega)]
        have h7 : N + 2 ^ (48 * i) * M < 2 ^ (48 * j) := by
          have h3 : 2 ^ (48 * j) = 2 ^ (48 * i) * 2 ^ 48 * 2 ^ (48 * (j - i - 1)) := by rw [← pow_add, ← pow_add]; congr 1; omega
          have h4 : 2 ^ (48 * i) * (M + 1) ≤ 2 ^ (48 * i) * 2 ^ 48 := Nat.mul_le_mul_left _ hte
          have h8 : 2 ^ (48 * i) * 2 ^ 48 * 1 ≤ 2 ^ (48 * i) * 2 ^ 48 * 2 ^ (48 * (j - i - 1)) := Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
          have h5 := h.lt
          rw [h3]; rw [Nat.mul_add, Nat.mul_one] at h4; omega
        have h8 : N < 2 ^ (48 * j) := lt_of_le_of_lt (Nat.le_add_right _ _) h7
        rw [Nat.div_eq_of_lt h7, Nat.div_eq_of_lt h8]
    have hlo : ∀ X j : ℕ, X / 2 ^ (48 * j) % 2 ^ 16 = X / 2 ^ (48 * j) % 2 ^ 48 % 2 ^ 16 := fun X j => by omega
    have hhi : ∀ X j : ℕ, X / 2 ^ (48 * j + 16) % 2 ^ 32 = X / 2 ^ (48 * j) % 2 ^ 48 / 2 ^ 16 := fun X j => by
      rw [pow_add, ← Nat.div_div_eq_div_mul]; omega
    show (if d = 2 * i + 1 then _ else if d = 2 * i then _ else a d) = _
    rw [h.eq d]
    unfold dcd
    rw [hlo N, hhi N, hlo (N + 2 ^ (48 * i) * M), hhi (N + 2 ^ (48 * i) * M), key]
    by_cases h1 : d = 2 * i + 1
    · have e1 : d / 2 = i := by omega
      have e2 : ¬ d % 2 = 0 := by omega
      have e3 : M % 2 ^ 16 = t := by omega
      rw [if_pos h1, if_neg e2, if_pos e1, e3]
    · by_cases h2 : d = 2 * i
      · have e1 : d / 2 = i := by omega
        have e2 : d % 2 = 0 := by omega
        have e3 : M / 2 ^ 16 = e := by omega
        rw [if_neg h1, if_pos h2, if_pos e2, if_pos e1, e3]
      · have e1 : ¬ d / 2 = i := by omega
        rw [if_neg h1, if_neg h2, if_neg e1]

/-! ## Rows of labels that do not occur -/
structure Cx (s : St) : Prop where
  g0 : s.g 0 = 0xfffffffe
  row : ∀ i, s.u.testBit i = false → s.q i = 0 ∧ s.t i = 0 ∧ ∀ b, s.p b i = 0

theorem upd_Cx {K : Cas} {d w : ℕ} {s : St} (h : Cx s) (hl : Loc K d s w) : Cx ((rul K).upd d s w) := by
  unfold Rules.upd
  by_cases hd : d % 2 = 0
  · simp only [rul, hd, if_true]
    split_ifs <;> exact ⟨h.g0, h.row⟩
  · simp only [rul, hd, if_false]
    split_ifs with hw
    · simp only [Loc, hd, if_false] at hl
      obtain ⟨h1, h2, _, _, _, h3, h4⟩ := hl hw
      have ux : s.u.testBit (w / 2 % 32) = true := hset_sub 1 s _ _ h3
      have uy : s.u.testBit (w / 64 % 32) = true := hset_sub 1 s _ _ h4
      refine ⟨rfl, fun i hi => ?_⟩
      have hi' : (s.u ||| set1 (w / 2048 % 32)).testBit i = false := hi
      rw [Nat.testBit_or, Bool.or_eq_false_iff] at hi'
      obtain ⟨r1, r2, r3⟩ := h.row i hi'.1
      have dx : ¬ (w / 2 % 32 ≠ 0 ∧ i = w / 2 % 32) := by rintro ⟨_, h5⟩; rw [h5, ux] at hi'; exact absurd hi'.1 (by decide)
      have dy : ¬ (w / 64 % 32 ≠ 0 ∧ i = w / 64 % 32) := by rintro ⟨_, h5⟩; rw [h5, uy] at hi'; exact absurd hi'.1 (by decide)
      have dc : ¬ (w / 2048 % 32 ≠ 0 ∧ i = w / 2048 % 32) := fun h5 => by
        have := (set1_bit _ _).mpr h5; rw [hi'.2] at this; exact absurd this (by decide)
      have hr : ∀ (b : Bool) (a c : ℕ), a = 0 → c = 0 → (Bool.rec (motive := fun _ => ℕ) a c b : ℕ) = 0 := fun b a c h1 h2 => by cases b <;> assumption
      refine ⟨hr _ _ _ ?_ r1, hr _ _ _ ?_ r2, fun b => hr _ _ _ ?_ (r3 b)⟩
      · simp only [sp_dead' dx, sp_dead' dy, sp_dead'' dc, z_land, lor_z]; exact r1
      · simp only [sp_dead' dx, sp_dead' dy, sp_dead'' dc, z_land, lor_z]; exact r2
      · simp only [sp_dead' dx, sp_dead' dy, sp_dead'' dc, z_land, lor_z]; exact r3 b
    · exact ⟨h.g0, h.row⟩

/-! ## One slot -/

/-- what is known of all lanes before the slot `i` -/
structure Rn (K : Cas) (root : St) (L v w i : ℕ) (P : ℕ → ℕ → ℕ) (r : Rs) : Prop where
  inv : Inv K root L v w P (2 * i) r
  cm : Cm r.s
  nb : ∀ d k, ln k (r.s.n d) ≤ 32
  cx : ∀ l, l < L → Cx (r.s.ln l)
  pf : Wd i r.pf (P 0)
  pl : Wd i r.pl (P (L - 1))

/-- the two halves with the words `E`, `T` -/
def mid5 (O : ℕ) (K : Cas) (r3 : Rs) (E ev : ℕ) : Rs := { ev5 O K r3 E ev with s := pass O K (ev5 O K r3 E ev).s (ev5 O K r3 E ev).s.n }
def slt (U O : ℕ) (K : Cas) (r3 : Rs) (E ev T : ℕ) : Rs :=
  let r5 := evT U O K (mid5 O K r3 E ev) T
  { r5 with s := cnt O r5.s }

/-- the changes at the beginning of a slot -/
structure Pre (O : ℕ) (K : Cas) (i L : ℕ) (r r3 : Rs) (E T0 : ℕ) : Prop where
  s : r3.s = cnt O (pass O K r.s r.s.n)
  v : r3.v = r.v
  w : r3.w = r.w
  e1 : r3.e1 = r.e1
  e2 : r3.e2 = r.e2
  k : r3.k = r.k
  pf : r3.pf = Nat.lor (Nat.lor r.pf (Nat.shiftLeft (Nat.land T0 F) (Nat.mul 48 i))) (Nat.shiftLeft (Nat.land E F) (Nat.add 16 (Nat.mul 48 i)))
  pl : r3.pl = Nat.lor (Nat.lor r.pl (Nat.shiftLeft (top L T0) (Nat.mul 48 i))) (Nat.shiftLeft (top L E) (Nat.add 16 (Nat.mul 48 i)))

theorem ev5_zero (O : ℕ) (K : Cas) (r : Rs) : ev5 O K r 0 0 = r := by
  have h1 : spf O (nat_lit 0) 0 = 0 := by show Nat.mul F (Nat.land (0 >>> 0) O) = 0; rw [Nat.zero_shiftRight, z_land]; rfl
  have h2 : ev4 O K r 0 = r := by unfold ev4; rw [h1]; rfl
  have h3 : evG O 0 0 = 0 := z_land _
  unfold ev5; rw [h3, h2]; rfl

/-- The words of a slot, whatever the data are. -/
theorem slot_eq (I m : ℕ) (D : Dat) (i : ℕ) (hL : 0 < L) : ∃ (r3 : Rs) (E ev T0 U : ℕ), slot (ones L) I L m K D i r = slt U (ones L) K r3 E ev (Nat.land T0 (Nat.mul 0xfffe (ones L))) ∧
    Pre (ones L) K i L r r3 E T0 ∧ U < 2 ^ 32 ∧ EvOk L E ev ∧ (∀ k, ln k T0 < 2 ^ 16) ∧ ∀ k, L ≤ k → ln k T0 = 0 := by
  let act := gt (ones L) (Nat.land (Nat.shiftRight D.hd (nat_lit 6)) (Nat.mul (nat_lit 63) (ones L))) i
  let ch := Nat.land act (no (ones L) (gt (ones L) (Nat.land D.hd (Nat.mul (nat_lit 63) (ones L))) i))
  let ra := pre (ones L) m (Nat.land ch (ones L))
  let Y := net (ones L) (Nat.sub I (Nat.land (Nat.shiftRight ra (nat_lit 1)) (Nat.mul LOW (ones L)))) m (Nat.land (Nat.shiftRight D.tr (Nat.mul (nat_lit 16) r.a)) (Nat.mul F (ones L)))
  let od := spf (ones L) (nat_lit 0) ra
  let T0 := Nat.land (Nat.lor (Nat.land Y (no (ones L) od)) (Nat.land (Nat.shiftRight Y (nat_lit 16)) od)) (Nat.land act (Nat.mul (nat_lit 0xffff) (ones L)))
  let ev := spf (ones L) (nat_lit 0) T0
  let na := Nat.add (Nat.add r.a (nat_lit 1)) (top L ra)
  let r1 : Rs := { r with s := cnt (ones L) (pass (ones L) K r.s r.s.n), a := Nat.add na (Nat.land na (nat_lit 1)), pf := Nat.lor r.pf (Nat.shiftLeft (Nat.land T0 F) (Nat.mul (nat_lit 48) i)), pl := Nat.lor r.pl (Nat.shiftLeft (top L T0) (Nat.mul (nat_lit 48) i)) }
  let rb := pre (ones L) m (Nat.land (Nat.land ch ev) (ones L))
  let E := Nat.land (net (ones L) (Nat.sub (Nat.add I (ones L)) rb) m (Nat.land (Nat.shiftRight D.ev (Nat.mul (nat_lit 32) r.b)) (Nat.mul F (ones L)))) ev
  let r3 : Rs := { r1 with b := Nat.add r.b (top L rb), pf := Nat.lor r1.pf (Nat.shiftLeft (Nat.land E F) (Nat.add (nat_lit 16) (Nat.mul (nat_lit 48) i))), pl := Nat.lor r1.pl (Nat.shiftLeft (top L E) (Nat.add (nat_lit 16) (Nat.mul (nat_lit 48) i))) }
  let U := Nat.land (Nat.shiftRight D.us (Nat.mul (nat_lit 32) i)) F
  have e : slot (ones L) I L m K D i r =
      (let r2 := ite0 ev r1 (ev5 (ones L) K r3 E ev)
       let r5 := evT U (ones L) K { r2 with s := pass (ones L) K r2.s r2.s.n } (Nat.land T0 (Nat.mul 0xfffe (ones L)))
       { r5 with s := cnt (ones L) r5.s }) := rfl
  have hU : U < 2 ^ 32 := land_lt_right (by decide)
  have hT : ∀ k, ln k T0 < 2 ^ 16 := fun k => by
    rcases Nat.lt_or_ge k L with hk | hk
    · have h1 : ln k (Nat.mul (nat_lit 0xffff) (ones L)) = 0xffff := ln_con hk (by decide)
      show ln k (Nat.land _ (Nat.land act (Nat.mul (nat_lit 0xffff) (ones L)))) < _
      rw [ln_land, ln_land, h1]; exact land_lt_right (land_lt_right (by decide))
    · have h1 : ln k (Nat.mul (nat_lit 0xffff) (ones L)) = 0 := ln_high (con_lt (by decide) L) hk
      show ln k (Nat.land _ (Nat.land act (Nat.mul (nat_lit 0xffff) (ones L)))) < _
      rw [ln_land, ln_land, h1, land_z, land_z]; decide
  have hT' : ∀ k, L ≤ k → ln k T0 = 0 := fun k hk => by
    have h1 : ln k (Nat.mul (nat_lit 0xffff) (ones L)) = 0 := ln_high (con_lt (by decide) L) hk
    show ln k (Nat.land _ (Nat.land act (Nat.mul (nat_lit 0xffff) (ones L)))) = _
    rw [ln_land, ln_land, h1, land_z, land_z]
  rcases ite0_or ev r1 (ev5 (ones L) K r3 E ev) with ⟨h1, h2⟩ | h2
  · refine ⟨r1, 0, 0, T0, U, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩, hU, ⟨fun k _ => Or.inl ln_zero, fun k _ => ln_zero, fun k => ?_⟩, hT, hT'⟩
    · rw [e, h2]; unfold slt mid5; rw [ev5_zero]
    · have : ∀ s, Nat.shiftLeft (Nat.land 0 F) s = 0 := fun s => by rw [z_land]; exact Nat.zero_shiftLeft s
      rw [this, lor_z]
    · have : ∀ s, Nat.shiftLeft (top L 0) s = 0 := fun s => by
        have h3 : top L 0 = 0 := Nat.zero_shiftRight _
        rw [h3]; exact Nat.zero_shiftLeft s
      rw [this, lor_z]
    · rw [ln_zero]; rfl
  · refine ⟨r3, E, ev, T0, U, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, hU, ⟨fun k hk => ?_, fun k hk => ?_, fun k => ?_⟩, hT, hT'⟩
    · rw [e, h2]; rfl
    · show Fg (ln k (spf (ones L) (nat_lit 0) T0))
      rw [ln_sp hk (by decide), spf_fl]
      by_cases h3 : (ln k T0).testBit 0 = true
      · exact Or.inr (fl_F.mpr h3)
      · exact Or.inl (fl_zero.mpr h3)
    · exact ln_high (mulF_low _ L) hk
    · show Nat.land (ln k (Nat.land _ ev)) (ln k ev) = ln k (Nat.land _ ev)
      rw [ln_land]
      show (_ &&& ln k ev) &&& ln k ev = _ &&& ln k ev
      rw [Nat.and_assoc, Nat.and_self]

/-! ## Errors stay -/
structure Le' (r r' : Rs) : Prop where
  e1 : ∀ b, r.e1.testBit b = true → r'.e1.testBit b = true
  e2 : ∀ b, r.e2.testBit b = true → r'.e2.testBit b = true
  u : ∀ b, r.s.u.testBit b = true → r'.s.u.testBit b = true
theorem Le'.refl (r : Rs) : Le' r r := ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem Le'.trans {a b c : Rs} (h : Le' a b) (k : Le' b c) : Le' a c := ⟨fun i h1 => k.e1 i (h.e1 i h1), fun i h1 => k.e2 i (h.e2 i h1), fun i h1 => k.u i (h.u i h1)⟩
theorem lor_bit (a c b : ℕ) (h : a.testBit b = true) : (Nat.lor a c).testBit b = true := by
  show (a ||| c).testBit b = true; rw [Nat.testBit_or, h, Bool.true_or]
theorem ln_sub {X Y : ℕ} (h : ∀ b, X.testBit b = true → Y.testBit b = true) (l i : ℕ) (h1 : (ln l X).testBit i = true) : (ln l Y).testBit i = true := by
  have h2 : ((X >>> (32 * l)) &&& F).testBit i = true := h1
  show ((Y >>> (32 * l)) &&& F).testBit i = true
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true] at h2 ⊢
  exact ⟨h _ h2.1, h2.2⟩
theorem Fin'.of_le {v n : ℕ} {r r' : Rs} (h : Le' r r') (f : Fin' L v n r') : Fin' L v n r := by
  have z : ∀ {X Y : ℕ}, (∀ b, X.testBit b = true → Y.testBit b = true) → ∀ l, ln l Y = 0 → ln l X = 0 := fun h l h1 => by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    by_contra h2; rw [Bool.not_eq_false] at h2
    have := ln_sub h l i h2; rw [h1, Nat.zero_testBit] at this; exact absurd this (by decide)
  exact ⟨fun l hl => z h.e1 l (f.e1 l hl), fun l hl ho => z h.e2 l (f.e2 l hl ho), fun l hl i hi => f.u l hl i (ln_sub h.u l i hi)⟩

theorem le_T (U O : ℕ) (K : Cas) (r : Rs) (T : ℕ) : Le' r (evT U O K r T) := ⟨fun _ => lor_bit _ _ _, fun _ => lor_bit _ _ _, fun _ => lor_bit _ _ _⟩
theorem le_4 (O : ℕ) (K : Cas) (r : Rs) (E : ℕ) : Le' r (ev4 O K r E) := by
  unfold ev4
  rcases ite0_or (spf O (nat_lit 0) E) r (evF O K r (evE O E) (spf O (nat_lit 0) E)) with ⟨_, h⟩ | h <;> rw [h]
  · exact Le'.refl r
  · exact ⟨fun _ => lor_bit _ _ _, fun _ => lor_bit _ _ _, fun _ h => h⟩
theorem le_5 (O : ℕ) (K : Cas) (r : Rs) (E ev : ℕ) : Le' r (ev5 O K r E ev) := by
  unfold ev5
  rcases ite0_or (evG O E ev) (ev4 O K r E) (evH O K.n (ev4 O K r E) E (evG O E ev)) with ⟨_, h⟩ | h <;> rw [h]
  · exact le_4 _ _ _ _
  · exact (le_4 _ _ _ _).trans ⟨fun _ => lor_bit _ _ _, fun _ => lor_bit _ _ _, fun _ h => h⟩
theorem pf_4 (O : ℕ) (K : Cas) (r : Rs) (E : ℕ) : (ev4 O K r E).pf = r.pf ∧ (ev4 O K r E).pl = r.pl := by
  unfold ev4
  rcases ite0_or (spf O (nat_lit 0) E) r (evF O K r (evE O E) (spf O (nat_lit 0) E)) with ⟨_, h⟩ | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
theorem pf_5 (O : ℕ) (K : Cas) (r : Rs) (E ev : ℕ) : (ev5 O K r E ev).pf = r.pf ∧ (ev5 O K r E ev).pl = r.pl := by
  unfold ev5
  rcases ite0_or (evG O E ev) (ev4 O K r E) (evH O K.n (ev4 O K r E) E (evG O E ev)) with ⟨_, h⟩ | h <;> rw [h]
  · exact pf_4 _ _ _ _
  · exact pf_4 _ _ _ _

theorem slot_le (I m : ℕ) (D : Dat) (i : ℕ) (hL : 0 < L) : Le' r (slot (ones L) I L m K D i r) := by
  obtain ⟨r3, E, ev, T0, U, e, p, _⟩ := slot_eq (K := K) (r := r) I m D i hL
  rw [e]
  refine Le'.trans (b := r3) ⟨fun b h => by rw [p.e1]; exact h, fun b h => by rw [p.e2]; exact h, fun b h => by rw [p.s]; exact h⟩ ?_
  refine (le_5 (ones L) K r3 E ev).trans ?_
  have h1 : Le' (mid5 (ones L) K r3 E ev) (slt U (ones L) K r3 E ev (Nat.land T0 (Nat.mul 0xfffe (ones L)))) := by
    have h2 := le_T U (ones L) K (mid5 (ones L) K r3 E ev) (Nat.land T0 (Nat.mul 0xfffe (ones L)))
    exact ⟨h2.e1, h2.e2, h2.u⟩
  exact Le'.trans (b := mid5 (ones L) K r3 E ev) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ h1

/-- the case of a slot: `K0` with other rows -/
structure CaOk (K K0 : Cas) : Prop where
  n : K.n ≤ 32
  eq : K = ⟨K.n, K0.all, K0.nd⟩
  all : Fr K0.all
theorem CaOk.a {K K0 : Cas} (h : CaOk K K0) : K.all < 2 ^ 32 ∧ K.all.testBit 0 = false := by rw [h.eq]; exact h.all

/-- **One slot.** -/
theorem slot_Rn {K0 : Cas} {root : St} {v w i : ℕ} {P : ℕ → ℕ → ℕ} (hL : 0 < L) (hK : CaOk K K0) (h : Rn K0 root L v w i P r) (I m : ℕ) (D : Dat)
    (hfin : Fin' L v K.n (slot (ones L) I L m K D i r)) : ∃ P', Rn K0 root L v w (i + 1) P' (slot (ones L) I L m K D i r) := by
  obtain ⟨r3, E, ev, T0, U, e, p, hU, hv, hT0, hT0'⟩ := slot_eq (K := K) (r := r) I m D i hL
  rw [e] at hfin ⊢
  have hT : TrOk L (Nat.land T0 (Nat.mul 0xfffe (ones L))) := by
    refine ⟨fun k => by rw [ln_land]; exact land_lt_left (hT0 k), fun k => ?_⟩
    rw [ln_land]
    rcases Nat.lt_or_ge k L with hk | hk
    · rw [show ln k (Nat.mul 0xfffe (ones L)) = 0xfffe from ln_con hk (by decide)]
      show (ln k T0 &&& 0xfffe).testBit 0 = false
      rw [Nat.testBit_and, show (0xfffe : ℕ).testBit 0 = false by decide, Bool.and_false]
    · rw [hT0' k hk, z_land]; exact Nat.zero_testBit _
  have hcm : Cm r3.s := by rw [p.s]; exact (h.cm.pass _ _ _).cnt _
  have hn : ∀ d k, ln k (r3.s.n d) ≤ 99 := fun d k => by rw [p.s]; exact (pop_le _ k).trans (by decide)
  have hs : ∀ l, l < L → r3.s.ln l = beg K0 (r.s.ln l) := fun l hl => by
    rw [p.s, cnt_ln hl, pass_ln hl K fun d k => (h.nb d k).trans (by decide), hK.eq]; rfl
  have f2 : Fin' L v K.n (evT U (ones L) K (mid5 (ones L) K r3 E ev) (Nat.land T0 (Nat.mul 0xfffe (ones L)))) := ⟨hfin.e1, hfin.e2, hfin.u⟩
  have f1 : Fin' L v K.n (ev5 (ones L) K r3 E ev) :=
    Fin'.of_le (Le'.trans (b := mid5 (ones L) K r3 E ev) ⟨fun _ h => h, fun _ h => h, fun _ h => h⟩ (le_T U (ones L) K _ _)) f2
  have hfg : ∀ {P : ℕ → ℕ → ℕ} {d : ℕ} {r : Rs}, Inv K0 root L v w P d r → ∀ l, l + 1 < L → Fg (ln l r.v) := fun h l hl => by
    rw [h.vv l hl]; split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have g1 : Stg K0 L v (2 * i) (fun l => ln l E) r (mid5 (ones L) K r3 E ev) := (ev_Stg (d := 2 * i) (r := r) (by omega) hK.n hK.eq hv hcm hn hs p.v p.w p.k (hfg h.inv) f1).1
  have I1 : Inv K0 root L v w (ext P (2 * i) fun l => ln l E) (2 * i + 1) (mid5 (ones L) K r3 E ev) := h.inv.step g1 hL
  have cx1 : ∀ l, l < L → Cx ((mid5 (ones L) K r3 E ev).s.ln l) := fun l hl => by
    have := g1.st l hl
    rw [this]; exact upd_Cx (h.cx l hl) (g1.loc l hl)
  have g2 := evT_Stg (r := mid5 (ones L) K r3 E ev) (d := 2 * i + 1) (v := v) (by omega) hK.n hK.eq hK.a.1 hK.a.2 hU hT ((ev5_SH (L := L) hK.n hv hcm hn).cm.pass _ _ _) (fun l hl => (cx1 l hl).g0) (hfg I1) f2
  have I2 := I1.step g2.1 hL
  have hE0 : ∀ k, L ≤ k → ln k E = 0 := fun k hk => by rw [← hv.sub k, hv.z k hk, land_z]
  have wd : ∀ {N l : ℕ}, l < L → Wd i N (P l) → Wd (i + 1) (Nat.lor (Nat.lor N (Nat.shiftLeft (ln l T0) (Nat.mul 48 i))) (Nat.shiftLeft (ln l E) (Nat.add 16 (Nat.mul 48 i))))
      (ext (ext P (2 * i) fun l => ln l E) (2 * i + 1) (fun l => ln l (Nat.land T0 (Nat.mul 0xfffe (ones L)))) l) := fun {N l} hl hw => by
    have h1 := hw.step (hT0 l) (ln_lt l E)
    refine ⟨h1.lt, fun d => ?_⟩
    rw [← h1.eq d]
    unfold ext
    beta_reduce
    rw [ln_land, show ln l (Nat.mul 0xfffe (ones L)) = 0xfffe from ln_con hl (by decide)]
  refine ⟨_, I2, ?_, fun d k => pop_le _ k, fun l hl => ?_, ?_, ?_⟩
  · exact g2.2.2.cnt L
  · have h1 := g2.1.st l hl
    have h2 := upd_Cx (cx1 l hl) (g2.1.loc l hl)
    exact h1 ▸ h2
  · show Wd (i + 1) (ev5 (ones L) K r3 E ev).pf _
    rw [(pf_5 _ _ _ _ _).1, p.pf]; exact wd hL h.pf
  · show Wd (i + 1) (ev5 (ones L) K r3 E ev).pl _
    rw [(pf_5 _ _ _ _ _).2, p.pl, ln_top hT0' hL, ln_top hE0 hL]; exact wd (by omega) h.pl

theorem run_le (I m : ℕ) (D : Dat) (s0 : ℕ) (hL : 0 < L) : ∀ n, Le' r (run (ones L) I L m K D s0 n r)
  | 0 => Le'.refl r
  | n + 1 => (run_le I m D s0 hL n).trans (slot_le I m D (Nat.add s0 n) hL)

/-- **A run of slots.** -/
theorem run_Rn {K0 : Cas} {root : St} {v w s0 : ℕ} {P : ℕ → ℕ → ℕ} (hL : 0 < L) (hK : CaOk K K0) (h : Rn K0 root L v w s0 P r) (I m : ℕ) (D : Dat) :
    ∀ n, Fin' L v K.n (run (ones L) I L m K D s0 n r) → ∃ P', Rn K0 root L v w (s0 + n) P' (run (ones L) I L m K D s0 n r)
  | 0, _ => ⟨P, h⟩
  | n + 1, hf => by
    obtain ⟨P1, h1⟩ := run_Rn hL hK h I m D n (hf.of_le (slot_le I m D (Nat.add s0 n) hL))
    exact slot_Rn hL hK h1 I m D hf

end Tammes.Lane.B
