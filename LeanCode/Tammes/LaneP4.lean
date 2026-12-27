import Tammes.LaneP3
import Tammes.LaneR11

/-! # Prices, last part: the steps, the sum, the comparison with the budget -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L j : ℕ}

theorem zero_land' (a : ℕ) : Nat.land 0 a = 0 := Nat.zero_and a
theorem lor_zero' (a : ℕ) : Nat.lor a 0 = a := Nat.or_zero a
theorem zero_lor' (a : ℕ) : Nat.lor 0 a = a := Nat.zero_or a

/-! ## Which stars a lane has -/
def acG (O hs k : ℕ) : ℕ := gt O (Nat.land (Nat.shiftRight hs 5) (Nat.mul 31 O)) k
theorem gt_off {x c : ℕ} (h : x ≤ 31) (hc : 31 ≤ c) : gt 1 x c = 0 := by
  show spf 1 31 (Nat.add x (Nat.mul (Nat.sub LOW c) 1)) = 0
  rw [spf_fl, fl_zero]
  have h1 : Nat.add x (Nat.mul (Nat.sub LOW c) 1) < 2 ^ 31 := by
    have h2 : LOW = 2 ^ 31 - 1 := LOW_eq
    have h3 : Nat.add x (Nat.mul (Nat.sub LOW c) 1) = x + (LOW - c) := congrArg (x + ·) (Nat.mul_one _)
    rw [h3, h2]; omega
  rw [Nat.testBit_lt_two_pow h1]; decide
theorem acG_fg (hj : j < L) (hs k : ℕ) : Fg (ln j (acG (ones L) hs k)) := gt_fg _ _ hj
theorem acG_off (hs : ℕ) {k : ℕ} (hk : 31 ≤ k) (i : ℕ) : ln i (acG (ones L) hs k) = 0 := by
  rcases Nat.lt_or_ge i L with hi | hi
  · have hx : ∀ i, ln i (Nat.land (Nat.shiftRight hs 5) (Nat.mul 31 (ones L))) ≤ 31 := fun i => by
      rw [ln_land]; exact le_trans Nat.and_le_right (con_le (by decide) i L)
    unfold acG
    rw [ln_gt k hi fun i => (hx i).trans (by decide)]
    exact gt_off (hx i) hk
  · exact ln_high (mulF_low _ L) hi

/-! ## The entry of the list of pairs -/
def gG (O C m a X : ℕ) : ℕ := net O C m (Nat.land (Nat.shiftRight X (Nat.mul 32 (Nat.succ a))) (Nat.mul F O))
theorem cs_shr (a : ℕ) : Cs fun X => Nat.shiftRight X (Nat.mul 32 a) := fun l => Or.inl ⟨_, fun X => CAP.Lanes.slot_shr 32 X a l⟩
theorem cs_gG (C m a : ℕ) : Cs (gG (ones L) C m a) := (cs_net C L m).comp ((Cs.mask (ms_all L)).comp (cs_shr _))
theorem ln_far {X i : ℕ} (h : X ≤ i) : ln i X = 0 :=
  ln_high (L := i) (lt_of_le_of_lt h (lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))) le_rfl
theorem mv_src {x y : Tr} (h : Mv x y) {g : ℕ → ℕ} (hg : Cs g) (j : ℕ) : ∃ i, ln j (g y.a) = ln i x.a ∧ ln j (g y.b) = ln i x.b ∧ ln j (g y.c) = ln i x.c := by
  obtain ⟨f, hf, rfl⟩ := h
  rcases (hg.comp hf) j with ⟨k, hk⟩ | hk
  · refine ⟨k, ?_, ?_, ?_⟩ <;> rw [ln_slot, ln_slot] <;> exact hk _
  · exact ⟨x.a + x.b + x.c, (ln_slot _ _).trans ((hk x.a).trans (ln_far (by omega)).symm), (ln_slot _ _).trans ((hk x.b).trans (ln_far (by omega)).symm),
      (ln_slot _ _).trans ((hk x.c).trans (ln_far (by omega)).symm)⟩

/-! ## The steps -/
theorem star_eqG (O : ℕ) (K : Cas) (rs : ℕ) (s : St) (S : Sd) (I L' m c0 c1 : ℕ) (P : Tr) (k : ℕ) (z : Ss) : ∃ Y C a, star O K rs s S I L' m c0 c1 P k z =
    starC O K rs s (acG O S.hs k) c0 (Nat.land Y (Nat.land (acG O S.hs k) (Nat.mul 0xffff O))) (gG O C m z.a P.a)
      (Nat.lor (Nat.land (gG O C m z.a P.b) (no O c1)) (Nat.land (gG O C m z.a P.c) c1)) z a := ⟨_, _, _, rfl⟩

/-- the numbers of a lane -/
def Ssl (j : ℕ) (z : Ss) : Ss := ⟨0, ln j z.e, ln j z.seen, ln j z.sum⟩
/-- the number of the condition of a lane -/
def cnd (x : ℕ) : ℕ := (if x.testBit 10 = true then 1 else 0) + (if x.testBit 11 = true then 2 else 0)
theorem cnd_lt (x : ℕ) : cnd x < 4 := by unfold cnd; split_ifs <;> decide
theorem cnd0 (x : ℕ) : (if (cnd x).testBit 0 then F else 0) = fl (x.testBit 10 = true) := by
  unfold cnd fl; by_cases h : x.testBit 10 = true <;> by_cases k : x.testBit 11 = true <;> simp only [h, k, if_true, if_false] <;> decide
theorem cnd1 (x : ℕ) : (cnd x).testBit 1 = x.testBit 11 := by
  unfold cnd; by_cases h : x.testBit 10 = true <;> by_cases k : x.testBit 11 = true <;> simp only [h, k, if_true, if_false] <;> decide

theorem star_step {K : Cas} (hK : K.n ≤ 32) {s : St} (cl : Cm s) (hj : j < L) (rs : ℕ) (d : Tr) (S : Sd) (I L' m k : ℕ) (z : Ss)
    (hs : ∀ i, ln i z.sum + 0x7fff < 2 ^ 32) :
    let z' := star (ones L) K rs s S I L' m (spf (ones L) 10 S.hs) (spf (ones L) 11 S.hs) (pairs d S) k z
    (∀ i, ln i z'.sum ≤ ln i z.sum + 0x7fff) ∧ (31 ≤ k → ∀ i, ln i z'.sum = ln i z.sum) ∧
      (Ssl j z' = Ssl j z ∨ ∃ e : ℕ × ℕ, Ssl j z' = starC 1 K rs (s.ln j) F (if (cnd (ln j S.hs)).testBit 0 then F else 0) e.1 (ln e.2 d.a)
        (if (cnd (ln j S.hs)).testBit 1 then ln e.2 d.c else ln e.2 d.b) (Ssl j z) 0) := by
  intro z'
  obtain ⟨Y, C, a, e⟩ := star_eqG (ones L) K rs s S I L' m (spf (ones L) 10 S.hs) (spf (ones L) 11 S.hs) (pairs d S) k z
  have e' : z' = _ := e
  have hsum : ∀ i, ∃ V, ln i z'.sum = ln i z.sum + ln i (prG (ones L) (acG (ones L) S.hs k) (spf (ones L) 10 S.hs) V) := fun i => by
    rw [e', starC_eqG]
    exact ⟨_, ln_add fun q _ => lt_of_le_of_lt (Nat.add_le_add_left (prG_le _ _ _ q) _) (hs q)⟩
  refine ⟨fun i => ?_, fun hk i => ?_, ?_⟩
  · obtain ⟨V, h⟩ := hsum i; rw [h]; exact Nat.add_le_add_left (prG_le _ _ _ i) _
  · obtain ⟨V, h⟩ := hsum i; rw [h, prG_off _ _ i (acG_off S.hs hk i)]; rfl
  · have h1 : Ssl j z' = _ := (congrArg (Ssl j) e').trans (starC_ln hK cl hj rs _ _ _ _ _ z a fun i _ => hs i)
    rw [h1]
    rcases acG_fg hj S.hs k with h0 | h0
    · left
      rw [ln_land, ln_land, h0, zero_land', land_zero', starC_eqG]
      have h2 : oh 1 0 1 = 0 := by decide
      have h3 : ∀ c V, prG 1 0 c V = 0 := fun c V => by unfold prG; rw [zero_land', land_zero']
      rw [h2, h3, zero_land', lor_zero', lor_zero']; rfl
    · right
      obtain ⟨i, ha, hb, hc⟩ := mv_src (pairs_mv d S) (cs_gG (L := L) C m z.a) j
      generalize ln j (Nat.land Y (Nat.land (acG (ones L) S.hs k) (Nat.mul 0xffff (ones L)))) = w
      refine ⟨⟨w, i⟩, ?_⟩
      rw [h0, ha, cnd0, cnd1, ln_sp hj (show 10 < 32 by decide), spf_fl, ln_lor, ln_land, ln_land, hb, hc, ln_no hj, ln_sp hj (show 11 < 32 by decide), spf_fl, fl_no,
        land_fl (ln_lt _ _), land_fl (ln_lt _ _)]
      by_cases h : (ln j S.hs).testBit 11 = true
      · simp only [h, not_true, if_true, if_false, zero_lor']; rfl
      · simp only [h, Bool.false_eq_true, not_false_iff, if_true, if_false, lor_zero']; rfl

/-- **The sum of a lane is the sum of a list of stars** (one condition for the whole lane). -/
theorem star_all {K : Cas} (hK : K.n ≤ 32) {s : St} (cl : Cm s) (hj : j < L) (rs : ℕ) (d : Tr) (S : Sd) (I L' m : ℕ) : ∀ n : ℕ,
    let z : Ss := Nat.rec (motive := fun _ => Ss) ⟨0, 0, 0, 0⟩ (fun k z => star (ones L) K rs s S I L' m (spf (ones L) 10 S.hs) (spf (ones L) 11 S.hs) (pairs d S) k z) n
    (∀ i, ln i z.sum ≤ 0x7fff * min n 31) ∧ ∃ l, Ssl j z = foldS K rs (s.ln j) d (cnd (ln j S.hs)) l ⟨0, 0, 0, 0⟩
  | 0 => ⟨fun i => by show ln i 0 ≤ _; rw [ln_zero]; exact Nat.zero_le _, [], by show (⟨0, ln j 0, ln j 0, ln j 0⟩ : Ss) = ⟨0, 0, 0, 0⟩; rw [ln_zero]⟩
  | n + 1 => by
    obtain ⟨h1, l, h2⟩ := star_all hK cl hj rs d S I L' m n
    have h3 := star_step hK cl hj rs d S I L' m n _ fun i => lt_of_le_of_lt (Nat.add_le_add_right (h1 i) _) (by have : min n 31 ≤ 31 := Nat.min_le_right _ _; omega)
    obtain ⟨a1, a2, a3⟩ := h3
    refine ⟨fun i => ?_, ?_⟩
    · rcases Nat.lt_or_ge n 31 with hn | hn
      · have h5 := h1 i
        rw [Nat.min_eq_left (by omega : n ≤ 31)] at h5
        rw [Nat.min_eq_left (by omega : n + 1 ≤ 31)]
        refine le_trans (a1 i) (le_trans (Nat.add_le_add_right h5 _) ?_)
        omega
      · have h4 := a2 hn i; have h5 := h1 i
        rw [Nat.min_eq_right hn] at h5
        rw [Nat.min_eq_right (by omega : 31 ≤ n + 1)]; exact h4.le.trans h5
    · rcases a3 with h | ⟨e, h⟩
      · exact ⟨l, h.trans h2⟩
      · refine ⟨l ++ [e], h.trans ?_⟩
        rw [h2]; unfold foldS; rw [List.foldl_append]; rfl

/-- **No lane is above its budget** when no list of stars is. -/
theorem price_zero {K : Cas} (hK : K.n ≤ 32) {s : St} (hj : j < L) (cl : Cm s) {rs : ℕ} {B : ℕ → ℕ} {d : Tr} {S : Sd} {I L' m : ℕ}
    (he : ln j (price (ones L) K rs B d s S I L' m).a = 0)
    (h : ∀ c l, c < 4 → (foldS K rs (s.ln j) d c l ⟨0, 0, 0, 0⟩).e = 0 → gt 1 (foldS K rs (s.ln j) d c l ⟨0, 0, 0, 0⟩).sum (B c) = 0) :
    ln j (price (ones L) K rs B d s S I L' m).b = 0 := by
  obtain ⟨h1, l, h2⟩ := star_all hK cl hj rs d S I L' m S.n
  have h0 := h (cnd (ln j S.hs)) l (cnd_lt _)
  rw [← h2] at h0
  have h3 := h0 he
  have hg : ∀ c, ln j (gt (ones L) (price (ones L) K rs B d s S I L' m).c c) = gt 1 (ln j (price (ones L) K rs B d s S I L' m).c) c := fun c =>
    ln_gt c hj fun i => (h1 i).trans (le_trans (Nat.mul_le_mul_left _ (Nat.min_le_right _ _)) (by decide))
  have h4 : gt 1 (ln j (price (ones L) K rs B d s S I L' m).c) (B (cnd (ln j S.hs))) = 0 := h3
  show ln j (Nat.lor (Nat.land (no (ones L) (spf (ones L) 11 S.hs)) (Nat.lor (Nat.land (no (ones L) (spf (ones L) 10 S.hs)) (gt (ones L) (price (ones L) K rs B d s S I L' m).c (B 0))) (Nat.land (spf (ones L) 10 S.hs) (gt (ones L) (price (ones L) K rs B d s S I L' m).c (B 1)))))
    (Nat.land (spf (ones L) 11 S.hs) (Nat.lor (Nat.land (no (ones L) (spf (ones L) 10 S.hs)) (gt (ones L) (price (ones L) K rs B d s S I L' m).c (B 2))) (Nat.land (spf (ones L) 10 S.hs) (gt (ones L) (price (ones L) K rs B d s S I L' m).c (B 3)))))) = 0
  simp only [ln_lor, ln_land, ln_no hj, ln_sp hj (show 10 < 32 by decide), ln_sp hj (show 11 < 32 by decide), spf_fl, fl_no, hg]
  unfold cnd at h4
  by_cases p : (ln j S.hs).testBit 10 = true <;> by_cases q : (ln j S.hs).testBit 11 = true <;>
    simp only [p, q, Bool.false_eq_true, if_true, if_false, Nat.zero_add, Nat.add_zero, Nat.reduceAdd] at h4 <;>
    simp only [fl, p, q, Bool.false_eq_true, not_true, not_false_iff, if_true, if_false, zero_land', land_zero', lor_zero', zero_lor', h4]

end Tammes.Lane.B
#print axioms Tammes.Lane.B.price_zero
