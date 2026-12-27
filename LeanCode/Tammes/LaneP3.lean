import Tammes.LaneP2
import Tammes.LaneR9

/-! # Prices, third part: the lanes of the word that is compared and of the price -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L j : ℕ}

theorem tland (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and a b i
theorem tlor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or a b i
theorem tshr (a k i : ℕ) : (Nat.shiftRight a k).testBit i = a.testBit (k + i) := Nat.testBit_shiftRight a

/-- a constant in every lane; the lanes behind the end are 0 -/
theorem con_or {c : ℕ} (hc : c < 2 ^ 32) (k L : ℕ) : ln k (Nat.mul c (ones L)) = c ∨ ln k (Nat.mul c (ones L)) = 0 := by
  rcases Nat.lt_or_ge k L with h | h
  · exact Or.inl ((ln_con h hc).trans (Nat.mul_one c))
  · refine Or.inr ?_
    exact ln_high (con_lt hc _) h
theorem con_le {c : ℕ} (hc : c < 2 ^ 32) (k L : ℕ) : ln k (Nat.mul c (ones L)) ≤ c := by
  rcases con_or hc k L with h | h <;> rw [h]
  exact Nat.zero_le c

theorem kn_shr (Q k : ℕ) : ln k (Nat.shiftRight (knG (ones L) Q) 2) = Nat.shiftRight (ln k (knG (ones L) Q)) 2 := by
  refine ln_shr (by decide) fun i hi => ?_
  unfold knG
  rw [ln_land, tland]
  rcases con_or (show 0x124924 < 2 ^ 32 by decide) (k + 1) L with h | h
  · rw [h]
    have : ∀ i, i < 2 → Nat.testBit 0x124924 i = false := by decide
    rw [this i hi, Bool.and_false]
  · rw [h, Nat.zero_testBit, Bool.and_false]
theorem kn_lt (Q k : ℕ) : 7 * ln k (Nat.shiftRight (knG (ones L) Q) 2) < 2 ^ 21 := by
  rw [kn_shr]
  have h : ln k (knG (ones L) Q) ≤ 0x124924 := by
    unfold knG; rw [ln_land]; exact le_trans Nat.and_le_right (con_le (by decide) k L)
  have h2 : Nat.shiftRight (ln k (knG (ones L) Q)) 2 = ln k (knG (ones L) Q) / 4 := Nat.shiftRight_eq_div_pow _ 2
  rw [h2]
  have : ln k (knG (ones L) Q) / 4 ≤ 0x124924 / 4 := Nat.div_le_div_right h
  omega
theorem kn7 (Q k : ℕ) : ln k (Nat.mul 7 (Nat.shiftRight (knG (ones L) Q) 2)) = Nat.mul 7 (Nat.shiftRight (ln k (knG (ones L) Q)) 2) := by
  rw [ln_smul 7 (fun i _ => (kn_lt Q i).trans (by decide)) k le_rfl, kn_shr]; rfl

/-- all lanes of the word have 25 bits -/
theorem q1G_lt (Q wd k : ℕ) : ln k (q1G (ones L) Q wd) < 2 ^ 25 := by
  have o : ∀ {a b : ℕ}, a < 2 ^ 25 → b < 2 ^ 25 → Nat.lor a b < 2 ^ 25 := fun h h' => Nat.or_lt_two_pow h h'
  have r : ∀ {a b : ℕ}, b < 2 ^ 25 → Nat.land a b < 2 ^ 25 := fun h => lt_of_le_of_lt Nat.and_le_right h
  have l : ∀ {a b : ℕ}, a < 2 ^ 25 → Nat.land a b < 2 ^ 25 := fun h => lt_of_le_of_lt Nat.and_le_left h
  have c : ln k (Nat.mul 0x124924 (ones L)) < 2 ^ 25 := lt_of_le_of_lt (con_le (by decide) k L) (by decide)
  unfold q1G
  simp only [ln_lor, ln_land]
  refine o (r (o ?_ ?_)) (o (l (l (l (r c)))) (l (l (l (r c)))))
  · rw [kn7, ← kn_shr]; exact (kn_lt Q k).trans (by decide)
  · exact lt_of_le_of_lt (con_le (by decide) k L) (by decide)

theorem q1G_ln (hj : j < L) (Q : ℕ) {wd : ℕ} (hw : ∀ k, k ≤ j → ln k wd < 2 ^ 25) : ln j (q1G (ones L) Q wd) = q1G 1 (ln j Q) (ln j wd) := by
  have h1 : ln j (Nat.shiftLeft wd 1) = Nat.shiftLeft (ln j wd) 1 := ln_shl (by decide) ((hw j le_rfl).trans (by decide)) fun i hi => (hw i (by omega)).trans (by decide)
  have h2 : ln j (Nat.shiftLeft wd 2) = Nat.shiftLeft (ln j wd) 2 := ln_shl (by decide) ((hw j le_rfl).trans (by decide)) fun i hi => (hw i (by omega)).trans (by decide)
  have h3 : ln j (knG (ones L) Q) = knG 1 (ln j Q) := by unfold knG; rw [ln_land, ln_con hj (by decide)]
  unfold q1G
  simp only [ln_lor, ln_land, kn7, h3, h1, h2, ln_no hj, ln_xor, ln_con hj (show 0x1e00000 < 2 ^ 32 by decide), ln_con hj (show 0x124924 < 2 ^ 32 by decide), ln_sp hj (show 25 < 32 by decide), ln_sp hj (show 26 < 32 by decide)]

theorem q1_nz (hj : j < L) (Q : ℕ) {wd : ℕ} (hw : ∀ k, k ≤ j → ln k wd < 2 ^ 25) :
    ln j (nzf (ones L) (Nat.shiftLeft (q1G (ones L) Q wd) 1)) = nzf 1 (Nat.shiftLeft (q1G 1 (ln j Q) (ln j wd)) 1) := by
  have h : ∀ k, ln k (Nat.shiftLeft (q1G (ones L) Q wd) 1) = Nat.shiftLeft (ln k (q1G (ones L) Q wd)) 1 := fun k =>
    ln_shl (by decide) ((q1G_lt Q wd k).trans (by decide)) fun i _ => (q1G_lt Q wd i).trans (by decide)
  have fr : Free (Nat.shiftLeft (q1G (ones L) Q wd) 1) := fun k => by
    rw [← tb_ln (by decide), h k]
    exact (Nat.testBit_shiftLeft _).trans (by simp)
  rw [ln_nz hj fr, h j, q1G_ln hj Q hw]

theorem prG_ln (hj : j < L) (act c0 V : ℕ) : ln j (prG (ones L) act c0 V) = prG 1 (ln j act) (ln j c0) (ln j V) := by
  unfold prG
  rw [ln_land, ln_lor, ln_land, ln_land, ln_land, ln_no hj, ln_con hj (show 0x7fff < 2 ^ 32 by decide)]
  apply Nat.eq_of_testBit_eq; intro i
  simp only [tland, tlor]
  rcases Nat.lt_or_ge i 15 with hi | hi
  · have e : (ln j (Nat.shiftRight V 16)).testBit i = (Nat.shiftRight (ln j V) 16).testBit i := by
      rw [tshr, tb_ln (by omega), tb_ln (by omega)]
      show (Nat.shiftRight V 16).testBit (32 * j + i) = V.testBit (32 * j + (16 + i))
      rw [tshr]; exact congrArg V.testBit (by omega)
    rw [e]
  · have e : (Nat.mul 0x7fff 1).testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le (show Nat.mul 0x7fff 1 < 2 ^ 15 by decide) (Nat.pow_le_pow_right (by decide) hi))
    rw [e, Bool.and_false, Bool.and_false, Bool.and_false]
theorem prG_le (act c0 V k : ℕ) : ln k (prG (ones L) act c0 V) ≤ 0x7fff := by
  unfold prG
  rw [ln_land, ln_land]
  exact le_trans Nat.and_le_right (le_trans Nat.and_le_right (con_le (by decide) k L))
theorem prG_off {act : ℕ} (c0 V k : ℕ) (h : ln k act = 0) : ln k (prG (ones L) act c0 V) = 0 := by
  unfold prG
  rw [ln_land, ln_land, h]
  exact (congrArg _ (Nat.zero_and _)).trans (Nat.and_zero _)

/-- **one lane of a star** -/
theorem starC_ln {K : Cas} (hK : K.n ≤ 32) {s : St} (cl : Cm s) (hj : j < L) (rs act c0 W Q V : ℕ) (z : Ss) (a : ℕ)
    (hs : ∀ k, k ≤ j → ln k z.sum + 0x7fff < 2 ^ 32) :
    (⟨0, ln j (starC (ones L) K rs s act c0 W Q V z a).e, ln j (starC (ones L) K rs s act c0 W Q V z a).seen, ln j (starC (ones L) K rs s act c0 W Q V z a).sum⟩ : Ss) =
      starC 1 K rs (s.ln j) (ln j act) (ln j c0) (ln j W) (ln j Q) (ln j V) ⟨0, ln j z.e, ln j z.seen, ln j z.sum⟩ 0 := by
  have fv : Free (oh (ones L) W 1) := free_oh _ _ _
  have fu : Free (oh (ones L) W 6) := free_oh _ _ _
  have fx : ∀ k, Free (xG (ones L) s K.n (oh (ones L) W 1) (oh (ones L) W 6) k) := fun k => xG_free fu _ k cl
  have hw : ∀ k, k ≤ j → ln k (wdG (ones L) s (oh (ones L) W 1) (xG (ones L) s K.n (oh (ones L) W 1) (oh (ones L) W 6))) < 2 ^ 25 := fun k hk => by
    rw [wdG_ln (by omega) s fv fx]; exact wdG_lt _ _ _
  rw [starC_eqG, starC_eqG]
  simp only [ln_lor, ln_land]
  rw [q1_nz hj Q hw, wdG_ln hj s fv fx, ln_add fun k hk => lt_of_le_of_lt (Nat.add_le_add_left (prG_le _ _ _ k) _) (hs k hk), prG_ln hj]
  have e1 : ∀ k, ln j (xG (ones L) s K.n (oh (ones L) W 1) (oh (ones L) W 6) k) = xG 1 (s.ln j) K.n (oh 1 (ln j W) 1) (oh 1 (ln j W) 6) k := fun k => by
    rw [xG_ln cl hK hj, ln_oh hj (by decide), ln_oh hj (by decide)]
  have e2 : ln j (fuG s) = fuG (s.ln j) := by unfold fuG; rw [ln_orN]; exact orN_congr' 4 fun d _ => ln_land _ _
  have e3 : ln j (stG (ones L) K s Q) = stG 1 K (s.ln j) (ln j Q) := by
    unfold stG
    rw [ln_lor, ln_land, ln_land, av_ln hj K 0 (cl.n 0), av_ln hj K 3 (cl.n 3), ln_no hj, ln_no hj, ln_sp hj (by decide), ln_sp hj (by decide)]
    rfl
  have e4 : ∀ a b, ln j (enG (ones L) a b (xG (ones L) s K.n (oh (ones L) W 1) (oh (ones L) W 6))) = enG 1 (ln j a) (ln j b) (xG 1 (s.ln j) K.n (oh 1 (ln j W) 1) (oh 1 (ln j W) 6)) := fun a b => by
    unfold enG
    simp only [ln_lor, ln_land, ln_no hj, ln_nz hj (fx _), e1]
  simp only [e1, e3, e4, ln_no hj, ln_nz hj (fv.land_l _), ln_nz hj (fv.land_r _), ln_land, ln_lor, e2, ln_oh hj (show 1 + 5 ≤ 32 by decide)]
  rfl

end Tammes.Lane.B
