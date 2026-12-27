import Tammes.ColBulkC

/-! # The colour test of a finished map: the keys

`keys_rep`: the number that `keys` gives to the continuation has 1024 fields of 16 bits; the field of the dart from `x` to `y` is 4096 plus the key of its face if `x` is the least corner and `x < y`, and 0 otherwise. -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000
noncomputable section
namespace Tammes.ColB
open Finset
open Tammes.Packed Tammes.WriteOut Tammes.Big.C
open Tammes.Big.C.Sl (Rep testBit_pack rep_on sg)

variable {W n X Y P b c nf w C : ℕ} {f g : ℕ → ℕ}

/-- the label at the place `j = 32 y + x`: the third vertex of the dart from `x` to `y` -/
def lab (n w j : ℕ) : ℕ := if (1 ≤ j / 32 ∧ j / 32 ≤ n) ∧ 1 ≤ j % 32 ∧ j % 32 ≤ n then (w >>> (8 * j + 3)) % 32 else 0
theorem lab_lt (n w j : ℕ) : lab n w j < 32 := by unfold lab; split_ifs <;> omega

theorem ins_rep : Rep 8 1024 (ct n nf).ins (fun j => if (1 ≤ j / 32 ∧ j / 32 ≤ n) ∧ 1 ≤ j % 32 ∧ j % 32 ≤ n then 248 else 0) 248 :=
  (pos_rep 248 _).congr fun j _ => by
    refine if_congr ?_ rfl rfl
    simp [Nat.ble_eq]
theorem in_rep : Rep 8 1024 (Nat.land w (ct n nf).ins) (fun j => 2 ^ 3 * lab n w j) 248 := by
  have r := ins_rep (n := n) (nf := nf)
  refine rep_bits (by norm_num) (lt_of_le_of_lt Nat.and_le_right (r.small (by norm_num))) (fun j _ => by have := lab_lt n w j; omega) (by norm_num) fun j hj i hi => ?_
  show (w &&& _).testBit _ = _
  rw [Nat.testBit_and, r.bit (by norm_num) hj hi, Nat.testBit_two_pow_mul]
  unfold lab
  split_ifs with h
  · rw [show (32 : ℕ) = 2 ^ 5 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases k : 3 ≤ i
    · rw [show 8 * j + 3 + (i - 3) = 8 * j + i by omega]
      have : (248 : ℕ).testBit i = true := by interval_cases i <;> decide
      rw [this]; simp [k]; intro _; omega
    · have : (248 : ℕ).testBit i = false := by interval_cases i <;> first | decide | omega
      rw [this]; simp [k]
  · simp

theorem bm_msk : Msk (bm (ct n nf) (Nat.land w (ct n nf).ins)) (lab n w) := by
  intro i hi j hj b hb
  have r := ((in_rep (w := w) (n := n) (nf := nf)).fld (p := 3 + i) (by norm_num) r8_rep (by norm_num) (by interval_cases i <;> norm_num)).mul 255
  refine (r.bit (by norm_num) hj hb).trans ?_
  have e : (2 ^ 3 * lab n w j) >>> (3 + i) = lab n w j >>> i := by rw [Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 3, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [e, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]
  by_cases c : (lab n w j).testBit i = true
  · rw [c, tb1.mp c, mul_one, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hb
  · have z : ¬lab n w j / 2 ^ i % 2 = 1 := fun h => c (tb1.mpr h)
    rw [(Nat.mod_two_eq_zero_or_one _).resolve_right z, mul_zero, Nat.zero_testBit]; simpa using c

/-! ## The values at a dart -/
def cE (n C w j : ℕ) : ℕ := 4 * co C (lab n w j) + co C (lab n w (sg j))
def cT (n C w j : ℕ) : ℕ := 4 * co C (lab n w (sg j)) + co C (lab n w j)
/-- the dart `j` belongs to the least corner of its face, and the other end has the greater label -/
def can (n w j : ℕ) : Prop := (1 ≤ j % 32 ∧ j % 32 < j / 32) ∧ j % 32 < lab n w j
instance (n w j : ℕ) : Decidable (can n w j) := by unfold can; infer_instance
def kv (n C w j : ℕ) : ℕ := cE n C w j + 16 * cT n C w (32 * lab n w j + j % 32) + 256 * cT n C w (32 * (j / 32) + lab n w j)
def fd (n C w j : ℕ) : ℕ := if can n w j then 4096 + kv n C w j else 0
theorem cE_le (n C w j : ℕ) : cE n C w j ≤ 15 := by unfold cE; have := co_le C (lab n w j); have := co_le C (lab n w (sg j)); omega
theorem cT_le (n C w j : ℕ) : cT n C w j ≤ 15 := by unfold cT; have := co_le C (lab n w j); have := co_le C (lab n w (sg j)); omega

section
variable {K : Ct} (hK : K = ct n nf)
theorem a255 {b : ℕ} (h : b ≤ 255) : b &&& 255 = b := by rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
theorem sel_rep : Rep 8 1024 (ct n nf).sel (fun j => if 1 ≤ j % 32 ∧ j % 32 < j / 32 then 128 else 0) 128 :=
  (pos_rep 128 _).congr fun j _ => by
    refine if_congr ?_ rfl rfl
    simp [Nat.ble_eq, Nat.blt_eq]
theorem cmp_rep : Rep 8 1024 (ct n nf).cmp (fun j => 127 - 4 * (j % 32)) 127 :=
  tab_rep (f := fun _ x => Nat.sub 127 (Nat.mul 4 x)) fun _ _ _ _ => Nat.sub_le _ _

theorem g_rep : Rep 8 1024 (Nat.land (Nat.add (Nat.shiftRight (Nat.land w (ct n nf).ins) 1) (ct n nf).cmp) (ct n nf).sel) (fun j => if can n w j then 128 else 0) 128 := by
  have r1 : Rep 8 1024 (Nat.shiftRight (Nat.land w (ct n nf).ins) 1) (fun j => 4 * lab n w j) 124 :=
    ((in_rep (w := w) (n := n) (nf := nf)).congr fun j _ => (by ring : _ = 2 ^ 1 * (4 * lab n w j))).shr 1 fun j _ => by have := lab_lt n w j; omega
  refine (((r1.add cmp_rep).and sel_rep (by norm_num) (by norm_num)).congr fun j hj => ?_)
  have l := lab_lt n w j
  have cn : can n w j ↔ (1 ≤ j % 32 ∧ j % 32 < j / 32) ∧ j % 32 < lab n w j := Iff.rfl
  by_cases h : 1 ≤ j % 32 ∧ j % 32 < j / 32
  · rw [if_pos h, show (128 : ℕ) = 2 ^ 7 from rfl, Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases k : j % 32 < lab n w j
    · rw [if_pos (cn.mpr ⟨h, k⟩), decide_eq_true (by omega)]; rfl
    · rw [if_neg fun q => k (cn.mp q).2, decide_eq_false (by omega)]; rfl
  · rw [if_neg h, if_neg fun q => h (cn.mp q).1, Nat.and_zero]
end

/-! ## Packing into fields of 16 bits -/
theorem mE_bit (k : ℕ) : (ct n nf).mE.testBit k = (decide (k < 8192) && decide (k % 16 < 8)) := by
  have r := (rep_on (W := 16) (by norm_num) 512).mul 255
  show (255 * on 16 512).testBit k = _
  rw [show 255 * on 16 512 = _ from r.eq, testBit_pack (by norm_num) (r.lt (by norm_num)), show 255 * 1 = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]
theorem mO_bit (k : ℕ) : (ct n nf).mO.testBit k = (decide (k < 8192) && decide (8 ≤ k % 16)) := by
  have r := (rep_on (W := 16) (by norm_num) 512).mul 65280
  show (65280 * on 16 512).testBit k = _
  rw [show 65280 * on 16 512 = _ from r.eq, testBit_pack (by norm_num) (r.lt (by norm_num)), show 65280 * 1 = 2 ^ 8 * (2 ^ 8 - 1) from rfl, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one]
  have := Nat.mod_lt k (show 16 > 0 by norm_num)
  congr 1
  by_cases h : 8 ≤ k % 16
  · simp [h]; omega
  · simp [h]
theorem two8 {a b k : ℕ} (ha : a < 256) : (a + 256 * b).testBit k = if k < 8 then a.testBit k else b.testBit (k - 8) := by
  rw [Nat.add_comm, show 256 * b = 2 ^ 8 * b from rfl, Nat.testBit_two_pow_mul_add _ ha]

set_option maxHeartbeats 2000000 in
theorem pack16 {L H : ℕ} {l h : ℕ → ℕ} (rl : Rep 8 1024 L l 255) (rh : Rep 8 1024 H h 31) :
    Rep 16 1024 (Nat.lor (Nat.lor (Nat.land L (ct n nf).mE) (Nat.shiftLeft (Nat.land H (ct n nf).mE) 8)) (Nat.shiftLeft (Nat.lor (Nat.land (Nat.shiftRight L 8) (ct n nf).mE) (Nat.land H (ct n nf).mO)) 8192))
      (fun j => l (2 * (j % 512) + j / 512) + 256 * h (2 * (j % 512) + j / 512)) 8191 := by
  have Ll := rl.small (by norm_num)
  have Hl := rh.small (by norm_num)
  have b1 : ∀ k, (Nat.lor (Nat.lor (Nat.land L (ct n nf).mE) (Nat.shiftLeft (Nat.land H (ct n nf).mE) 8)) (Nat.shiftLeft (Nat.lor (Nat.land (Nat.shiftRight L 8) (ct n nf).mE) (Nat.land H (ct n nf).mO)) 8192)).testBit k =
      (((L.testBit k && (decide (k < 8192) && decide (k % 16 < 8))) || (decide (k ≥ 8) && (H.testBit (k - 8) && (decide (k - 8 < 8192) && decide ((k - 8) % 16 < 8))))) ||
        (decide (k ≥ 8192) && ((L.testBit (8 + (k - 8192)) && (decide (k - 8192 < 8192) && decide ((k - 8192) % 16 < 8))) || (H.testBit (k - 8192) && (decide (k - 8192 < 8192) && decide (8 ≤ (k - 8192) % 16)))))) := by
    intro k
    show (((L &&& (ct n nf).mE) ||| ((H &&& (ct n nf).mE) <<< 8)) ||| ((((L >>> 8) &&& (ct n nf).mE) ||| (H &&& (ct n nf).mO)) <<< 8192)).testBit k = _
    simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, mE_bit, mO_bit]
  set T := Nat.lor (Nat.lor (Nat.land L (ct n nf).mE) (Nat.shiftLeft (Nat.land H (ct n nf).mE) 8)) (Nat.shiftLeft (Nat.lor (Nat.land (Nat.shiftRight L 8) (ct n nf).mE) (Nat.land H (ct n nf).mO)) 8192)
  refine rep_bits (by norm_num) (Nat.lt_pow_two_of_testBit _ fun k hk => ?_) (fun j hj => ?_) (by norm_num) fun j hj i hi => ?_
  · rw [b1, decide_eq_false (by omega : ¬k < 8192), decide_eq_false (by omega : ¬k - 8 < 8192), decide_eq_false (by omega : ¬k - 8192 < 8192)]; simp
  · have := rl.le (2 * (j % 512) + j / 512) (by omega)
    have := rh.le (2 * (j % 512) + j / 512) (by omega)
    omega
  · have la := rl.le (2 * (j % 512) + j / 512) (by omega)
    rw [b1, two8 (by omega)]
    rcases Nat.lt_or_ge j 512 with c | c
    · have e1 : 2 * (j % 512) + j / 512 = 2 * j := by omega
      rw [e1, decide_eq_false (by omega : ¬16 * j + i ≥ 8192), Bool.false_and, Bool.or_false]
      split_ifs with d
      · have : (decide (16 * j + i ≥ 8) && (H.testBit (16 * j + i - 8) && (decide (16 * j + i - 8 < 8192) && decide ((16 * j + i - 8) % 16 < 8)))) = false := by
          by_cases z : 16 * j + i ≥ 8
          · rw [decide_eq_false (by omega : ¬(16 * j + i - 8) % 16 < 8)]; simp
          · simp [z]
        rw [this, Bool.or_false, decide_eq_true (by omega : 16 * j + i < 8192), decide_eq_true (by omega : (16 * j + i) % 16 < 8), show 16 * j + i = 8 * (2 * j) + i by ring, rl.bit (by norm_num) (by omega) d]; simp
      · rw [decide_eq_false (by omega : ¬(16 * j + i) % 16 < 8), decide_eq_true (by omega : 16 * j + i ≥ 8), decide_eq_true (by omega : 16 * j + i - 8 < 8192), decide_eq_true (by omega : (16 * j + i - 8) % 16 < 8),
          show 16 * j + i - 8 = 8 * (2 * j) + (i - 8) by omega, rh.bit (by norm_num) (by omega) (by omega)]; simp
    · have e1 : 2 * (j % 512) + j / 512 = 2 * (j - 512) + 1 := by omega
      have : (decide (16 * j + i ≥ 8) && (H.testBit (16 * j + i - 8) && (decide (16 * j + i - 8 < 8192) && decide ((16 * j + i - 8) % 16 < 8)))) = false := by
        by_cases z : 16 * j + i - 8 < 8192
        · rw [decide_eq_false (by omega : ¬(16 * j + i - 8) % 16 < 8)]; simp
        · simp [z]
      rw [e1, this, decide_eq_false (by omega : ¬16 * j + i < 8192), decide_eq_true (by omega : 16 * j + i ≥ 8192), decide_eq_true (by omega : 16 * j + i - 8192 < 8192)]
      clear this
      generalize hq : 16 * j + i - 8192 = q
      split_ifs with d
      · rw [decide_eq_false (by omega : ¬8 ≤ q % 16), decide_eq_true (by omega : q % 16 < 8), show 8 + q = 8 * (2 * (j - 512) + 1) + i by omega, rl.bit (by norm_num) (by omega) d]; simp
      · rw [decide_eq_true (by omega : 8 ≤ q % 16), decide_eq_false (by omega : ¬q % 16 < 8), show q = 8 * (2 * (j - 512) + 1) + (i - 8) by omega, rh.bit (by norm_num) (by omega) (by omega)]; simp

/-! ## The keys -/
theorem keys_rep {k : ℕ → Bool} (h : keys (ct n nf) C w k = true) : ∃ T, k (Nat.shiftLeft T 5) = true ∧ Rep 16 1024 T (fun j => fd n C w (2 * (j % 512) + j / 512)) 8191 := by
  unfold keys at h
  simp only [force_ne] at h
  have M := bm_msk (n := n) (nf := nf) (w := w)
  have ht : ∀ j < 1024, lab n w j < 32 := fun j _ => lab_lt n w j
  set m := bm (ct n nf) (Nat.land w (ct n nf).ins)
  have rD := cols_rep (nv := n) (nf := nf) (C := C) M ht
  set D := cols (ct n nf) C m
  clear_value m
  have rT := tr_ok (nv := n) (nf := nf) rD (by norm_num)
  set DT := tr (ct n nf) D
  clear_value DT D
  have rE : Rep 8 1024 (Nat.add (Nat.mul 4 D) DT) (cE n C w) 15 := (rD.mul 4).add rT
  have rF : Rep 8 1024 (Nat.add (Nat.mul 4 DT) D) (cT n C w) 15 := (rT.mul 4).add rD
  have r2 := gat_row (nv := n) (nf := nf) M ht rF
  have r3 := gat_col (nv := n) (nf := nf) M ht rF
  set E2 := gat (ct n nf) m 124 (fun P v => Nat.mul (ct n nf).rep32 (Nat.land (Nat.shiftRight P (Nat.mul 8 v)) (ct n nf).col0)) (Nat.add (Nat.mul 4 DT) D)
  set E3 := gat (ct n nf) m 4092 (fun P v => Nat.mul (ct n nf).repr (Nat.land (Nat.shiftRight P (Nat.mul 256 v)) (ct n nf).row0)) (Nat.add (Nat.mul 4 DT) D)
  clear_value E2 E3
  have rg := g_rep (n := n) (nf := nf) (w := w)
  set g := Nat.land (Nat.add (Nat.shiftRight (Nat.land w (ct n nf).ins) 1) (ct n nf).cmp) (ct n nf).sel
  clear_value g
  have rm : Rep 8 1024 (Nat.mul 255 (Nat.shiftRight g 7)) (fun j => 255 * if can n w j then 1 else 0) (255 * 1) :=
    ((rg.congr fun j _ => (by split_ifs <;> rfl : _ = 2 ^ 7 * if can n w j then 1 else 0)).shr 7 fun j _ => by split_ifs <;> omega).mul 255
  have r16 : Rep 8 1024 (Nat.shiftRight g 3) (fun j => if can n w j then 16 else 0) 16 :=
    (rg.congr fun j _ => (by split_ifs <;> rfl : _ = 2 ^ 3 * if can n w j then 16 else 0)).shr 3 fun j _ => by split_ifs <;> omega
  have c7 : ∀ {p : Prop} [Decidable p], 255 * (if p then 1 else 0) ≤ 255 := by intro p _; split_ifs <;> omega
  have rL : Rep 8 1024 (Nat.land (Nat.add (Nat.add (Nat.mul 4 D) DT) (Nat.mul 16 E3)) (Nat.mul 255 (Nat.shiftRight g 7))) (fun j => if can n w j then cE n C w j + 16 * cT n C w (32 * lab n w j + j % 32) else 0) 255 :=
    ((rE.add (r3.mul 16)).and rm (by norm_num) (by norm_num)).congr fun j _ => by
      have := cE_le n C w j
      have := cT_le n C w (32 * lab n w j + j % 32)
      split_ifs
      · exact a255 (by omega)
      · exact Nat.and_zero _
  have rH : Rep 8 1024 (Nat.lor (Nat.land E2 (Nat.mul 255 (Nat.shiftRight g 7))) (Nat.shiftRight g 3)) (fun j => if can n w j then cT n C w (32 * (j / 32) + lab n w j) + 16 else 0) 31 :=
    ((((r2.and rm (by norm_num) (by norm_num)).mono (c := 15) fun j hj => Nat.and_le_left.trans (r2.le j hj)).or r16 5 (by norm_num) (by norm_num) (by norm_num))).congr fun j _ => by
      have l := cT_le n C w (32 * (j / 32) + lab n w j)
      split_ifs
      · rw [mul_one, a255 (by omega), Nat.or_comm, show (16 : ℕ) = 2 ^ 4 * 1 from rfl, ← Nat.two_pow_add_eq_or_of_lt (by omega), add_comm]
      · rw [mul_zero, Nat.and_zero]; rfl
  refine ⟨_, h, (pack16 rL rH).congr fun j _ => ?_⟩
  unfold fd kv
  split_ifs <;> ring
end Tammes.ColB
