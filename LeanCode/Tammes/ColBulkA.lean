import Tammes.ColBulkK
import Tammes.SlimQ

/-! # The colour test of a finished map: lanes (first part)

The operations of Tammes/ColBulkK.lean on whole tables, as statements about the 1024 bytes: `cols_rep` (the colours of the labels), `gat_row`, `gat_col` (the entry of the same row or column at the place of the
label), `tr_ok` (rows and columns exchanged). -/

set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.ColB
open Finset
open Tammes.Packed Tammes.WriteOut Tammes.Big.C
open Tammes.Big.C.Sl (Rep testBit_pack rep_on sg tr_rep)

variable {W n X Y P b c : ℕ} {f g t : ℕ → ℕ} {m : ℕ → ℕ}

theorem rep_bits (W0 : 0 < W) (hX : X < 2 ^ (W * n)) (hf : ∀ j < n, f j ≤ b) (hb : b < 2 ^ W) (h : ∀ j < n, ∀ i < W, X.testBit (W * j + i) = (f j).testBit i) : Rep W n X f b := by
  refine ⟨Nat.eq_of_testBit_eq fun k => ?_, hf⟩
  rw [testBit_pack W0 fun j hj => lt_of_le_of_lt (hf j hj) hb]
  by_cases c : k < W * n
  · have := h (k / W) (Nat.div_lt_of_lt_mul c) (k % W) (Nat.mod_lt _ W0)
    rw [Nat.div_add_mod] at this
    simp [c, this]
  · rw [Nat.testBit_lt_two_pow (hX.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp [c]

theorem _root_.Tammes.Big.C.Sl.Rep.bit (r : Rep W n X f b) (hb : b < 2 ^ W) {j i : ℕ} (hj : j < n) (hi : i < W) : X.testBit (W * j + i) = (f j).testBit i := by
  have W0 : 0 < W := by omega
  have l : W * j + i < W * n := by have : W * (j + 1) ≤ W * n := Nat.mul_le_mul_left _ hj; rw [Nat.mul_add] at this; omega
  rw [r.eq, testBit_pack W0 (r.lt hb), Nat.mul_add_div W0, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, add_zero]
  simp [l]
theorem _root_.Tammes.Big.C.Sl.Rep.small (r : Rep W n X f b) (hb : b < 2 ^ W) : X < 2 ^ (W * n) := by rw [r.eq]; exact packSum_lt W n f (r.lt hb)
theorem _root_.Tammes.Big.C.Sl.Rep.shr (k : ℕ) (r : Rep W n X (fun j => 2 ^ k * f j) b) (h : ∀ j < n, f j ≤ c) : Rep W n (X >>> k) f c :=
  ⟨by rw [r.eq, packSum_mul, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos k)], h⟩

/-! ## Tables -/
theorem sm_sum (n : ℕ) (f : ℕ → ℕ) : sm n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; rfl
theorem sum_rows (g : ℕ → ℕ) (m k : ℕ) : ∑ y ∈ range m, ∑ x ∈ range k, g (k * y + x) = ∑ j ∈ range (k * m), g j := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.mul_succ, sum_range_add]
theorem tab_rep {f : ℕ → ℕ → ℕ} (h : ∀ y < 32, ∀ x < 32, f y x ≤ b) :
    Rep 8 1024 (sm 32 fun y => sm 32 fun x => Nat.shiftLeft (f y x) (Nat.add (Nat.mul 256 y) (Nat.mul 8 x))) (fun j => f (j / 32) (j % 32)) b := by
  refine ⟨?_, fun j hj => h _ (by omega) _ (by omega)⟩
  rw [sm_sum]
  unfold packSum
  rw [show 1024 = 32 * 32 from rfl, ← sum_rows]
  refine sum_congr rfl fun y _ => ?_
  rw [sm_sum]
  refine sum_congr rfl fun x hx => ?_
  have hx := mem_range.mp hx
  show _ = f ((32 * y + x) / 32) ((32 * y + x) % 32) * 2 ^ (8 * (32 * y + x))
  rw [show (32 * y + x) / 32 = y by omega, show (32 * y + x) % 32 = x by omega, show 8 * (32 * y + x) = 256 * y + 8 * x by ring]
  exact Nat.shiftLeft_eq _ _
theorem pos_rep (c : ℕ) (p : ℕ → ℕ → Bool) : Rep 8 1024 (Nat.mul c (pos p)) (fun j => if p (j / 32) (j % 32) = true then c else 0) c := by
  have e : pos p = sm 32 fun y => sm 32 fun x => Nat.shiftLeft (if p y x = true then 1 else 0) (Nat.add (Nat.mul 256 y) (Nat.mul 8 x)) := by
    unfold pos; congr 1; funext y; congr 1; funext x
    cases p y x
    · exact (Nat.zero_shiftLeft _).symm
    · rfl
  rw [e]
  refine (((tab_rep (b := 1) fun y _ x _ => by split_ifs <;> omega).mul c).congr fun j _ => ?_).mono fun j _ => ?_
  · split_ifs <;> simp
  · split_ifs <;> simp

/-! ## Choice by the bits of the labels -/
/-- the bit `i` of the label `t j` fills the byte `j` of the mask `m i` -/
def Msk (m t : ℕ → ℕ) : Prop := ∀ i < 5, ∀ j < 1024, ∀ b < 8, (m i).testBit (8 * j + b) = (t j).testBit i

theorem tb1 {t i : ℕ} : t.testBit i = true ↔ t / 2 ^ i % 2 = 1 := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp
theorem mux_bit (a b m k : ℕ) : (mux a b m).testBit k = if m.testBit k = true then b.testBit k else a.testBit k := by
  show (a ^^^ ((a ^^^ b) &&& m)).testBit k = _
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor]
  cases m.testBit k <;> cases a.testBit k <;> cases b.testBit k <;> rfl

theorem tree_bit {m leaf : ℕ → ℕ} {s k : ℕ} (d : ℕ) (h : ∀ i < d, (m i).testBit k = s.testBit i) (v : ℕ) : (tree m leaf d v).testBit k = (leaf (v + s % 2 ^ d)).testBit k := by
  induction d generalizing v with
  | zero => rw [pow_zero, Nat.mod_one]; rfl
  | succ d ih =>
    show (mux (tree m leaf d v) (tree m leaf d (Nat.add v (pw d))) (m d)).testBit k = _
    have ih := ih fun i hi => h i (by omega)
    rw [mux_bit, ih, ih, h d (by omega), Nat.mod_pow_succ]
    have e : Nat.add v (pw d) = v + 2 ^ d := by show v + 1 <<< d = _; rw [Nat.one_shiftLeft]
    split_ifs with c
    · rw [tb1.mp c, e]; congr 2; ring
    · have c : ¬s / 2 ^ d % 2 = 1 := fun h => c (tb1.mpr h)
      rw [(Nat.mod_two_eq_zero_or_one (s / 2 ^ d)).resolve_right c]; rfl

/-- the colour number `i`: two bits -/
def co (C l : ℕ) : ℕ := (C >>> (2 * l)) &&& 3
theorem co_le (C l : ℕ) : co C l ≤ 3 := Nat.and_le_right
theorem co_bit (C l i : ℕ) : (co C l).testBit i = (C.testBit (2 * l + i) && decide (i < 2)) := by
  unfold co
  rw [Nat.testBit_and, Nat.testBit_shiftRight, show (3 : ℕ) = 2 ^ 2 - 1 from rfl, Nat.testBit_two_pow_sub_one]

theorem r8_rep : Rep 8 1024 (on 8 1024) (fun _ => 1) 1 := rep_on (by norm_num) 1024
variable {nv nf : ℕ}


theorem cols_rep {C : ℕ} (M : Msk m t) (ht : ∀ j < 1024, t j < 32) : Rep 8 1024 (cols (ct nv nf) C m) (fun j => co C (t j)) 3 := by
  unfold cols
  simp only [force_eq]
  have c3 := r8_rep.mul 3
  have c3l := c3.small (by norm_num)
  refine rep_bits (by norm_num) (lt_of_le_of_lt Nat.and_le_right c3l) (fun j _ => co_le _ _) (by norm_num) fun j hj i hi => ?_
  rw [co_bit]
  show (_ &&& (3 * on 8 1024)).testBit _ = _
  rw [Nat.testBit_and, c3.bit (by norm_num) hj hi, show 3 * 1 = 2 ^ 2 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases i2 : i < 2
  swap; · simp [i2]
  simp only [i2, decide_true, Bool.and_true]
  have h := ht j hj
  -- the leaves
  have T : ∀ b < 8, (tree (fun i => m (Nat.add i 2)) (fun j => Nat.mul (ct nv nf).r8 (Nat.land (Nat.shiftRight C (Nat.mul 8 j)) 255)) 3 0).testBit (8 * j + b) = C.testBit (8 * (t j / 4) + b) := by
    intro b hb
    rw [tree_bit (s := t j / 4) 3 fun i hi => ?_]
    · rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega : t j / 4 < 2 ^ 3)]
      have r := (r8_rep.mulr ((C >>> (8 * (t j / 4))) &&& 255)).bit (by have := Nat.and_le_right (n := C >>> (8 * (t j / 4))) (m := 255); omega) hj hb
      refine Eq.trans r ?_
      rw [mul_one, Nat.testBit_and, Nat.testBit_shiftRight, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one]; simp [hb]
    · rw [show Nat.add i 2 = i + 2 from rfl, M _ (by omega) j hj b hb, show t j / 4 = t j / 2 ^ 2 from rfl, Nat.testBit_div_two_pow]
  set X := tree (fun i => m (Nat.add i 2)) (fun j => Nat.mul (ct nv nf).r8 (Nat.land (Nat.shiftRight C (Nat.mul 8 j)) 255)) 3 0
  have S : ∀ b < 4, (mux X (Nat.shiftRight X 4) (m 1)).testBit (8 * j + b) = C.testBit (8 * (t j / 4) + 4 * (t j / 2 % 2) + b) := by
    intro b hb
    rw [mux_bit, M 1 (by norm_num) j hj b (by omega), show Nat.shiftRight X 4 = X >>> 4 from rfl, Nat.testBit_shiftRight, show 4 + (8 * j + b) = 8 * j + (b + 4) by ring, T _ (by omega), T _ (by omega)]
    split_ifs with e
    · have e := tb1.mp e; norm_num at e; rw [e]; congr 1; omega
    · have e := fun h => e (tb1.mpr h); norm_num at e; rw [e]; congr 1
  rw [mux_bit, M 0 (by norm_num) j hj i (by omega), show ∀ Y, Nat.shiftRight Y 2 = Y >>> 2 from fun _ => rfl, Nat.testBit_shiftRight, show 2 + (8 * j + i) = 8 * j + (i + 2) by ring, S _ (by omega), S _ (by omega)]
  split_ifs with e
  · have e := tb1.mp e; norm_num at e; congr 1; omega
  · have e := fun h => e (tb1.mpr h); norm_num at e; congr 1; omega

/-! ## The entry of the same row or column at the place of the label -/
/-- the byte `(y, v)` in the whole row `y` -/
theorem leaf_row {v y x i : ℕ} (hy : y < 32) (hx : x < 32) (hi : i < 8) :
    (Nat.mul (ct nv nf).rep32 (Nat.land (Nat.shiftRight P (Nat.mul 8 v)) (ct nv nf).col0)).testBit (8 * (32 * y + x) + i) = P.testBit (8 * (32 * y + v) + i) := by
  have c0 : Rep 256 32 (255 * on 256 32) (fun _ => 255) 255 := (rep_on (W := 256) (by norm_num) 32).mul 255
  have z : Rep 256 32 ((P >>> (8 * v)) &&& (255 * on 256 32)) (fun y => (P >>> (8 * v + 256 * y)) &&& 255) 255 := by
    refine rep_bits (by norm_num) (lt_of_le_of_lt Nat.and_le_right (c0.small (by norm_num))) (fun _ _ => Nat.and_le_right) (by norm_num) fun j hj i hi => ?_
    rw [Nat.testBit_and, c0.bit (by norm_num) hj hi, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, add_assoc]
  set u := (P >>> (8 * v + 256 * y)) &&& 255 with hu
  have ul : u ≤ 255 := Nat.and_le_right
  have o : Rep 8 32 (on 8 32) (fun _ => 1) 1 := rep_on (by norm_num) 32
  have ol := (o.mul 255).small (by norm_num)
  have r := (z.mul (on 8 32)).bit (by rw [mul_comm]; exact ol) hy (i := 8 * x + i) (by omega)
  rw [show 8 * (32 * y + x) + i = 256 * y + (8 * x + i) by ring]
  refine Eq.trans r ?_
  have q := (o.mulr u).bit (by omega) hx hi
  rw [mul_one] at q
  refine Eq.trans q ?_
  rw [hu, Nat.testBit_and, Nat.testBit_shiftRight, show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.testBit_two_pow_sub_one, show 8 * v + 256 * y + i = 8 * (32 * y + v) + i by ring]; simp [hi]
/-- the row `v` in every row -/
theorem leaf_col {v y x i : ℕ} (hy : y < 32) (hx : x < 32) (hi : i < 8) :
    (Nat.mul (ct nv nf).repr (Nat.land (Nat.shiftRight P (Nat.mul 256 v)) (ct nv nf).row0)).testBit (8 * (32 * y + x) + i) = P.testBit (8 * (32 * v + x) + i) := by
  have e0 : (ct nv nf).row0 = 2 ^ 256 - 1 := by show 1 <<< 256 - 1 = _; rw [Nat.one_shiftLeft]
  set Z := (P >>> (256 * v)) &&& (2 ^ 256 - 1) with hZ
  have zl : Z < 2 ^ 256 := lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
  have r := ((rep_on (W := 256) (by norm_num) 32).mulr Z).bit (by rw [mul_one]; exact zl) hy (i := 8 * x + i) (by omega)
  rw [show 8 * (32 * y + x) + i = 256 * y + (8 * x + i) by ring]
  rw [e0]
  refine Eq.trans r ?_
  rw [mul_one, hZ, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, show 256 * v + (8 * x + i) = 8 * (32 * v + x) + i by ring]
  simp; intro _; omega

theorem hi_no {a i : ℕ} (h : a ≤ 15) (hi : 4 ≤ i) : a.testBit i = false :=
  Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : a < 2 ^ 4) (Nat.pow_le_pow_right (by norm_num) hi))

theorem gat_fin {R : ℕ} {a u : ℕ → ℕ} (hu : ∀ j < 1024, u j < 1024) (ha : ∀ j < 1024, a j ≤ 15) (hR : ∀ j < 1024, ∀ i < 4, R.testBit (8 * j + i) = (a (u j)).testBit i) :
    Rep 8 1024 (Nat.land R (ct nv nf).c15) (fun j => a (u j)) 15 := by
  have c15 := r8_rep.mul 15
  refine rep_bits (by norm_num) (lt_of_le_of_lt Nat.and_le_right (c15.small (by norm_num))) (fun j hj => ha _ (hu j hj)) (by norm_num) fun j hj i hi => ?_
  show (R &&& (15 * on 8 1024)).testBit _ = _
  rw [Nat.testBit_and, c15.bit (by norm_num) hj hi, show 15 * 1 = 2 ^ 4 - 1 from rfl, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 4
  · rw [hR j hj i h]; simp [h]
  · rw [hi_no (ha _ (hu j hj)) (by omega)]; simp [h]

theorem gat_row {A : ℕ} {a : ℕ → ℕ} (M : Msk m t) (ht : ∀ j < 1024, t j < 32) (r : Rep 8 1024 A a 15) :
    Rep 8 1024 (gat (ct nv nf) m 124 (fun P v => Nat.mul (ct nv nf).rep32 (Nat.land (Nat.shiftRight P (Nat.mul 8 v)) (ct nv nf).col0)) A) (fun j => a (32 * (j / 32) + t j)) 15 := by
  unfold gat
  simp only [force_eq]
  refine gat_fin (u := fun j => 32 * (j / 32) + t j) (fun j hj => by have := ht j hj; show 32 * (j / 32) + t j < 1024; omega) r.le fun j hj i hi => ?_
  have h := ht j hj
  have ej : j = 32 * (j / 32) + j % 32 := by omega
  set P := Nat.lor A (Nat.shiftRight A 124) with hP
  have p : ∀ b < 8, P.testBit (8 * (32 * (j / 32) + t j % 16) + b) = if b < 4 then (a (32 * (j / 32) + t j % 16)).testBit b else (a (32 * (j / 32) + t j % 16 + 16)).testBit (b - 4) := by
    intro b hb
    show (A ||| A >>> 124).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftRight, r.bit (j := 32 * (j / 32) + t j % 16) (by norm_num) (by omega) hb]
    split_ifs with c
    · rw [show 124 + (8 * (32 * (j / 32) + t j % 16) + b) = 8 * (32 * (j / 32) + t j % 16 + 15) + (b + 4) by ring, r.bit (j := 32 * (j / 32) + t j % 16 + 15) (i := b + 4) (by norm_num) (by omega) (by omega), hi_no (r.le (32 * (j / 32) + t j % 16 + 15) (by omega)) (by omega)]; simp
    · rw [show 124 + (8 * (32 * (j / 32) + t j % 16) + b) = 8 * (32 * (j / 32) + t j % 16 + 16) + (b - 4) by omega, r.bit (j := 32 * (j / 32) + t j % 16 + 16) (i := b - 4) (by norm_num) (by omega) (by omega), hi_no (r.le _ (by omega)) (by omega)]; simp
  have T : ∀ b < 8, (tree m (fun v => Nat.mul (ct nv nf).rep32 (Nat.land (Nat.shiftRight P (Nat.mul 8 v)) (ct nv nf).col0)) 4 0).testBit (8 * j + b) = P.testBit (8 * (32 * (j / 32) + t j % 16) + b) := by
    intro b hb
    rw [tree_bit (s := t j) 4 fun i hi => M i (by omega) j hj b hb, Nat.zero_add]
    have l := leaf_row (nv := nv) (nf := nf) (P := P) (v := t j % 2 ^ 4) (y := j / 32) (x := j % 32) (by omega) (by omega) hb
    rwa [← ej] at l
  rw [mux_bit, M 4 (by norm_num) j hj i (by omega), show ∀ Y, Nat.shiftRight Y 4 = Y >>> 4 from fun _ => rfl, Nat.testBit_shiftRight, show 4 + (8 * j + i) = 8 * j + (i + 4) by ring, T _ (by omega), T _ (by omega), p _ (by omega), p _ (by omega),
    if_neg (by omega : ¬i + 4 < 4), if_pos hi, Nat.add_sub_cancel]
  split_ifs with c
  · have c := tb1.mp c; norm_num at c; rw [show 32 * (j / 32) + t j % 16 + 16 = 32 * (j / 32) + t j by omega]
  · have c := fun h => c (tb1.mpr h); norm_num at c; rw [show t j % 16 = t j by omega]

theorem gat_col {A : ℕ} {a : ℕ → ℕ} (M : Msk m t) (ht : ∀ j < 1024, t j < 32) (r : Rep 8 1024 A a 15) :
    Rep 8 1024 (gat (ct nv nf) m 4092 (fun P v => Nat.mul (ct nv nf).repr (Nat.land (Nat.shiftRight P (Nat.mul 256 v)) (ct nv nf).row0)) A) (fun j => a (32 * t j + j % 32)) 15 := by
  unfold gat
  simp only [force_eq]
  refine gat_fin (u := fun j => 32 * t j + j % 32) (fun j hj => by have := ht j hj; show 32 * t j + j % 32 < 1024; omega) r.le fun j hj i hi => ?_
  have h := ht j hj
  have ej : j = 32 * (j / 32) + j % 32 := by omega
  set P := Nat.lor A (Nat.shiftRight A 4092) with hP
  have p : ∀ b < 8, P.testBit (8 * (32 * (t j % 16) + j % 32) + b) = if b < 4 then (a (32 * (t j % 16) + j % 32)).testBit b else (a (32 * (t j % 16) + j % 32 + 512)).testBit (b - 4) := by
    intro b hb
    show (A ||| A >>> 4092).testBit _ = _
    rw [Nat.testBit_or, Nat.testBit_shiftRight, r.bit (j := 32 * (t j % 16) + j % 32) (by norm_num) (by omega) hb]
    split_ifs with c
    · rw [show 4092 + (8 * (32 * (t j % 16) + j % 32) + b) = 8 * (32 * (t j % 16) + j % 32 + 511) + (b + 4) by ring, r.bit (j := 32 * (t j % 16) + j % 32 + 511) (i := b + 4) (by norm_num) (by omega) (by omega), hi_no (r.le (32 * (t j % 16) + j % 32 + 511) (by omega)) (by omega)]; simp
    · rw [show 4092 + (8 * (32 * (t j % 16) + j % 32) + b) = 8 * (32 * (t j % 16) + j % 32 + 512) + (b - 4) by omega, r.bit (j := 32 * (t j % 16) + j % 32 + 512) (i := b - 4) (by norm_num) (by omega) (by omega), hi_no (r.le _ (by omega)) (by omega)]; simp
  have T : ∀ b < 8, (tree m (fun v => Nat.mul (ct nv nf).repr (Nat.land (Nat.shiftRight P (Nat.mul 256 v)) (ct nv nf).row0)) 4 0).testBit (8 * j + b) = P.testBit (8 * (32 * (t j % 16) + j % 32) + b) := by
    intro b hb
    rw [tree_bit (s := t j) 4 fun i hi => M i (by omega) j hj b hb, Nat.zero_add]
    have l := leaf_col (nv := nv) (nf := nf) (P := P) (v := t j % 2 ^ 4) (y := j / 32) (x := j % 32) (by omega) (by omega) hb
    rwa [← ej] at l
  rw [mux_bit, M 4 (by norm_num) j hj i (by omega), show ∀ Y, Nat.shiftRight Y 4 = Y >>> 4 from fun _ => rfl, Nat.testBit_shiftRight, show 4 + (8 * j + i) = 8 * j + (i + 4) by ring, T _ (by omega), T _ (by omega), p _ (by omega), p _ (by omega),
    if_neg (by omega : ¬i + 4 < 4), if_pos hi, Nat.add_sub_cancel]
  split_ifs with c
  · have c := tb1.mp c; norm_num at c; rw [show 32 * (t j % 16) + j % 32 + 512 = 32 * t j + j % 32 by omega]
  · have c := fun h => c (tb1.mpr h); norm_num at c; rw [show t j % 16 = t j by omega]

/-! ## Rows and columns exchanged -/
theorem tr1_eq (d m A : ℕ) : tr1 d m A = Sl.tr1 d m A := by unfold tr1; rw [force_eq]; rfl
theorem trm_eq : trm 0 = Sl.Q.m0 ∧ trm 1 = Sl.Q.m1 ∧ trm 2 = Sl.Q.m2 ∧ trm 3 = Sl.Q.m3 ∧ trm 4 = Sl.Q.m4 := by decide +kernel
theorem tr_ok {A : ℕ} {a : ℕ → ℕ} (r : Rep 8 1024 A a b) (hb : b < 256) : Rep 8 1024 (tr (ct nv nf) A) (fun j => a (sg j)) b := by
  have e : tr (ct nv nf) A = Sl.tr Sl.Q A := by
    obtain ⟨h0, h1, h2, h3, h4⟩ := trm_eq
    unfold tr Sl.tr
    simp only [tr1_eq]
    rw [← h0, ← h1, ← h2, ← h3, ← h4]; rfl
  rw [e]; exact tr_rep r hb
end Tammes.ColB
