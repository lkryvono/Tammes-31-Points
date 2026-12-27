import Tammes.LaneD3
import Tammes.BigRun

/-! # The prices of the stars (worker D)

`star_price`: the table value for the letters that a pair of the list knows is at most the slack of the star. `lb`: the set with one label, empty for 0. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Packed Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {K : Cas} {s : ℕ → Fin nv → ℕ} {C : Big.Cls} {i y h st c : ℕ}

/-! ## The word that a pair knows -/
/-- the letters of the number `k`, 3 bits each; 0 for an open letter -/
def ltr : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n + 1, k => (if k % 8 < 4 then 0 else k % 8) :: ltr n (k / 8)
theorem ltr_len : ∀ n k, (ltr n k).length = n
  | 0, _ => rfl
  | n + 1, k => by rw [ltr, List.length_cons, ltr_len]
theorem w5_eq (n k : ℕ) : w5 k n = wnum (ltr n k) := by
  have go : ∀ n k a, (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ a => a) (fun _ ih k a => ih (Nat.shiftRight k 3) (Nat.add (Nat.mul 5 a) (Nat.sub (Nat.land k 7) 3))) n k a : ℕ) =
      (ltr n k).foldl (fun a p => p - 3 + 5 * a) a := by
    intro n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro k a
      refine (ih _ _).trans ?_
      rw [ltr, List.foldl_cons, show Nat.shiftRight k 3 = k / 8 from Nat.shiftRight_eq_div_pow k 3]
      congr 1
      show 5 * a + (Nat.land k 7 - 3) = _
      rw [show Nat.land k 7 = k % 8 from Nat.and_two_pow_sub_one_eq_mod k 3]
      split_ifs <;> omega
  exact go n k 0

/-- the letter `p` of the pair for the known degree `w` (0: not known) while the status is `st` -/
def Opn (st p w : ℕ) : Prop := p = w ∨ p = 0 ∧ (w = 4 → st = 1 ∨ st = 3) ∧ (w = 7 → 2 ≤ st)
theorem opn_lets {q : ℕ → ℕ} {ps ws ds : List ℕ} (h4 : 1 ≤ q 4 → st = 1 ∨ st = 3) (h7 : 1 ≤ q 7 → 2 ≤ st) (h1 : List.Forall₂ (Opn st) ps ws) (h2 : List.Forall₂ (Wide.Fits q) ws ds) :
    List.Forall₂ (Lets st) ps ds := by
  induction h1 generalizing ds with
  | nil => cases h2; exact List.Forall₂.nil
  | cons a _ ih =>
    cases h2 with
    | cons b t =>
      refine List.Forall₂.cons ?_ (ih t)
      obtain ⟨b1, b2, b3⟩ := b
      refine ⟨b1, b2, ?_⟩
      rcases a with rfl | ⟨rfl, a1, a2⟩
      · rcases b3 with rfl | ⟨rfl, b3⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, fun e => h4 (e ▸ b3), fun e => h7 (e ▸ b3)⟩
      · rcases b3 with rfl | ⟨rfl, b3⟩
        · exact Or.inr ⟨rfl, a1, a2⟩
        · exact Or.inr ⟨rfl, fun e => h4 (e ▸ b3), fun e => h7 (e ▸ b3)⟩
theorem opn_word (n : ℕ) : ∀ k y, (∀ j < n, Opn st (if k / 8 ^ j % 8 < 4 then 0 else k / 8 ^ j % 8) (V.lab (V.walk i j y))) → List.Forall₂ (Opn st) (ltr n k) (V.word i n y) := by
  induction n with
  | zero => intro _ _ _; exact List.Forall₂.nil
  | succ n ih =>
    intro k y h
    refine List.Forall₂.cons (by have := h 0 (by omega); rw [pow_zero, Nat.div_one] at this; exact this) (ih _ _ fun j hj => ?_)
    have := h (j + 1) (by omega)
    rwa [pow_succ', ← Nat.div_div_eq_div_mul] at this
theorem walk_succ (V : View) (i : ℕ) : ∀ k y, V.walk i (k + 1) y = V.τ (V.walk i k y) i
  | 0, _ => rfl
  | k + 1, y => by rw [View.walk, walk_succ V i k, View.walk]

/-- the status of the state: the degrees 4 and 7 that are still possible -/
theorem star_price (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (X : Big.Ctx T z0 (free0 nv)) (S : Big.W.Slk T s v0.1 C) (r1 : φ 1 = v0.1) (hi : V.id i) (hl : V.lab i ≠ 0)
    {t k : ℕ} (wz : V.walk i (V.lab i - 1) y ≠ 0) (hk : ∀ j < V.lab i, Opn st (if k / 8 ^ j % 8 < 4 then 0 else k / 8 ^ j % 8) (V.lab (V.walk i j y)))
    (st3 : st ≤ 3) (h4 : 1 ≤ V.q 4 → st = 1 ∨ st = 3) (h7 : 1 ≤ V.q 7 → 2 ≤ st) (t0 : t = 0 → i = 1) (t1 : t = 1 → V.τ 1 i ≠ 0) (hc : c < 4) :
    tabVal4 (tb C t) st (V.lab i) (w5 k (V.lab i)) c ≤ s c (φ i) := by
  have e := R.lab i hi hl
  obtain ⟨d4, d7⟩ := X.reg (φ i)
  obtain ⟨n, hn⟩ : ∃ n, V.lab i = n + 4 := ⟨V.lab i - 4, by omega⟩
  have hd : deg T (φ i) = n + 4 := by rw [← e, hn]
  have tz : V.τ y i ≠ 0 := fun h => wz (by rw [hn, show n + 4 - 1 = (n + 2) + 1 by omega, View.walk, h, R.walk_zero])
  have iy := (R.map.dom _ _ tz).1
  have ed : T.edge (φ i) (φ y) := X.ht.rev (R.map.edge _ _ tz).1
  have F := R.word (x := i) X.reg (n + 3) y iy (by rw [hn] at wz; exact wz)
  have L := opn_lets h4 h7 (opn_word (st := st) (V := V) (i := i) (n + 3 + 1) k y (by rw [hn] at hk; exact hk)) F
  rw [hn, w5_eq]
  have len : (letters T (φ i) (n + 3 + 1) (φ y)).length = n + 4 := letters_len _ _ _ _
  rcases t with _ | _ | t
  · obtain rfl := t0 rfl
    rw [r1, S.d0] at hd
    have a := S.tab0 c hc st st3 _ _ (by rw [len, hd]) L
    rw [hd] at a
    refine a.trans ?_
    have b := S.le0 c hc (φ y) (by rw [← r1]; exact ed)
    rw [hd] at b; rw [r1]; exact b
  · have a := S.tab1 (n + 4) (by omega) (by omega) c hc st st3 _ _ len L
    refine a.trans ?_
    have b := S.le1 c hc (φ i) (φ y) (by rw [← r1]; exact X.ht.rev (R.map.edge _ _ (t1 rfl)).1) ed
    rw [hd] at b; exact b
  · have a := S.tab2 (n + 4) (by omega) (by omega) c hc st st3 _ _ len L
    refine a.trans ?_
    have b := S.le2 c hc (φ i) (φ y) ed
    rw [hd] at b; exact b

/-! ## One label -/
/-- the set of the label, empty for 0 -/
def lb (i : ℕ) : ℕ := if i = 0 then 0 else 2 ^ i
theorem lb_bit (i x : ℕ) : (lb i).testBit x = true ↔ i ≠ 0 ∧ x = i := by
  unfold lb; split_ifs with h
  · simp [h]
  · rw [Nat.testBit_two_pow]; simp [h, eq_comm]
theorem lb_lt (h : i < 32) : Lt (lb i) := lt_of_bit fun x hx => by have := (lb_bit i x).mp hx; omega
/-- `F` or 0 -/
def fb (b : Bool) : ℕ := bif b then F else 0
theorem flag_fb (p : Prop) [Decidable p] : flag p = fb (decide p) := by unfold flag fb; by_cases h : p <;> simp [h]
def num5 (a b c d e : Bool) : ℕ := a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat + 16 * e.toNat
theorem ch_up : ∀ a b c d e : Bool, Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.mul 0xfffffffe 1) (Nat.xor (Nat.mul (pat 0) 1) (fb a))) (Nat.xor (Nat.mul (pat 1) 1) (fb b)))
    (Nat.xor (Nat.mul (pat 2) 1) (fb c))) (Nat.xor (Nat.mul (pat 3) 1) (fb d))) (Nat.xor (Nat.mul (pat 4) 1) (fb e)) = lb (num5 a b c d e) := by decide +kernel
theorem ch_dn : ∀ a b c d e : Bool, Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.mul 0xfffffffe 1) (Nat.xor (Nat.mul (pat 4) 1) (fb e))) (Nat.xor (Nat.mul (pat 3) 1) (fb d)))
    (Nat.xor (Nat.mul (pat 2) 1) (fb c))) (Nat.xor (Nat.mul (pat 1) 1) (fb b))) (Nat.xor (Nat.mul (pat 0) 1) (fb a)) = lb (num5 a b c d e) := by decide +kernel
theorem num5_bits (x : ℕ) (hx : x < 32) : num5 (x.testBit 0) (x.testBit 1) (x.testBit 2) (x.testBit 3) (x.testBit 4) = x := by
  revert x; decide +kernel
/-- `oh`: the label in the bits `b .. b + 4` -/
theorem oh_lb (D b : ℕ) : oh 1 D b = lb (D / 2 ^ b % 32) := by
  have e : ∀ i, Nat.mul F (Nat.land (Nat.shiftRight D (Nat.add b i)) 1) = fb (D.testBit (b + i)) := fun i => by rw [sp_eq, flag_fb]; simp
  have := ch_up (D.testBit (b + 0)) (D.testBit (b + 1)) (D.testBit (b + 2)) (D.testBit (b + 3)) (D.testBit (b + 4))
  rw [← e, ← e, ← e, ← e, ← e] at this
  refine Eq.trans this ?_
  congr 1
  have b5 : ∀ i < 5, (D / 2 ^ b % 32).testBit i = D.testBit (b + i) := fun i hi => by
    rw [show 32 = 2 ^ 5 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm i]; simp [hi]
  rw [← num5_bits (D / 2 ^ b % 32) (Nat.mod_lt _ (by norm_num)), b5 0, b5 1, b5 2, b5 3, b5 4] <;> norm_num

/-! ## The functions of a star -/
def nzz (X : ℕ) : ℕ := Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW 1)) 31) 1)
def nn (X : ℕ) : ℕ := Nat.xor (Nat.mul F 1) X
theorem fb_bit0 (b : Bool) : (fb b).testBit 0 = b := by cases b <;> decide
theorem nn_bit0 (X : ℕ) : (nn X).testBit 0 = !X.testBit 0 := by
  show (F * 1 ^^^ X).testBit 0 = _
  rw [Nat.testBit_xor, mul_one, F_bit]; simp
theorem nzz_fb {X : ℕ} (h : Lt X) : nzz X = fb (decide (∃ y, 1 ≤ y ∧ X.testBit y = true)) := (nz_eq h).trans (flag_fb _)
/-- is the label `y` in the set `L`? -/
theorem nzz_lb {L : ℕ} (hy : y < 32) : nzz (Nat.land L (lb y)) = fb (decide (y ≠ 0) && L.testBit y) := by
  rw [nzz_fb (land_lt' (lb_lt hy) L)]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨x, h1, h2⟩
    rw [land_eq, Nat.testBit_and, Bool.and_eq_true, lb_bit] at h2
    obtain ⟨h2, h3, rfl⟩ := h2; exact ⟨h3, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨y, by omega, by rw [land_eq, Nat.testBit_and, Bool.and_eq_true, lb_bit]; exact ⟨h2, h1, rfl⟩⟩
theorem nzz_lb' {L : ℕ} (hy : y < 32) : nzz (Nat.land (lb y) L) = fb (decide (y ≠ 0) && L.testBit y) := by
  rw [← nzz_lb hy]; congr 1; exact Nat.and_comm _ _
theorem sel_lb {f : ℕ → ℕ} {n : ℕ} (hf : ∀ i, Lt (f i)) (hi : i < 32) (x : ℕ) : (sel 1 f (lb i) n).testBit x = (decide (i ≠ 0 ∧ i < n) && (f i).testBit x) := by
  unfold sel
  rw [Bool.eq_iff_iff, orN_bit, Bool.and_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨j, hj, h⟩
    rw [sp_eq, land_eq, Nat.testBit_and, Bool.and_eq_true, flag_bit, Bool.and_eq_true, decide_eq_true_iff, lb_bit] at h
    obtain ⟨h1, ⟨h2, rfl⟩, -⟩ := h
    exact ⟨⟨h2, hj⟩, h1⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨i, h2, ?_⟩
    rw [sp_eq, land_eq, Nat.testBit_and, Bool.and_eq_true, flag_bit, Bool.and_eq_true, decide_eq_true_iff, lb_bit]
    exact ⟨h3, ⟨h1, rfl⟩, by simpa using (hf i).bit h3⟩

/-- the next neighbour of the centre `v` after `X` -/
def nxt (s : St) (n v X : ℕ) : ℕ :=
  let R := fun b => sel 1 (s.p b) v n
  Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.mul 0xfffffffe 1) (Nat.xor (Nat.mul (pat 4) 1) (nzz (Nat.land (R 4) X)))) (Nat.xor (Nat.mul (pat 3) 1) (nzz (Nat.land (R 3) X))))
    (Nat.xor (Nat.mul (pat 2) 1) (nzz (Nat.land (R 2) X)))) (Nat.xor (Nat.mul (pat 1) 1) (nzz (Nat.land (R 1) X)))) (Nat.xor (Nat.mul (pat 0) 1) (nzz (Nat.land (R 0) X)))
variable {t : St}
theorem p_lt (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) {b : ℕ} (hb : b < 5) (y : ℕ) : Lt (t.p b y) := lt_of_bit fun x h => by
  rw [P.p b hb x y] at h
  refine id_lt P (R.map.dom x y fun k => ?_).1
  rw [k] at h; simp at h
theorem nxt_lb (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) {n : ℕ} (hi : i < 32) (i0 : i ≠ 0) (hy : y < 32) : nxt t n (lb i) (lb y) = lb (if i < n then V.τ y i else 0) := by
  unfold nxt
  simp only [nzz_lb hy]
  rw [ch_dn]
  congr 1
  have τ31 : V.τ y i < 32 := by
    by_contra h; have := id_lt P (R.map.dom y i (by omega)).2.2; omega
  have τ0 : y = 0 → V.τ y i = 0 := fun h => by by_contra k; have := (R.map.dom _ _ k).1.1; omega
  have b : ∀ b < 5, (decide (y ≠ 0) && (sel 1 (t.p b) (lb i) n).testBit y) = (if i < n then V.τ y i else 0).testBit b := fun b hb => by
    rw [sel_lb (fun j => p_lt R P hb j) hi, P.p b hb]
    by_cases h : i < n
    · by_cases h0 : y = 0
      · rw [if_pos h, τ0 h0]; simp
      · simp [h, h0, i0]
    · simp [h]
  rw [b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), b 4 (by norm_num)]
  exact num5_bits _ (by split_ifs <;> omega)

/-- three bits for the degree of the label `X`, from the place `k` on -/
def cdd (a b c X k : ℕ) : ℕ := Nat.lor (Nat.land (nzz (Nat.land X a)) (Nat.shiftLeft 1 k)) (Nat.lor (Nat.land (nzz (Nat.land X b)) (Nat.shiftLeft 1 (Nat.add k 1))) (Nat.land (nzz (Nat.land X c)) (Nat.shiftLeft 1 (Nat.add k 2))))
theorem fb_shl (b : Bool) {k : ℕ} (hk : k < 32) (x : ℕ) : (Nat.land (fb b) (Nat.shiftLeft 1 k)).testBit x = (b && decide (x = k)) := by
  show (fb b &&& (1 <<< k)).testBit x = _
  rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow]
  unfold fb
  by_cases h : x = k
  · subst h
    cases b
    · rw [cond_false, Nat.zero_testBit]; try rfl
    · rw [cond_true, F_bit, decide_eq_true hk, decide_eq_true rfl]
  · rw [decide_eq_false h, decide_eq_false fun e => h e.symm, Bool.and_false, Bool.and_false]
theorem cdd_bit {a b c k : ℕ} (hy : y < 32) (hk : k + 2 < 32) (x : ℕ) : (cdd a b c (lb y) k).testBit x =
    (decide (y ≠ 0) && ((a.testBit y && decide (x = k)) || (b.testBit y && decide (x = k + 1)) || (c.testBit y && decide (x = k + 2)))) := by
  show (Nat.land (nzz _) _ ||| (Nat.land (nzz _) _ ||| Nat.land (nzz _) _)).testBit x = _
  rw [nzz_lb' hy, nzz_lb' hy, nzz_lb' hy, Nat.testBit_or, Nat.testBit_or, fb_shl _ (by omega), fb_shl _ (show Nat.add k 1 < 32 by show k + 1 < 32; omega), fb_shl _ (show Nat.add k 2 < 32 from hk)]
  show _ = _
  cases decide (y ≠ 0) <;> simp [Bool.or_assoc]

/-- the number of the known part of the star with the labels `x k`; `r`: the row of the root -/
def wrd7 (s : St) (r v : ℕ) (x : ℕ → ℕ) : ℕ :=
  Nat.lor (orN (fun k => cdd (Nat.lor (s.l 1) (s.l 3)) (Nat.lor (s.l 2) (s.l 3)) (lab s.l) (x k) (Nat.mul 3 k)) 7)
    (Nat.lor (Nat.lor (Nat.land (nzz (Nat.land v (Nat.lor (s.l 1) (s.l 3)))) (Nat.shiftLeft 1 21)) (Nat.land (nzz (Nat.land v (Nat.lor (s.l 2) (s.l 3)))) (Nat.shiftLeft 1 22)))
      (Nat.lor (Nat.land (nzz (Nat.land v r)) (Nat.shiftLeft 1 23)) (Nat.land (nzz (Nat.land v (nn (Nat.lor r (Nat.mul 2 1))))) (Nat.shiftLeft 1 24))))
/-- the bits of the word: the letter `j`, the degree of the centre, its place -/
theorem wrd7_bit {Y : ℕ → ℕ} {r : ℕ} (hr : Lt r) (hY : ∀ k < 7, Y k < 32) (hi : i < 32) (i0 : i ≠ 0) :
    (∀ j < 7, ∀ m < 3, (wrd7 t r (lb i) fun k => lb (Y k)).testBit (3 * j + m) = (decide (Y j ≠ 0) &&
      (((Nat.lor (t.l 1) (t.l 3)).testBit (Y j) && decide (m = 0)) || ((Nat.lor (t.l 2) (t.l 3)).testBit (Y j) && decide (m = 1)) || ((lab t.l).testBit (Y j) && decide (m = 2))))) ∧
    (wrd7 t r (lb i) fun k => lb (Y k)).testBit 21 = (Nat.lor (t.l 1) (t.l 3)).testBit i ∧ (wrd7 t r (lb i) fun k => lb (Y k)).testBit 22 = (Nat.lor (t.l 2) (t.l 3)).testBit i ∧
    (wrd7 t r (lb i) fun k => lb (Y k)).testBit 23 = r.testBit i ∧ (wrd7 t r (lb i) fun k => lb (Y k)).testBit 24 = (!r.testBit i && decide (i ≠ 1)) := by
  have o : ∀ x, (orN (fun k => cdd (Nat.lor (t.l 1) (t.l 3)) (Nat.lor (t.l 2) (t.l 3)) (lab t.l) (lb (Y k)) (Nat.mul 3 k)) 7).testBit x = true ↔ ∃ k < 7, (decide (Y k ≠ 0) &&
      (((Nat.lor (t.l 1) (t.l 3)).testBit (Y k) && decide (x = 3 * k)) || ((Nat.lor (t.l 2) (t.l 3)).testBit (Y k) && decide (x = 3 * k + 1)) || ((lab t.l).testBit (Y k) && decide (x = 3 * k + 2)))) = true := fun x => by
    rw [orN_bit]
    exact exists_congr fun k => and_congr_right fun hk => by rw [show Nat.mul 3 k = 3 * k from rfl, cdd_bit (hY k hk) (show 3 * k + 2 < 32 by omega)]
  have big : ∀ x, 21 ≤ x → (orN (fun k => cdd (Nat.lor (t.l 1) (t.l 3)) (Nat.lor (t.l 2) (t.l 3)) (lab t.l) (lb (Y k)) (Nat.mul 3 k)) 7).testBit x = false := fun x hx => by
    rw [Bool.eq_false_iff]; intro h
    obtain ⟨k, hk, h⟩ := (o x).mp h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    omega
  have tw : (Nat.lor r (Nat.mul 2 1)).testBit i = (r.testBit i || decide (i = 1)) := by
    show (r ||| 2 ^ 1).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_two_pow]; simp [eq_comm]
  have hn : (nn (Nat.lor r (Nat.mul 2 1))).testBit i = (!r.testBit i && decide (i ≠ 1)) := by
    unfold nn
    rw [no_bit (lor_lt hr (by norm_num [Lt])), tw]; simp [hi]
  have e : ∀ x, (wrd7 t r (lb i) fun k => lb (Y k)).testBit x = ((orN (fun k => cdd (Nat.lor (t.l 1) (t.l 3)) (Nat.lor (t.l 2) (t.l 3)) (lab t.l) (lb (Y k)) (Nat.mul 3 k)) 7).testBit x ||
      ((((Nat.lor (t.l 1) (t.l 3)).testBit i && decide (x = 21)) || ((Nat.lor (t.l 2) (t.l 3)).testBit i && decide (x = 22))) || ((r.testBit i && decide (x = 23)) || ((!r.testBit i && decide (i ≠ 1)) && decide (x = 24))))) := fun x => by
    have d : decide (i ≠ 0) = true := decide_eq_true i0
    show (_ ||| ((Nat.land (nzz _) (Nat.shiftLeft 1 21) ||| Nat.land (nzz _) (Nat.shiftLeft 1 22)) ||| (Nat.land (nzz _) (Nat.shiftLeft 1 23) ||| Nat.land (nzz _) (Nat.shiftLeft 1 24)))).testBit x = _
    rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, nzz_lb' hi, nzz_lb' hi, nzz_lb' hi, nzz_lb' hi, hn, fb_shl _ (show 21 < 32 by norm_num), fb_shl _ (show 22 < 32 by norm_num), fb_shl _ (show 23 < 32 by norm_num), fb_shl _ (show 24 < 32 by norm_num), d, Bool.true_and, Bool.true_and, Bool.true_and, Bool.true_and]
  refine ⟨fun j hj m hm => ?_, ?_, ?_, ?_, ?_⟩
  · rw [e, Bool.eq_iff_iff, Bool.or_eq_true, o]
    have n1 : ¬3 * j + m = 21 := by omega
    have n2 : ¬3 * j + m = 22 := by omega
    have n3 : ¬3 * j + m = 23 := by omega
    have n4 : ¬3 * j + m = 24 := by omega
    simp only [n1, n2, n3, n4, decide_false, Bool.and_false, Bool.or_false, Bool.false_eq_true, or_false]
    constructor
    · rintro ⟨k, hk, h⟩
      have : k = j := by simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; omega
      subst this
      have a1 : (3 * k + m = 3 * k) = (m = 0) := propext (by omega)
      have a2 : (3 * k + m = 3 * k + 1) = (m = 1) := propext (by omega)
      have a3 : (3 * k + m = 3 * k + 2) = (m = 2) := propext (by omega)
      simpa only [a1, a2, a3] using h
    · intro h
      refine ⟨j, hj, ?_⟩
      have a1 : (3 * j + m = 3 * j) = (m = 0) := propext (by omega)
      have a2 : (3 * j + m = 3 * j + 1) = (m = 1) := propext (by omega)
      have a3 : (3 * j + m = 3 * j + 2) = (m = 2) := propext (by omega)
      simpa only [a1, a2, a3] using h
  all_goals rw [e, big _ (by norm_num)]; simp

/-! ## One star of the list -/
/-- the prices of a pair: the lanes of the table value -/
theorem pick {f : ℕ → ℕ} (hf : ∀ j, f j < 32768) {b d : ℕ} (hb : b < 2 ^ 32) (hd : d < 2 ^ 32) (e : pk f = b ||| d <<< 32) (hc : c < 4) :
    Nat.land (Nat.lor (Nat.land (if c.testBit 1 then d else b) (nn (if c.testBit 0 then F else 0))) (Nat.land (Nat.shiftRight (if c.testBit 1 then d else b) 16) (if c.testBit 0 then F else 0)))
      (Nat.land F (Nat.mul 0x7fff 1)) = f c := by
  have h0 := hf 0; have h1 := hf 1; have h2 := hf 2; have h3 := hf 3
  have e' : b ||| d <<< 32 = b + 2 ^ 32 * d := by
    rw [Nat.shiftLeft_eq, Nat.or_comm, mul_comm d, ← Nat.two_pow_add_eq_or_of_lt hb, add_comm]
  have e2 : pk f = f 0 + 2 ^ 16 * f 1 + 2 ^ 32 * (f 2 + 2 ^ 16 * f 3) := by
    simp only [pk, packSum, sum_range_succ, range_zero, sum_empty]; norm_num; ring
  rw [e', e2] at e
  have hb' : b = f 0 + 2 ^ 16 * f 1 := by omega
  have hd' : d = f 2 + 2 ^ 16 * f 3 := by omega
  have A : ∀ X < 2 ^ 32, Nat.land (Nat.lor (Nat.land X (nn 0)) (Nat.land (Nat.shiftRight X 16) 0)) (Nat.land F (Nat.mul 0x7fff 1)) = X % 32768 := fun X hX => by
    rw [show nn 0 = 2 ^ 32 - 1 from by decide, show Nat.land F (Nat.mul 0x7fff 1) = 2 ^ 15 - 1 from by decide]
    show ((X &&& (2 ^ 32 - 1)) ||| (X >>> 16 &&& 0)) &&& (2 ^ 15 - 1) = _
    rw [Nat.and_zero, Nat.or_zero, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hX]
  have B : ∀ X < 2 ^ 32, Nat.land (Nat.lor (Nat.land X (nn F)) (Nat.land (Nat.shiftRight X 16) F)) (Nat.land F (Nat.mul 0x7fff 1)) = X / 65536 % 32768 := fun X hX => by
    rw [show nn F = 0 from by decide, show Nat.land F (Nat.mul 0x7fff 1) = 2 ^ 15 - 1 from by decide]
    show ((X &&& 0) ||| (X >>> 16 &&& F)) &&& (2 ^ 15 - 1) = _
    rw [Nat.and_zero, Nat.zero_or, F_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    omega
  interval_cases c
  · exact (A b hb).trans (by omega)
  · exact (B b hb).trans (by omega)
  · exact (A d hd).trans (by omega)
  · exact (B d hd).trans (by omega)

def fullK (s : St) : ℕ := orN (fun d => Nat.land (s.l d) (s.g (Nat.add d 4))) 4
def spp (i X : ℕ) : ℕ := Nat.mul F (Nat.land (Nat.shiftRight X i) 1)
def q1K (Q wd : ℕ) : ℕ :=
  let fg := Nat.land (Nat.land wd (Nat.mul 0x124924 1)) (nn Q)
  Nat.lor (Nat.land (Nat.xor wd Q) (Nat.lor (Nat.mul 7 (Nat.shiftRight (Nat.land Q (Nat.mul 0x124924 1)) 2)) (Nat.mul 0x1e00000 1)))
    (Nat.lor (Nat.land (Nat.land fg (nn (Nat.lor (Nat.shiftLeft wd 1) (Nat.shiftLeft wd 2)))) (nn (spp 25 Q))) (Nat.land (Nat.land fg (Nat.land (Nat.shiftLeft wd 1) (Nat.shiftLeft wd 2))) (nn (spp 26 Q))))
def endK (h0 h1 : ℕ) (x : ℕ → ℕ) : ℕ :=
  Nat.lor (Nat.land (nn (nzz (x 3))) (nn (Nat.lor h0 h1))) (Nat.lor (Nat.land (nn (nzz (x 4))) (Nat.land h0 (nn h1))) (Nat.lor (Nat.land (nn (nzz (x 5))) (Nat.land h1 (nn h0))) (Nat.land (nn (nzz (x 6))) (Nat.land h0 h1))))
def stK (K : Cas) (s : St) (Q : ℕ) : ℕ := Nat.lor (Nat.land (av 1 K s.n 0) (nn (spp 25 Q))) (Nat.land (av 1 K s.n 3) (nn (spp 26 Q)))
def xs (s : St) (n v u k : ℕ) : ℕ := Nat.rec u (fun _ X => nxt s n v X) k
def prK (c0 V : ℕ) : ℕ := Nat.land (Nat.lor (Nat.land V (nn c0)) (Nat.land (Nat.shiftRight V 16) c0)) (Nat.land F (Nat.mul 0x7fff 1))
/-- the kernel function in these words -/
theorem starC_eq (K : Cas) (rs : ℕ) (s : St) (c0 W Q V : ℕ) (z : Ss) : starC 1 K rs s F c0 W Q V z 0 =
    ⟨0, Nat.lor z.e (Nat.land F (Nat.lor (Nat.lor (nn (nzz (Nat.land (oh 1 W 1) (fullK s)))) (nzz (Nat.shiftLeft (q1K Q (wrd7 s (s.q 1) (oh 1 W 1) (xs s K.n (oh 1 W 1) (oh 1 W 6)))) 1)))
      (Nat.lor (Nat.lor (endK (nzz (Nat.land (oh 1 W 1) (Nat.lor (s.l 1) (s.l 3)))) (nzz (Nat.land (oh 1 W 1) (Nat.lor (s.l 2) (s.l 3)))) (xs s K.n (oh 1 W 1) (oh 1 W 6))) (stK K s Q)) (nzz (Nat.land z.seen (oh 1 W 1)))))),
      Nat.lor z.seen (oh 1 W 1), Nat.add z.sum (prK c0 V)⟩ := rfl

/-! ## What a star without error says -/
theorem nn_bit (X : ℕ) {b : ℕ} (hb : b < 32) : (nn X).testBit b = !X.testBit b := by
  show (F * 1 ^^^ X).testBit b = _
  rw [Nat.testBit_xor, mul_one, F_bit, decide_eq_true hb, Bool.true_xor]
theorem spp_bit (i X : ℕ) {b : ℕ} (hb : b < 32) : (spp i X).testBit b = X.testBit i := by
  unfold spp; rw [sp_eq, flag_bit, decide_eq_true hb, Bool.and_true]; simp
theorem bits3 : ∀ x < 8, x = (x.testBit 0).toNat + 2 * (x.testBit 1).toNat + 4 * (x.testBit 2).toNat := by decide
theorem dig8_bit (X j : ℕ) {m : ℕ} (hm : m < 3) : (X / 8 ^ j % 8).testBit m = X.testBit (3 * j + m) := by
  rw [show 8 ^ j = 2 ^ (3 * j) by rw [pow_mul]; norm_num, show 8 = 2 ^ 3 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm m, decide_eq_true hm, Bool.true_and]
theorem dig8 (X j : ℕ) : X / 8 ^ j % 8 = (X.testBit (3 * j)).toNat + 2 * (X.testBit (3 * j + 1)).toNat + 4 * (X.testBit (3 * j + 2)).toNat := by
  rw [← dig8_bit X j (show 1 < 3 by norm_num), ← dig8_bit X j (show 2 < 3 by norm_num), ← Nat.add_zero (3 * j), ← dig8_bit X j (show 0 < 3 by norm_num)]
  exact bits3 _ (Nat.mod_lt _ (by norm_num))
theorem two_bits (X a : ℕ) : X / 2 ^ a % 4 = (X.testBit a).toNat + 2 * (X.testBit (a + 1)).toNat := by
  have : ∀ x < 4, x = (x.testBit 0).toNat + 2 * (x.testBit 1).toNat := by decide
  have e : ∀ m < 2, (X / 2 ^ a % 4).testBit m = X.testBit (a + m) := fun m hm => by
    rw [show 4 = 2 ^ 2 by norm_num, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, add_comm m, decide_eq_true hm, Bool.true_and]
  have := this _ (Nat.mod_lt (X / 2 ^ a) (show 0 < 4 by norm_num))
  rwa [e 0 (by norm_num), e 1 (by norm_num)] at this
theorem c12 : ∀ j < 7, (0x124924 : ℕ).testBit (3 * j + 2) = true := by decide
theorem c12' (p : ℕ) : (0x124924 : ℕ).testBit (3 * p + 1 + 2) = false ∧ (0x124924 : ℕ).testBit (3 * p + 2 + 2) = false := by
  by_cases h : p < 7
  · revert h; revert p; decide
  · exact ⟨Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 21 ≤ 3 * p + 1 + 2 by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 21 ≤ 3 * p + 2 + 2 by omega)))⟩
theorem seven {Q j m : ℕ} (hj : j < 7) (hm : m < 3) (h : Q.testBit (3 * j + 2) = true) : (7 * ((Q &&& 0x124924) >>> 2)).testBit (3 * j + m) = true := by
  have b : ∀ x, ((Q &&& 0x124924) >>> 2).testBit x = (Q.testBit (x + 2) && (0x124924 : ℕ).testBit (x + 2)) := fun x => by
    rw [Nat.testBit_shiftRight, Nat.testBit_and, add_comm 2]
  have d : ∀ p, ((Q &&& 0x124924) >>> 2) / 8 ^ p % 8 = (((Q &&& 0x124924) >>> 2).testBit (3 * p)).toNat := fun p => by
    rw [dig8, b (3 * p + 1), b (3 * p + 2), (c12' p).1, (c12' p).2]; simp
  have lt : ∀ p, 7 * (((Q &&& 0x124924) >>> 2) / 8 ^ p % 8) < 8 := fun p => by rw [d]; have := Bool.toNat_lt (((Q &&& 0x124924) >>> 2).testBit (3 * p)); omega
  rw [← dig8_bit _ j hm, Rec.dig_mul (by norm_num) lt, d, b, h, c12 j hj]
  revert m; decide

/-- the walk around `i` in the rows below `n` -/
def Yy (V : View) (n i y : ℕ) : ℕ → ℕ
  | 0 => y
  | k + 1 => if i < n then V.τ (Yy V n i y k) i else 0
theorem tau0 (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (i : ℕ) : V.τ 0 i = 0 := by by_contra k; have := (R.map.dom _ _ k).1.1; omega
theorem tau32 (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) (x i : ℕ) : V.τ x i < 32 := by
  by_contra h; have := id_lt P (R.map.dom x i (by omega)).2.2; omega
theorem Yy_lt (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) {n : ℕ} (hy : y < 32) : ∀ k, Yy V n i y k < 32
  | 0 => hy
  | k + 1 => by unfold Yy; split_ifs; exacts [tau32 R P _ _, by norm_num]
theorem xs_lb (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) {n : ℕ} (hi : i < 32) (i0 : i ≠ 0) (hy : y < 32) : xs t n (lb i) (lb y) = fun k => lb (Yy V n i y k) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    show nxt t n (lb i) (xs t n (lb i) (lb y) k) = _
    rw [ih, nxt_lb R P hi i0 (Yy_lt R P hy k)]; rfl
theorem Yy_ids (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) {n k : ℕ} (h : Yy V n i y (k + 1) ≠ 0) : V.id (Yy V n i y k) ∧ V.id (Yy V n i y (k + 1)) := by
  have e : i < n := by by_contra k; exact h (if_neg k)
  have h' : V.τ (Yy V n i y k) i ≠ 0 := by rwa [Yy, if_pos e] at h
  have := R.map.dom _ _ h'
  exact ⟨this.1, by rw [Yy, if_pos e]; exact this.2.2⟩
theorem Yy_down (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) {n k : ℕ} (h : Yy V n i y k ≠ 0) : ∀ j ≤ k, Yy V n i y j ≠ 0 := by
  induction k with
  | zero => intro j hj; obtain rfl : j = 0 := (by omega); exact h
  | succ k ih =>
    intro j hj
    rcases Nat.lt_or_ge j (k + 1) with h' | h'
    · exact ih (by have := (Yy_ids R h).1.1; omega) j (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact h
theorem Yy_walk (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) {n k : ℕ} (h : Yy V n i y (k + 1) ≠ 0) (j : ℕ) : Yy V n i y j = V.walk i j y := by
  have e : i < n := by by_contra k; exact h (if_neg k)
  induction j with
  | zero => rfl
  | succ j ih => rw [walk_succ, ← ih, Yy, if_pos e]

theorem b57 (P : Rep t V Hs) (x : ℕ) : (Nat.lor (t.l 1) (t.l 3)).testBit x = true ↔ V.id x ∧ (V.lab x = 5 ∨ V.lab x = 7) := by
  rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, P.l 1 (by norm_num), P.l 3 (by norm_num), ← and_or_left]
theorem b67 (P : Rep t V Hs) (x : ℕ) : (Nat.lor (t.l 2) (t.l 3)).testBit x = true ↔ V.id x ∧ (V.lab x = 6 ∨ V.lab x = 7) := by
  rw [lor_eq, Nat.testBit_or, Bool.or_eq_true, P.l 2 (by norm_num), P.l 3 (by norm_num), ← and_or_left]

theorem q1K_lt (Q wd : ℕ) : q1K Q wd < 2 ^ 31 := by
  have k : Nat.shiftRight (Nat.land Q (Nat.mul 0x124924 1)) 2 ≤ 0x124924 / 4 := by
    rw [show Nat.shiftRight (Nat.land Q (Nat.mul 0x124924 1)) 2 = (Q &&& 0x124924) / 2 ^ 2 from Nat.shiftRight_eq_div_pow _ _]
    exact Nat.div_le_div_right Nat.and_le_right
  have f : ∀ X Y, Nat.land (Nat.land (Nat.land wd (Nat.mul 0x124924 1)) X) Y < 2 ^ 31 := fun X Y =>
    lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_left (lt_of_le_of_lt Nat.and_le_right (by norm_num)))
  have g : Nat.lor (Nat.mul 7 (Nat.shiftRight (Nat.land Q (Nat.mul 0x124924 1)) 2)) (Nat.mul 0x1e00000 1) < 2 ^ 31 :=
    Nat.or_lt_two_pow (by show 7 * _ < _; omega) (by norm_num)
  exact Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right g) (Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_left (f _ (nn (Nat.lor (Nat.shiftLeft wd 1) (Nat.shiftLeft wd 2))))) (lt_of_le_of_lt Nat.and_le_left (f _ (Nat.land (Nat.shiftLeft wd 1) (Nat.shiftLeft wd 2)))))
/-- the pair of the list agrees with the word of the state -/
theorem q1K_zero {Q wd : ℕ} (h : nzz (Nat.shiftLeft (q1K Q wd) 1) = fb false) :
    (∀ j < 7, ∀ m < 3, Q.testBit (3 * j + 2) = true → wd.testBit (3 * j + m) = Q.testBit (3 * j + m)) ∧ (∀ b, 21 ≤ b → b < 25 → wd.testBit b = Q.testBit b) ∧
    ∀ j < 7, Q.testBit (3 * j + 2) = false → wd.testBit (3 * j + 2) = true →
      (wd.testBit (3 * j) = false → wd.testBit (3 * j + 1) = false → Q.testBit 25 = true) ∧ (wd.testBit (3 * j) = true → wd.testBit (3 * j + 1) = true → Q.testBit 26 = true) := by
  have lt : Lt (Nat.shiftLeft (q1K Q wd) 1) := by
    have := q1K_lt Q wd
    show q1K Q wd <<< 1 < _
    rw [Nat.shiftLeft_eq]; omega
  have z : ∀ b, (q1K Q wd).testBit b = false := fun b => by
    rw [Bool.eq_false_iff]; intro k
    rw [nzz_fb lt] at h
    have : decide (∃ y, 1 ≤ y ∧ (Nat.shiftLeft (q1K Q wd) 1).testBit y = true) = false := by
      have := congrArg (fun X => X.testBit 0) h
      simpa only [fb_bit0] using this
    refine of_decide_eq_false this ⟨b + 1, by omega, ?_⟩
    rw [shl_eq, Nat.testBit_shiftLeft]; simpa using k
  have z' : ∀ b < 32, ((wd.testBit b ^^ Q.testBit b) && ((7 * ((Q &&& 0x124924) >>> 2)).testBit b || (0x1e00000 : ℕ).testBit b)) = false ∧
      (((wd.testBit b && (0x124924 : ℕ).testBit b) && !Q.testBit b) && (!((wd <<< 1).testBit b || (wd <<< 2).testBit b)) && (!Q.testBit 25)) = false ∧
      (((wd.testBit b && (0x124924 : ℕ).testBit b) && !Q.testBit b) && ((wd <<< 1).testBit b && (wd <<< 2).testBit b) && (!Q.testBit 26)) = false := fun b hb => by
    have := z b
    unfold q1K at this
    simp only [lor_eq, land_eq, xor_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, nn_bit _ hb, spp_bit _ _ hb, Bool.or_eq_false_iff] at this
    exact this
  refine ⟨fun j hj m hm h => ?_, fun b h1 h2 => ?_, fun j hj h1 h2 => ?_⟩
  · have := (z' (3 * j + m) (by omega)).1
    rw [seven hj hm h, Bool.true_or, Bool.and_true] at this
    simpa using this
  · have := (z' b (by omega)).1
    rw [show (0x1e00000 : ℕ).testBit b = true by interval_cases b <;> rfl, Bool.or_true, Bool.and_true] at this
    simpa using this
  · have := z' (3 * j + 2) (by omega)
    have s1 : (wd <<< 1).testBit (3 * j + 2) = wd.testBit (3 * j + 1) := by rw [Nat.testBit_shiftLeft]; simp
    have s2 : (wd <<< 2).testBit (3 * j + 2) = wd.testBit (3 * j) := by rw [Nat.testBit_shiftLeft]; simp
    rw [s1, s2, h1, h2, c12 j hj] at this
    exact ⟨fun a b => by simpa [a, b] using this.2.1, fun a b => by simpa [a, b] using this.2.2⟩

theorem five {A B C D E : ℕ} (h : Nat.land F (Nat.lor (Nat.lor A B) (Nat.lor (Nat.lor C D) E)) = 0) :
    A.testBit 0 = false ∧ B.testBit 0 = false ∧ C.testBit 0 = false ∧ D.testBit 0 = false ∧ E.testBit 0 = false := by
  have b : (F &&& ((A ||| B) ||| ((C ||| D) ||| E))).testBit 0 = false := by
    rw [show F &&& ((A ||| B) ||| ((C ||| D) ||| E)) = 0 from h]; exact Nat.zero_testBit 0
  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, F_bit, decide_eq_true (show 0 < 32 by norm_num), Bool.true_and,
    Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at b
  exact ⟨b.1.1, b.1.2, b.2.1.1, b.2.1.2, b.2.2⟩
theorem endK_bit (a b : Bool) (x : ℕ → ℕ) (c : ℕ → Bool) (hx : ∀ k, nzz (x k) = fb (c k)) (h : (endK (fb a) (fb b) x).testBit 0 = false) :
    c (3 + a.toNat + 2 * b.toNat) = true := by
  unfold endK at h
  rw [hx, hx, hx, hx] at h
  cases a <;> cases b
  · show c 3 = true
    cases h3 : c 3
    · rw [h3] at h; revert h; cases c 4 <;> cases c 5 <;> cases c 6 <;> decide +kernel
    · rfl
  · show c 5 = true
    cases h3 : c 5
    · rw [h3] at h; revert h; cases c 3 <;> cases c 4 <;> cases c 6 <;> decide +kernel
    · rfl
  · show c 4 = true
    cases h3 : c 4
    · rw [h3] at h; revert h; cases c 3 <;> cases c 5 <;> cases c 6 <;> decide +kernel
    · rfl
  · show c 6 = true
    cases h3 : c 6
    · rw [h3] at h; revert h; cases c 3 <;> cases c 4 <;> cases c 5 <;> decide +kernel
    · rfl

/-- a star without error -/
theorem star_zero (H : Wk T v0 V φ Hs) (P : Rep t V Hs) (nd31 : ∀ d < 4, K.nd d ≤ 31) (nd : ∀ d < 4, K.nd d = num T (d + 4)) (gn : ∀ d < 4, t.n d = pop 1 (t.l d))
    {i y Q e0 seen : ℕ} (hi : i < 32) (hy : y < 32)
    (e : Nat.lor e0 (Nat.land F (Nat.lor (Nat.lor (nn (nzz (Nat.land (lb i) (fullK t)))) (nzz (Nat.shiftLeft (q1K Q (wrd7 t (t.q 1) (lb i) (xs t K.n (lb i) (lb y)))) 1)))
      (Nat.lor (Nat.lor (endK (nzz (Nat.land (lb i) (Nat.lor (t.l 1) (t.l 3)))) (nzz (Nat.land (lb i) (Nat.lor (t.l 2) (t.l 3)))) (xs t K.n (lb i) (lb y))) (stK K t Q)) (nzz (Nat.land seen (lb i)))))) = 0) :
    e0 = 0 ∧ V.id i ∧ V.lab i ≠ 0 ∧ seen.testBit i = false ∧ V.walk i (V.lab i - 1) y ≠ 0 ∧ Q / 2 ^ 21 % 4 + 4 = V.lab i ∧
      (∀ j < V.lab i, Opn (Q / 2 ^ 25 % 4) (if Q / 8 ^ j % 8 < 4 then 0 else Q / 8 ^ j % 8) (V.lab (V.walk i j y))) ∧
      (1 ≤ V.q 4 → Q / 2 ^ 25 % 4 = 1 ∨ Q / 2 ^ 25 % 4 = 3) ∧ (1 ≤ V.q 7 → 2 ≤ Q / 2 ^ 25 % 4) ∧ (Q / 2 ^ 23 % 4 = 0 → i = 1) ∧ (Q / 2 ^ 23 % 4 = 1 → V.τ 1 i ≠ 0) := by
  have R := H.real
  obtain ⟨e1, e2⟩ := Nat.or_eq_zero_iff.mp e
  obtain ⟨a1, a2, a3, a4, a5⟩ := five e2
  -- the label `i` and its degree
  have i0 : i ≠ 0 := by
    rintro rfl
    rw [nn_bit0, show Nat.land (lb 0) (fullK t) = 0 from Nat.zero_and _] at a1
    exact absurd a1 (by decide)
  have n0 : decide (i ≠ 0) = true := decide_eq_true i0
  rw [nzz_lb' hi, nn_bit0, fb_bit0, n0, Bool.true_and, Bool.not_eq_false', fullK, orN_bit] at a1
  obtain ⟨d, hd, a1⟩ := a1
  rw [land_eq, Nat.testBit_and, Bool.and_eq_true, P.l d hd] at a1
  obtain ⟨⟨ii, li⟩, -⟩ := a1
  -- the walk
  rw [nzz_lb' hi, nzz_lb' hi, n0, Bool.true_and, Bool.true_and, xs_lb R P hi i0 hy] at a3
  have hY := Yy_lt (n := K.n) R P (i := i) hy
  have c0 := endK_bit _ _ _ (fun k => decide (Yy V K.n i y k ≠ 0)) (fun k => by
    have := nzz_lb' (L := F) (hY k)
    rw [show Nat.land (lb (Yy V K.n i y k)) F = lb (Yy V K.n i y k) from by
      show _ &&& F = _
      rw [F_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (lb_lt (hY k))], F_bit, decide_eq_true (hY k), Bool.and_true] at this
    exact this) a3
  have h5 : (Nat.lor (t.l 1) (t.l 3)).testBit i = decide (d = 1 ∨ d = 3) := by
    rw [Bool.eq_iff_iff, b57 P, li, decide_eq_true_iff]; constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨ii, by omega⟩
  have h6 : (Nat.lor (t.l 2) (t.l 3)).testBit i = decide (d = 2 ∨ d = 3) := by
    rw [Bool.eq_iff_iff, b67 P, li, decide_eq_true_iff]; constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨ii, by omega⟩
  have dd : 3 + (decide (d = 1 ∨ d = 3)).toNat + 2 * (decide (d = 2 ∨ d = 3)).toNat = (d + 2) + 1 := by interval_cases d <;> rfl
  rw [h5, h6, dd, decide_eq_true_iff] at c0
  have wk := Yy_walk R c0
  have dn := Yy_down R c0
  have yid : ∀ j ≤ d + 3, V.id (Yy V K.n i y j) := fun j hj => by
    rcases Nat.lt_or_ge j (d + 3) with h | h
    · exact (Yy_ids R (dn (j + 1) (by omega))).1
    · obtain rfl : j = d + 2 + 1 := (by omega)
      exact (Yy_ids R c0).2
  -- the word
  have q1l : Lt (t.q 1) := lt_of_bit fun x hx => by
    rw [P.q] at hx
    exact id_lt P (R.map.dom _ _ hx).2.1
  obtain ⟨w1, w2, w3, w4, w5⟩ := wrd7_bit (t := t) (Y := Yy V K.n i y) q1l (fun k _ => hY k) hi i0
  rw [xs_lb R P hi i0 hy, nzz_fb (by
    have := q1K_lt Q (wrd7 t (t.q 1) (lb i) fun k => lb (Yy V K.n i y k))
    show _ <<< 1 < _
    rw [Nat.shiftLeft_eq]; omega), fb_bit0] at a2
  obtain ⟨u1, u2, u3⟩ := q1K_zero (Q := Q) (wd := wrd7 t (t.q 1) (lb i) fun k => lb (Yy V K.n i y k)) (by
    rw [nzz_fb (by
      have := q1K_lt Q (wrd7 t (t.q 1) (lb i) fun k => lb (Yy V K.n i y k))
      show _ <<< 1 < _
      rw [Nat.shiftLeft_eq]; omega), a2])
  rw [nzz_lb hi, fb_bit0, n0, Bool.true_and] at a5
  -- the numbers of known degrees
  have nq : ∀ d < 4, 1 ≤ V.q (d + 4) → t.n d < K.nd d := fun d hd h => by
    have := R.q (d + 4) (by omega) (by omega)
    rw [nd d hd, gn d hd, pop_cd P (P.l d hd), cd]; omega
  have sb : (1 ≤ V.q 4 → Q.testBit 25 = true) ∧ (1 ≤ V.q 7 → Q.testBit 26 = true) := by
    unfold stK at a4
    rw [av_eq _ (n_31 P (by norm_num)) (nd31 0 (by norm_num)), av_eq _ (n_31 P (by norm_num)) (nd31 3 (by norm_num)), lor_eq, Nat.testBit_or, Bool.or_eq_false_iff,
      land_eq, land_eq, Nat.testBit_and, Nat.testBit_and, flag_bit, flag_bit, nn_bit0, nn_bit0, spp_bit _ _ (by norm_num), spp_bit _ _ (by norm_num)] at a4
    exact ⟨fun h => by simpa [nq 0 (by norm_num) h] using a4.1, fun h => by simpa [nq 3 (by norm_num) h] using a4.2⟩
  have st2 := two_bits Q 25
  refine ⟨e1, ii, by omega, a5, ?_, ?_, fun j hj => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [li, ← wk]; exact c0
  · rw [two_bits, ← u2 21 (by norm_num) (by norm_num), ← u2 22 (by norm_num) (by norm_num), w2, w3, h5, h6, li]
    interval_cases d <;> rfl
  · rw [← wk]
    have ia := yid j (by omega)
    have a0 : decide (Yy V K.n i y j ≠ 0) = true := decide_eq_true (dn j (by omega))
    have W0 := w1 j (by omega) 0 (by norm_num)
    have W1 := w1 j (by omega) 1 (by norm_num)
    have W2 := w1 j (by omega) 2 (by norm_num)
    have k0 : (Nat.lor (t.l 1) (t.l 3)).testBit (Yy V K.n i y j) = decide (V.lab (Yy V K.n i y j) = 5 ∨ V.lab (Yy V K.n i y j) = 7) := by
      rw [Bool.eq_iff_iff, b57 P, decide_eq_true_iff]; exact ⟨fun h => h.2, fun h => ⟨ia, h⟩⟩
    have k1 : (Nat.lor (t.l 2) (t.l 3)).testBit (Yy V K.n i y j) = decide (V.lab (Yy V K.n i y j) = 6 ∨ V.lab (Yy V K.n i y j) = 7) := by
      rw [Bool.eq_iff_iff, b67 P, decide_eq_true_iff]; exact ⟨fun h => h.2, fun h => ⟨ia, h⟩⟩
    have k2 : (lab t.l).testBit (Yy V K.n i y j) = decide (V.lab (Yy V K.n i y j) ≠ 0) := by
      rw [Bool.eq_iff_iff, lab_bit H P, decide_eq_true_iff]; exact ⟨fun h => h.2, fun h => ⟨ia, h⟩⟩
    rw [a0, k0, k1, k2] at W0 W1 W2
    norm_num at W0 W1 W2
    have l7 := H.lab7 (Yy V K.n i y j)
    revert W0 W1 W2 l7
    generalize V.lab (Yy V K.n i y j) = L
    intro W0 W1 W2 l7
    have dq := dig8 Q j
    cases hb : Q.testBit (3 * j + 2)
    · have lt : Q / 8 ^ j % 8 < 4 := by
        rw [dq, hb]; have := Bool.toNat_lt (Q.testBit (3 * j)); have := Bool.toNat_lt (Q.testBit (3 * j + 1)); simp only [Bool.toNat_false]; omega
      rw [if_pos lt]
      by_cases L0 : L = 0
      · exact Or.inl L0.symm
      have := u3 j (by omega) hb (by rw [W2]; simpa using L0)
      refine Or.inr ⟨rfl, fun h => ?_, fun h => ?_⟩
      · have := this.1 (by rw [W0, h]; rfl) (by rw [W1, h]; rfl)
        rw [st2, this, Bool.toNat_true]; have := Bool.toNat_lt (Q.testBit (25 + 1)); omega
      · have := this.2 (by rw [W0, h]; rfl) (by rw [W1, h]; rfl)
        rw [st2, show Q.testBit (25 + 1) = true from this, Bool.toNat_true]; omega
    · have v0 := u1 j (by omega) 0 (by norm_num) hb
      have v1 := u1 j (by omega) 1 (by norm_num) hb
      have v2 := u1 j (by omega) 2 (by norm_num) hb
      rw [add_zero, W0] at v0; rw [W1] at v1; rw [W2] at v2
      left
      rw [dq, ← v0, ← v1, ← v2]
      have L0 : L ≠ 0 := by rw [hb] at v2; simpa using v2
      obtain ⟨g4, g7⟩ := l7.resolve_left L0
      interval_cases L <;> rfl
  · rw [st2, sb.1 h, Bool.toNat_true]; have := Bool.toNat_lt (Q.testBit (25 + 1)); omega
  · rw [st2, show Q.testBit (25 + 1) = true from sb.2 h, Bool.toNat_true]; omega
  · rw [two_bits, ← u2 23 (by norm_num) (by norm_num), ← u2 (23 + 1) (by norm_num) (by norm_num), w4, show 23 + 1 = 24 from rfl, w5] at h
    revert h
    cases (t.q 1).testBit i
    · intro h; by_contra k; simp [k] at h
    · intro h; simp at h
  · rw [two_bits, ← u2 23 (by norm_num) (by norm_num), ← u2 (23 + 1) (by norm_num) (by norm_num), w4, show 23 + 1 = 24 from rfl, w5] at h
    rw [← P.q]
    revert h
    cases (t.q 1).testBit i
    · intro h; have := Bool.toNat_lt (!false && decide (i ≠ 1)); rw [Bool.toNat_false] at h; omega
    · intro _; rfl

/-! ## The list of the stars -/
theorem ent_st (t : Wide.Tr) (st : ℕ) (h4 : 4 ≤ h) (h7 : h ≤ 7) (i : ℕ) : Big.ent t (4 * st) (192 + 8 * h) (8 * i) = pk fun j => tabVal4 t st h i j := by
  have eh : Nat.land (Nat.shiftRight (192 + 8 * h) 3) 3 = h % 4 := by interval_cases h <;> rfl
  unfold Big.ent
  rw [eh, land_M4]
  refine packSum_congr _ _ fun j _ => ?_
  unfold tabVal4
  show Nat.shiftRight (t.get (h % 4 + 4 * st + 16 * (8 * i / 25000))) (8 * (8 * i % 25000)) / _ % _ = _
  rw [show 8 * i / 25000 = i / 3125 by omega, show 8 * (8 * i % 25000) = 64 * (i % 3125) by omega,
    show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k, Nat.div_div_eq_div_mul, ← pow_add]
/-- the price of a pair of the list is the table value -/
theorem pair_price {Q b d : ℕ} (hb : b < 2 ^ 32) (hd : d < 2 ^ 32) (h : pairOk C Q b d = true) (hc : c < 4) :
    prK (if c.testBit 0 then F else 0) (if c.testBit 1 then d else b) = tabVal4 (tb C (Q / 2 ^ 23 % 4)) (Q / 2 ^ 25 % 4) (Q / 2 ^ 21 % 4 + 4) (w5 Q (Q / 2 ^ 21 % 4 + 4)) c := by
  have a : ∀ k, Nat.land (Nat.shiftRight Q k) 3 = Q / 2 ^ k % 4 := fun k => by
    show Q >>> k &&& (2 ^ 2 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
  have := Nat.eq_of_beq_eq_true h
  rw [a, a, a] at this
  have m := Nat.mod_lt (Q / 2 ^ 21) (show 0 < 4 by norm_num)
  rw [show Nat.shiftLeft (Q / 2 ^ 25 % 4) 2 = 4 * (Q / 2 ^ 25 % 4) by rw [shl_eq, Nat.shiftLeft_eq]; ring,
    show Nat.add 224 (Nat.mul 8 (Q / 2 ^ 21 % 4)) = 192 + 8 * (Q / 2 ^ 21 % 4 + 4) by show 224 + 8 * _ = _; ring,
    show ∀ x, Nat.mul 8 x = 8 * x from fun _ => rfl, ent_st _ _ (by omega) (by omega)] at this
  exact pick (f := fun j => tabVal4 (tb C (Q / 2 ^ 23 % 4)) (Q / 2 ^ 25 % 4) (Q / 2 ^ 21 % 4 + 4) (w5 Q (Q / 2 ^ 21 % 4 + 4)) j) (fun j => Nat.mod_lt _ (by norm_num)) hb hd this hc

theorem starC_e {rs c0 W Q b : ℕ} {z : Ss} (h : (starC 1 K rs t F c0 W Q b z 0).e = 0) : z.e = 0 := by
  rw [starC_eq] at h; exact (Nat.or_eq_zero_iff.mp h).1
theorem foldS_e {rs c : ℕ} {D : Tr} : ∀ (l : List (ℕ × ℕ)) (z : Ss), (foldS K rs t D c l z).e = 0 → z.e = 0
  | [], _, h => h
  | e :: l, z, h => starC_e (foldS_e l _ h)

theorem foldS_ok (H : Wk T v0 V φ Hs) (P : Rep t V Hs) (nd31 : ∀ d < 4, K.nd d ≤ 31) (nd : ∀ d < 4, K.nd d = num T (d + 4)) (gn : ∀ d < 4, t.n d = pop 1 (t.l d))
    (X : Big.Ctx T z0 (free0 nv)) (S : Big.W.Slk T s v0.1 C) {D : Tr} (hD : ∀ i, pairOk C (ln i D.a) (ln i D.b) (ln i D.c) = true ∨ ln i D.a = 0 ∧ ln i D.b = 0 ∧ ln i D.c = 0)
    (hc : c < 4) (rs : ℕ) : ∀ (l : List (ℕ × ℕ)) (z : Ss) (A : Finset ℕ), (∀ x ∈ A, V.id x ∧ z.seen.testBit x = true) → z.sum ≤ ∑ x ∈ A, s c (φ x) → (foldS K rs t D c l z).e = 0 →
      ∃ A : Finset ℕ, (∀ x ∈ A, V.id x) ∧ (foldS K rs t D c l z).sum ≤ ∑ x ∈ A, s c (φ x)
  | [], z, A, hA, hs, _ => ⟨A, fun x hx => (hA x hx).1, hs⟩
  | e :: l, z, A, hA, hs, h => by
    have h1 := foldS_e l _ h
    set Q := ln e.2 D.a with hQ
    set b := (if c.testBit 1 then ln e.2 D.c else ln e.2 D.b) with hb
    have h2 : (starC 1 K rs t F (if c.testBit 0 then F else 0) e.1 Q b z 0).e = 0 := h1
    rw [starC_eq, oh_lb, oh_lb] at h2
    obtain ⟨-, ii, l0, sn, wz, hl, wd, q4, q7, t0, t1⟩ := star_zero H P nd31 nd gn (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) h2
    set i := e.1 / 2 ^ 1 % 32 with hi
    have pr : prK (if c.testBit 0 then F else 0) b ≤ s c (φ i) := by
      rcases hD e.2 with k | ⟨-, k1, k2⟩
      · rw [hb, pair_price (Rec.ln_lt _ _) (Rec.ln_lt _ _) k hc, hl]
        exact star_price H.real X S H.root.1 ii l0 wz wd (by omega) q4 q7 t0 t1 hc
      · rw [hb, k1, k2, ite_self]
        have : prK (if c.testBit 0 then F else 0) 0 = 0 := by cases c.testBit 0 <;> decide
        rw [this]; exact Nat.zero_le _
    have iA : i ∉ A := fun k => by have := (hA i k).2; rw [sn] at this; exact Bool.false_ne_true this
    refine foldS_ok H P nd31 nd gn X S hD hc rs l (starC 1 K rs t F (if c.testBit 0 then F else 0) e.1 Q b z 0) (insert i A) (fun x hx => ?_) ?_ h
    · rw [starC_eq, oh_lb]
      show V.id x ∧ (z.seen ||| lb i).testBit x = true
      rw [Nat.testBit_or, Bool.or_eq_true, lb_bit]
      rcases mem_insert.mp hx with rfl | hx
      · exact ⟨ii, Or.inr ⟨by have := ii.1; omega, rfl⟩⟩
      · exact ⟨(hA x hx).1, Or.inl (hA x hx).2⟩
    · rw [starC_eq, sum_insert iA]
      show z.sum + prK _ b ≤ _
      omega

/-- **The prices of the stars of a list without error are not above the budget.** -/
theorem price_ok {J K' R : List ℕ → ℕ → Bool} {N r : List ℕ} {Q : Rt} (hQ : RtOk nv C J K' R N r Q) (X : Big.Ctx T z0 (free0 nv)) (S : Big.W.Slk T s v0.1 C)
    (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) (h : Good T v0 t) (hc : c < 4) {l : List (ℕ × ℕ)}
    (h0 : (foldS Q.K Q.rs t Q.dic c l ⟨0, 0, 0, 0⟩).e = 0) : gt 1 (foldS Q.K Q.rs t Q.dic c l ⟨0, 0, 0, 0⟩).sum (Q.bs c) = 0 := by
  obtain ⟨hw, gn⟩ := h
  obtain ⟨V, φ, Hs, H, P⟩ := Weak.iff.mp hw
  obtain ⟨A, hA, hs⟩ := foldS_ok H P (hQ.nums hN).2 (hQ.nums hN).1 gn X S hQ.dic hc Q.rs l ⟨0, 0, 0, 0⟩ ∅ (fun x hx => absurd hx (notMem_empty x)) (Nat.zero_le _) h0
  obtain ⟨B, hB, hB1, hB2⟩ := S.bud
  have e : Q.bs c = B c := by
    rw [hQ.bs c hc, hB]
    have := slot_packSum 16 4 (fun j => 32767 - B j) (fun j hj => by omega) c hc
    rw [slot_eq] at this
    rw [show (pk fun j => 32767 - B j) / 2 ^ (16 * c) % 65536 = 32767 - B c from this]
    have := hB1 c hc; omega
  have le : (foldS Q.K Q.rs t Q.dic c l ⟨0, 0, 0, 0⟩).sum ≤ B c := by
    refine hs.trans (le_trans ?_ (hB2 c hc))
    rw [← sum_image (f := s c) (g := φ) fun x hx y hy e => H.real.map.inj _ _ (hA x hx) (hA y hy) e]
    exact sum_le_sum_of_subset (subset_univ _)
  have := hB1 c hc
  rw [e, gt_eq (by omega) (by omega), flag, if_neg (by omega)]

end Tammes.Lane
