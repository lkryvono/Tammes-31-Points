import Tammes.LaneA

/-! # The search side by side: one lane of the functions of the search

`Cm s`: in the states `s` of all lanes every set has the bit 0 free, and the numbers of known degrees are small. For such states the lane `j` of a function of the search is this
function for one lane (`O = 1`) applied to the lane `j`. -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B
open CAP.Lanes (bt bt_slot slot_testBit nib)

local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
local notation:max "nz " O:max X:max => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X (nat_lit 1)) (Nat.mul LOW O)) (nat_lit 31)) O)

variable {L j : ℕ}

/-! ## The bit 0 is free -/

theorem Free.land_l {X : ℕ} (h : Free X) (Y : ℕ) : Free (Nat.land X Y) := fun k => by rw [CAP.Lanes.bt_land, h k, Bool.false_and]
theorem Free.land_r {Y : ℕ} (h : Free Y) (X : ℕ) : Free (Nat.land X Y) := fun k => by rw [CAP.Lanes.bt_land, h k, Bool.and_false]
theorem Free.lor {X Y : ℕ} (h : Free X) (h' : Free Y) : Free (Nat.lor X Y) := fun k => by rw [CAP.Lanes.bt_lor, h k, h' k]; rfl
theorem Free.xor {X Y : ℕ} (h : Free X) (h' : Free Y) : Free (Nat.xor X Y) := fun k => by rw [CAP.Lanes.bt_xor, h k, h' k]; rfl
theorem free_zero : Free 0 := fun k => CAP.Lanes.bt_zero k 0
theorem Free.orN {f : ℕ → ℕ} (h : ∀ i, Free (f i)) : ∀ n, Free (orN f n)
  | 0 => free_zero
  | n + 1 => (Free.orN h n).lor (h n)
theorem Free.sel {f : ℕ → ℕ} (h : ∀ i, Free (f i)) (O X n : ℕ) : Free (sel O f X n) := Free.orN (fun i => (h i).land_l _) n
theorem Free.selU {f : ℕ → ℕ} (h : ∀ i, Free (f i)) (U O X : ℕ) : ∀ n, Free (selU U O f X n)
  | 0 => free_zero
  | n + 1 => by
    show Free (Bool.rec (motive := fun _ => ℕ) (Nat.lor (Lane.selU U O f X n) (Nat.land (f n) (sp O n X))) (Lane.selU U O f X n) (Nat.beq (Nat.land (Nat.shiftRight U n) (nat_lit 1)) (nat_lit 0)))
    cases Nat.beq (Nat.land (Nat.shiftRight U n) (nat_lit 1)) (nat_lit 0)
    · exact (Free.selU h U O X n).lor ((h n).land_l _)
    · exact Free.selU h U O X n
theorem Free.shr {X : ℕ} (h : Free X) : Free (Nat.shiftRight X 32) := fun k => by rw [CAP.Lanes.bt_shr]; exact h (k + 1)
theorem free_con {c : ℕ} (hc : c < 2 ^ 32) (h : c.testBit 0 = false) (L : ℕ) : Free (Nat.mul c (ones L)) := fun k => by
  by_cases hk : k < L
  · rw [bt_con hc hk (by decide), h]
  · have := slot_above (con_lt hc L) (not_lt.mp hk)
    exact (CAP.Lanes.slot_eq_zero.mp this) 0 (by decide)
theorem free_start (L : ℕ) : Free (Nat.mul (nat_lit 0xfffffffe) (ones L)) := free_con (c := nat_lit 0xfffffffe) (by decide) (by decide) L
theorem free_oh (D b L : ℕ) : Free (oh (ones L) D b) := ((((((free_start L).land_l _).land_l _).land_l _).land_l _).land_l _)

/-- The states of all lanes are clean. -/
structure Cm (s : St) : Prop where
  q : ∀ i, Free (s.q i)
  t : ∀ i, Free (s.t i)
  p : ∀ b i, Free (s.p b i)
  g : ∀ k, Free (s.g k)
  l : ∀ d, Free (s.l d)
  h : ∀ i, Free (s.h i)
  u : Free s.u
  c : Free s.c
  n : ∀ d k, ln k (s.n d) ≤ 100

theorem Cm.op {s : St} (h : Cm s) (O : ℕ) (K : Cas) (n : ℕ → ℕ) (d : ℕ) : Free (op O K s n d) := ((h.u.land_l _).land_l _).land_l _

theorem Cm.hset {s : St} (h : Cm s) (O P : ℕ) : Free (hset O s P) := by
  have key : ∀ n, Free (Nat.rec s.u (fun j r => Nat.land r (Nat.lor (s.h j) (no O (con O s P j)))) n : ℕ) := by
    intro n
    induction n with
    | zero => exact h.u
    | succ n ih => exact ih.land_l _
  exact key JH

/-- Proves that a set has the bit 0 free, from the parts. -/
syntax "free" : tactic
macro_rules | `(tactic| free) => `(tactic| first
  | assumption
  | exact Cm.op ‹_› _ _ _ _ | exact Cm.hset ‹_› _ _ | exact Cm.u ‹_› | exact Cm.c ‹_› | exact Cm.q ‹_› _ | exact Cm.t ‹_› _ | exact Cm.p ‹_› _ _ | exact Cm.g ‹_› _ | exact Cm.l ‹_› _ | exact Cm.h ‹_› _
  | exact free_oh _ _ _ | exact free_start _ | exact free_zero
  | (refine Free.lor ?_ ?_ <;> free) | (refine Free.xor ?_ ?_ <;> free)
  | (refine Free.land_l ?_ _; free) | (refine Free.land_r ?_ _; free)
  | (refine Free.orN ?_ _; intro _; free) | (refine Free.sel ?_ _ _ _; intro _; free) | (refine Free.selU ?_ _ _ _ _; intro _; free)
  | (refine Free.shr ?_; free))

/-! ## Known degrees -/

theorem St.eq {a b : St} (hq : ∀ i, a.q i = b.q i) (ht : ∀ i, a.t i = b.t i) (hp : ∀ c i, a.p c i = b.p c i) (hg : ∀ i, a.g i = b.g i) (hl : ∀ i, a.l i = b.l i)
    (hn : ∀ i, a.n i = b.n i) (hu : a.u = b.u) (hh : ∀ i, a.h i = b.h i) (hc : a.c = b.c) : a = b := by
  cases a; cases b
  simp only [St.mk.injEq]
  exact ⟨funext hq, funext ht, funext fun c => funext (hp c), funext hg, funext hl, funext hn, hu, funext hh, hc⟩

theorem ln_no (hj : j < L) (X : ℕ) : ln j (no (ones L) X) = no 1 (ln j X) := by rw [ln_xor, ln_con hj (by decide)]

theorem lab_ln (l : ℕ → ℕ) : ln j (lab l) = lab fun d => ln j (l d) := by simp only [lab, ln_lor]

theorem av_ln (hj : j < L) (K : Cas) {n : ℕ → ℕ} (d : ℕ) (hn : ∀ k, ln k (n d) ≤ 100) : ln j (av (ones L) K n d) = av 1 K (fun d => ln j (n d)) d := by
  have h1 : Nat.sub (nat_lit 0x80000000) (K.nd d) ≤ 2147483648 := Nat.sub_le _ _
  unfold av
  simp only [sp_def]
  generalize Nat.sub (nat_lit 0x80000000) (K.nd d) = c at h1 ⊢
  rw [ln_no hj, ln_sp hj (by decide), ln_add, ln_con hj (by omega)]
  intro k hk
  rw [ln_con (hk.trans_lt hj) (by omega)]
  have := hn k
  show _ + _ * 1 < _
  omega

theorem op_ln (hj : j < L) (K : Cas) {s : St} {n : ℕ → ℕ} (d : ℕ) (hn : ∀ d k, ln k (n d) ≤ 100) : ln j (op (ones L) K s n d) = op 1 K (s.ln j) (fun d => ln j (n d)) d := by
  simp only [op, ln_land, ln_no hj, lab_ln, av_ln hj K d (hn d), St.ln]

theorem oth_ln (f : ℕ → ℕ) (d : ℕ) : ln j (oth f d) = oth (fun d => ln j (f d)) d := by
  rcases d with _ | _ | _ | d <;> exact (ln_lor _ _).trans (congrArg _ (ln_lor _ _))

theorem pass_ln (hj : j < L) (K : Cas) {s : St} {n : ℕ → ℕ} (hn : ∀ d k, ln k (n d) ≤ 100) : (pass (ones L) K s n).ln j = pass 1 K (s.ln j) (fun d => ln j (n d)) := by
  refine St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun d => ?_) (fun _ => rfl) rfl (fun _ => rfl) rfl
  show ln j (Nat.lor (s.l d) (Nat.land (op (ones L) K s n d) (no (ones L) (oth (op (ones L) K s n) d)))) = Nat.lor (ln j (s.l d)) (Nat.land (op 1 K (s.ln j) (fun d => ln j (n d)) d)
    (no 1 (oth (op 1 K (s.ln j) (fun d => ln j (n d))) d)))
  rw [ln_lor, ln_land, ln_no hj, oth_ln, op_ln hj K d hn]
  simp only [op_ln hj K _ hn]

theorem cnt_ln (hj : j < L) (s : St) : (cnt (ones L) s).ln j = cnt 1 (s.ln j) :=
  St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => ln_pop hj _) rfl (fun _ => rfl) rfl


theorem Cm.pass {s : St} (h : Cm s) (O : ℕ) (K : Cas) (n : ℕ → ℕ) : Cm (pass O K s n) :=
  ⟨h.q, h.t, h.p, h.g, fun d => (h.l d).lor ((h.op O K n d).land_l _), h.h, h.u, h.c, h.n⟩

theorem Cm.cnt {s : St} (h : Cm s) (L : ℕ) : Cm (cnt (ones L) s) := ⟨h.q, h.t, h.p, h.g, h.l, h.h, h.u, h.c, fun d k => (pop_le _ k).trans (by decide)⟩

/-! ## The third vertex -/

theorem con_ln (hj : j < L) {s : St} (P i : ℕ) (hP : Free P) : ln j (con (ones L) s P i) = con 1 (s.ln j) (ln j P) i := by
  unfold con
  simp only [nz_def]
  rw [ln_no hj, ln_nz hj (hP.land_l _), ln_land, ln_no hj]; rfl

theorem hset_ln (hj : j < L) {s : St} (P : ℕ) (hP : Free P) : ln j (hset (ones L) s P) = hset 1 (s.ln j) (ln j P) := by
  have key : ∀ n, ln j (Nat.rec s.u (fun j r => Nat.land r (Nat.lor (s.h j) (no (ones L) (con (ones L) s P j)))) n : ℕ) =
      (Nat.rec (ln j s.u) (fun i r => Nat.land r (Nat.lor (ln j (s.h i)) (no 1 (con 1 (s.ln j) (ln j P) i)))) n : ℕ) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      show ln j (Nat.land _ _) = Nat.land _ _
      rw [ln_land, ih, ln_lor, ln_no hj, con_ln hj P n hP]
  exact key JH

/-- `Y + 1` in the filter: the set of the next new label. -/
theorem ln_shl1 (hj : j < L) (X : ℕ) {a : ℕ} (ha : a < 2 ^ 32) (h0 : a.testBit 0 = false) :
    ln j (Nat.land (Nat.shiftLeft X (nat_lit 1)) (Nat.mul a (ones L))) = Nat.land (Nat.shiftLeft (ln j X) (nat_lit 1)) (Nat.mul a 1) := by
  refine lane_eq (land_lt_right (by show a * 1 < _; omega)) fun b hb => ?_
  have h1 : bt 32 (Nat.mul a 1) 0 b = a.testBit b := by
    show (a * 1).testBit (32 * 0 + b) = _
    rw [Nat.mul_one, Nat.mul_zero, Nat.zero_add]
  rw [CAP.Lanes.bt_land, CAP.Lanes.bt_land, bt_con ha hj hb, h1]
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [h0, Bool.and_false, Bool.and_false]
  · congr 1
    show (X <<< 1).testBit (32 * j + b) = (ln j X <<< 1).testBit (32 * 0 + b)
    rw [Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.mul_zero, Nat.zero_add, tb_ln (by omega), decide_eq_true (show 1 ≤ 32 * j + b by omega), decide_eq_true (show 1 ≤ b by omega)]
    unfold bt
    rw [show 32 * j + b - 1 = 32 * j + (b - 1) by omega]

def _root_.Tammes.Lane.Fl.ln (j : ℕ) (f : Fl) : Fl := ⟨Lane.ln j f.h, Lane.ln j f.qx, Lane.ln j f.tx, Lane.ln j f.qy, Lane.ln j f.ty, Lane.ln j f.a⟩

theorem filt_ln (hj : j < L) {K : Cas} (hK : K.n ≤ 32) (ha : K.all < 2 ^ 32) (ha0 : K.all.testBit 0 = false) (U : ℕ) {s : St} (h : Cm s) {X Y : ℕ} (hX : Free X) (hY : Free Y) :
    (filt U (ones L) K s X Y).ln j = filt U 1 K (s.ln j) (ln j X) (ln j Y) := by
  have hO : ∀ d, ln j (op (ones L) K s s.n d) = op 1 K (s.ln j) (s.ln j).n d := fun d => op_ln hj K d h.n
  have hH := hset_ln hj (s := s) (Nat.lor X Y) (hX.lor hY)
  have fH : Free (hset (ones L) s (Nat.lor X Y)) := h.hset _ _
  have fO : ∀ d, Free (op (ones L) K s s.n d) := fun d => h.op _ _ _ d
  have fq : ∀ Z, Free (selU U (ones L) s.q Z K.n) := fun Z => Free.selU h.q _ _ _ _
  have ft : ∀ Z, Free (selU U (ones L) s.t Z K.n) := fun Z => Free.selU h.t _ _ _ _
  have eq : ∀ Z, ln j (selU U (ones L) s.q Z K.n) = selU U 1 (s.ln j).q (ln j Z) K.n := fun Z => ln_selU hj hK U s.q Z
  have et : ∀ Z, ln j (selU U (ones L) s.t Z K.n) = selU U 1 (s.ln j).t (ln j Z) K.n := fun Z => ln_selU hj hK U s.t Z
  rw [ln_lor] at hH
  unfold filt Fl.ln
  simp only [nz_def]
  simp (disch := free) only [ln_land, ln_lor, ln_xor, ln_con hj (show F < 2 ^ 32 by decide), ln_shl1 hj _ ha ha0, hO, hH, eq, et, ln_orN, ln_nz hj, ln_two hj]
  rfl

end Tammes.Lane.B
