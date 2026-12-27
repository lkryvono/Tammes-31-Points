import Tammes.LaneA2

/-! # The search side by side: one lane of a triangle, of a chosen degree, of a split, of the tests at the end -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B
open CAP.Lanes (bt bt_slot slot_testBit nib)

local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
local notation:max "nz " O:max X:max => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X (nat_lit 1)) (Nat.mul LOW O)) (nat_lit 31)) O)
local notation:max "off " U:max i:max => Nat.beq (Nat.land (Nat.shiftRight U i) (nat_lit 1)) (nat_lit 0)

variable {L j : ℕ}

/-! ## Triangle -/

theorem off_true {U : ℕ} (hU : U < 2 ^ 32) {i : ℕ} (hi : 32 ≤ i) : off U i = true := by
  have h := off_eq U i
  rw [Nat.testBit_lt_two_pow (hU.trans_le (Nat.pow_le_pow_right (by decide) hi))] at h
  exact h

/-- Rows from 32 on do not change. -/
theorem new_ln {U : ℕ} (hU : U < 2 ^ 32) (i a b : ℕ) {b' : ℕ} (h : i < 32 → ln j b = b') :
    ln j (Bool.rec (motive := fun _ => ℕ) b a (off U i)) = Bool.rec (motive := fun _ => ℕ) b' (ln j a) (off U i) := by
  by_cases hi : i < 32
  · rw [← h hi]; cases off U i <;> rfl
  · rw [off_true hU (not_lt.mp hi)]

theorem ln_start (hj : j < L) : ln j (Nat.mul (nat_lit 0xfffffffe) (ones L)) = Nat.mul (nat_lit 0xfffffffe) 1 := ln_con hj (by decide)

/-- the labels that get one more known neighbour -/
def triE1 (O : ℕ) (f : Fl) (X Y C : ℕ) : ℕ := Nat.land (nz O C) (Nat.lor (Nat.lor (Nat.land X (no O (nz O (Nat.land C (Nat.lor f.qx f.tx)))))
  (Nat.land Y (no O (nz O (Nat.land C (Nat.lor f.qy f.ty)))))) (Nat.xor (Nat.land C (Nat.lor f.qx f.tx)) (Nat.land C (Nat.lor f.qy f.ty))))
/-- the label that gets two more -/
def triE2 (O : ℕ) (f : Fl) (C : ℕ) : ℕ := Nat.land C (no O (Nat.lor (nz O (Nat.land C (Nat.lor f.qx f.tx))) (nz O (Nat.land C (Nat.lor f.qy f.ty)))))
/-- the labels that are finished with this triangle -/
def triC (U O n : ℕ) (s : St) (f : Fl) (X Y C : ℕ) : ℕ := Nat.lor (Nat.lor (Nat.land (Nat.land X (nz O C)) (no O (nz O (Nat.xor (Nat.lor f.qx Y) (Nat.lor f.tx C)))))
    (Nat.land (Nat.land Y (nz O C)) (no O (nz O (Nat.xor (Nat.lor f.qy C) (Nat.lor f.ty X))))))
    (Nat.land C (no O (nz O (Nat.xor (Nat.lor (selU U O s.q C n) X) (Nat.lor (selU U O s.t C n) Y)))))
def triG (O : ℕ) (s : St) (e1 e2 k : ℕ) : ℕ :=
  Nat.rec (Nat.mul (nat_lit 0xfffffffe) O) (fun j _ => Nat.lor (s.g (Nat.succ j)) (Nat.lor (Nat.land e1 (s.g j)) (Nat.land e2 (s.g (Nat.pred j))))) k

theorem tri_eq (U O n : ℕ) (s : St) (f : Fl) (X Y C T : ℕ) : tri U O n s f X Y C T =
  { q := fun i => Bool.rec (motive := fun _ => ℕ) (Nat.lor (s.q i) (Nat.lor (Nat.land (sp O i (Nat.land X (nz O C))) Y) (Nat.lor (Nat.land (sp O i (Nat.land Y (nz O C))) C) (Nat.land (sp O i C) X)))) (s.q i) (off U i)
    t := fun i => Bool.rec (motive := fun _ => ℕ) (Nat.lor (s.t i) (Nat.lor (Nat.land (sp O i (Nat.land Y (nz O C))) X) (Nat.lor (Nat.land (sp O i C) Y) (Nat.land (sp O i (Nat.land X (nz O C))) C)))) (s.t i) (off U i)
    p := fun b i => Bool.rec (motive := fun _ => ℕ) (Nat.lor (s.p b i) (Nat.lor (Nat.land (sp O i (Nat.land Y (nz O C))) (Nat.land X (sp O (Nat.land (Nat.add (nat_lit 11) b) (nat_lit 31)) T)))
      (Nat.lor (Nat.land (sp O i C) (Nat.land Y (sp O (Nat.land (Nat.add (nat_lit 1) b) (nat_lit 31)) T))) (Nat.land (sp O i (Nat.land X (nz O C))) (Nat.land C (sp O (Nat.land (Nat.add (nat_lit 6) b) (nat_lit 31)) T)))))) (s.p b i) (off U i)
    g := triG O s (triE1 O f X Y C) (triE2 O f C)
    l := fun d => Nat.lor (s.l d) (Nat.land (Nat.land (triC U O n s f X Y C) (no O (lab s.l))) (Nat.land (triG O s (triE1 O f X Y C) (triE2 O f C) (Nat.add d (nat_lit 4))) (no O (triG O s (triE1 O f X Y C) (triE2 O f C) (Nat.add d (nat_lit 5))))))
    n := s.n
    u := Nat.lor s.u C
    h := fun j => Nat.lor (s.h j) (Nat.land C (con O s (Nat.lor X Y) j))
    c := Nat.lor s.c (triC U O n s f X Y C) } := rfl

theorem triE1_ln (hj : j < L) (f : Fl) {X Y C : ℕ} (hC : Free C) : ln j (triE1 (ones L) f X Y C) = triE1 1 (f.ln j) (ln j X) (ln j Y) (ln j C) := by
  unfold triE1
  simp only [nz_def]
  simp (disch := free) only [ln_land, ln_lor, ln_xor, ln_con hj (show F < 2 ^ 32 by decide), ln_nz hj]
  rfl

theorem triE2_ln (hj : j < L) (f : Fl) {C : ℕ} (hC : Free C) : ln j (triE2 (ones L) f C) = triE2 1 (f.ln j) (ln j C) := by
  unfold triE2
  simp only [nz_def]
  simp (disch := free) only [ln_land, ln_lor, ln_xor, ln_con hj (show F < 2 ^ 32 by decide), ln_nz hj]
  rfl

/-- The rows of a filter are clean. -/
structure _root_.Tammes.Lane.Fl.Cm (f : Fl) : Prop where
  h : Free f.h
  qx : Free f.qx
  tx : Free f.tx
  qy : Free f.qy
  ty : Free f.ty
  a : Free f.a

theorem triC_ln (hj : j < L) {n : ℕ} (hn : n ≤ 32) (U : ℕ) {s : St} (h : Cm s) {f : Fl} (hf : f.Cm) {X Y C : ℕ} (hX : Free X) (hY : Free Y) (hC : Free C) :
    ln j (triC U (ones L) n s f X Y C) = triC U 1 n (s.ln j) (f.ln j) (ln j X) (ln j Y) (ln j C) := by
  have eq : ∀ Z, ln j (selU U (ones L) s.q Z n) = selU U 1 (s.ln j).q (ln j Z) n := fun Z => ln_selU hj hn U s.q Z
  have et : ∀ Z, ln j (selU U (ones L) s.t Z n) = selU U 1 (s.ln j).t (ln j Z) n := fun Z => ln_selU hj hn U s.t Z
  have h1 := hf.qx; have h2 := hf.tx; have h3 := hf.qy; have h4 := hf.ty
  unfold triC
  simp only [nz_def]
  simp (disch := free) only [ln_land, ln_lor, ln_xor, ln_con hj (show F < 2 ^ 32 by decide), ln_nz hj, eq, et]
  rfl

theorem triG_ln (hj : j < L) (s : St) (e1 e2 k : ℕ) : ln j (triG (ones L) s e1 e2 k) = triG 1 (s.ln j) (ln j e1) (ln j e2) k := by
  cases k with
  | zero => exact ln_start hj
  | succ k =>
    show ln j (Nat.lor (s.g (Nat.succ k)) (Nat.lor (Nat.land e1 (s.g k)) (Nat.land e2 (s.g (Nat.pred k))))) = Nat.lor (ln j (s.g (Nat.succ k))) (Nat.lor (Nat.land (ln j e1) (ln j (s.g k))) (Nat.land (ln j e2) (ln j (s.g (Nat.pred k)))))
    simp only [ln_lor, ln_land]

theorem land31 (b : ℕ) : Nat.land b (nat_lit 31) < 32 := lt_of_le_of_lt Nat.and_le_right (by decide)

theorem tri_ln (hj : j < L) {U : ℕ} (hU : U < 2 ^ 32) {n : ℕ} (hn : n ≤ 32) {s : St} (h : Cm s) {f : Fl} (hf : f.Cm) {X Y C : ℕ} (hX : Free X) (hY : Free Y) (hC : Free C) (T : ℕ) :
    (tri U (ones L) n s f X Y C T).ln j = tri U 1 n (s.ln j) (f.ln j) (ln j X) (ln j Y) (ln j C) (ln j T) := by
  rw [tri_eq, tri_eq]
  have hc := triC_ln hj hn U h hf hX hY hC
  have hg : ∀ k, ln j (triG (ones L) s (triE1 (ones L) f X Y C) (triE2 (ones L) f C) k) = triG 1 (s.ln j) (triE1 1 (f.ln j) (ln j X) (ln j Y) (ln j C)) (triE2 1 (f.ln j) (ln j C)) k := fun k => by
    rw [triG_ln hj, triE1_ln hj f hC, triE2_ln hj f hC]
  refine St.eq (fun i => new_ln hU i _ _ fun hi => ?_) (fun i => new_ln hU i _ _ fun hi => ?_) (fun b i => new_ln hU i _ _ fun hi => ?_) hg (fun d => ?_) (fun _ => rfl) (ln_lor _ _) (fun i => ?_) ?_
  · simp only [nz_def]; simp only [sp_def, ln_lor, ln_land, ln_sp hj hi, ln_nz hj hC]; rfl
  · simp only [nz_def]; simp only [sp_def, ln_lor, ln_land, ln_sp hj hi, ln_nz hj hC]; rfl
  · simp only [nz_def]; simp only [sp_def, ln_lor, ln_land, ln_sp hj hi, ln_sp hj (land31 _), ln_nz hj hC]; rfl
  · show ln j (Nat.lor (s.l d) (Nat.land (Nat.land _ (no (ones L) (lab s.l))) (Nat.land _ (no (ones L) _)))) = Nat.lor (ln j (s.l d)) (Nat.land (Nat.land _ (no 1 (lab (s.ln j).l))) (Nat.land _ (no 1 _)))
    rw [ln_lor, ln_land, ln_land, ln_land, ln_no hj, ln_no hj, hg, hg, hc, lab_ln]; rfl
  · show ln j (Nat.lor (s.h i) (Nat.land C (con (ones L) s (Nat.lor X Y) i))) = Nat.lor (ln j (s.h i)) (Nat.land (ln j C) (con 1 (s.ln j) (Nat.lor (ln j X) (ln j Y)) i))
    rw [ln_lor, ln_land, con_ln hj _ i (hX.lor hY), ln_lor]
  · show ln j (Nat.lor s.c _) = Nat.lor (ln j s.c) _
    rw [ln_lor, hc]

theorem filt_cm {s : St} (h : Cm s) (U : ℕ) {K : Cas} (ha : K.all < 2 ^ 32) (ha0 : K.all.testBit 0 = false) (X Y : ℕ) : (filt U (ones L) K s X Y).Cm := by
  refine ⟨h.hset _ _, Free.selU h.q _ _ _ _, Free.selU h.t _ _ _ _, Free.selU h.q _ _ _ _, Free.selU h.t _ _ _ _, ?_⟩
  exact Free.lor (Free.land_l (Free.land_l (Free.land_l (Free.land_l (Free.land_l h.u _) _) _) _) _)
    (Free.land_l (Free.land_l (Free.land_l (Free.land_r (free_con ha ha0 L) _) _) _) _)

theorem Cm.tri {s : St} (h : Cm s) (U n : ℕ) {f : Fl} (hf : f.Cm) {X Y C : ℕ} (hX : Free X) (hY : Free Y) (hC : Free C) (T : ℕ) : Cm (tri U (ones L) n s f X Y C T) := by
  have hn : ∀ i a b, Free a → Free b → Free (Bool.rec (motive := fun _ => ℕ) b a (off U i)) := fun i a b ha hb => by cases off U i <;> assumption
  have hc : Free (triC U (ones L) n s f X Y C) := ((((hX.land_l _).land_l _).lor ((hY.land_l _).land_l _)).lor (hC.land_l _))
  have h1 := hf.qx; have h2 := hf.tx; have h3 := hf.qy; have h4 := hf.ty
  rw [tri_eq]
  refine ⟨fun i => hn i _ _ (h.q i) ((h.q i).lor ((hY.land_r _).lor ((hC.land_r _).lor (hX.land_r _)))), fun i => hn i _ _ (h.t i) ((h.t i).lor ((hX.land_r _).lor ((hY.land_r _).lor (hC.land_r _)))),
    fun b i => hn i _ _ (h.p b i) ((h.p b i).lor (((hX.land_l _).land_r _).lor (((hY.land_l _).land_r _).lor ((hC.land_l _).land_r _)))), fun k => ?_, fun d => (h.l d).lor ((hc.land_l _).land_l _),
    fun i => (h.h i).lor (hC.land_l _), h.u.lor hC, h.c.lor hc, h.n⟩
  cases k with
  | zero => exact free_start L
  | succ k => exact (h.g (k + 1)).lor (((h.g k).land_r _).lor ((h.g (Nat.pred k)).land_r _))

theorem degS_ln (hj : j < L) {s : St} (h : ∀ d k, ln k (s.n d) ≤ 100) (V : ℕ) (m : ℕ → ℕ) : (degS (ones L) s V m).ln j = degS 1 (s.ln j) (ln j V) (fun d => ln j (m d)) := by
  refine St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun d => ?_) (fun d => ?_) rfl (fun _ => rfl) rfl
  · exact (ln_lor _ _).trans (congrArg _ (ln_land _ _))
  · show ln j (Nat.add (s.n d) (Nat.land (m d) (ones L))) = Nat.add (ln j (s.n d)) (Nat.land (ln j (m d)) 1)
    rw [ln_add, ln_land, ln_O hj]
    intro k hk
    have h1 : Nat.land (ln k (m d)) 1 ≤ 1 := Nat.and_le_right
    have := h d k
    rw [ln_land, ln_O (hk.trans_lt hj)]; omega

theorem Cm.degS {s : St} (h : Cm s) (hn : ∀ d k, ln k (s.n d) ≤ 99) {V : ℕ} (hV : Free V) (m : ℕ → ℕ) (L : ℕ) : Cm (degS (ones L) s V m) := by
  refine ⟨h.q, h.t, h.p, h.g, fun d => (h.l d).lor (hV.land_l _), h.h, h.u, h.c, fun d k => ?_⟩
  show ln k (Nat.add (s.n d) (Nat.land (m d) (ones L))) ≤ 100
  have h1 : ∀ k, ln k (Nat.land (m d) (ones L)) ≤ 1 := fun k => by
    by_cases hk : k < L
    · rw [ln_land, ln_O hk]; exact Nat.and_le_right
    · rw [ln_slot, slot_above (land_lt_right (O_lt L)) (not_lt.mp hk)]; exact Nat.zero_le _
  rw [ln_add fun i _ => by have := h1 i; have := hn d i; omega]
  have := h1 k; have := hn d k
  show _ + _ ≤ 100
  omega

/-! ## Split -/

theorem rstS_ln (hj : j < L) {s : St} {P : ℕ} (hP : Free P) (f : ℕ) : ln j (rstS (ones L) s P f) = rstS 1 (s.ln j) (ln j P) (ln j f) := by
  unfold rstS; rw [ln_land, ln_land, ln_no hj, hset_ln hj P hP]

theorem wayS_ln (hj : j < L) {n : ℕ} (hn : n ≤ 32) {s : St} {P : ℕ} (hP : Free P) (f : ℕ) : ln j (wayS (ones L) n s P f) = wayS 1 n (s.ln j) (ln j P) (ln j f) := by
  have e : ∀ O (s : St) R, orN (fun i => Nat.land (Nat.xor (s.q i) (s.t i)) (sp O i R)) n = sel O (fun i => Nat.xor (s.q i) (s.t i)) R n := fun _ _ _ => rfl
  unfold wayS
  rw [ln_land, e, e, ln_sel hj hn, rstS_ln hj hP]
  simp only [ln_xor]; rfl

theorem splS_ln (hj : j < L) {n : ℕ} (hn : n ≤ 32) {s : St} {P : ℕ} (hP : Free P) (f : ℕ) : (splS (ones L) n s P f).ln j = splS 1 n (s.ln j) (ln j P) (ln j f) := by
  refine St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl (fun i => ?_) rfl
  cases i with
  | zero =>
    show ln j (Nat.lor (Nat.lor (rstS (ones L) s P f) (wayS (ones L) n s P f)) (Nat.land (s.h 0) (no (ones L) f))) =
      Nat.lor (Nat.lor (rstS 1 (s.ln j) (ln j P) (ln j f)) (wayS 1 n (s.ln j) (ln j P) (ln j f))) (Nat.land (ln j (s.h 0)) (no 1 (ln j f)))
    rw [ln_lor, ln_lor, ln_land, ln_no hj, rstS_ln hj hP, wayS_ln hj hn hP]
  | succ i =>
    show ln j (Nat.lor (Nat.land f (Nat.lor (Nat.land (Nat.land P s.u) (con (ones L) s P i)) (Nat.land (s.h i) (no (ones L) (con (ones L) s P i))))) (Nat.land (s.h (Nat.succ i)) (no (ones L) f))) =
      Nat.lor (Nat.land (ln j f) (Nat.lor (Nat.land (Nat.land (ln j P) (ln j s.u)) (con 1 (s.ln j) (ln j P) i)) (Nat.land (ln j (s.h i)) (no 1 (con 1 (s.ln j) (ln j P) i))))) (Nat.land (ln j (s.h (Nat.succ i))) (no 1 (ln j f)))
    simp only [ln_lor, ln_land, ln_no hj, con_ln hj P i hP]

theorem Cm.rstS {s : St} (h : Cm s) (O P f : ℕ) : Free (rstS O s P f) := ((h.hset O P).land_l _).land_l _
theorem Cm.wayS {s : St} (h : Cm s) (O n P f : ℕ) : Free (wayS O n s P f) := Free.land_l (Free.orN (fun i => ((h.q i).xor (h.t i)).land_l _) n) _

theorem Cm.splS {s : St} (h : Cm s) {P : ℕ} (hP : Free P) (O n f : ℕ) : Cm (splS O n s P f) := by
  refine ⟨h.q, h.t, h.p, h.g, h.l, fun i => ?_, h.u, h.c, h.n⟩
  cases i with
  | zero => exact ((h.rstS O P f).lor (h.wayS O n P f)).lor ((h.h 0).land_l _)
  | succ i => exact (Free.land_r (((hP.land_l _).land_l _).lor ((h.h i).land_l _)) f).lor ((h.h (i + 1)).land_l _)

/-! ## Contradictions in the degrees -/

theorem dead_ln (hj : j < L) {K : Cas} (ha : K.all < 2 ^ 32) (ha0 : K.all.testBit 0 = false) {s : St} (h : Cm s) : ln j (dead (ones L) K s) = dead 1 K (s.ln j) := by
  have hO : ∀ d, ln j (op (ones L) K s s.n d) = op 1 K (s.ln j) (s.ln j).n d := fun d => op_ln hj K d h.n
  have fa : Free (Nat.mul K.all (ones L)) := free_con ha ha0 L
  have hg : ∀ d, ln j (gt (ones L) (s.n d) (K.nd d)) = gt 1 (ln j (s.n d)) (K.nd d) := fun d => ln_gt _ hj fun k => (h.n d k).trans (by decide)
  unfold dead
  simp only [nz_def]
  simp (disch := free) only [ln_land, ln_lor, ln_xor, ln_con hj (show F < 2 ^ 32 by decide), ln_con hj ha, hO, lab_ln, ln_orN, ln_nz hj, hg]
  rfl

/-! ## The states of a level come from the level before -/

theorem mapS_ln {G : ℕ → ℕ} {k : ℕ} (hG : ∀ X, ln j (G X) = ln k X) (n : ℕ) (s : St) : (mapS n G s).ln j = mapS n (fun X => X) (s.ln k) := by
  have e : ∀ (f : ℕ → ℕ) i, ln j (Bool.rec (motive := fun _ => ℕ) 0 (G (f i)) (Nat.blt i n)) = Bool.rec (motive := fun _ => ℕ) 0 (ln k (f i)) (Nat.blt i n) := fun f i => by
    cases Nat.blt i n
    · exact ln_zero
    · exact hG _
  exact St.eq (e s.q) (e s.t) (fun b => e (s.p b)) (fun _ => hG _) (fun _ => hG _) (fun _ => hG _) (hG _) (fun _ => hG _) (hG _)

theorem Cs.free {G : ℕ → ℕ} (hG : Cs G) {X : ℕ} (hX : Free X) : Free (G X) := fun k => by
  rw [← tb_ln (by decide), ln_slot]
  rcases hG k with ⟨i, h⟩ | h
  · rw [h, ← ln_slot]; exact hX.ln i
  · rw [h]; rfl

theorem Cm.mapS {G : ℕ → ℕ} (hG : Cs G) (n : ℕ) {s : St} (h : Cm s) : Cm (mapS n G s) := by
  have e : ∀ (f : ℕ → ℕ), (∀ i, Free (f i)) → ∀ i, Free (Bool.rec (motive := fun _ => ℕ) 0 (G (f i)) (Nat.blt i n)) := fun f hf i => by
    cases Nat.blt i n
    · exact free_zero
    · exact hG.free (hf i)
  refine ⟨e _ h.q, e _ h.t, fun b => e _ (h.p b), fun _ => hG.free (h.g _), fun _ => hG.free (h.l _), fun _ => hG.free (h.h _), hG.free h.u, hG.free h.c, fun d k => ?_⟩
  show ln k (G (s.n d)) ≤ 100
  rw [ln_slot]
  rcases hG k with ⟨i, hi⟩ | hi
  · rw [hi, ← ln_slot]; exact h.n d i
  · rw [hi]; decide

end Tammes.Lane.B
