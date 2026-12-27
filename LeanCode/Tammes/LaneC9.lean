import Tammes.LaneC8
import Tammes.RepUnit

/-! # The first state: the closed star of the root -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open Tammes.Big.Rep (ClosedR NoRep mix)
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {C : Big.Cls} {J K R : List ℕ → ℕ → Bool} {N r : List ℕ} {Q : Rt}

theorem RtOk.envC (hQ : RtOk nv C J K R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : Env T Q.K where
  ht := X.ht
  pure := X.pure
  clique := X.clique
  reg := X.reg
  cap := cap
  n31 := X.n28
  all := hQ.all
  nd := fun d hd => by rw [(hQ.nd d hd).1, hN (d + 4) (by omega) (by omega)]
  nd31 := fun d hd => by rw [(hQ.nd d hd).1]; exact (hQ.nd d hd).2

theorem Fr.bit {X x : ℕ} (h : Fr X) (hx : X.testBit x = true) : 1 ≤ x ∧ x < 32 := by
  refine ⟨?_, Lt.bit h.1 hx⟩
  by_contra k
  have : x = 0 := by omega
  rw [this, h.2] at hx; exact absurd hx (by simp)

theorem hole_bit (m i : ℕ) : (2 ^ (m + 2) - 4).testBit i = true ↔ 2 ≤ i ∧ i ≤ m + 1 := by
  have e : 2 ^ (m + 2) - 4 = 2 * (2 ^ (m + 1) - 2) := by rw [pow_succ]; omega
  rw [e]
  cases i with
  | zero => rw [Nat.testBit_zero, decide_eq_true_iff]; omega
  | succ i => rw [Nat.testBit_succ, Nat.mul_div_cancel_left _ (by norm_num), all_bit]; omega

theorem root_ok (hQ : RtOk nv C J K R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (e : T.edge v0.1 v0.2) (hd : T.word v0.1 v0.2 = r) : Good T v0 Q.root ∧ Full Q.root := by
  have M := Big.star_real (s := z0) X (cap.lone v0.1) hN e hd
  have E := hQ.envC X cap hN
  have len : r.length = (T.nbr v0.1).card := by rw [← hd]; simp [Atlas.word]
  have h4 := Big.four_le X v0.1
  have h7 := cap v0.1
  rw [← len] at h4 h7
  have ck := hQ.root
  have cl := hQ.clean
  set s := Q.root with hs
  set V := stV r (cn N) with hV
  set φ : ℕ → Fin nv := fun x => if x = 1 then v0.1 else T.ringAt v0.1 v0.2 (x - 2) with hφ
  have ids : ∀ x, V.id x ↔ 1 ≤ x ∧ x ≤ r.length + 1 := fun x => Iff.rfl
  unfold rootOk at ck
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq] at ck
  obtain ⟨⟨⟨⟨-, cc⟩, row⟩, nn⟩, hh⟩ := ck
  have tau : ∀ x y, V.τ x y ≠ 0 → x < 32 ∧ y < 32 := fun x y h => by
    obtain ⟨i, j, -⟩ := M.map.dom x y h
    have := i.2; have := j.2
    have n : V.n = r.length + 1 := rfl
    omega
  have ul : ∀ x, 32 ≤ x → s.u.testBit x = false := fun x hx => by
    by_contra k; have := (cl.u.bit (Bool.not_eq_false _ ▸ k)).2; omega
  have idb : ∀ x, (Nat.ble 1 x && Nat.ble x (r.length + 1)) = decide (V.id x) := fun x => by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, decide_eq_true_iff, ids]
  have n9 : V.n = r.length + 1 := rfl
  have i32 : ∀ x, V.id x → x < 32 := fun x h => by have := h.2; omega
  have no : ∀ {A : ℕ}, Fr A → ∀ x, ¬x < 32 → ¬A.testBit x = true := fun h x k l => k (h.bit l).2
  have t0 : ∀ x y, ¬(x < 32 ∧ y < 32) → V.τ x y = 0 := fun x y h => by by_contra k; exact h (tau x y k)
  have cb : ∀ x, s.c.testBit x = true ↔ x = 1 := fun x => by rw [cc]; exact (bt_bit 1 x).trans eq_comm
  have hm : ∀ x, x ∈ List.range' 2 r.length ↔ 2 ≤ x ∧ x ≤ r.length + 1 := fun x => by rw [List.mem_range'_1]; omega
  have lb : ∀ d < 4, ∀ x, (s.l d).testBit x = true ↔ V.id x ∧ V.lab x = d + 4 := fun d hd x => by
    by_cases x32 : x < 32
    · rw [(row x x32).1.2 d hd, idb, Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
    · exact ⟨fun h => absurd h (no (cl.l d) x x32), fun h => absurd (i32 x h.1) x32⟩
  have P : Rep s V [List.range' 2 r.length] := by
    refine { n31 := by omega, u := fun x => ?_, q := fun x y => ?_, t := fun x y => ?_, p := fun b hb x y => ?_, g0 := fun x => ?_, g := fun k k1 k8 x => ?_, l := lb, n := fun d hd => ?_,
             hu := fun j hj x hx => ?_, h := fun j hj H hH => ?_, c := fun x => ?_ }
    · by_cases x32 : x < 32
      · rw [(row x x32).1.1.1, idb, decide_eq_true_iff]
      · exact ⟨fun h => absurd h (no cl.u x x32), fun h => absurd (i32 x h) x32⟩
    · by_cases h : x < 32 ∧ y < 32
      · rw [((row x h.1).2 y h.2).1.1.1, Bool.not_eq_true', beq_eq_false_iff_ne]
      · rw [t0 x y h]
        refine ⟨fun k => absurd k ?_, fun k => absurd rfl k⟩
        by_cases x32 : x < 32
        · exact no (cl.q x) y fun l => h ⟨x32, l⟩
        · rw [(cl.row x (ul x (by omega))).1, Nat.zero_testBit]; simp
    · by_cases h : x < 32 ∧ y < 32
      · rw [((row x h.1).2 y h.2).1.1.2, Bool.not_eq_true', beq_eq_false_iff_ne]
      · rw [t0 y x fun k => h k.symm]
        refine ⟨fun k => absurd k ?_, fun k => absurd rfl k⟩
        by_cases x32 : x < 32
        · exact no (cl.t x) y fun l => h ⟨x32, l⟩
        · rw [(cl.row x (ul x (by omega))).2.1, Nat.zero_testBit]; simp
    · by_cases h : x < 32 ∧ y < 32
      · exact ((row x h.1).2 y h.2).1.2 b hb
      · rw [t0 x y h, Nat.zero_testBit]
        by_cases y32 : y < 32
        · exact Bool.eq_false_iff.mpr (no (cl.p b y) x fun l => h ⟨l, y32⟩)
        · rw [(cl.row y (ul y (by omega))).2.2 b, Nat.zero_testBit]
    · rw [cl.g0]; exact all_bit 31 x
    · by_cases x32 : x < 32
      · rw [((row x x32).1.1.2 k (by omega)).resolve_left (by omega), idb, Bool.and_eq_true, decide_eq_true_iff, Nat.ble_eq]
      · exact ⟨fun h => absurd h (no (cl.g k) x x32), fun h => absurd (i32 x h.1) x32⟩
    · rw [nn d hd, pop_card (cl.l d).1]
      refine card_le_card fun x hx => ?_
      obtain ⟨i, k⟩ := (lb d hd x).mp (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_Icc.mpr i, k⟩
    · rcases hh j hj with k | k <;> rw [k] at hx
      · have := (hole_bit _ _).mp hx; exact ⟨by omega, by omega⟩
      · exact absurd hx (by simp)
    · obtain rfl : H = List.range' 2 r.length := by simpa using hH
      rcases hh j hj with k | k <;> rw [k]
      · exact Or.inl fun x hx => (hole_bit _ _).mpr ((hm x).mp hx)
      · exact Or.inr fun x _ y _ l _ => absurd l (by simp)
    · rw [cb, show [List.range' 2 r.length].flatten = List.range' 2 r.length by simp, hm, ids]; omega
  have bl : V.Blank := fun x hx => by
    have hx : r.length + 1 < x := hx
    have a : r.getD (x - 2) 0 = 0 := List.getD_eq_default _ _ (by omega)
    refine ⟨?_, ?_, ?_⟩
    · show (if x = 1 then min r.length 7 else r.getD (x - 2) 0) = 0
      rw [if_neg (by omega)]; exact a
    · show (if x = 1 then min r.length 7 else if 2 ≤ x ∧ x ≤ r.length + 1 then 3 else 0) = 0
      rw [if_neg (by omega), if_neg (by omega)]
    · show (if x = 1 ∧ 8 ≤ r.length then 1 else 0) = 0
      rw [if_neg (by omega)]
  have l7 : ∀ x, V.id x → V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7 := fun x i => by
    by_cases h : V.lab x = 0
    · exact Or.inl h
    · have := M.lab x i h; have := X.reg (φ x); exact Or.inr (by omega)
  have W : Wk T v0 V φ [List.range' 2 r.length] := by
    refine ⟨M, bl, fun x => ?_, fun x y h => ?_, if_pos rfl, by omega, ?_⟩
    · by_cases i : V.id x
      · exact l7 x i
      · by_cases z : x = 0
        · have : V.lab x = V.lab 2 := by rw [z]; rfl
          rw [this]; exact l7 2 ⟨by norm_num, by omega⟩
        · exact Or.inl (bl x (by by_contra k; exact i ⟨by omega, by omega⟩)).1
    · obtain ⟨a, b⟩ := tau x y h
      rcases ((row x a).2 y b).2 with ((k | k) | k) | k
      · exact absurd k h
      · exact Or.inl k
      · exact Or.inr (Or.inl k)
      · exact Or.inr (Or.inr k)
    · show (if (2 : ℕ) = 1 then v0.1 else T.ringAt v0.1 v0.2 (2 - 2)) = v0.2
      rw [if_neg (by norm_num)]; simp [Atlas.ringAt]
  refine ⟨⟨Weak.iff.mpr ⟨V, φ, _, W, P⟩, nn⟩, fun x hx => (lab_bit W P x).mpr ?_⟩
  rw [(cb x).mp hx]
  refine ⟨⟨le_rfl, by omega⟩, ?_⟩
  show (if (1 : ℕ) = 1 then min r.length 7 else r.getD (1 - 2) 0) ≠ 0
  rw [if_pos rfl]; omega

/-! ## All together -/
/-- `price`, `test`: Tammes/LaneD*.lean -/
theorem sem_of (hQ : RtOk nv C J K R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (e : T.edge v0.1 v0.2) (hd : T.word v0.1 v0.2 = r)
    (price : ∀ t, Good T v0 t → ∀ c < 4, ∀ l : List (ℕ × ℕ), (foldS Q.K Q.rs t Q.dic c l ⟨0, 0, 0, 0⟩).e = 0 → gt 1 (foldS Q.K Q.rs t Q.dic c l ⟨0, 0, 0, 0⟩).sum (Q.bs c) = 0)
    (test : ∀ t, Good T v0 t → ∀ b e, Q.T e (recS Q.K (hidS 1 (Nat.land b Q.hm) t)) (hidS 1 (Nat.land b Q.hm) t) = false) :
    Sem Q (fun t => Weak T v0 t ∧ Full t) (fun t => Good T v0 t ∧ Full t) := by
  have E := hQ.envC X cap hN
  have E' : Env T ⟨32, Q.K.all, Q.K.nd⟩ := { E with all := E.all, nd := E.nd, nd31 := E.nd31 }
  exact {
    root := root_ok hQ X cap hN e hd
    clean := hQ.clean
    all := ⟨lt_of_bit fun y hy => by rw [hQ.all, all_bit] at hy; have := E.n31; omega, by
      by_contra k; rw [Bool.not_eq_false, hQ.all, all_bit] at k; omega⟩
    nd31 := E.nd31
    n32 := hQ.n32
    hm32 := hQ.hm32
    rs := by
      have := cap v0.1
      have len : r.length = (T.nbr v0.1).card := by rw [← hd]; simp [Atlas.word]
      have : 2 ^ (r.length + 2) ≤ 2 ^ 9 := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [hQ.rs]; norm_num at this ⊢; omega
    pass := fun s h => ⟨cnt_ok E (pass_ok E h.1.1), (h.2.pass _).cnt⟩
    weak := fun s h => ⟨h.1.1, h.2⟩
    deg := fun s x h k => by
      obtain ⟨d, hd, k1, k2⟩ := deg_ok E h.1 k
      exact ⟨d, hd, k1, k2, h.2.degS _ _⟩
    spl := fun s P hP h k => ⟨spl_ok h.1 k hP, h.2.splS _ _ _⟩
    fix := fun s h => ⟨pass_ok E h.1, h.2.pass _⟩
    cnt := fun s h => ⟨cnt_ok E h.1, h.2.cnt⟩
    tri := fun s x y h x1 x32 y1 y32 a1 a2 _ _ _ => by
      have sel : ∀ (V : View) φ Hs, Wk T v0 V φ Hs → Rep s V Hs → (filt F 1 ⟨32, Q.K.all, Q.K.nd⟩ s (bt x) (bt y)).qx = s.q x ∧ (filt F 1 ⟨32, Q.K.all, Q.K.nd⟩ s (bt x) (bt y)).tx = s.t x := fun V φ Hs W R => sel_x W R x32
      obtain ⟨V, φ, Hs, W, R⟩ := Weak.iff.mp h.1
      rw [(sel V φ Hs W R).1] at a1
      rw [(sel V φ Hs W R).2] at a2
      obtain ⟨c, c1, c2, c3, c4, c5⟩ := tri_ok E' rfl h.1 a1 a2
      exact ⟨c, c1, c2, c3, cnt_ok E c4, (c5 h.2).cnt⟩
    dead := fun s h => dead_ok E X.conn h.1 h.2
    price := fun s c l h hc h0 => price s h.1 c hc l h0
    test := fun s b e h => test s h.1 b e }
end Tammes.Lane
