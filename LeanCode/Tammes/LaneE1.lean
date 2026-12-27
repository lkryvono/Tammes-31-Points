import Tammes.LaneS
import Tammes.LaneT

/-! # The data of a root, given by lists of numbers -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide
open Tammes.Big.Rep (mix)

theorem nth_nil (i : ℕ) : nth [] i = 0 := rfl
theorem nth_zero (a : ℕ) (l : List ℕ) : nth (a :: l) 0 = a := rfl
theorem nth_succ (a : ℕ) (l : List ℕ) (i : ℕ) : nth (a :: l) (i + 1) = nth l i := rfl
theorem nth_mem : ∀ (l : List ℕ) (i : ℕ), nth l i ∈ l ∨ nth l i = 0
  | [], i => Or.inr rfl
  | a :: l, 0 => Or.inl (by rw [nth_zero]; simp)
  | a :: l, i + 1 => by rw [nth_succ]; exact (nth_mem l i).imp (List.mem_cons_of_mem _) id
theorem nth_out : ∀ (l : List ℕ) (i : ℕ), l.length ≤ i → nth l i = 0
  | [], i, _ => rfl
  | a :: l, 0, h => by simp at h
  | a :: l, i + 1, h => by rw [nth_succ]; exact nth_out l i (by simpa using h)

def frB (X : ℕ) : Bool := Nat.blt X (2 ^ 32) && !X.testBit 0
theorem frB_ok {X : ℕ} (h : frB X = true) : Fr X := by
  unfold frB at h
  rw [Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨by simpa [Nat.blt_eq] using h.1, h.2⟩
theorem fr_zero : Fr 0 := ⟨by norm_num, by simp⟩
theorem fr_nth {l : List ℕ} (h : l.all frB = true) (i : ℕ) : Fr (nth l i) := by
  rcases nth_mem l i with k | k
  · exact frB_ok (List.all_eq_true.mp h _ k)
  · rw [k]; exact fr_zero

/-! ## The list of pairs -/
theorem ln_ge {X j M : ℕ} (h : X < 2 ^ (32 * M)) (hj : M ≤ j) : ln j X = 0 := by
  have : Nat.shiftRight X (Nat.mul 32 j) = 0 := by
    rw [shr_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left 32 hj)))
  unfold ln; rw [this]; exact Nat.zero_and _
/-- one part of the list is checked -/
theorem dict_all {C : Tammes.Big.Cls} {d : Tr} {i0 : ℕ} : ∀ {n : ℕ}, dictOk C d i0 n = true → ∀ i, i0 ≤ i → i < i0 + n → pairOk C (ln i d.a) (ln i d.b) (ln i d.c) = true
  | 0, _, i, h1, h2 => by omega
  | n + 1, h, i, h1, h2 => by
    have h : and (pairOk C (ln (i0 + n) d.a) (ln (i0 + n) d.b) (ln (i0 + n) d.c)) (dictOk C d i0 n) = true := h
    rw [Bool.and_eq_true] at h
    by_cases k : i = i0 + n
    · subst k; exact h.1
    · exact dict_all h.2 i h1 (by omega)
/-- all parts: `n` entries a part -/
inductive Dict (C : Tammes.Big.Cls) (d : Tr) : ℕ → Prop
  | zero : Dict C d 0
  | step {i n : ℕ} : Dict C d i → dictOk C d i n = true → Dict C d (i + n)
theorem Dict.all {C : Tammes.Big.Cls} {d : Tr} {M : ℕ} (h : Dict C d M) : ∀ i < M, pairOk C (ln i d.a) (ln i d.b) (ln i d.c) = true := by
  induction h with
  | zero => intro i hi; omega
  | @step j n _ k ih =>
    intro i hi
    by_cases l : i < j
    · exact ih i l
    · exact dict_all k i (by omega) hi

/-! ## The checks of a root -/
def rtB (nv : ℕ) (Cc M : ℕ) (N r : List ℕ) (n all : ℕ) (nd q t p0 p1 p2 p3 p4 g l m : List ℕ) (u h c rs hm : ℕ) (bs : List ℕ) (d : Tr) : Bool :=
  let Q := mkRt n all nd q t p0 p1 p2 p3 p4 g l m u h c rs hm bs d (fun _ _ _ => false)
  (all == 2 ^ (nv + 1) - 2 && Nat.ble n 32 && rs == 2 ^ (r.length + 2) - 4 && (Nat.ble r.length 7 || !hm.testBit 1) && Nat.blt hm (2 ^ 32)) &&
  (Nat.blt d.a (2 ^ (32 * M)) && Nat.blt d.b (2 ^ (32 * M)) && Nat.blt d.c (2 ^ (32 * M))) &&
  (List.range 4).all (fun e => nth nd e == cn N (e + 4) && Nat.ble (cn N (e + 4)) 31 && nth bs e == 32767 - Cc / 2 ^ (16 * e) % 65536) &&
  (q.all frB && t.all frB && p0.all frB && p1.all frB && p2.all frB && p3.all frB && p4.all frB && g.all frB && l.all frB && m.all (fun a => Nat.ble a 32) && frB u && frB h && frB c && nth g 0 == 0xfffffffe) &&
  (Nat.ble q.length 32 && Nat.ble t.length 32 && Nat.ble p0.length 32 && Nat.ble p1.length 32 && Nat.ble p2.length 32 && Nat.ble p3.length 32 && Nat.ble p4.length 32) &&
  (List.range 32).all (fun i => u.testBit i || (nth q i == 0 && nth t i == 0 && nth p0 i == 0 && nth p1 i == 0 && nth p2 i == 0 && nth p3 i == 0 && nth p4 i == 0)) &&
  rootOk Q.root r (cn N)

variable {nv : ℕ} {C : Big.Cls} {J K R : List ℕ → ℕ → Bool} {N r : List ℕ} {n all M : ℕ} {nd q t p0 p1 p2 p3 p4 g l m bs : List ℕ} {u h c rs hm : ℕ} {d : Tr}
  {T : Tammes.Big.End → ℕ → St → Bool}

theorem p_cases {P : List ℕ → Prop} (h0 : P p0) (h1 : P p1) (h2 : P p2) (h3 : P p3) (h4 : P p4) (b : ℕ) :
    P (Nat.rec p0 (fun b _ => Nat.rec p1 (fun b _ => Nat.rec p2 (fun b _ => Nat.rec p3 (fun _ _ => p4) b) b) b) b) := by
  match b with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | 3 => exact h3
  | b + 4 => exact h4

theorem rtOk_of (ck : rtB nv C.c M N r n all nd q t p0 p1 p2 p3 p4 g l m u h c rs hm bs d = true) (D : Dict C d M)
    (test : ∀ e w s, T e w s = true → (∃ d, e = .fin d ∧ s.c = s.u ∧ J d w = true) ∨ ∃ d, e = .cut d ∧ mix K R d (Lane.clr w) = true) :
    RtOk nv C J K R N r (mkRt n all nd q t p0 p1 p2 p3 p4 g l m u h c rs hm bs d T) := by
  unfold rtB at ck
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true'] at ck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩, ⟨b1, b2⟩, b3⟩, c1⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, d10⟩, d11⟩, d12⟩, d13⟩, d14⟩⟩, ⟨⟨⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩, e6⟩, e7⟩⟩, f1⟩, g1⟩ := ck
  rw [List.all_eq_true] at c1 f1
  have c1 : ∀ e < 4, (nth nd e = cn N (e + 4) ∧ cn N (e + 4) ≤ 31) ∧ nth bs e = 32767 - C.c / 2 ^ (16 * e) % 65536 := fun e he => by
    have := c1 e (List.mem_range.mpr he)
    simpa [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] using this
  have big : ∀ {l : List ℕ} {i : ℕ}, l.length ≤ 32 → ¬i < 32 → nth l i = 0 := fun h k => nth_out _ _ (by omega)
  refine { all := a1, n32 := a2, clean := ?_, nd := fun e he => (c1 e he).1, root := g1, rs := a3, hm := a4, hm32 := by rwa [Nat.blt_eq] at a5, bs := fun e he => (c1 e he).2, dic := fun i => ?_, test := test }
  · refine { q := fr_nth d1, t := fr_nth d2, p := fun b i => ?_, g := fr_nth d8, l := fr_nth d9, h := fun j => ?_, u := frB_ok d11, c := frB_ok d13, n := fun e => ?_, g0 := d14, row := fun i hi => ?_ }
    · exact p_cases (P := fun L => Fr (nth L i)) (fr_nth d3 i) (fr_nth d4 i) (fr_nth d5 i) (fr_nth d6 i) (fr_nth d7 i) b
    · cases j with
      | zero => exact frB_ok d12
      | succ j => exact fr_zero
    · rcases nth_mem m e with k | k
      · have := List.all_eq_true.mp d10 _ k; exact Nat.ble_eq.mp this
      · show nth m e ≤ 32; rw [k]; omega
    · by_cases k : i < 32
      · have := f1 i (List.mem_range.mpr k)
        have hi : u.testBit i = false := hi
        simp only [hi, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at this
        obtain ⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩ := this
        exact ⟨k1, k2, fun b => p_cases (P := fun L => nth L i = 0) k3 k4 k5 k6 k7 b⟩
      · exact ⟨big e1 k, big e2 k, fun b => p_cases (P := fun L => nth L i = 0) (big e3 k) (big e4 k) (big e5 k) (big e6 k) (big e7 k) b⟩
  · by_cases k : i < M
    · exact Or.inl (D.all i k)
    · rw [Nat.blt_eq] at b1 b2 b3
      exact Or.inr ⟨ln_ge b1 (by omega), ln_ge b2 (by omega), ln_ge b3 (by omega)⟩
end Tammes.Lane
