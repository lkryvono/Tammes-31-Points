import Tammes.LaneD2
import Tammes.LaneC2

/-! # The record of a real state is the number of a real state of the old engine (worker D)

`rec_enc`: the 37 rows of `recS` are the bytes of `Big.Enc` for the view of the state in which the room, the marks and the numbers of holes are computed anew. -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset Rec
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {t : St} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {K : Cas} {x y d : ℕ}

/-- the view with the room, the marks and the numbers of holes that the record shows -/
def recV (V : View) (Hs : List (List ℕ)) : View :=
  { V with rm := fun x => if V.lab x = 0 then 7 else V.lab x - V.kn x, q := fun h => if 4 ≤ h ∧ h ≤ 7 then V.q h else 0,
           mark := fun x => if V.id x then 1 else 0, occ := fun x => Hs.flatten.count x }

theorem recV_real (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (ht : T.Sphere) (cap : Cap T) : Wide.Real T z0 (recV V Hs) 0 (fun _ => False) Hs φ := by
  have le : ∀ x, V.id x → V.lab x ≠ 0 → V.kn x ≤ V.lab x := fun x i h => by rw [R.lab x i h, R.kn x i]; exact R.map.nb_le ht
  have d7 : ∀ v, deg T v ≤ 7 := fun v => min_le_right _ _
  refine { map := { R.map with }, nd := R.nd, lab := R.lab, rm := fun x i => ?_, labrm := fun x i _ h => ?_, kn := R.kn, q := fun h h4 h7 => ?_, occ := fun x _ => ?_,
           bank := Nat.zero_le _, big := fun v hv => absurd (cap v) (by omega), cover := R.cover }
  · show deg T (φ x) ≤ V.kn x + if V.lab x = 0 then 7 else V.lab x - V.kn x
    split_ifs with h
    · have := d7 (φ x); omega
    · have := le x i h; rw [← R.lab x i h]; omega
  · show V.kn x + (if V.lab x = 0 then 7 else V.lab x - V.kn x) = V.lab x
    have h : V.lab x ≠ 0 := h
    have := le x i h; rw [if_neg h]; omega
  · show (if 4 ≤ h ∧ h ≤ 7 then V.q h else 0) + _ = _
    rw [if_pos ⟨h4, h7⟩]; exact R.q h h4 h7
  · show Hs.flatten.count x = _; simp

/-- the number of holes at a label is the number of its darts that are still open -/
theorem count_open (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) (x : ℕ) :
    Hs.flatten.count x = ((range 32).filter fun y => (Nat.land (t.t x) (Nat.xor (Nat.mul F 1) (t.q x))).testBit y = true).card := by
  have nd := R.map.nodup
  have bit : ∀ y, y ∈ (range 32).filter (fun y => (Nat.land (t.t x) (Nat.xor (Nat.mul F 1) (t.q x))).testBit y = true) ↔ (x, y) ∈ Hs.flatMap ring := fun y => by
    rw [mem_filter, mem_range, R.map.bd]
    show y < 32 ∧ (t.t x &&& (F * 1 ^^^ t.q x)).testBit y = true ↔ _
    have hq := P.q x y; have hh := P.t x y
    rw [Nat.testBit_and, Nat.testBit_xor, mul_one, F_bit, Bool.and_eq_true, hh]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2⟩
      by_contra k
      rw [hq.mpr k] at h3; simp [h1] at h3
    · rintro ⟨h1, h2⟩
      have i := (R.map.dom _ _ h2).1
      have := i.2; have := P.n31
      have h1' : (t.q x).testBit y = false := by by_contra k; exact hq.mp (by simpa using k) h1
      exact ⟨by omega, h2, by rw [h1']; simp; omega⟩
  rw [← flat_fst Hs]
  have e : ((Hs.flatMap ring).filter fun p => p.1 = x).map Prod.snd = (((Hs.flatMap ring).filter fun p => p.1 = x).map Prod.snd) := rfl
  have len : ((Hs.flatMap ring).map Prod.fst).count x = (((Hs.flatMap ring).filter fun p => p.1 = x).map Prod.snd).length := by
    rw [List.length_map, List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
  have nd2 : (((Hs.flatMap ring).filter fun p => p.1 = x).map Prod.snd).Nodup := by
    refine List.Nodup.map_on ?_ (nd.filter _)
    rintro ⟨a, b⟩ ha ⟨a', b'⟩ ha' h
    have h1 := (List.mem_filter.mp ha).2; have h2 := (List.mem_filter.mp ha').2
    simp only [decide_eq_true_eq] at h1 h2 h
    rw [h1, h2, h]
  rw [len, ← List.toFinset_card_of_nodup nd2]
  congr 1; ext y
  rw [bit, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp h
    simp only [decide_eq_true_eq] at h2; subst h2; exact h1
  · exact fun h => ⟨(x, y), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

theorem rep_fits (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) (hn : ∀ d < 4, t.n d ≤ 32) : Fits 0 t := by
  have n31 := P.n31
  have lt : ∀ X : ℕ, (∀ y, X.testBit y = true → y < 32) → X < 2 ^ (32 * 2 ^ 0) := fun X h => lt_of_bit h
  have i32 : ∀ {x}, V.id x → x < 32 := fun h => by have := h.2; omega
  refine ⟨fun x => lt _ fun y h => i32 (R.map.dom _ _ ((P.q x y).mp h)).2.1, fun x => lt _ fun y h => i32 (R.map.dom _ _ ((P.t x y).mp h)).1, fun b hb y => lt _ fun x h => ?_, fun k hk => lt _ fun x h => ?_,
    fun d hd => lt _ fun x h => i32 ((P.l d hd x).mp h).1, lt _ fun x h => i32 ((P.u x).mp h), fun d hd j => ?_, fun d hd => ?_⟩
  · rw [P.p b hb x y] at h
    refine i32 (R.map.dom x y fun k => ?_).1
    rw [k] at h; simp at h
  · rcases Nat.eq_zero_or_pos k with rfl | k0
    · have := (P.g0 x).mp h; omega
    · exact i32 ((P.g k k0 hk x).mp h).1
  · have := hn d hd
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · rw [ln_zero (by omega)]; omega
    · rw [ln_big (n := 1) (by omega) hj]; norm_num
  · have := hn d hd; omega

/-- **The record has the bytes of the view.** -/
theorem recV_enc (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (P : Rep t V Hs) (hB : V.Blank) (hL : ∀ x, V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7) (ht : T.Sphere) (n1 : 1 ≤ V.n)
    (hn : ∀ d < 4, t.n d = pop 1 (t.l d)) (nd : ∀ d < 4, K.nd d = num T (d + 4)) (nd31 : ∀ d < 4, K.nd d ≤ 31) : Big.Enc (recS K t) (recV V Hs) := by
  have n31 := P.n31
  have i32 : ∀ {x}, V.id x → x < 32 := fun h => by have := h.2; omega
  have ltl : ∀ d < 4, Lt (t.l d) := fun d hd => lt_of_bit fun x h => i32 ((P.l d hd x).mp h).1
  have ltu : Lt t.u := lt_of_bit fun x h => i32 ((P.u x).mp h)
  have nle : ∀ d < 4, t.n d ≤ 32 := fun d hd => by
    rw [hn d hd, pop_card (ltl d hd)]; exact (card_filter_le _ _).trans (by simp)
  have FT := rep_fits R P nle
  have popu : pop 1 t.u = V.n := by
    rw [pop_card ltu]
    have : (range 32).filter (fun x => t.u.testBit x = true) = Icc 1 V.n := by
      ext x; rw [mem_filter, mem_range, P.u, mem_Icc]; exact ⟨fun h => h.2, fun h => ⟨i32 h, h⟩⟩
    rw [this]; simp
  have popl : ∀ d < 4, pop 1 (t.l d) = ((Icc 1 V.n).filter (V.lab · = d + 4)).card := fun d hd => by
    rw [pop_card (ltl d hd)]; congr 1
    ext x; rw [mem_filter, mem_filter, mem_range, P.l d hd, mem_Icc]
    exact ⟨fun h => h.2, fun h => ⟨i32 h.1, h⟩⟩
  have kle : ∀ x, V.id x → V.lab x ≠ 0 → V.kn x ≤ V.lab x := fun x i h => by rw [R.lab x i h, R.kn x i]; exact R.map.nb_le ht
  have k7 : ∀ x, V.id x → V.kn x ≤ 7 := fun x i => by rw [R.kn x i]; exact min_le_right _ _
  have τ31 : ∀ x y, V.τ x y ≤ 31 := fun x y => by
    by_contra h; have := i32 (R.map.dom x y (by omega)).2.2; omega
  -- bits of the sets
  have bu : ∀ x, t.u.testBit x = decide (V.id x) := fun x => by rw [Bool.eq_iff_iff, P.u, decide_eq_true_iff]
  have bl : ∀ d < 4, ∀ x, (t.l d).testBit x = decide (V.id x ∧ V.lab x = d + 4) := fun d hd x => by rw [Bool.eq_iff_iff, P.l d hd, decide_eq_true_iff]
  have bg : ∀ k, 1 ≤ k → k ≤ 8 → ∀ x, (t.g k).testBit x = decide (V.id x ∧ k ≤ V.kn x) := fun k h1 h8 x => by rw [Bool.eq_iff_iff, P.g k h1 h8, decide_eq_true_iff]
  have blab : ∀ x, (lab t.l).testBit x = decide (V.id x ∧ V.lab x ≠ 0) := fun x => by
    show (((t.l 0 ||| t.l 1) ||| (t.l 2 ||| t.l 3))).testBit x = _
    simp only [Nat.testBit_or, bl 0 (by norm_num), bl 1 (by norm_num), bl 2 (by norm_num), bl 3 (by norm_num)]
    have := hL x
    rw [Bool.eq_iff_iff]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases i : V.id x <;> simp only [i, true_and, false_and, or_false] <;> omega
  -- the byte of the degree
  have A0 : ∀ x, 1 ≤ x → byt (rowA 1 0 t 0) x = code (V.lab x) := fun x x1 => by
    have o1 : (1 : ℕ).testBit x = false := by rw [one_bit]; simp; omega
    by_cases i : V.id x
    · have b0 := bl 0 (by norm_num) x; have b1 := bl 1 (by norm_num) x; have b2 := bl 2 (by norm_num) x; have b3 := bl 3 (by norm_num) x; have b4 := blab x
      simp only [i, true_and] at b0 b1 b2 b3 b4
      refine rowA_byt FT ?_ ?_ fun b hb => ?_
      · rcases hL x with h | ⟨h, h'⟩ <;> unfold code <;> split_ifs <;> omega
      · unfold code; split_ifs <;> omega
      · unfold rowT; rw [if_pos rfl]
        rcases hL x with h | ⟨h, h'⟩
        · rw [h] at b0 b1 b2 b3 b4 ⊢
          interval_cases b <;> simp [Nat.testBit_or, b0, b1, b2, b3, b4, o1, code]
        · interval_cases hv : V.lab x <;> interval_cases b <;> simp [Nat.testBit_or, b0, b1, b2, b3, b4, o1, code] <;> decide
    · have l0 : V.lab x = 0 := (hB x (by by_contra k; exact i ⟨x1, by omega⟩)).1
      rw [l0]
      refine rowA_byt FT (by simp [code]) (by simp [code]) fun b hb => ?_
      unfold rowT; rw [if_pos rfl]
      have b0 := bl 0 (by norm_num) x; have b1 := bl 1 (by norm_num) x; have b2 := bl 2 (by norm_num) x; have b3 := bl 3 (by norm_num) x; have b4 := blab x
      simp only [i, false_and, decide_false] at b0 b1 b2 b3 b4
      interval_cases b <;> simp [Nat.testBit_or, b0, b1, b2, b3, b4, o1, code]
  -- the byte of the number of known neighbours
  have A32 : ∀ x, byt (rowA 1 0 t 32) x = if V.id x then 192 + 8 * V.kn x else 0 := fun x => by
    have g := fun k h1 h8 => bg k h1 h8 x
    have g1 := g 1 (by norm_num) (by norm_num); have g2 := g 2 (by norm_num) (by norm_num); have g3 := g 3 (by norm_num) (by norm_num); have g4 := g 4 (by norm_num) (by norm_num)
    have g5 := g 5 (by norm_num) (by norm_num); have g6 := g 6 (by norm_num) (by norm_num); have g7 := g 7 (by norm_num) (by norm_num)
    have u := bu x
    by_cases i : V.id x
    · have h7 := k7 x i
      have fo : F.testBit x = true := by rw [F_bit]; simpa using i32 i
      rw [if_pos i]
      simp only [i, true_and, decide_true] at g1 g2 g3 g4 g5 g6 g7 u
      refine rowA_byt FT (by omega) (by omega) fun b hb => ?_
      unfold rowT; rw [if_neg (by norm_num), if_pos rfl]
      interval_cases hv : V.kn x <;> interval_cases b <;> simp [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, fo, g1, g2, g3, g4, g5, g6, g7, u] <;> decide
    · rw [if_neg i]
      simp only [i, false_and, decide_false] at g1 g2 g3 g4 g5 g6 g7 u
      refine rowA_byt FT (by norm_num) (by norm_num) fun b hb => ?_
      unfold rowT; rw [if_neg (by norm_num), if_pos rfl]
      interval_cases b <;> simp [Nat.testBit_or, Nat.testBit_and, g1, g2, g3, g4, g5, g6, g7, u]
  -- the number of labels
  have A32' : ∀ x < 32, byt (rowR 1 0 K t 32) x = byt (rowA 1 0 t 32) x ||| if x = 0 then 8 * V.n else 0 := fun x hx => by
    rw [rowR_32, byt_or]; congr 1
    show byt (pop 1 t.u <<< 3) x = _
    rw [popu, Nat.shiftLeft_eq]
    unfold byt
    split_ifs with h
    · subst h; omega
    · rw [Nat.div_eq_of_lt ((show V.n * 2 ^ 3 < 256 ^ 1 by omega).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  have nid : ∀ {x}, 1 ≤ x → ¬x ≤ V.n → ¬V.id x := fun _ h i => h i.2
  refine ⟨?_, n31, n1, ?_, fun x _ _ => hL x, fun x x1 x31 => ?_, fun h h4 h7 => ?_, fun h => ?_, fun x y hx y1 hy => ?_, fun x x1 x31 => ?_, fun x x1 x31 => ?_, fun x x1 xn => ?_, fun x x1 x31 => ?_, ⟨?_, ?_⟩, fun x x1 x31 => ?_⟩
  · rw [show 1024 = 32 * 32 + 0 by norm_num, recS_byt (by norm_num) (by norm_num), A32' 0 (by norm_num), A32, if_neg (fun i => absurd i.1 (by norm_num)), if_pos rfl]
    exact Nat.zero_or _
  · intro y hy
    obtain ⟨h1, h2, -⟩ := hB y hy
    exact ⟨h1, h2, if_neg fun i => absurd i.2 (not_le.mpr hy)⟩
  · rw [show x = 32 * 0 + x by omega, recS_byt (by norm_num) (by omega), rowR_a (by norm_num), Nat.or_zero, show 32 * 0 + x = x by omega]
    exact A0 x x1
  · obtain ⟨d, rfl⟩ : ∃ d, h = d + 4 := ⟨h - 4, by omega⟩
    have hd : d < 4 := by omega
    rw [show Big.cnt (d + 4) = 32 * 36 + d by unfold Big.cnt; omega, recS_byt (by norm_num) (by omega), rowR_36]
    have q := R.q (d + 4) h4 h7
    rw [← popl d hd, ← nd d hd, ← hn d hd] at q
    have e := orN_byt (n := 4) (x := d) (f := fun d => Nat.add (t.n d) (Nat.mul (Nat.sub 255 (K.nd d)) 1)) fun k hk => by
      have q := R.q (k + 4) (by omega) (by omega)
      rw [← popl k hk, ← nd k hk, ← hn k hk] at q
      have := nd31 k hk
      show t.n k + (255 - K.nd k) * 1 < 256; omega
    refine e.trans ?_
    rw [if_pos hd]
    show t.n d + (255 - K.nd d) * 1 = 255 - if 4 ≤ d + 4 ∧ d + 4 ≤ 7 then V.q (d + 4) else 0
    have := nd31 d hd
    rw [if_pos ⟨h4, h7⟩]; omega
  · show (if 4 ≤ h ∧ h ≤ 7 then V.q h else 0) ≤ 31
    split_ifs with k
    · have q := R.q h k.1 k.2
      have := nd31 (h - 4) (by omega)
      rw [nd (h - 4) (by omega), show h - 4 + 4 = h by omega] at this; omega
    · norm_num
  · rw [recS_byt (by omega) (by omega), rowR_a (by omega), Nat.or_zero]
    have := τ31 x y
    refine rowA_byt FT (show 8 * V.τ x y < 256 by omega) (by show 8 * V.τ x y % 8 = 0; omega) fun b hb => ?_
    unfold rowT; rw [if_neg (by omega), if_neg (by omega), P.p b hb]
    show _ = (2 ^ 3 * V.τ x y).testBit (3 + b)
    rw [Nat.testBit_two_pow_mul]; simp
  · rw [show 1024 + x = 32 * 32 + x by omega, recS_byt (by norm_num) (by omega), A32' x (by omega), A32, if_neg (show ¬x = 0 by omega), Nat.or_zero]
    show _ = if x ≤ V.n then 192 + 8 * V.kn x else 0
    by_cases h : x ≤ V.n
    · rw [if_pos (show V.id x from ⟨x1, h⟩), if_pos h]
    · rw [if_neg (nid x1 h), if_neg h]
  · rw [show 1056 + x = 32 * 33 + x by omega, recS_byt (by norm_num) (by omega), rowR_33, rowM_byt FT.u (Rec.lab_lt FT), A32, A0 x x1, bu, blab]
    show _ = if x ≤ V.n then 255 - 8 * (if V.lab x = 0 then 7 else V.lab x - V.kn x) else 0
    by_cases h : x ≤ V.n
    · have i : V.id x := ⟨x1, h⟩
      have a7 := k7 x i; have ak := kle x i
      rcases hL x with l | ⟨l4, l7⟩
      · simp [i, h, l]
      · have := ak (by omega)
        simp only [i, h, if_true, true_and, decide_true, show V.lab x ≠ 0 by omega, code]
        interval_cases hv : V.lab x <;> interval_cases hw : V.kn x <;> first | omega | decide
    · simp [h, nid x1 h]
  · show (if V.lab x = 0 then 7 else V.lab x - V.kn x) ≤ 7
    have := hL x; split_ifs <;> omega
  · rw [show 1088 + x = 32 * 34 + x by omega, recS_byt (by norm_num) (by omega), rowR_34, byt_or, spr_byt FT.u, bu]
    have : byt (wid 0 1) x = 0 := by
      show 1 / 256 ^ x % 256 = 0
      rw [Nat.div_eq_of_lt (Nat.one_lt_pow (by omega) (by norm_num))]
    rw [this, Nat.zero_or]
    show _ = if V.id x then 1 else 0
    by_cases i : V.id x <;> simp [i]
  · rw [show 1088 = 32 * 34 + 0 by norm_num, recS_byt (by norm_num) (by norm_num), rowR_34, byt_or]
    have : byt (wid 0 1) 0 = 1 := rfl
    rw [this]; intro h
    have := congrArg (·.testBit 0) h
    simp at this
  · rw [show 0 = 32 * 0 + 0 by norm_num, recS_byt (by norm_num) (by norm_num), rowR_a (by norm_num), Nat.or_zero]
    intro h
    have k := byt_bit (rowA 1 0 t 0) 0 5
    rw [h] at k
    have := (rowA_bit (e := 0) (s := t) (O := 1) (y := 0) (fun b hb => by have := rowS_lt FT hb 0; rwa [pow_zero, ones_one] at this) (p := 0) (c := 5) (by norm_num)).mpr ⟨by norm_num, by
      rw [rowS_eq]; unfold rowT; simp⟩
    rw [this] at k; simp at k
  · rw [show 1120 + x = 32 * 35 + x by omega, recS_byt (by norm_num) (by omega), rowR_35]
    have lt : ∀ k, Lt (Nat.land (t.t k) (Nat.xor (Nat.mul F 1) (t.q k))) := fun k => lt_of_le_of_lt Nat.and_le_left (by simpa using FT.t k)
    have e := orN_byt (n := 32) (x := x) (f := fun k => pop 1 (Nat.land (t.t k) (Nat.xor (Nat.mul F 1) (t.q k)))) fun k _ => by
      show pop 1 _ < 256
      rw [pop_card (lt k)]; exact lt_of_le_of_lt (card_filter_le _ _) (by simp)
    refine e.trans ?_
    rw [if_pos (by omega)]
    show pop 1 _ = if x ≤ V.n then Hs.flatten.count x else 0
    rw [pop_card (lt x), ← count_open R P x]
    split_ifs with h
    · rfl
    · rw [List.count_eq_zero]
      exact fun k => nid x1 h (R.flat_id k)

/-- **The record of a real state is the number of a real state of the old engine.** -/
theorem rec_enc' {t : St} (ht : T.Sphere) (cap : Cap T) (nd : ∀ d < 4, K.nd d = num T (d + 4)) (nd31 : ∀ d < 4, K.nd d ≤ 31) (h : Good T v0 t) :
    ∃ V φ Hs, Wide.Real T z0 V 0 (fun _ => False) Hs φ ∧ Big.Enc (recS K t) V ∧ φ 1 = v0.1 ∧ 2 ≤ V.n ∧ φ 2 = v0.2 ∧ (t.c = t.u → Hs = []) := by
  obtain ⟨⟨V, φ, Hs, R, hB, hL, -, ⟨r1, r2, r3⟩, P⟩, hn⟩ := h
  have R' := recV_real R ht cap
  have En := recV_enc (K := K) R P hB hL ht (by omega) hn nd nd31
  by_cases c : t.c = t.u
  · have fl : Hs.flatten = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
      have := (P.u x).mpr (R.flat_id hx)
      rw [← c, P.c] at this
      exact this.2 hx
    have fr : Hs.flatMap ring = [] := by rw [← flat_fst] at fl; exact List.map_eq_nil_iff.mp fl
    exact ⟨_, φ, [], R'.holes (os := []) (by simp) (by rw [fr]; exact List.Perm.refl _), En, r1, r2, r3, fun _ => rfl⟩
  · exact ⟨_, φ, Hs, R', En, r1, r2, r3, fun h => absurd h c⟩

section
open Tammes.Big.Rep (NoRep mix)
variable {C : Big.Cls} {J K' R : List ℕ → ℕ → Bool} {N r : List ℕ} {Q : Rt}

/-- the numbers of the vertices of the degrees -/
theorem RtOk.nums (hQ : RtOk nv C J K' R N r Q) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : (∀ d < 4, Q.K.nd d = num T (d + 4)) ∧ ∀ d < 4, Q.K.nd d ≤ 31 :=
  ⟨fun d hd => by rw [(hQ.nd d hd).1, hN (d + 4) (by omega) (by omega)], fun d hd => by rw [(hQ.nd d hd).1]; exact (hQ.nd d hd).2⟩

theorem rec_enc (hQ : RtOk nv C J K' R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) {t : St} (h : Good T v0 t) :
    ∃ V φ Hs, Wide.Real T z0 V 0 (fun _ => False) Hs φ ∧ Big.Enc (recS Q.K t) V ∧ φ 1 = v0.1 ∧ 2 ≤ V.n ∧ φ 2 = v0.2 ∧ (t.c = t.u → Hs = []) :=
  rec_enc' X.ht cap (hQ.nums hN).1 (hQ.nums hN).2 h

/-- the byte 0 has no meaning -/
theorem enc_clr {w : ℕ} {V : View} (E : Big.Enc w V) : Big.Enc (Lane.clr w) V := by
  have e : Lane.clr w = 256 * (w / 256) + 1 := by
    show (w >>> 8) <<< 8 ||| 1 = _
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by norm_num), Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]; norm_num; ring
  have b : ∀ k, k ≠ 0 → Wide.byt (Lane.clr w) k = Wide.byt w k := fun k hk => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    unfold Wide.byt
    have h : ∀ a : ℕ, a / 256 ^ (j + 1) = a / 256 / 256 ^ j := fun a => by rw [Nat.div_div_eq_div_mul, pow_succ, mul_comm]
    show _ / 256 ^ (j + 1) % 256 = _ / 256 ^ (j + 1) % 256
    rw [h, h w, e, show (256 * (w / 256) + 1) / 256 = w / 256 by omega]
  have b0 : Wide.byt (Lane.clr w) 0 = 1 := by unfold Wide.byt; rw [e]; norm_num
  refine ⟨?_, E.n28, E.n1, E.blank, E.lab7, fun x h1 h2 => ?_, fun h h1 h2 => ?_, E.q28, fun x y h1 h2 h3 => ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_, E.rm7, fun x h1 h2 => ?_, ⟨?_, ?_⟩, fun x h1 h2 => ?_⟩
  · rw [b _ (by norm_num)]; exact E.n
  · rw [b _ (by omega)]; exact E.lab x h1 h2
  · rw [b _ (by unfold Big.cnt; omega)]; exact E.q h h1 h2
  · rw [b _ (by omega)]; exact E.third x y h1 h2 h3
  · rw [b _ (by omega)]; exact E.kn x h1 h2
  · rw [b _ (by omega)]; exact E.rm x h1 h2
  · rw [b _ (by omega)]; exact E.mark x h1 h2
  · rw [b _ (by norm_num)]; exact E.mark1.1
  · rw [b0]; norm_num
  · rw [b _ (by omega)]; exact E.occ x h1 h2

/-- **The tests of single lanes never accept a real state.** -/
theorem test_ok (hQ : RtOk nv C J K' R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (no : Big.Never J T) (nc : Big.W.NoCut K' T) (nr : NoRep R T v0) {t : St} (h : Good T v0 t) (e : Big.End) : Q.T e (recS Q.K t) t = false := by
  obtain ⟨V, φ, Hs, Re, En, h1, h2, h3, h4⟩ := rec_enc hQ X cap hN h
  rw [Bool.eq_false_iff]
  intro k
  rcases hQ.test _ _ _ k with ⟨d, -, c, j⟩ | ⟨d, -, m⟩
  · obtain ⟨ψ, F⟩ := Big.St.shape X ⟨V, φ, Hs, Re, En, show [] = Hs.map hole by rw [h4 c]; rfl⟩
    exact no d _ ψ j F
  · rcases Big.Rep.mix_ok m with m | m
    · exact nc d _ V φ Hs m (enc_clr En) Re
    · exact nr d _ V φ Hs m (enc_clr En) h1 h2 h3 Re

/-- **Degrees may be forgotten.** -/
theorem hide_ok' (E : Env T K) {t : St} (h : Good T v0 t) (b : ℕ) : Good T v0 (hidS 1 b t) := by
  obtain ⟨V, φ, Hs, H, P⟩ := Weak.iff.mp h.1
  let L : ℕ → ℕ := fun x => if V.id x ∧ ¬b.testBit x = true then V.lab x else 0
  have hL : ∀ x, L x ≠ 0 → V.id x ∧ L x = deg T (φ x) := fun x hx => by
    by_cases c : V.id x ∧ ¬b.testBit x = true
    · have e : L x = V.lab x := if_pos c
      exact ⟨c.1, by rw [e]; exact H.real.lab x c.1 (by rw [← e]; exact hx)⟩
    · exact absurd (if_neg c) hx
  have hl : ∀ d < 4, ∀ x, ((hidS 1 b t).l d).testBit x = true ↔ V.id x ∧ L x = d + 4 := fun d hd x => by
    show (t.l d &&& (F * 1 ^^^ b)).testBit x = true ↔ _
    rw [Nat.testBit_and, Nat.testBit_xor, mul_one, F_bit, Bool.and_eq_true, P.l d hd]
    by_cases i : V.id x
    · have := id_lt P i
      by_cases c : b.testBit x = true
      · have e : L x = 0 := if_neg fun k => k.2 c
        simp [e, c, this]
      · have e : L x = V.lab x := if_pos ⟨i, c⟩
        simp only [Bool.not_eq_true] at c
        simp [e, c, this, i]
    · simp [i]
  have lt : ∀ d < 4, Lt ((hidS 1 b t).l d) := fun d hd => lt_of_bit fun x hx => id_lt P ((hl d hd x).mp hx).1
  refine ⟨Weak.iff.mpr ⟨_, φ, Hs, H.relab E hL, P.relab (T := T) hl fun d hd => ?_⟩, fun d _ => rfl⟩
  show pop 1 ((hidS 1 b t).l d) ≤ _
  rw [pop_card (lt d hd)]
  refine card_le_card fun x hx => ?_
  have := (hl d hd x).mp (mem_filter.mp hx).2
  exact mem_filter.mpr ⟨mem_Icc.mpr this.1, this.2⟩

theorem RtOk.env (hQ : RtOk nv C J K' R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) : Env T Q.K :=
  ⟨X.ht, X.pure, X.clique, X.reg, cap, X.n28, hQ.all, (hQ.nums hN).1, (hQ.nums hN).2⟩
theorem hide_ok (hQ : RtOk nv C J K' R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) {t : St} (h : Good T v0 t) (b : ℕ) :
    Good T v0 (hidS 1 (Nat.land b Q.hm) t) := hide_ok' (hQ.env X cap hN) h _
end

end Tammes.Lane
