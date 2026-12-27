import Tammes.BiggState
import Tammes.OctState

/-! # The packed form of a state with degrees 4 to 8, and the first state

As `Tammes/BiggBytes.lean` and `Tammes/BiggState.lean` (written by work/e/oct/mk.py): the code of the degree 8 is 256, and there is a fifth counter at the bit 9512. -/

noncomputable section
namespace Tammes.Bigg.Oct
open Tammes.Wide
open Tammes.Big.W (z0)
open Hull27 Hull27.Atlas Finset
open scoped Classical

theorem cnt_or {h : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 8) : h = 4 ∧ Bigg.cnt h = 1185 ∨ 5 ≤ h ∧ Bigg.cnt h = 1181 + h := by unfold Bigg.cnt; omega

section
structure Enc (w : ℕ) (V : View) : Prop where
  n : fld w 0 = 8 * V.n
  n28 : V.n ≤ 32
  n1 : 1 ≤ V.n
  blank : V.Blank
  lab7 : ∀ x, 1 ≤ x → x ≤ 32 → V.lab x = 0 ∨ 3 ≤ V.lab x ∧ V.lab x ≤ 8
  lab : ∀ x, 1 ≤ x → x ≤ 32 → fld w x = code (V.lab x)
  q : ∀ h, 4 ≤ h → h ≤ 8 → fld w (Bigg.cnt h) = 504 - 8 * V.q h
  q28 : ∀ h, V.q h ≤ 32
  third : ∀ x y, 1 ≤ x → x ≤ 32 → 1 ≤ y → y ≤ 32 → fld w (32 * y + x) = 8 * V.τ x y
  kn : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1056 + x) = if x ≤ V.n then 192 + 8 * V.kn x else 0
  rm : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1088 + x) = if x ≤ V.n then 248 - 8 * V.rm x else 0
  rm7 : ∀ x, 1 ≤ x → x ≤ V.n → V.rm x ≤ 8
  mark : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1120 + x) = 8 * V.mark x
  occ : ∀ x, 1 ≤ x → x ≤ 32 → fld w (1152 + x) = if x ≤ V.n then 8 * V.occ x else 0

variable {w : ℕ} {V : View} {a b c x y h e1 e2 o r : ℕ}

theorem Enc.one_mark (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h : V.mark x = 0) :
    Enc (w + 8 * 256 ^ (1120 + x)) { V with mark := Function.update V.mark x 1 } := by
  have n28 := E.n28
  have k := fld_add (w := w) (z := 8) (k := 1120 + x) (by rw [E.mark x x1 (by omega), h]; norm_num)
  constructor
  · rw [k, if_neg (by omega), add_zero]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy; change V.n < y at hy; obtain ⟨h1, h2, h3⟩ := E.blank y hy
    exact ⟨h1, h2, by simp only [Function.update_of_ne (show y ≠ x by omega)]; exact h3⟩
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), add_zero]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.rm y h1 h2
  · exact E.rm7
  · intro y h1 h2; rw [k, E.mark y h1 h2]
    by_cases e : y = x
    · subst e; simp [h]
    · rw [if_neg (show 1120 + y ≠ 1120 + x by omega), add_zero]; simp [e]
  · intro y h1 h2; rw [k, if_neg (by omega), add_zero]; exact E.occ y h1 h2

theorem Enc.one_occ (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h : 1 ≤ V.occ x) :
    Enc (w - 8 * 256 ^ (1152 + x)) { V with occ := Function.update V.occ x (V.occ x - 1) } := by
  have n28 := E.n28
  have k := fld_sub (w := w) (z := 8) (k := 1152 + x) (by rw [E.occ x x1 (by omega), if_pos x28]; omega)
  constructor
  · rw [k, if_neg (by omega), tsub_zero]; exact E.n
  · exact E.n28
  · exact E.n1
  · exact E.blank
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), tsub_zero]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.rm y h1 h2
  · exact E.rm7
  · intro y h1 h2; rw [k, if_neg (by omega), tsub_zero]; exact E.mark y h1 h2
  · intro y h1 h2; rw [k, E.occ y h1 h2]
    by_cases e : y = x
    · subst e; simp [x28]; omega
    · rw [if_neg (show 1152 + y ≠ 1152 + x by omega), tsub_zero]; simp [e]

/-- `x` gets the final degree `h`, and its room becomes `r`, which is not larger than before. -/
theorem Enc.label (E : Enc w V) (x1 : 1 ≤ x) (x28 : x ≤ V.n) (h0 : V.lab x = 0) (h4 : 4 ≤ h) (h7 : h ≤ 8) (q1 : 1 ≤ V.q h)
    (hr : r ≤ V.rm x) : Enc (w + (192 + 8 * h) * 256 ^ x + 8 * 256 ^ Bigg.cnt h + (8 * (V.rm x - r)) * 256 ^ (1088 + x))
      { V with lab := Function.update V.lab x h, q := Function.update V.q h (V.q h - 1), rm := Function.update V.rm x r } := by
  have n28 := E.n28
  have r7 := E.rm7 x x1 x28
  have q28 := E.q28 h
  have ch := cnt_or h4 h7
  have k := fld_add3 (w := w) (x := 192 + 8 * h) (y := 8) (z := 8 * (V.rm x - r)) (i := x) (j := Bigg.cnt h) (k := 1088 + x)
    (by omega) (by omega) (by omega) (by rw [E.lab x x1 (by omega), h0]; simp [code]; omega) (by rw [E.q h h4 h7]; omega)
    (by rw [E.rm x x1 (by omega), if_pos x28]; omega)
  constructor
  · rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy; change V.n < y at hy; obtain ⟨h1, h2, h3⟩ := E.blank y hy
    exact ⟨by simp only [Function.update_of_ne (show y ≠ x by omega)]; exact h1, h2, h3⟩
  · intro y h1 h2
    by_cases e : y = x
    · subst e; simp only [Function.update_self]; exact Or.inr ⟨by omega, h7⟩
    · simp only [Function.update_of_ne e]; exact E.lab7 y h1 h2
  · intro y h1 h2; rw [k, E.lab y h1 h2, if_neg (show y ≠ Bigg.cnt h by omega), if_neg (show y ≠ 1088 + x by omega)]
    by_cases e : y = x
    · subst e; simp [h0, code]; omega
    · simp [e]
  · intro g h1 h2; have cg := cnt_or h1 h2; rw [k, E.q g h1 h2, if_neg (show Bigg.cnt g ≠ x by omega), if_neg (show Bigg.cnt g ≠ 1088 + x by omega)]
    by_cases e : g = h
    · subst e; simp; omega
    · rw [if_neg (by omega)]; simp [e]
  · intro g
    by_cases e : g = h
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.q28 g
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.kn y h1 h2
  · intro y h1 h2; rw [k, E.rm y h1 h2, if_neg (show 1088 + y ≠ x by omega), if_neg (show 1088 + y ≠ Bigg.cnt h by omega)]
    by_cases e : y = x
    · subst e; simp [x28]; omega
    · rw [if_neg (show 1088 + y ≠ 1088 + x by omega)]; simp [e]
  · intro y h1 h2
    by_cases e : y = x
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.rm7 y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.mark y h1 h2
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.occ y h1 h2

/-- a new label with room for `r` neighbours -/
theorem Enc.new (E : Enc w V) (n27 : V.n < 32) (hr : r ≤ 8) :
    Enc (w + 8 * 256 ^ 0 + 192 * 256 ^ (1056 + (V.n + 1)) + (248 - 8 * r) * 256 ^ (1088 + (V.n + 1)))
      { V.new r with occ := Function.update V.occ (V.n + 1) 0 } := by
  have hn := E.n
  have k := fld_add3 (w := w) (x := 8) (y := 192) (z := 248 - 8 * r) (i := 0) (j := 1056 + (V.n + 1)) (k := 1088 + (V.n + 1))
    (by omega) (by omega) (by omega) (by rw [E.n]; omega) (by rw [E.kn _ (by omega) (by omega), if_neg (by omega)]; omega)
    (by rw [E.rm _ (by omega) (by omega), if_neg (by omega)]; omega)
  obtain ⟨b1, b2, b3⟩ := E.blank (V.n + 1) (by omega)
  constructor
  · rw [k, if_pos rfl, if_neg (by omega), if_neg (by omega), hn]; simp only [View.new]; omega
  · simp only [View.new]; omega
  · simp only [View.new]; omega
  · intro y hy; simp only [View.new] at hy; exact E.blank y (by omega)
  · exact E.lab7
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.q y h1 h2
  · exact E.q28
  · intro y z h0 h1 h2 h3; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.third y z h0 h1 h2 h3
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 192 + 8 * V.kn y else 0
    rw [k, E.kn y h1 h2, if_neg (show 1056 + y ≠ 0 by omega), if_neg (show 1056 + y ≠ 1088 + (V.n + 1) by omega)]
    by_cases e : y = V.n + 1
    · subst e; simp [b2]
    · rw [if_neg (show 1056 + y ≠ 1056 + (V.n + 1) by omega)]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 248 - 8 * Function.update V.rm (V.n + 1) r y else 0
    rw [k, E.rm y h1 h2, if_neg (show 1088 + y ≠ 0 by omega), if_neg (show 1088 + y ≠ 1056 + (V.n + 1) by omega)]
    by_cases e : y = V.n + 1
    · subst e; simp
    · rw [if_neg (show 1088 + y ≠ 1088 + (V.n + 1) by omega), Function.update_of_ne e]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]
  · intro y h1 h2
    simp only [View.new] at h2 ⊢
    by_cases e : y = V.n + 1
    · subst e; simp only [Function.update_self]; omega
    · simp only [Function.update_of_ne e]; exact E.rm7 y h1 (by omega)
  · intro y h1 h2; rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact E.mark y h1 h2
  · intro y h1 h2; show _ = if y ≤ V.n + 1 then 8 * Function.update V.occ (V.n + 1) 0 y else 0
    rw [k, if_neg (by omega), if_neg (by omega), if_neg (by omega), E.occ y h1 h2]
    by_cases e : y = V.n + 1
    · subst e; simp
    · rw [Function.update_of_ne e]
      by_cases l : y ≤ V.n
      · rw [if_pos l, if_pos (by omega)]; rfl
      · rw [if_neg l, if_neg (by omega)]

/-- One more face -/
theorem Enc.face (E : Enc w V) (ia : V.id a) (ib : V.id b) (ic : V.id c) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (t1 : V.τ a b = 0) (t2 : V.τ b c = 0) (t3 : V.τ c a = 0) (hk : ∀ x, V.id x → V.kn x + inc a b c e1 e2 x ≤ 8)
    (hr : ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x) (ho : V.occ c + o < 256) :
    Enc (w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c)
        + (8 * e2) * 256 ^ (1056 + a) + (8 * e1) * 256 ^ (1056 + b) + (8 * (e1 + e2)) * 256 ^ (1056 + c)
        + (8 * e2) * 256 ^ (1088 + a) + (8 * e1) * 256 ^ (1088 + b) + (8 * (e1 + e2)) * 256 ^ (1088 + c)
        + 8 * o * 256 ^ (1152 + c)) (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) := by
  have n28 := E.n28
  obtain ⟨a1, a2⟩ := ia
  obtain ⟨b1, b2⟩ := ib
  obtain ⟨c1, c2⟩ := ic
  have ka := hk a ⟨a1, a2⟩; have kb := hk b ⟨b1, b2⟩; have kc := hk c ⟨c1, c2⟩
  have ra := hr a ⟨a1, a2⟩; have rb := hr b ⟨b1, b2⟩; have rc := hr c ⟨c1, c2⟩
  have za := E.rm7 a a1 a2; have zb := E.rm7 b b1 b2; have zc := E.rm7 c c1 c2
  simp only [inc, if_true, ab, ab.symm, ac, ac.symm, bc, bc.symm, if_false, zero_add, add_zero] at ka kb kc ra rb rc
  have k1 := fld_add3 (w := w) (x := 8 * c) (y := 8 * a) (z := 8 * b) (i := 32 * b + a) (j := 32 * c + b) (k := 32 * a + c)
    (by omega) (by omega) (by omega) (by rw [E.third a b (by omega) (by omega) b1 (by omega), t1]; omega)
    (by rw [E.third b c (by omega) (by omega) c1 (by omega), t2]; omega) (by rw [E.third c a (by omega) (by omega) a1 (by omega), t3]; omega)
  set w1 := w + (8 * c) * 256 ^ (32 * b + a) + (8 * a) * 256 ^ (32 * c + b) + (8 * b) * 256 ^ (32 * a + c)
  have l1 : ∀ j, j = 0 ∨ 1057 ≤ j → fld w1 j = fld w j := fun j hj => by
    rw [k1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have k2 := fld_add3 (w := w1) (x := 8 * e2) (y := 8 * e1) (z := 8 * (e1 + e2)) (i := 1056 + a) (j := 1056 + b) (k := 1056 + c)
    (by omega) (by omega) (by omega) (by rw [l1 _ (by omega), E.kn a a1 (by omega), if_pos a2]; omega)
    (by rw [l1 _ (by omega), E.kn b b1 (by omega), if_pos b2]; omega) (by rw [l1 _ (by omega), E.kn c c1 (by omega), if_pos c2]; omega)
  set w2 := w1 + (8 * e2) * 256 ^ (1056 + a) + (8 * e1) * 256 ^ (1056 + b) + (8 * (e1 + e2)) * 256 ^ (1056 + c)
  have l2 : ∀ j, j = 0 ∨ 1089 ≤ j → fld w2 j = fld w j := fun j hj => by
    rw [k2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact l1 j (by omega)
  have k3 := fld_add3 (w := w2) (x := 8 * e2) (y := 8 * e1) (z := 8 * (e1 + e2)) (i := 1088 + a) (j := 1088 + b) (k := 1088 + c)
    (by omega) (by omega) (by omega) (by rw [l2 _ (by omega), E.rm a a1 (by omega), if_pos a2]; omega)
    (by rw [l2 _ (by omega), E.rm b b1 (by omega), if_pos b2]; omega) (by rw [l2 _ (by omega), E.rm c c1 (by omega), if_pos c2]; omega)
  set w3 := w2 + (8 * e2) * 256 ^ (1088 + a) + (8 * e1) * 256 ^ (1088 + b) + (8 * (e1 + e2)) * 256 ^ (1088 + c)
  have l3 : ∀ j, j = 0 ∨ 1121 ≤ j → fld w3 j = fld w j := fun j hj => by
    rw [k3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; exact l2 j (by omega)
  have k4 := fld_add (w := w3) (z := 8 * o) (k := 1152 + c) (by rw [l3 _ (by omega), E.occ c c1 (by omega), if_pos c2]; omega)
  have low : ∀ j, j < 1057 → fld (w3 + 8 * o * 256 ^ (1152 + c)) j = fld w1 j := fun j hj => by
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  have low32 : ∀ j, j ≤ 32 → fld (w3 + 8 * o * 256 ^ (1152 + c)) j = fld w j := fun j hj => by
    rw [low j (by omega), k1, if_neg (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  constructor
  · rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega), l1 _ (by omega)]; exact E.n
  · exact E.n28
  · exact E.n1
  · intro y hy
    obtain ⟨h1, h2, h3⟩ := E.blank y hy
    replace hy : V.n < y := hy
    refine ⟨h1, ?_, h3⟩
    simp only [View.face, inc, h2, if_neg (show y ≠ a by omega), if_neg (show y ≠ b by omega), if_neg (show y ≠ c by omega)]
  · exact E.lab7
  · intro y h1 h2; rw [low32 _ (by omega)]; exact E.lab y h1 h2
  · intro y h1 h2; have cy := cnt_or h1 h2
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, if_neg (by omega), if_neg (by omega), if_neg (by omega), l1 _ (by omega)]
    exact E.q y h1 h2
  · exact E.q28
  · intro x y h0 h1 h2 h3
    rw [low _ (by omega), k1, E.third x y h0 h1 h2 h3]
    simp only [View.face, tri]
    by_cases p1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := p1
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), t1]; simp
    by_cases p2 : x = b ∧ y = c
    · obtain ⟨rfl, rfl⟩ := p2
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), t2, if_neg p1]; simp
    by_cases p3 : x = c ∧ y = a
    · obtain ⟨rfl, rfl⟩ := p3
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, t3, if_neg p1, if_neg p2]; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg p1, if_neg p2, if_neg p3]; rfl
  · intro y h1 h2
    show _ = if y ≤ V.n then 192 + 8 * (V.kn y + ((if y = a then e2 else 0) + (if y = b then e1 else 0) + (if y = c then e1 + e2 else 0))) else 0
    rw [k4, if_neg (by omega), k3, if_neg (by omega), if_neg (by omega), if_neg (by omega), k2, l1 _ (by omega), E.kn y h1 h2]
    simp only [Nat.add_left_cancel_iff]
    by_cases l : y ≤ V.n
    · simp only [if_pos l]; split_ifs <;> omega
    · rw [if_neg l, if_neg l, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro y h1 h2
    show _ = if y ≤ V.n then 248 - 8 * (V.rm y - ((if y = a then e2 else 0) + (if y = b then e1 else 0) + (if y = c then e1 + e2 else 0))) else 0
    rw [k4, if_neg (by omega), k3, l2 _ (by omega), E.rm y h1 h2]
    simp only [Nat.add_left_cancel_iff]
    by_cases l : y ≤ V.n
    · have k := hr y ⟨h1, l⟩
      have := E.rm7 y h1 l
      simp only [inc] at k
      simp only [if_pos l]
      by_cases e : y = a
      · subst e; simp only [if_true, if_neg ab, if_neg ac]; omega
      by_cases e : y = b
      · subst e; simp only [if_true, if_neg ab.symm, if_neg bc]; omega
      by_cases e : y = c
      · subst e; simp only [if_true, if_neg ac.symm, if_neg bc.symm]; omega
      · simp only [if_neg ‹y ≠ a›, if_neg ‹y ≠ b›, if_neg e]; rfl
    · rw [if_neg l, if_neg l, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · intro y h1 h2
    have := E.rm7 y h1 h2
    simp only [View.face]; omega
  · intro y h1 h2; rw [k4, if_neg (by omega), l3 _ (by omega)]; exact E.mark y h1 h2
  · intro y h1 h2
    show _ = if y ≤ V.n then 8 * Function.update V.occ c (V.occ c + o) y else 0
    rw [k4, l3 _ (by omega), E.occ y h1 h2]
    by_cases e : y = c
    · subst e; simp [c2]; ring
    · rw [if_neg (show 1152 + y ≠ 1152 + c by omega), Function.update_of_ne e]; rfl

end

/-! ### The triangulation -/

/-- What the search uses of `T`. The marks `s`: the vertices with `s v = 1` have a label in every state, those with `s v = 2` are closed besides. All other vertices have a degree of at
least 4, and every 3-cycle without a vertex of the mark 2 is a tile. -/
structure Ctx {nv : ℕ} (T : Atlas nv) (s : Fin nv → ℕ) : Prop where
  ht : T.Sphere
  pure : T.Pure
  clique : ∀ x u y, s x < 2 → s u < 2 → s y < 2 → T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  conn : Linked (relation T) (support (relation T))
  reg : ∀ v, s v = 0 → 4 ≤ deg T v
  n28 : nv ≤ 32

section
variable {nv : ℕ} {T : Atlas nv} {s : Fin nv → ℕ} {V : View} {φ : ℕ → Fin nv} {P : ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {m : List ℕ} {t : Fin nv}

theorem Real.small {l : List ℕ} (R : Real T s V b P Hs φ) (E : Enc w V) (hl : l ∈ Hs) :
    (∀ x ∈ l, V.id x) ∧ (∀ x ∈ l, x < 33) ∧ l.length ≤ 32 := by
  have h1 : ∀ x ∈ l, V.id x := fun x hx => R.flat_id (List.mem_flatten.mpr ⟨l, hl, hx⟩)
  have n28 := E.n28
  refine ⟨h1, fun x hx => by have := (h1 x hx).2; omega, ?_⟩
  rw [← List.toFinset_card_of_nodup (R.nd l hl)]
  refine le_trans (card_le_card (t := Icc 1 V.n) fun x hx => mem_Icc.mpr (h1 x (List.mem_toFinset.mp hx))) ?_
  simpa using n28

/-- `Enc.face` with the bounds taken from the new state -/
theorem Enc.next {a b c e1 e2 o β : ℕ} (E : Enc w V) (X : Ctx T s) (A : Apart V a b c)
    (R : Real T s (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) β P Hs φ)
    (ha : e2 ≤ V.rm a) (hb : e1 ≤ V.rm b) (hc : e1 + e2 ≤ V.rm c) (ho : V.occ c + o < 256) :
    Enc (Wide.face w (8 * a) (8 * b) (8 * c)
        + (8 * e2) * 256 ^ (1056 + a) + (8 * e1) * 256 ^ (1056 + b) + (8 * (e1 + e2)) * 256 ^ (1056 + c)
        + (8 * e2) * 256 ^ (1088 + a) + (8 * e1) * 256 ^ (1088 + b) + (8 * (e1 + e2)) * 256 ^ (1088 + c)
        + 8 * o * 256 ^ (1152 + c)) (V.face a b c e1 e2 (Function.update V.occ c (V.occ c + o))) := by
  rw [face_eq]
  exact E.face A.ia A.ib A.ic A.ab A.ac A.bc A.t1 A.t2 A.t3
    (fun x ix => (R.kn_le X.ht (x := x) ix).trans (min_le_right _ _)) (fun x _ => inc_le A ha hb hc x) ho

theorem full_eq (E : Enc w V) (iv : V.id v) : Nat.land (Nat.shiftRight w (Nat.add 8704 (8 * v))) 2040 = 248 - 8 * V.rm v := by
  have := E.n28; have := iv.2
  rw [at_rm, fl_eq, E.rm v iv.1 (by omega), if_pos iv.2]
theorem edge_eq {x y : ℕ} (E : Enc w V) (ix : V.id x) (iy : V.id y) :
    Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 (8 * y)) (8 * x))) 2040 = 8 * V.τ x y := by
  have := E.n28; have := ix.2; have := iy.2
  rw [at_th, fl_eq, E.third x y ix.1 (by omega) iy.1 (by omega)]

theorem Real.occ_le (R : Real T s V b (fun _ => False) Hs φ) (E : Enc w V) (X : Ctx T s) (hx : x ∈ Hs.flatten) : V.occ x ≤ 8 := by
  classical
  have ix := R.flat_id hx
  have low : (nb V x).card ≤ 8 := by
    refine (R.map.nb_le' X.ht).trans ?_
    by_contra k
    obtain ⟨y, iy, ey, -, off⟩ := R.big (φ x) (by omega)
    rw [R.map.inj _ _ iy ix ey] at off
    exact (off (by omega)).2 hx
  refine le_trans ?_ low
  rw [R.occ x (Or.inr hx), if_neg not_false, add_zero, ← flat_fst, List.count_eq_length_filter, List.filter_map, List.length_map]
  set F := (Hs.flatMap ring).filter ((fun y => y == x) ∘ Prod.fst)
  have hF : ∀ p ∈ F, p ∈ Hs.flatMap ring ∧ p.1 = x := fun p hp => by simpa [F] using hp
  have nd : (F.map Prod.snd).Nodup := (List.nodup_map_iff_inj_on (R.map.nodup.filter _)).mpr fun p hp q hq e =>
    Prod.ext ((hF p hp).2.trans (hF q hq).2.symm) e
  rw [← List.length_map (f := Prod.snd), ← List.toFinset_card_of_nodup nd]
  refine card_le_card fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  obtain ⟨h1, rfl⟩ := hF p hp
  exact mem_nb.mpr ⟨(R.map.bd_id h1).2, Or.inr ((R.map.bd _ _).mp h1).2⟩

end

/-! ### The mirror image -/

theorem Ctx.flip {nv : ℕ} {T : Atlas nv} {s : Fin nv → ℕ} (X : Ctx T s) : Ctx (Wide.flip T) s where
  ht := Wide.flip_sphere X.ht X.pure
  pure := flip_pure X.ht.toRegular X.pure
  clique := by
    have r := X.ht.toRegular
    intro x u y s1 s2 s3 h1 h2 h3
    rcases X.clique u x y s2 s1 s3 (r.rev h1) (r.rev h3) (r.rev h2) with t | t
    · exact Or.inl (tri_flip r t)
    · exact Or.inr (tri_flip r t.rot.rot)
  conn := X.conn
  reg := X.reg
  n28 := X.n28

/-! ### The first state: the closed star of the hub

The hub has the label 1 and its neighbours the labels `2 .. h + 1` in cyclic order. -/

/-- The state of a star with the degrees `ds` of the neighbours; `N k`: number of vertices of degree `k`, where the hub counts as a vertex of degree 8 if its degree is 9. A hub of
degree 9 is marked. -/
def stV (ds : List ℕ) (N : ℕ → ℕ) : View where
  n := ds.length + 1
  τ x y := if y = 1 then (if 2 ≤ x ∧ x ≤ ds.length + 1 then nx ds.length x else 0)
    else if x = 1 then (if 2 ≤ y ∧ y ≤ ds.length + 1 then pv ds.length y else 0)
    else if 2 ≤ y ∧ y ≤ ds.length + 1 ∧ x = nx ds.length y then 1 else 0
  lab x := if x = 1 then min ds.length 8 else ds.getD (x - 2) 0
  kn x := if x = 1 then min ds.length 8 else if 2 ≤ x ∧ x ≤ ds.length + 1 then 3 else 0
  rm x := if x = 1 then 0 else ds.getD (x - 2) 0 - 3
  q k := N k - ((if min ds.length 8 = k then 1 else 0) + ds.count k)
  mark x := if x = 1 ∧ 9 ≤ ds.length then 1 else 0
  occ x := if 2 ≤ x ∧ x ≤ ds.length + 1 then 1 else 0

/-- the field `k` of the number of a state -/
def spec (V : View) (k : ℕ) : ℕ :=
  if k = 0 then 8 * V.n
  else if k ≤ 32 then code (V.lab k)
  else if k ≤ 1056 then 8 * V.τ ((k - 1) % 32 + 1) ((k - 1) / 32)
  else if k ≤ 1088 then (if k - 1056 ≤ V.n then 192 + 8 * V.kn (k - 1056) else 0)
  else if k ≤ 1120 then (if k - 1088 ≤ V.n then 248 - 8 * V.rm (k - 1088) else 0)
  else if k ≤ 1152 then 8 * V.mark (k - 1120)
  else if k ≤ 1184 then (if k - 1152 ≤ V.n then 8 * V.occ (k - 1152) else 0)
  else 504 - 8 * V.q (k - 1181)
def encB (w : ℕ) (V : View) : Bool := (List.range 1190).all fun k => Nat.beq (Nat.land (Nat.shiftRight w (8 * k)) 2040) (spec V k)

theorem encB_ok {w : ℕ} {V : View} (h : encB w V = true) (n28 : V.n ≤ 32) (n1 : 1 ≤ V.n) (bl : V.Blank)
    (lab7 : ∀ x, 1 ≤ x → x ≤ 32 → V.lab x = 0 ∨ 3 ≤ V.lab x ∧ V.lab x ≤ 8) (q28 : ∀ h, V.q h ≤ 32)
    (rm7 : ∀ x, 1 ≤ x → x ≤ V.n → V.rm x ≤ 8) : Enc w V := by
  have k : ∀ k < 1190, fld w k = spec V k := fun k hk => (fl_eq _ _).symm.trans
    (Nat.eq_of_beq_eq_true (List.all_eq_true.mp h k (List.mem_range.mpr hk)))
  constructor
  · have := k 0 (by norm_num); simpa [spec] using this
  · exact n28
  · exact n1
  · exact bl
  · exact lab7
  · intro x h1 h2; have := k x (by omega)
    rw [spec, if_neg (by omega), if_pos (by omega)] at this; exact this
  · intro g h4 h7
    have := k (cnt g) (by unfold cnt; omega)
    unfold cnt at this
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this
    exact this
  · exact q28
  · intro x y x1 hx y1 y28; have := k (32 * y + x) (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_pos (by omega), show (32 * y + x - 1) % 32 + 1 = x by omega, show (32 * y + x - 1) / 32 = y by omega] at this; exact this
  · intro x h1 h2; have := k (1056 + x) (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this; exact this
  · intro x h1 h2; have := k (1088 + x) (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this; exact this
  · exact rm7
  · intro x h1 h2; have := k (1120 + x) (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this; exact this
  · intro x h1 h2; have := k (1152 + x) (by omega)
    rw [spec, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left] at this; exact this

theorem ring_hole {h x y : ℕ} (h4 : 4 ≤ h) (h7 : h ≤ 9) : (x, y) ∈ ring (List.range' 2 h) ↔ 2 ≤ x ∧ x ≤ h + 1 ∧ y = nx h x := by
  unfold nx
  interval_cases h <;> simp [List.range', ring, steps] <;> split_ifs <;> omega

variable {nv : ℕ} {T : Atlas nv} {s : Fin nv → ℕ} {u v : Fin nv} {N : ℕ → ℕ} {ds : List ℕ} {w : ℕ}

theorem lab_card (ds : List ℕ) (N : ℕ → ℕ) (k : ℕ) :
    ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card = (if min ds.length 8 = k then 1 else 0) + ds.count k := by
  rw [card_filter]
  show ∑ x ∈ Icc 1 (ds.length + 1), (if (if x = 1 then min ds.length 8 else ds.getD (x - 2) 0) = k then 1 else 0) = _
  rw [← count_sum k ds, show Icc 1 (ds.length + 1) = (range (ds.length + 1)).image (· + 1) by
    ext x; simp only [mem_Icc, mem_image, mem_range]; exact ⟨fun h => ⟨x - 1, by omega, by omega⟩, by rintro ⟨y, h, rfl⟩; omega⟩,
    sum_image (by intro a _ b _ h; simpa using h), sum_range_succ', add_comm]
  refine congrArg₂ _ rfl (sum_congr rfl fun i _ => ?_)
  rw [if_neg (show ¬i + 1 + 1 = 1 by omega)]; rfl

/-- the hub `v` is the only vertex with a degree above 8, which is then 9, and the only one with the mark 2; the vertices with the mark 1 are neighbours of it -/
structure Lone (T : Atlas nv) (s : Fin nv → ℕ) (v : Fin nv) : Prop where
  big : ∀ z, 8 < (T.nbr z).card → z = v ∧ (T.nbr z).card = 9
  two : ∀ z, 2 ≤ s z → z = v
  one : ∀ z, s z = 1 → T.edge v z
  four : 4 ≤ (T.nbr v).card
theorem Lone.nine (h : Lone T s v) : (T.nbr v).card ≤ 9 := by
  by_contra k; have := (h.big v (by omega)).2; omega
theorem Lone.ring (h : Lone T s v) (r : T.Regular) (e : T.edge v u) (i : ℕ) : (T.nbr (T.ringAt v u i)).card ≤ 8 := by
  by_contra k; exact r.ne (ringAt_edge r e i) (h.big _ (by omega)).1.symm

theorem star_real (X : Ctx T s) (lone : Lone T s v) (hN : ∀ k, 4 ≤ k → k ≤ 8 → num T k = N k) (e : T.edge v u) (hd : T.word v u = ds) :
    Real T s (stV ds N) 0 (fun _ => False) [List.range' 2 ds.length] (fun x => if x = 1 then v else T.ringAt v u (x - 2)) := by
  have r := X.ht.toRegular
  have len : ds.length = (T.nbr v).card := by rw [← hd]; simp [Atlas.word]
  have h4 := lone.four
  have h7 := lone.nine
  rw [← len] at h4 h7
  obtain ⟨h, hh⟩ : ∃ h, h = ds.length := ⟨_, rfl⟩
  have hw : ∀ i < h, ds.getD i 0 = deg T (T.ringAt v u i) := fun i hi => by
    have : i < (T.word v u).length := by rw [hd]; omega
    subst hd
    rw [List.getD_eq_getElem _ _ this]
    simp only [Atlas.word, List.getElem_map, List.getElem_range]
    exact (deg_low (lone.ring r e i)).symm
  have per : T.ringAt v u h = u := by
    have := ringAt_add_card r e 0; rw [zero_add] at this
    rw [hh, len]; exact this
  -- the faces
  have tri : ∀ i, T.Tri (T.ringAt v u i) v (T.ringAt v u (i + 1)) := fun i => by
    obtain ⟨z, t⟩ := X.pure _ _ (r.rev (ringAt_edge r e i))
    rw [ringAt_succ, t.a.next]; exact t
  set φ : ℕ → Fin nv := fun x => if x = 1 then v else T.ringAt v u (x - 2) with hφ
  have f1 : φ 1 = v := if_pos rfl
  have f2 : ∀ x, 2 ≤ x → φ x = T.ringAt v u (x - 2) := fun x hx => if_neg (by omega)
  have nxr : ∀ x, 2 ≤ x → x ≤ h + 1 → φ (nx h x) = T.ringAt v u (x - 2 + 1) := fun x h1 h2 => by
    unfold nx; split_ifs with k
    · rw [f2 _ le_rfl, show x - 2 + 1 = h by omega, per]; rfl
    · rw [f2 _ (by omega)]; congr 1; omega
  have T3 : ∀ x, 2 ≤ x → x ≤ h + 1 → T.Tri (φ x) (φ 1) (φ (nx h x)) := fun x h1 h2 => by
    rw [nxr x h1 h2, f1, f2 x h1]; exact tri _
  -- the third vertices
  have τ1 : ∀ x y, (stV ds N).τ x y ≠ 0 → (y = 1 ∧ 2 ≤ x ∧ x ≤ h + 1 ∧ (stV ds N).τ x y = nx h x) ∨
      (∃ z, x = 1 ∧ 2 ≤ z ∧ z ≤ h + 1 ∧ y = nx h z ∧ (stV ds N).τ x y = z) ∨ (2 ≤ y ∧ y ≤ h + 1 ∧ x = nx h y ∧ (stV ds N).τ x y = 1) := by
    intro x y k
    simp only [stV, ← hh] at k ⊢
    by_cases a : y = 1
    · rw [if_pos a] at k ⊢
      by_cases b : 2 ≤ x ∧ x ≤ h + 1
      · rw [if_pos b]; exact Or.inl ⟨a, b.1, b.2, rfl⟩
      · rw [if_neg b] at k; exact absurd rfl k
    rw [if_neg a] at k ⊢
    by_cases c : x = 1
    · rw [if_pos c] at k ⊢
      by_cases b : 2 ≤ y ∧ y ≤ h + 1
      · rw [if_pos b]
        exact Or.inr (Or.inl ⟨pv h y, c, by unfold pv; split_ifs <;> omega, by unfold pv; split_ifs <;> omega, by unfold pv nx; split_ifs <;> omega, rfl⟩)
      · rw [if_neg b] at k; exact absurd rfl k
    rw [if_neg c] at k ⊢
    by_cases f : 2 ≤ y ∧ y ≤ h + 1 ∧ x = nx h y
    · rw [if_pos f]; exact Or.inr (Or.inr ⟨f.1, f.2.1, f.2.2, rfl⟩)
    · rw [if_neg f] at k; exact absurd rfl k
  have n2 : ∀ x, 2 ≤ x → x ≤ h + 1 → 2 ≤ nx h x ∧ nx h x ≤ h + 1 ∧ nx h x ≠ x := fun x h1 h2 => by
    unfold nx; split_ifs <;> omega
  have t1 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ x 1 = nx h x := fun x h1 h2 => by
    simp only [stV, ← hh]; rw [if_pos trivial, if_pos ⟨h1, h2⟩]
  have t2 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ 1 (nx h x) = x := fun x h1 h2 => by
    obtain ⟨a, b, -⟩ := n2 x h1 h2
    simp only [stV, ← hh]; rw [if_neg (by omega), if_pos trivial, if_pos ⟨a, b⟩]; unfold pv nx; split_ifs <;> omega
  have t3 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ (nx h x) x = 1 := fun x h1 h2 => by
    obtain ⟨a, b, -⟩ := n2 x h1 h2
    simp only [stV, ← hh]; rw [if_neg (by omega), if_neg (by omega), if_pos ⟨h1, h2, trivial⟩]
  have ids : ∀ x, (stV ds N).id x ↔ 1 ≤ x ∧ x ≤ h + 1 := fun x => by rw [hh]; rfl
  have inj : ∀ x y, (stV ds N).id x → (stV ds N).id y → φ x = φ y → x = y := by
    intro x y hx hy he
    rw [ids] at hx hy
    have off : ∀ i, T.ringAt v u i ≠ v := fun i k => r.ne (ringAt_edge r e i) k.symm
    by_cases x1 : x = 1 <;> by_cases y1 : y = 1
    · rw [x1, y1]
    · rw [x1, f1, f2 y (by omega)] at he; exact absurd he.symm (off _)
    · rw [y1, f1, f2 x (by omega)] at he; exact absurd he (off _)
    · rw [f2 x (by omega), f2 y (by omega)] at he
      have := ringAt_injOn r e (x₁ := x - 2) (x₂ := y - 2) (by simp; omega) (by simp; omega) he
      omega
  have rng : ∀ x, x ∈ List.range' 2 h ↔ 2 ≤ x ∧ x ≤ h + 1 := fun x => by rw [List.mem_range'_1]; omega
  have labs : ∀ x, (stV ds N).id x → (stV ds N).lab x = deg T (φ x) := by
    intro x hx
    rw [ids] at hx
    show (if x = 1 then min ds.length 8 else ds.getD (x - 2) 0) = _
    split_ifs with k
    · rw [k, f1, len]; rfl
    · rw [f2 x (by omega), hw _ (by omega)]
  have map : Map T (stV ds N) ([List.range' 2 ds.length].flatMap ring) φ := by
    rw [← hh, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨inj, fun x y k => ?_, fun x y k => ?_, fun x y k => ?_, ?_, ?_, fun x y => ?_⟩
    · simp only [ids]
      rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · have := n2 x h1 h2; rw [h3]; omega
      · have := n2 z h1 h2; rw [h3]; omega
      · have := n2 y h1 h2; rw [h3]; omega
    · rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · rw [h3]; exact ⟨(T3 x h1 h2).a.edge, (T3 x h1 h2).a.next⟩
      · rw [h3]; exact ⟨(T3 z h1 h2).b.edge, (T3 z h1 h2).b.next⟩
      · rw [h3]; exact ⟨(T3 y h1 h2).c.edge, (T3 y h1 h2).c.next⟩
    · rcases τ1 x y k with ⟨rfl, h1, h2, h3⟩ | ⟨z, rfl, h1, h2, rfl, h3⟩ | ⟨h1, h2, rfl, h3⟩
      · rw [h3, t2 x h1 h2]
      · rw [h3, t3 z h1 h2]
      · rw [h3, t1 y h1 h2]
    · intro q q1 q2
      have nz1 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ x 1 ≠ 0 := fun x h1 h2 => by rw [t1 x h1 h2]; have := n2 x h1 h2; omega
      have nz2 : ∀ x, 2 ≤ x → x ≤ h + 1 → (stV ds N).τ 1 (nx h x) ≠ 0 := fun x h1 h2 => by rw [t2 x h1 h2]; omega
      have a1 : ∀ x, 2 ≤ x → x ≤ h + 1 → q x 1 = q 1 (nx h x) := fun x h1 h2 => by
        have := q1 x 1 (nz1 x h1 h2); rwa [t1 x h1 h2] at this
      have a2 : ∀ x, 2 ≤ x → x ≤ h + 1 → q 1 (nx h x) = q (nx h x) x := fun x h1 h2 => by
        have := q1 1 (nx h x) (nz2 x h1 h2); rwa [t2 x h1 h2] at this
      have a3 : ∀ x, 2 ≤ x → x ≤ h + 1 → q 1 (nx h x) = q (nx h x) 1 := fun x h1 h2 => by
        obtain ⟨a, b, -⟩ := n2 x h1 h2
        exact q2 _ _ (nz2 x h1 h2) (nz1 _ a b)
      have all : ∀ i, i < h → q (i + 2) 1 = q 2 1 := by
        intro i; induction i with
        | zero => intro _; rfl
        | succ i ih =>
          intro hi
          have e1 := (a1 (i + 2) (by omega) (by omega)).trans (a3 (i + 2) (by omega) (by omega))
          have : nx h (i + 2) = i + 1 + 2 := by unfold nx; rw [if_neg (by omega)]
          rw [this] at e1
          rw [← e1]; exact ih (by omega)
      have all' : ∀ x, 2 ≤ x → x ≤ h + 1 → q x 1 = q 2 1 := fun x h1 h2 => by
        have := all (x - 2) (by omega); rwa [show x - 2 + 2 = x by omega] at this
      have one : ∀ x y, (stV ds N).τ x y ≠ 0 → q x y = q 2 1 := fun x y k => by
        rcases τ1 x y k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
        · exact all' x h1 h2
        · rw [← a1 z h1 h2]; exact all' z h1 h2
        · rw [← a2 y h1 h2, ← a1 y h1 h2]; exact all' y h1 h2
      exact fun x y x' y' k k' => (one x y k).trans (one x' y' k').symm
    · exact List.Nodup.of_map Prod.fst (by rw [ring_fst]; exact List.nodup_range')
    · rw [ring_hole (by omega) (by omega)]
      constructor
      · rintro ⟨h1, h2, rfl⟩
        obtain ⟨a, b, c⟩ := n2 x h1 h2
        refine ⟨?_, by rw [t3 x h1 h2]; exact one_ne_zero⟩
        by_contra k
        rcases τ1 _ _ k with ⟨h, -⟩ | ⟨z, h, -⟩ | ⟨-, -, h, -⟩
        · omega
        · omega
        · unfold nx at h; split_ifs at h <;> omega
      · rintro ⟨k0, k⟩
        rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, h3, -⟩
        · exfalso
          have : y = nx h (pv h y) := by unfold nx pv; split_ifs <;> omega
          rw [this, t2 (pv h y) (by unfold pv; split_ifs <;> omega) (by unfold pv; split_ifs <;> omega)] at k0
          unfold pv at k0; split_ifs at k0 <;> omega
        · exfalso
          obtain ⟨a, b, -⟩ := n2 z h1 h2
          rw [t1 _ a b] at k0
          have := n2 _ a b; omega
        · exact ⟨h1, h2, h3⟩
  refine ⟨⟨map, ?_, fun x i _ => labs x i, ?_, ?_, ?_, ?_, ?_, Nat.zero_le _, ?_⟩, ?_⟩
  · intro H hH; rw [List.mem_singleton.mp hH]; exact List.nodup_range'
  · intro x i
    rw [← labs x i]
    rw [ids] at i
    show (if x = 1 then min ds.length 8 else ds.getD (x - 2) 0) ≤ (if x = 1 then min ds.length 8 else if _ then 3 else 0) + if x = 1 then 0 else _
    split_ifs <;> omega
  · intro x i hx _
    have hx : 2 ≤ x ∧ x ≤ h + 1 := by simpa [← hh, rng] using hx
    have g4 : 3 ≤ deg T (φ x) := le_min (r.degree _) (by norm_num)
    rw [← labs x i] at g4
    have g4 : 3 ≤ if x = 1 then min ds.length 8 else ds.getD (x - 2) 0 := g4
    show (if x = 1 then min ds.length 8 else if _ then 3 else 0) + (if x = 1 then 0 else _) = if x = 1 then min ds.length 8 else _
    have x1 : ¬x = 1 := by omega
    have x2 : 2 ≤ x ∧ x ≤ ds.length + 1 := by omega
    rw [if_neg x1] at g4
    simp only [if_neg x1, if_pos x2]; omega
  · intro x i
    rw [ids] at i
    show (if x = 1 then min ds.length 8 else if _ then 3 else 0) = _
    have hτ : ∀ y, (stV ds N).id y → (((stV ds N).τ x y ≠ 0 ∨ (stV ds N).τ y x ≠ 0) ↔ if x = 1 then 2 ≤ y else y = 1 ∨ y = nx h x ∨ y = pv h x) := by
      intro y iy
      rw [ids] at iy
      constructor
      · rintro (k | k)
        · rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
          · rw [if_neg (by omega)]; exact Or.inl rfl
          · rw [if_pos rfl]; exact (n2 z h1 h2).1
          · rw [if_neg (by have := n2 y h1 h2; omega)]; right; right; unfold pv nx; split_ifs <;> omega
        · rcases τ1 _ _ k with ⟨rfl, h1, h2, -⟩ | ⟨z, rfl, h1, h2, rfl, -⟩ | ⟨h1, h2, rfl, -⟩
          · rw [if_pos rfl]; exact h1
          · rw [if_neg (by have := n2 z h1 h2; omega)]; exact Or.inl rfl
          · rw [if_neg (by omega)]; exact Or.inr (Or.inl rfl)
      · intro k
        split_ifs at k with x1
        · right; rw [x1, t1 y k iy.2]; have := n2 y k iy.2; omega
        · rcases k with rfl | rfl | rfl
          · left; rw [t1 x (by omega) i.2]; have := n2 x (by omega) i.2; omega
          · right; rw [t3 x (by omega) i.2]; exact one_ne_zero
          · left
            have : x = nx h (pv h x) := by unfold nx pv; split_ifs <;> omega
            have t := t3 (pv h x) (by unfold pv; split_ifs <;> omega) (by unfold pv; split_ifs <;> omega)
            rw [← this] at t; rw [t]; exact one_ne_zero
    by_cases x1 : x = 1
    · rw [if_pos x1]
      have : nb (stV ds N) x = Icc 2 (h + 1) := by
        ext y; rw [mem_nb, mem_Icc]
        constructor
        · rintro ⟨iy, k⟩; rw [hτ y iy, if_pos x1] at k; rw [ids] at iy; exact ⟨k, iy.2⟩
        · rintro ⟨h1, h2⟩
          have iy : (stV ds N).id y := (ids y).mpr ⟨by omega, h2⟩
          exact ⟨iy, by rw [hτ y iy, if_pos x1]; exact h1⟩
      rw [this, Nat.card_Icc]; omega
    · rw [if_neg x1, if_pos (by omega)]
      have : nb (stV ds N) x = {1, nx h x, pv h x} := by
        ext y; rw [mem_nb, mem_insert, mem_insert, mem_singleton]
        constructor
        · rintro ⟨iy, k⟩; rwa [hτ y iy, if_neg x1] at k
        · intro k
          have iy : (stV ds N).id y := by
            rw [ids]; rcases k with rfl | rfl | rfl
            · omega
            · have := n2 x (by omega) i.2; omega
            · unfold pv; split_ifs <;> omega
          exact ⟨iy, by rw [hτ y iy, if_neg x1]; exact k⟩
      suffices c3 : (nb (stV ds N) x).card = 3 by rw [c3]; rfl
      rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · rw [mem_singleton]; unfold nx pv; split_ifs <;> omega
      · rw [mem_insert, mem_singleton]; unfold nx pv; split_ifs <;> omega
  · intro k k4 k7
    have cnt := lab_card ds N k
    have le : ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card ≤ num T k := by
      rw [← card_image_of_injOn (f := φ) fun x hx y hy h => inj x y (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) h]
      refine card_le_card fun z hz => ?_
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
      obtain ⟨h1, h2⟩ := mem_filter.mp hx
      rw [mem_filter]; exact ⟨mem_univ _, by rw [← labs x (mem_Icc.mp h1)]; exact h2⟩
    have e1 : (stV ds N).q k = N k - ((if min ds.length 8 = k then 1 else 0) + ds.count k) := rfl
    rw [cnt] at le
    rw [hN k k4 k7] at le ⊢
    have : (stV ds N).q k + ((Icc 1 (stV ds N).n).filter ((stV ds N).lab · = k)).card = N k := by rw [e1, cnt]; omega
    convert this using 3
  · rintro x (h | hx)
    · exact h.elim
    have hx : 2 ≤ x ∧ x ≤ h + 1 := by simpa [← hh, rng] using hx
    have : ([List.range' 2 ds.length].flatten.count x) = 1 := by
      rw [List.flatten_singleton]
      exact List.count_eq_one_of_mem List.nodup_range' (by rw [← hh]; exact (rng x).mpr hx)
    rw [this, if_neg not_false]
    show (if 2 ≤ x ∧ x ≤ ds.length + 1 then 1 else 0) = 1
    rw [if_pos (by omega)]
  · intro z hz
    have hub : z = v → ∃ x, (stV ds N).id x ∧ φ x = z ∧ (stV ds N).lab x ≠ 0 ∧ (8 < (T.nbr z).card ∨ 2 ≤ s z → ¬False ∧ x ∉ [List.range' 2 ds.length].flatten) := fun zv => by
      refine ⟨1, (ids 1).mpr ⟨le_rfl, by omega⟩, f1.trans zv.symm, ?_, fun _ => ⟨not_false, fun k => ?_⟩⟩
      · show (if 1 = 1 then min ds.length 8 else ds.getD (1 - 2) 0) ≠ 0
        rw [if_pos rfl]; omega
      · have : 2 ≤ 1 ∧ 1 ≤ h + 1 := by simpa [← hh, rng] using k
        omega
    by_cases big : 8 < (T.nbr z).card ∨ 2 ≤ s z
    · exact hub (big.elim (fun k => (lone.big z k).1) (lone.two z))
    · have zn : z ∈ T.nbr v := Atlas.mem_nbr.mpr (lone.one z (by omega))
      rw [← ringAt_image r e] at zn
      obtain ⟨i, hi, rfl⟩ := mem_image.mp zn
      have hi := mem_range.mp hi
      have ix : (stV ds N).id (i + 2) := (ids _).mpr ⟨by omega, by omega⟩
      refine ⟨i + 2, ix, f2 _ (by omega), ?_, fun k => absurd k big⟩
      rw [labs _ ix]
      have : 3 ≤ deg T (φ (i + 2)) := le_min (r.degree _) (by norm_num)
      omega
  · intro x i
    rw [ids] at i
    by_cases x1 : x = 1
    · refine ⟨nx h 2, ?_⟩; rw [x1, t2 2 le_rfl (by omega)]; norm_num
    · refine ⟨1, ?_⟩; rw [t1 x (by omega) i.2]; have := n2 x (by omega) i.2; omega

end Tammes.Bigg.Oct
