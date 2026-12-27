import Tammes.BigBytes
import Tammes.RepKernel
import Tammes.WideWRoot

/-! # The rule of the representative: what the kernel functions read from a state

`Rd T w V φ`: the number `w` holds the state `V`, and `V` is a part of the triangulation `T` under the labelling `φ`. `Ori g T`: `T` for `g = 0`, otherwise its mirror image. -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {w : ℕ} {V : View} {φ : ℕ → Fin nv} {i j g n e a : ℕ} {K : ℕ → Bool} {Tb : Tr}

/-! ## The objects -/

def Ori (g : ℕ) (T : Atlas nv) : Atlas nv := if g = 0 then T else Wide.flip T
/-- number of a word with 4 letters, first letter highest, from `a` on -/
def num4 (a : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a p => 4 * a + (p - 4)) a
/-- the degrees opposite `n` successive edges of the star `v` -/
def oppl (T : Atlas nv) (v : Fin nv) : ℕ → Fin nv → List ℕ
  | 0, _ => []
  | n + 1, u => deg T (T.turn u (T.turn u v)) :: oppl T v n (T.turn u v)

theorem Ori.deg (g : ℕ) (T : Atlas nv) (v : Fin nv) : Wide.deg (Ori g T) v = Wide.deg T v := by unfold Ori; split_ifs <;> rfl
theorem Ori.edge {g : ℕ} {T : Atlas nv} {u v : Fin nv} : (Ori g T).edge u v ↔ T.edge u v := by unfold Ori; split_ifs <;> rfl
theorem Ori.nbr (g : ℕ) (T : Atlas nv) (v : Fin nv) : (Ori g T).nbr v = T.nbr v := by unfold Ori; split_ifs <;> rfl
theorem Ori.regular (r : T.Regular) (p : T.Pure) (g : ℕ) : (Ori g T).Regular := by
  unfold Ori; split_ifs
  · exact r
  · exact flip_regular r p

structure Rd (T : Atlas nv) (w : ℕ) (V : View) (φ : ℕ → Fin nv) : Prop where
  enc : Enc w V
  map : ∃ Bd, Map T V Bd φ
  lab : ∀ x, V.id x → V.lab x ≠ 0 → V.lab x = deg T (φ x)

theorem brec {α : Type} (b : Bool) (t e : α) : @Bool.rec (fun _ => α) e t b = if b = true then t else e := by cases b <;> rfl

/-! ## Single bytes -/

theorem low0_byt (hi : i ≤ 31) : Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255 = if i = 0 then 0 else byt w i := by
  have h : Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255 = Nat.land (Nat.shiftRight w (8 * i)) (Nat.land (Nat.shiftRight low0 (8 * i)) 255) := by
    show ((w &&& low0) >>> (8 * i)) &&& 255 = (w >>> (8 * i)) &&& ((low0 >>> (8 * i)) &&& 255)
    rw [Nat.shiftRight_and_distrib, Nat.and_assoc]
  rw [h]
  split_ifs with h0
  · subst h0; exact Nat.and_zero _
  · rw [show Nat.land (Nat.shiftRight low0 (8 * i)) 255 = 255 by interval_cases i <;> first | rfl | exact absurd rfl h0, by_eq]

/-- a final degree -/
theorem Rd.dg (R : Rd T w V φ) (hi : i ≤ 31) :
    (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255 = 0) ∨
    (V.id i ∧ 4 ≤ deg T (φ i) ∧ deg T (φ i) ≤ 7 ∧ Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255 = 192 + 8 * deg T (φ i)) := by
  rw [low0_byt hi]
  split_ifs with h0
  · exact Or.inl rfl
  have i1 : 1 ≤ i := by omega
  rw [R.enc.lab i i1 hi]
  rcases R.enc.lab7 i i1 hi with h | ⟨h4, h7⟩
  · left; rw [h]; rfl
  · right
    have id : V.id i := ⟨i1, by by_contra k; have := (R.enc.blank i (by omega)).1; omega⟩
    have e := R.lab i id (by omega)
    refine ⟨id, by omega, by omega, ?_⟩
    rw [e, code, if_neg (by omega)]

theorem Rd.id31 (R : Rd T w V φ) (h : V.id i) : 1 ≤ i ∧ i ≤ 31 := ⟨h.1, h.2.trans R.enc.n28⟩
theorem Rd.third (R : Rd T w V φ) (hi : i ≤ 31) (hj : V.id j) :
    Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 (8 * j)) (8 * i))) 255 = 8 * V.τ i j := by
  rw [show Nat.add (Nat.mul 32 (8 * j)) (8 * i) = 8 * (32 * j + i) by show 32 * (8 * j) + 8 * i = _; ring, by_eq]
  exact R.enc.third i j hi (R.id31 hj).1 (R.id31 hj).2
theorem Rd.τ31 (R : Rd T w V φ) (hi : i ≤ 31) (hj : V.id j) : V.τ i j ≤ 31 := by
  have h := R.enc.third i j hi (R.id31 hj).1 (R.id31 hj).2
  have := byt_lt w (32 * j + i)
  omega

/-- the third vertex in the orientation `g` -/
def τg (V : View) (g i j : ℕ) : ℕ := if g = 0 then V.τ i j else V.τ j i
theorem Rd.nxt (R : Rd T w V φ) (hi : V.id i) (hj : V.id j) : nxt w (8 * j) g (8 * i) = 8 * τg V g i j := by
  unfold Rep.nxt τg
  rw [brec, nbeq]
  by_cases h : g = 0
  · simp only [h, decide_true, if_true]; exact R.third (R.id31 hi).2 hj
  · simp only [h, decide_false, if_false, Bool.false_eq_true]; exact R.third (R.id31 hj).2 hi
theorem Rd.τg31 (R : Rd T w V φ) (hi : V.id i) (hj : V.id j) : τg V g i j ≤ 31 := by
  unfold τg; split_ifs
  · exact R.τ31 (R.id31 hi).2 hj
  · exact R.τ31 (R.id31 hj).2 hi
theorem Rd.go (R : Rd T w V φ) (r : T.Regular) (h : τg V g i j ≠ 0) :
    V.id i ∧ V.id j ∧ V.id (τg V g i j) ∧ T.edge (φ j) (φ i) ∧ φ (τg V g i j) = (Ori g T).turn (φ i) (φ j) := by
  obtain ⟨Bd, M⟩ := R.map
  unfold τg Ori at *
  by_cases h0 : g = 0
  · simp only [h0, if_true] at *
    obtain ⟨a, b, c⟩ := M.dom _ _ h
    obtain ⟨e, t⟩ := M.edge _ _ h
    exact ⟨a, b, c, r.rev e, t.symm⟩
  · simp only [h0, if_false] at *
    obtain ⟨a, b, c⟩ := M.dom _ _ h
    obtain ⟨e, t⟩ := M.edge _ _ h
    exact ⟨b, a, c, e, t.symm⟩

/-! ## The word of a star -/

theorem num_step {p : ℕ} (h4 : 4 ≤ p) (a : ℕ) : Nat.sub (Nat.add (Nat.mul 4 a) (Nat.shiftRight (192 + 8 * p) 3)) 28 = 4 * a + (p - 4) := by
  rw [show Nat.shiftRight (192 + 8 * p) 3 = (192 + 8 * p) / 2 ^ 3 from Nat.shiftRight_eq_div_pow _ _]
  show 4 * a + (192 + 8 * p) / 2 ^ 3 - 28 = _
  omega

theorem num_ok (R : Rd T w V φ) (r : T.Regular) (hj : V.id j) (he : V.id e) : ∀ n i a, i ≤ 31 →
    num w (Nat.land w low0) (8 * j) g (8 * e) K n (8 * i) a = true → V.id i ∧ K (num4 a (letters (Ori g T) (φ j) n (φ i))) = true ∧
      ∀ k < n, ∃ x, V.id x ∧ V.lab x ≠ 0 ∧ φ x = (Ori g T).ringAt (φ j) (φ i) k ∧ τg V g x j ≠ 0
  | 0, i, a, hi, h => by
    change @Bool.rec (fun _ => Bool) false (K a) (Nat.beq (8 * i) (8 * e)) = true at h
    rw [brec, nbeq] at h
    split_ifs at h with c
    have c := of_decide_eq_true c
    have : i = e := by omega
    subst this
    exact ⟨he, h, fun k hk => absurd hk (by omega)⟩
  | n + 1, i, a, hi, h => by
    change @Bool.rec (fun _ => Bool) (num w (Nat.land w low0) (8 * j) g (8 * e) K n (nxt w (8 * j) g (8 * i))
      (Nat.sub (Nat.add (Nat.mul 4 a) (Nat.shiftRight (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255) 3)) 28)) false
      (Nat.beq (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255) 0) = true at h
    rcases R.dg hi with z | ⟨id, h4, h7, z⟩
    · rw [z] at h; exact absurd h (by simp)
    rw [z, brec, nbeq, if_neg (by simp), num_step h4, R.nxt id hj] at h
    obtain ⟨id', h, H⟩ := num_ok R r hj he n _ _ (R.τg31 id hj) h
    have ne : τg V g i j ≠ 0 := by have := id'.1; omega
    obtain ⟨-, -, -, -, t⟩ := R.go r ne
    rw [t] at h H
    refine ⟨id, ?_, fun k hk => ?_⟩
    · rw [letters, Ori.deg]; exact h
    · cases k with
      | zero =>
        refine ⟨i, id, fun l0 => ?_, rfl, ne⟩
        have := R.enc.lab i (R.id31 id).1 hi
        rw [low0_byt hi, if_neg (by have := id.1; omega), this, l0] at z
        simp only [code, if_true] at z
        omega
      | succ k =>
        obtain ⟨x, h1, h2, h3, h4⟩ := H k (by omega)
        exact ⟨x, h1, h2, h3.trans (Function.iterate_succ_apply _ _ _).symm, h4⟩

/-- all neighbours of `j` are known, with their degrees and with both faces -/
def Full (T : Atlas nv) (V : View) (φ : ℕ → Fin nv) (j : ℕ) : Prop := ∀ q, T.edge (φ j) q → ∃ x, V.id x ∧ V.lab x ≠ 0 ∧ φ x = q ∧ V.τ x j ≠ 0 ∧ V.τ j x ≠ 0

theorem full_of (R : Rd T w V φ) (r : T.Regular) (p : T.Pure) (hu : T.edge (φ j) (φ i)) (hn : (T.nbr (φ j)).card = n)
    (H : ∀ k < n, ∃ x, V.id x ∧ V.lab x ≠ 0 ∧ φ x = (Ori g T).ringAt (φ j) (φ i) k ∧ τg V g x j ≠ 0) : Full T V φ j := by
  intro q hq
  have r' := Ori.regular r p g
  have hu' : (Ori g T).edge (φ j) (φ i) := Ori.edge.mpr hu
  have cn : ((Ori g T).nbr (φ j)).card = n := by rw [Ori.nbr]; exact hn
  have : q ∈ (Ori g T).nbr (φ j) := by rw [Ori.nbr]; exact mem_nbr.mpr hq
  rw [← ringAt_image r' hu', cn] at this
  obtain ⟨k, hk, rfl⟩ := mem_image.mp this
  have hk := mem_range.mp hk
  obtain ⟨x, h1, h2, h3, h4⟩ := H k hk
  have n0 : 0 < n := by omega
  -- the neighbour before
  obtain ⟨m, hm, e⟩ : ∃ m < n, (Ori g T).turn ((Ori g T).ringAt (φ j) (φ i) m) (φ j) = (Ori g T).ringAt (φ j) (φ i) k := by
    by_cases k0 : k = 0
    · refine ⟨n - 1, by omega, ?_⟩
      rw [← ringAt_succ, show n - 1 + 1 = 0 + n by omega, ← cn, ringAt_add_card r' hu', k0]
    · exact ⟨k - 1, by omega, by rw [← ringAt_succ, show k - 1 + 1 = k by omega]⟩
  obtain ⟨y, g1, g2, g3, g4⟩ := H m hm
  obtain ⟨-, -, idt, -, t⟩ := R.go r g4
  obtain ⟨Bd, M⟩ := R.map
  have yx : τg V g y j = x := M.inj _ _ idt h1 (by rw [t, g3, e, h3])
  refine ⟨x, h1, h2, h3, ?_⟩
  have x0 : x ≠ 0 := by have := h1.1; omega
  have y0 : y ≠ 0 := by have := g1.1; omega
  have j0 : j ≠ 0 := by have := (R.go r g4).2.1.1; omega
  unfold τg at yx h4 g4
  by_cases h0 : g = 0
  · rw [if_pos h0] at yx h4 g4
    refine ⟨h4, ?_⟩
    have := M.rot _ _ g4
    rw [yx] at this; rw [this]; exact y0
  · rw [if_neg h0] at yx h4 g4
    refine ⟨?_, h4⟩
    have s := M.rot _ _ g4
    rw [yx] at s
    have s2 := M.rot y x (by rw [s]; exact j0)
    rw [s] at s2; rw [s2]; exact y0

/-! ## Weights -/

theorem wr_ok (R : Rd T w V φ) (r : T.Regular) (hj : V.id j) : ∀ n i u a, i ≤ 31 → (i ≠ 0 → φ i = u) →
    wr (Nat.land w low0) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) K n (8 * i) a = true → K (num4 a (letters T (φ j) n u)) = true
  | 0, _, _, _, _, _, h => h
  | n + 1, i, u, a, hi, hu, h => by
    change @Bool.rec (fun _ => Bool) (wr (Nat.land w low0) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) K n
      (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) (8 * i)) 255)
      (Nat.sub (Nat.add (Nat.mul 4 a) (Nat.shiftRight (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255) 3)) 28)) false
      (Nat.beq (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255) 0) = true at h
    rcases R.dg hi with z | ⟨id, h4, h7, z⟩
    · rw [z] at h; exact absurd h (by simp)
    rw [z, brec, nbeq, if_neg (by simp), num_step h4, R.enc.row_eq (R.id31 hj).1 (R.id31 hj).2 hi] at h
    have := wr_ok R r hj n _ (T.turn (φ i) (φ j)) _ (R.τ31 hi hj) (fun ne => by
      obtain ⟨Bd, M⟩ := R.map
      exact (M.edge _ _ ne).2.symm) h
    rw [letters, ← hu (by have := id.1; omega)]; exact this

/-- value of the table for a star -/
def ent (Tb : Tr) (T : Atlas nv) (v u : Fin nv) : ℕ := rget Tb (num4 1 (letters T v (deg T v) u))

theorem addL_ok (R : Rd T w V φ) (r : T.Regular) (t1 : rget Tb 1 = 0) (hj : j ≤ 31) (hi : i ≤ 31) {u : Fin nv} (hu : i ≠ 0 → φ i = u) {s : ℕ}
    (h : addL Tb w (Nat.land w low0) (8 * j) (8 * i) s K = true) :
    V.id j ∧ Nat.land (Nat.shiftRight (Nat.land w low0) (8 * j)) 255 = 192 + 8 * deg T (φ j) ∧ K (s + Nat.land (ent Tb T (φ j) u) 0xffffff) = true := by
  unfold addL at h
  rcases R.dg hj with z | ⟨id, h4, h7, z⟩
  · rw [z] at h
    change @Bool.rec (fun _ => Bool) (K (Nat.add s (Nat.land (rget Tb 1) 0xffffff))) false (Nat.beq (rget Tb 1) 0) = true at h
    rw [t1] at h; exact absurd h (by simp)
  · rw [z, show Nat.sub (Nat.shiftRight (192 + 8 * deg T (φ j)) 3) 24 = deg T (φ j) by
      rw [show ∀ a k, Nat.shiftRight a k = a / 2 ^ k from fun a k => Nat.shiftRight_eq_div_pow a k]
      show (192 + 8 * deg T (φ j)) / 2 ^ 3 - 24 = _; omega] at h
    have := wr_ok R r id _ i u 1 hi hu h
    rw [brec, nbeq] at this
    split_ifs at this
    exact ⟨id, z, this⟩

end Tammes.Big.Rep
