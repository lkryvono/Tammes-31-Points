import Tammes.LaneC5

/-! # One more triangle at an open dart: the new numbers of the state -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {a b c x y z d p : ℕ} {H L : List ℕ}

/-! ## Single operations -/
theorem bt_lt (h : x < 32) : Lt (bt x) := lt_of_bit fun y hy => by rw [bt_bit] at hy; omega
theorem land_F {X : ℕ} (h : Lt X) : Nat.land X F = X := by rw [land_eq, F_eq, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]
theorem F_land {X : ℕ} (h : Lt X) : Nat.land F X = X := (Nat.land_comm _ _).trans (land_F h)
theorem or_bit (A B z : ℕ) : (Nat.lor A B).testBit z = true ↔ A.testBit z = true ∨ B.testBit z = true := by rw [lor_eq, Nat.testBit_or, Bool.or_eq_true]
theorem an_bit (A B z : ℕ) : (Nat.land A B).testBit z = true ↔ A.testBit z = true ∧ B.testBit z = true := by rw [land_eq, Nat.testBit_and, Bool.and_eq_true]
theorem xo_bit (A B z : ℕ) : (Nat.xor A B).testBit z = true ↔ ¬(A.testBit z = true ↔ B.testBit z = true) := by
  rw [xor_eq, Nat.testBit_xor, bne_iff_ne, ne_eq, Bool.eq_iff_iff]
theorem no_bi {X : ℕ} (h : Lt X) (z : ℕ) : (Nat.xor (Nat.mul F 1) X).testBit z = true ↔ z < 32 ∧ ¬X.testBit z = true := by
  rw [no_bit h, Bool.and_eq_true, decide_eq_true_iff, Bool.not_eq_true', Bool.eq_false_iff]
theorem fl_bit (q : Prop) [Decidable q] (z : ℕ) : (flag q).testBit z = true ↔ q ∧ z < 32 := by rw [flag_bit, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
theorem nz_btc (h1 : 1 ≤ c) (h2 : c < 32) : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight (bt c) 1) (Nat.mul LOW 1)) 31) 1) = F := by
  rw [nz_eq (bt_lt h2)]; exact if_pos ⟨c, h1, (bt_bit c c).mpr rfl⟩
theorem new_eq (i a b : ℕ) : Bool.rec (motive := fun _ => ℕ) b a (Nat.beq (Nat.land (Nat.shiftRight F i) 1) 0) = if i < 32 then b else a := by
  by_cases h : i < 32
  · rw [if_pos h]; interval_cases i <;> rfl
  · rw [if_neg h]
    have : Nat.shiftRight F i = 0 := by
      rw [shr_eq, Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt (F_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [this]; rfl
theorem word_bit {x y c k : ℕ} (hx : x < 32) (hy : y < 32) (hk : k < 5) :
    (2 * x + 64 * y + 2048 * c).testBit (11 + k) = c.testBit k ∧ (2 * x + 64 * y + 2048 * c).testBit (1 + k) = x.testBit k ∧ (2 * x + 64 * y + 2048 * c).testBit (6 + k) = y.testBit k := by
  have g : ∀ (a b n k : ℕ), a < 2 ^ n → (a + 2 ^ n * b).testBit (n + k) = b.testBit k := fun a b n k h => by
    rw [Nat.add_comm a, Nat.testBit_two_pow_mul_add _ h, if_neg (by omega), Nat.add_sub_cancel_left]
  have l : ∀ (a b n k : ℕ), k < n → a < 2 ^ n → (a + 2 ^ n * b).testBit k = a.testBit k := fun a b n k h h' => by
    rw [Nat.add_comm, Nat.testBit_two_pow_mul_add _ h', if_pos h]
  refine ⟨?_, ?_, ?_⟩
  · have := g (2 * x + 64 * y) c 11 k (by omega); norm_num at this ⊢; exact this
  · have h1 := l (2 * x) (y + 32 * c) 6 (1 + k) (by omega) (by omega)
    have h2 := g 0 x 1 k (by norm_num)
    rw [show 2 * x + 2 ^ 6 * (y + 32 * c) = 2 * x + 64 * y + 2048 * c by ring] at h1
    rw [show 0 + 2 ^ 1 * x = 2 * x by ring] at h2
    rw [h1, h2]
  · have h1 := l (2 * x + 64 * y) c 11 (6 + k) (by omega) (by omega)
    have h2 := g (2 * x) y 6 k (by omega)
    rw [show 2 * x + 64 * y + 2 ^ 11 * c = 2 * x + 64 * y + 2048 * c by ring] at h1
    rw [show 2 * x + 2 ^ 6 * y = 2 * x + 64 * y by ring] at h2
    rw [h1, h2]

/-! ## The view after the step -/
theorem Wk.next (W : Wk T v0 V φ Hs) (S : Step T V φ Hs x y c L V' φ' Hs') (h0 : V.τ x y = 0) (h1 : V.τ y x ≠ 0) : Wk T v0 V' φ' Hs' := by
  have ix := S.id_x W; have iy := S.id_y W; have ic := S.id_c
  have le : V.n ≤ V'.n := by rcases S.n with ⟨-, h⟩ | ⟨-, h, -⟩ <;> omega
  have k1 : V'.τ y x ≠ 0 := (S.nz W y x).mpr (Or.inr (Or.inr (Or.inr h1)))
  refine ⟨S.real, fun z hz => ?_, fun z => by rw [S.lab]; exact W.lab7 z, fun u w h => ?_, ?_⟩
  · obtain ⟨b1, b2, b3⟩ := W.blank z (by omega)
    rw [S.lab, S.mark, S.kn, b1, b2, b3]
    have n1 : z ≠ x := by have := ix.2; omega
    have n2 : z ≠ y := by have := iy.2; omega
    have n3 : z ≠ c := by have := ic.2; omega
    simp [inc, n1, n2, n3]
  · have x0 := ix.1; have y0 := iy.1; have c0 := ic.1
    rcases (S.nz W u w).mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | k
    · exact Or.inl k1
    · have : V'.τ u w = x := by rw [S.τ]; simp [Wide.tri, S.ab.symm]
      rw [this]; exact Or.inr (Or.inr k1)
    · have : V'.τ u w = y := by rw [S.τ]; simp [Wide.tri, S.ac.symm, S.bc.symm]
      rw [this]; exact Or.inr (Or.inl k1)
    · have m : ∀ u w, V.τ u w ≠ 0 → V'.τ u w ≠ 0 := fun u w h => (S.nz W u w).mpr (Or.inr (Or.inr (Or.inr h)))
      rw [S.keep h0 k]
      rcases W.rev u w k with r | r | r
      · exact Or.inl (m _ _ r)
      · exact Or.inr (Or.inl (m _ _ r))
      · exact Or.inr (Or.inr (m _ _ r))
  · obtain ⟨a, b, c⟩ := W.root
    exact ⟨(S.same 1 ⟨le_rfl, by omega⟩).trans a, by omega, (S.same 2 ⟨by norm_num, b⟩).trans c⟩

/-! ## The new numbers -/
section
variable {f : Fl} (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (S : Step T V φ Hs x y c L V' φ' Hs') (c32 : c < 32)
include W R S c32

theorem tri_q (i z : ℕ) : ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).q i).testBit z = true ↔ V'.τ i z ≠ 0 := by
  have x32 := id_lt R (S.id_x W); have y32 := id_lt R (S.id_y W); have c1 := S.id_c.1
  have : (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).q i = if i < 32 then Nat.lor (s.q i) (Nat.lor (Nat.land (flag ((bt x).testBit i = true)) (bt y)) (Nat.lor (Nat.land (flag ((bt y).testBit i = true)) (bt c)) (Nat.land (flag ((bt c).testBit i = true)) (bt x)))) else s.q i := by
    refine (new_eq i _ _).trans ?_
    rw [nz_btc c1 c32, land_F (bt_lt x32), land_F (bt_lt y32), sp_eq, sp_eq, sp_eq]
  rw [this, S.nz W]
  split_ifs with h
  · simp only [or_bit, an_bit, fl_bit, bt_bit, R.q]
    constructor
    · rintro (k | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩) <;> tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | k)
      · exact Or.inr (Or.inl ⟨⟨rfl, y32⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, c32⟩, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, x32⟩, rfl⟩))
      · exact Or.inl k
  · rw [R.q]
    constructor
    · tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | k)
      · exact absurd x32 h
      · exact absurd y32 h
      · exact absurd c32 h
      · exact k
theorem tri_t (i z : ℕ) : ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).t i).testBit z = true ↔ V'.τ z i ≠ 0 := by
  have x32 := id_lt R (S.id_x W); have y32 := id_lt R (S.id_y W); have c1 := S.id_c.1
  have : (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).t i = if i < 32 then Nat.lor (s.t i) (Nat.lor (Nat.land (flag ((bt y).testBit i = true)) (bt x)) (Nat.lor (Nat.land (flag ((bt c).testBit i = true)) (bt y)) (Nat.land (flag ((bt x).testBit i = true)) (bt c)))) else s.t i := by
    refine (new_eq i _ _).trans ?_
    rw [nz_btc c1 c32, land_F (bt_lt x32), land_F (bt_lt y32), sp_eq, sp_eq, sp_eq]
  rw [this, S.nz W]
  split_ifs with h
  · simp only [or_bit, an_bit, fl_bit, bt_bit, R.t]
    constructor
    · rintro (k | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩) <;> tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | k)
      · exact Or.inr (Or.inl ⟨⟨rfl, x32⟩, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨rfl, y32⟩, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨rfl, c32⟩, rfl⟩))
      · exact Or.inl k
  · rw [R.t]
    constructor
    · tauto
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | k)
      · exact absurd y32 h
      · exact absurd c32 h
      · exact absurd x32 h
      · exact k
theorem tri_p (h0 : V.τ x y = 0) (b : ℕ) (hb : b < 5) (z i : ℕ) : ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)).p b i).testBit z = (V'.τ z i).testBit b := by
  have x32 := id_lt R (S.id_x W); have y32 := id_lt R (S.id_y W); have c1 := S.id_c.1
  obtain ⟨w1, w2, w3⟩ := word_bit (c := c) x32 y32 hb
  have m : ∀ k, k + b < 32 → Nat.land (Nat.add k b) 31 = k + b := fun k h => by
    rw [land_eq, show 31 = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_eq_of_lt h
  have : (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)).p b i = if i < 32 then Nat.lor (s.p b i) (Nat.lor (Nat.land (flag ((bt y).testBit i = true)) (Nat.land (bt x) (flag (c.testBit b = true)))) (Nat.lor (Nat.land (flag ((bt c).testBit i = true)) (Nat.land (bt y) (flag (x.testBit b = true)))) (Nat.land (flag ((bt x).testBit i = true)) (Nat.land (bt c) (flag (y.testBit b = true)))))) else s.p b i := by
    refine (new_eq i _ _).trans ?_
    rw [nz_btc c1 c32, land_F (bt_lt x32), land_F (bt_lt y32), m 11 (by omega), m 1 (by omega), m 6 (by omega), sp_eq, sp_eq, sp_eq, sp_eq, sp_eq, sp_eq, w1, w2, w3]
  rw [this]
  have xy := S.ab; have xc := S.ac; have yc := S.bc
  have n1 : V'.τ z i = if z = x ∧ i = y then c else if z = y ∧ i = c then x else if z = c ∧ i = x then y else V.τ z i := by rw [S.τ]; rfl
  rw [n1]
  have old := R.p b hb z i
  rw [Bool.eq_iff_iff]
  by_cases k1 : z = x ∧ i = y
  · obtain ⟨rfl, rfl⟩ := k1
    rw [h0] at old
    rw [if_pos y32, if_pos ⟨rfl, rfl⟩]
    simp only [or_bit, an_bit, fl_bit, bt_bit, old, Nat.zero_testBit, Bool.false_eq_true, false_or, x32, y32, and_true, true_and, xy, xy.symm, xc, xc.symm, yc, yc.symm, false_and, and_false, or_false]
  by_cases k2 : z = y ∧ i = c
  · obtain ⟨rfl, rfl⟩ := k2
    rw [S.t2] at old
    rw [if_pos c32, if_neg k1, if_pos ⟨rfl, rfl⟩]
    simp only [or_bit, an_bit, fl_bit, bt_bit, old, Nat.zero_testBit, Bool.false_eq_true, false_or, c32, y32, and_true, true_and, xy, xy.symm, xc, xc.symm, yc, yc.symm, false_and, and_false, or_false]
  by_cases k3 : z = c ∧ i = x
  · obtain ⟨rfl, rfl⟩ := k3
    rw [S.t3] at old
    rw [if_pos x32, if_neg k1, if_neg k2, if_pos ⟨rfl, rfl⟩]
    simp only [or_bit, an_bit, fl_bit, bt_bit, old, Nat.zero_testBit, Bool.false_eq_true, false_or, c32, x32, and_true, true_and, xy, xy.symm, xc, xc.symm, yc, yc.symm, false_and, and_false, or_false]
  rw [if_neg k1, if_neg k2, if_neg k3]
  split_ifs with h
  · simp only [or_bit, an_bit, fl_bit, bt_bit, old]
    constructor
    · rintro (k | ⟨⟨e1, -⟩, e2, -⟩ | ⟨⟨e1, -⟩, e2, -⟩ | ⟨⟨e1, -⟩, e2, -⟩)
      · exact k
      · exact absurd ⟨e2.symm, e1.symm⟩ k1
      · exact absurd ⟨e2.symm, e1.symm⟩ k2
      · exact absurd ⟨e2.symm, e1.symm⟩ k3
    · exact Or.inl
  · rw [old]
theorem tri_u (z : ℕ) : (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).u.testBit z = true ↔ V'.id z := by
  show (Nat.lor s.u (bt c)).testBit z = true ↔ _
  rw [or_bit, bt_bit, R.u, S.id, eq_comm (a := c)]

/-- the sets with the holes -/
theorem tri_h (j : ℕ) (hj : j < 5) : (∀ z, ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j).testBit z = true → V'.id z) ∧ ∀ H ∈ Hs', Fits H ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j) := by
  have ix := S.id_x W; have iy := S.id_y W
  have x32 := id_lt R ix; have y32 := id_lt R iy
  have hP : Lt (Nat.lor (bt x) (bt y)) := lor_lt (bt_lt x32) (bt_lt y32)
  have e : (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j = Nat.lor (s.h j) (Nat.land (bt c) (flag (In s (Nat.lor (bt x) (bt y)) j))) := by rw [← con_eq hP (R.h31 j hj)]; rfl
  have eb : ∀ z, ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j).testBit z = true ↔ (s.h j).testBit z = true ∨ z = c ∧ In s (Nat.lor (bt x) (bt y)) j := fun z => by
    rw [e, or_bit, an_bit, bt_bit, fl_bit]
    constructor
    · rintro (h | ⟨rfl, h, -⟩); exacts [Or.inl h, Or.inr ⟨rfl, h⟩]
    · rintro (h | ⟨rfl, h⟩); exacts [Or.inl h, Or.inr ⟨rfl, h, c32⟩]
  have inn : In s (Nat.lor (bt x) (bt y)) j ↔ (s.h j).testBit x = true ∧ (s.h j).testBit y = true := by
    constructor
    · exact fun h => ⟨h x ix.1 (by rw [or_bit, bt_bit]; exact Or.inl rfl), h y iy.1 (by rw [or_bit, bt_bit, bt_bit]; exact Or.inr rfl)⟩
    · rintro ⟨h1, h2⟩ w - h
      rw [or_bit, bt_bit, bt_bit] at h; rcases h with rfl | rfl; exacts [h1, h2]
  refine ⟨fun z h => ?_, fun H hH => ?_⟩
  · rcases (eb z).mp h with h | ⟨rfl, -⟩
    · exact (S.id z).mpr (Or.inl (R.hu j hj z h))
    · exact S.id_c
  by_cases i : In s (Nat.lor (bt x) (bt y)) j
  · -- the set contains the hole through the dart
    obtain ⟨h1, h2⟩ := inn.mp i
    have all : ∀ z ∈ L, (s.h j).testBit z = true := (R.h j hj L S.old).resolve_right fun h => S.ab (h x S.aL y S.bL h1 h2)
    rcases S.holes H hH with o | o
    · by_cases ic : V.id c
      · have same : ∀ z, ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j).testBit z = true ↔ (s.h j).testBit z = true := fun z => by
          rw [eb]; exact ⟨fun h => h.elim id fun h => by rw [h.1]; exact all c (S.cL ic), Or.inl⟩
        rcases R.h j hj H o with k | k
        · exact Or.inl fun z hz => (same z).mpr (k z hz)
        · exact Or.inr fun z hz w hw h3 h4 => k z hz w hw ((same z).mp h3) ((same w).mp h4)
      · have ne : ∀ z ∈ H, z ≠ c := fun z hz e => ic (e ▸ hole_id W.real o hz)
        have same : ∀ z ∈ H, (((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j).testBit z = true ↔ (s.h j).testBit z = true) := fun z hz => by
          rw [eb]; exact ⟨fun h => h.resolve_right fun h => ne z hz h.1, Or.inl⟩
        rcases R.h j hj H o with k | k
        · exact Or.inl fun z hz => (same z hz).mpr (k z hz)
        · exact Or.inr fun z hz w hw h3 h4 => k z hz w hw ((same z hz).mp h3) ((same w hw).mp h4)
    · exact Or.inl fun z hz => (eb z).mpr ((o z hz).imp (all z) fun e => ⟨e, i⟩)
  · have same : ∀ z, ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).h j).testBit z = true ↔ (s.h j).testBit z = true := fun z => by
      rw [eb]; exact ⟨fun h => h.resolve_right fun h => i h.2, Or.inl⟩
    have k : Fits H (s.h j) := by
      rcases S.holes H hH with o | o
      · exact R.h j hj H o
      · have one := (R.h j hj L S.old).resolve_left fun h => i (inn.mpr ⟨h x S.aL, h y S.bL⟩)
        have inL : ∀ z ∈ H, (s.h j).testBit z = true → z ∈ L := fun z hz h => (o z hz).elim id fun e => by rw [e]; exact S.cL (e ▸ R.hu j hj z h)
        exact Or.inr fun z hz w hw h3 h4 => one z (inL z hz h3) w (inL w hw h4) h3 h4
    rcases k with k | k
    · exact Or.inl fun z hz => (same z).mpr (k z hz)
    · exact Or.inr fun z hz w hw h3 h4 => k z hz w hw ((same z).mp h3) ((same w).mp h4)
end
end Tammes.Lane
