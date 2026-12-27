import Tammes.FaceBoxTab
import Tammes.FaceBoxPatch
import Tammes.StarRow

/-! # Box trees give lower bounds for stars (worker B)

`star_box`, `pair_box`, `ring_box`: an accepted tree of `Tammes/FaceBoxK.lean` proves its price for the cost of a star, of two adjacent stars, of a star with its second ring. The statements
are those of `sg_ok`, `pr_ok`, `ring_ok` in `Tammes/StarRow.lean` (worker E); the parameters `P` are those of the rows, the tables `L` may have another grid. Written by work/face/box/mkbox.py:
the lemmas on free corners and the final sums are worker E's proofs with intervals. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff InF BoxBound)
open BoxK (fld Tr trOK cutH cutL full Bb)

variable {c0 : ℝ} {m : ℕ} {l d : List ℕ} {P : Pm} {L : List Bb}

/-! ### Faces with free corners -/
theorem ad_eq (c t s : ℕ) : StarK.ad c t s = s + c * t := by
  unfold StarK.ad
  cases e : Nat.beq c 0 with
  | true => rw [Nat.eq_of_beq_eq_true e]; simp
  | false => rfl
theorem sv_add (k : Sb) (a n q p m s : ℕ) : sv k a n q p m s = s + a * k.A + n * k.N + q * k.Q + p * k.X + m * k.Y := by
  unfold sv; simp only [ad_eq]
theorem tst_iff {G I : ℕ} : BoxK.tst G I = true ↔ G &&& I = 0 := ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => by show Nat.beq (G &&& I) 0 = true; rw [h]; rfl⟩
theorem loop_of {g : Bk → ℕ} {f0 f1 f2 : ℕ} : ∀ {L : List Bb}, (∀ B ∈ L, BoxK.ins f0 f1 f2 B = 0 ∨ g B.k &&& BoxK.ins f0 f1 f2 B = 0) → BoxK.loop g f0 f1 f2 L = true
  | [], _ => rfl
  | k :: L, h => by
    have r := loop_of (g := g) fun B hB => h B (List.mem_cons_of_mem _ hB)
    show (Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.land (g k.k) (BoxK.ins f0 f1 f2 k)) 0) (BoxK.loop g f0 f1 f2 L)) (BoxK.loop g f0 f1 f2 L) (Nat.beq (BoxK.ins f0 f1 f2 k) 0) : Bool) = true
    cases e : Nat.beq (BoxK.ins f0 f1 f2 k) 0 with
    | true => exact r
    | false =>
      refine and2_iff.mpr ⟨?_, r⟩
      rcases h k List.mem_cons_self with h | h
      · rw [h] at e; exact absurd e (by decide)
      · exact tst_iff.mpr h
theorem loopx_spec {e c : ℕ} {w1 w2 : Bool} {g : Bk → ℕ} {f0 f1 f2 : ℕ} : ∀ {L : List Bb}, BoxK.loopx e c w1 w2 g f0 f1 f2 L = true →
    ∀ B ∈ L, BoxK.ins f0 f1 f2 B = 0 ∨ (g B.k &&& BoxK.ins f0 f1 f2 B = 0 ∧ (e = 0 ∨ BoxK.cor e c w1 w2 B.k (g B.k) (BoxK.ins f0 f1 f2 B) = true))
  | [], _, B, h => by simp at h
  | k :: L, h, B, hB => by
    have h : (force (BoxK.ins f0 f1 f2 k) fun I => Bool.rec (motive := fun _ => Bool) (and2 (force (g k.k) fun G => and2 (BoxK.tst G I) (Nat.rec (motive := fun _ => Bool) true (fun _ _ => BoxK.cor e c w1 w2 k.k G I) e))
      (BoxK.loopx e c w1 w2 g f0 f1 f2 L)) (BoxK.loopx e c w1 w2 g f0 f1 f2 L) (Nat.beq I 0)) = true := h
    simp only [fast_force] at h
    cases b : Nat.beq (BoxK.ins f0 f1 f2 k) 0 with
    | true =>
      rw [b] at h
      rcases List.mem_cons.mp hB with rfl | hB
      · exact .inl (Nat.eq_of_beq_eq_true b)
      · exact loopx_spec h B hB
    | false =>
      rw [b] at h
      obtain ⟨h1, h2⟩ := and2_iff.mp h
      rcases List.mem_cons.mp hB with rfl | hB
      · obtain ⟨h1, h3⟩ := and2_iff.mp h1
        refine .inr ⟨tst_iff.mp h1, ?_⟩
        cases e with
        | zero => exact .inl rfl
        | succ e => exact .inr h3
      · exact loopx_spec h2 B hB
theorem dn_eq {k : Bk} {e c D a0 a1 a2 n0 q0 p0 m0 n1 q1 p1 m1 n2 q2 p2 m2 : ℕ} {u v : Sb} {b0 b1 b2 : ℕ}
    (h : a0 * k.a.A + a1 * k.b.A + a2 * k.c.A = b0 * k.a.A + b1 * k.b.A + b2 * k.c.A + e * (u.A + v.A)) :
    BoxK.dn e c k.one u v (sv k.c a2 n2 q2 p2 m2 (sv k.b a1 n1 q1 p1 m1 (sv k.a a0 n0 q0 p0 m0 (Nat.mul D k.one)))) =
      sv k.c b2 n2 q2 p2 m2 (sv k.b b1 n1 q1 p1 m1 (sv k.a b0 n0 q0 p0 m0 (Nat.mul (D + c) k.one))) := by
  simp only [sv_add]
  show D * k.one + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + c * k.one - e * (u.A + v.A) = (D + c) * k.one + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _ + _
  refine Nat.sub_eq_of_eq_add ?_
  rw [Nat.add_mul]
  generalize D * k.one = d at *
  generalize c * k.one = c' at *
  generalize e * (u.A + v.A) = z at *
  omega
theorem side_last {k0 k1 k2 : Sb} {a0 a1 a2 n0 q0 p0 m0 n1 q1 p1 m1 n2 q2 p2 m2 s : ℕ} : Nat.add (sv k2 a2 n2 q2 p2 m2 (sv k0 a0 n0 q0 p0 m0 s)) (sv k1 a1 n1 q1 p1 m1 0) =
    sv k2 a2 n2 q2 p2 m2 (sv k1 a1 n1 q1 p1 m1 (sv k0 a0 n0 q0 p0 m0 s)) := by
  rw [show ∀ x y : ℕ, Nat.add x y = x + y from fun _ _ => rfl]
  simp only [sv_add]; omega
/-- the face with paying corners from the sum of a node -/
theorem fk_of {I0 I1 I2 a0 E0 a1 E1 a2 E2 M k k0 k1 k2 : ℕ} (hk : k0 + k1 + k2 = 2 * k) (h0 : P.e * k0 ≤ a0) (h1 : P.e * k1 ≤ a1) (h2 : P.e * k2 ≤ a2) (an : P.an ≤ 524288)
    (hA : sum5 a0 (fE E0 0) (fE E0 16) (fE E0 32) (fE E0 48) + (sum5 a1 (fE E1 0) (fE E1 16) (fE E1 32) (fE E1 48) + sum5 a2 (fE E2 0) (fE E2 16) (fE E2 32) (fE E2 48)) < 2097152)
    (hz : fE E0 32 * fE E0 48 + (fE E1 32 * fE E1 48 + fE E2 32 * fE E2 48) = 0) {A c : ℕ}
    (eA : A = sum5 a0 (fE E0 0) (fE E0 16) (fE E0 32) (fE E0 48) + (sum5 a1 (fE E1 0) (fE E1 16) (fE E1 32) (fE E1 48) + sum5 a2 (fE E2 0) (fE E2 16) (fE E2 32) (fE E2 48)))
    (hc : c = P.e * (524288 - P.an)) (hT : M + 262144 * A ≤ 3298534883327) (hT' : 1099511627776 + c * k ≤ M + 262144 * A)
    (h : ∀ B ∈ L, BoxK.ins I0 I1 I2 B = 0 ∨ sv B.k.c (a2 - P.e * k2) (fE E2 0) (fE E2 16) (fE E2 32) (fE E2 48) (sv B.k.b (a1 - P.e * k1) (fE E1 0) (fE E1 16) (fE E1 32) (fE E1 48)
      (sv B.k.a (a0 - P.e * k0) (fE E0 0) (fE E0 16) (fE E0 32) (fE E0 48) (Nat.mul (3298534883327 - (M + 262144 * A) + c * k) B.k.one))) &&& BoxK.ins I0 I1 I2 B = 0) :
    BoxK.fk P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M k k0 k1 k2 = true := by
  unfold BoxK.fk BoxK.fc
  simp only [fast_force, and2_iff]
  generalize fE E0 0 = n0 at *
  generalize fE E0 16 = q0 at *
  generalize fE E0 32 = p0 at *
  generalize fE E0 48 = m0 at *
  generalize fE E1 0 = n1 at *
  generalize fE E1 16 = q1 at *
  generalize fE E1 32 = p1 at *
  generalize fE E1 48 = m1 at *
  generalize fE E2 0 = n2 at *
  generalize fE E2 16 = q2 at *
  generalize fE E2 32 = p2 at *
  generalize fE E2 48 = m2 at *
  have s (a b c d e : ℕ) : sum5 a b c d e = a + b + (c + d) + e := rfl
  simp only [s] at *
  have ec : c * k + P.e * P.an * k = P.e * k * 524288 := by
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le an
    rw [hc, hy, Nat.add_sub_cancel_left]; ring
  have ek : P.e * k0 + P.e * k1 + P.e * k2 = 2 * (P.e * k) := by rw [← Nat.mul_add, ← Nat.mul_add, hk]; ring
  have key : 262144 * (a0 - P.e * k0 + n0 + (q0 + p0) + m0 + (a1 - P.e * k1 + n1 + (q1 + p1) + m1 + (a2 - P.e * k2 + n2 + (q2 + p2) + m2))) + 524288 * (P.e * k) = 262144 * A := by omega
  refine ⟨⟨Nat.ble_eq_true_of_le h0, Nat.ble_eq_true_of_le h1, Nat.ble_eq_true_of_le h2⟩, ⟨Nat.ble_eq_true_of_le (?_ : _ + 1 ≤ 2097152), ?_⟩, Nat.ble_eq_true_of_le ?_, loop_of ?_⟩
  · show a0 - P.e * k0 + n0 + (q0 + p0) + m0 + (a1 - P.e * k1 + n1 + (q1 + p1) + m1 + (a2 - P.e * k2 + n2 + (q2 + p2) + m2)) + 1 ≤ 2097152
    omega
  · show Nat.beq (p0 * m0 + (p1 * m1 + p2 * m2)) 0 = true
    rw [hz]; rfl
  · show 1099511627776 ≤ M + P.e * P.an * k + 262144 * (a0 - P.e * k0 + n0 + (q0 + p0) + m0 + (a1 - P.e * k1 + n1 + (q1 + p1) + m1 + (a2 - P.e * k2 + n2 + (q2 + p2) + m2)))
    omega
  · have eD : Nat.sub 3298534883327 (Nat.add (Nat.add M (Nat.mul (Nat.mul P.e P.an) k)) (Nat.mul 262144 (Nat.add (a0 - P.e * k0 + n0 + (q0 + p0) + m0) (Nat.add (a1 - P.e * k1 + n1 + (q1 + p1) + m1) (a2 - P.e * k2 + n2 + (q2 + p2) + m2)))))
        = 3298534883327 - (M + 262144 * A) + c * k := by
      show 3298534883327 - (M + P.e * P.an * k + 262144 * (a0 - P.e * k0 + n0 + (q0 + p0) + m0 + (a1 - P.e * k1 + n1 + (q1 + p1) + m1 + (a2 - P.e * k2 + n2 + (q2 + p2) + m2)))) = _
      omega
    intro B hB
    have := h B hB
    rw [← eD] at this
    exact this

theorem fx_ok {w1 w2 : Bool} {I0 I1 I2 a0 E0 a1 E1 a2 E2 M : ℕ} (h : BoxK.fx P L w1 w2 I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true) : BoxK.fc L I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true ∧ (P.e = 0 ∨
    ((w1 = true → BoxK.fk P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M 1 1 1 0 = true) ∧ (w2 = true → BoxK.fk P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M 1 0 1 1 = true) ∧
      (w1 = true → w2 = true → BoxK.fk P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M 2 1 2 1 = true))) := by
  unfold BoxK.fx at h
  simp only [fast_force, and2_iff, side_last] at h
  obtain ⟨⟨hA, hz⟩, hT, hc, h⟩ := h
  have sp := loopx_spec h
  refine ⟨?_, ?_⟩
  · unfold BoxK.fc
    simp only [fast_force, and2_iff]
    exact ⟨⟨hA, hz⟩, hT, loop_of fun B hB => (sp B hB).imp_right And.left⟩
  · rcases Nat.eq_zero_or_pos P.e with e0 | e0
    · exact .inl e0
    · obtain ⟨e', ee⟩ : ∃ e', P.e = e' + 1 := ⟨P.e - 1, by omega⟩
      rw [ee] at hc
      have hc : and2 (and2 _ _) (and2 _ _) = true := hc
      rw [← ee] at hc
      simp only [and2_iff] at hc
      obtain ⟨⟨c1, c2, c3⟩, c4, c5, c6⟩ := hc
      have c1 := Nat.le_of_ble_eq_true c1
      have c2 := Nat.le_of_ble_eq_true c2
      have c3 : 1099511627776 + P.e * (524288 - P.an) * 2 ≤ _ := Nat.le_of_ble_eq_true c3
      have c4 := Nat.le_of_ble_eq_true c4
      have c5 : P.e * 2 ≤ a1 := Nat.le_of_ble_eq_true c5
      have c6 := Nat.le_of_ble_eq_true c6
      have hA' := Nat.le_of_ble_eq_true hA
      have hz' := Nat.eq_of_beq_eq_true hz
      have cr (B) (hB : B ∈ L) := (sp B hB).imp_right fun x => x.2.resolve_left (by omega)
      refine .inr ⟨fun hw => ?_, fun hw => ?_, fun hw hw' => ?_⟩
      · subst hw
        refine fk_of rfl (by omega) (by omega) (by omega) c2 hA' hz' rfl rfl c1 (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by norm_num : 1 ≤ 2)) _) c3) fun B hB => (cr B hB).imp_right fun x => ?_
        have x := (and2_iff.mp x).1
        have x : force _ _ = true := x
        rw [fast_force] at x
        have x := tst_iff.mp (and2_iff.mp x).1
        rw [dn_eq (b0 := a0 - P.e * 1) (b1 := a1 - P.e * 1) (b2 := a2 - P.e * 0) ?_] at x
        · rw [mul_one (_ * _)]; exact x
        · obtain ⟨y0, h0⟩ := Nat.exists_eq_add_of_le c4
          obtain ⟨y1, h1⟩ := Nat.exists_eq_add_of_le (show P.e ≤ a1 by omega)
          rw [mul_one, mul_zero, Nat.sub_zero, h0, h1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
      · subst hw
        refine fk_of rfl (by omega) (by omega) (by omega) c2 hA' hz' rfl rfl c1 (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by norm_num : 1 ≤ 2)) _) c3) fun B hB => (cr B hB).imp_right fun x => ?_
        have x := tst_iff.mp (and2_iff.mp x).2
        rw [dn_eq (b0 := a0 - P.e * 0) (b1 := a1 - P.e * 1) (b2 := a2 - P.e * 1) ?_] at x
        · rw [mul_one (_ * _)]; exact x
        · obtain ⟨y0, h0⟩ := Nat.exists_eq_add_of_le c6
          obtain ⟨y1, h1⟩ := Nat.exists_eq_add_of_le (show P.e ≤ a1 by omega)
          rw [mul_one, mul_zero, Nat.sub_zero, h0, h1, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]; ring
      · subst hw hw'
        refine fk_of rfl (by omega) (by omega) (by omega) c2 hA' hz' rfl rfl c1 c3 fun B hB => (cr B hB).imp_right fun x => ?_
        have x := (and2_iff.mp x).1
        have x : force _ _ = true := x
        rw [fast_force] at x
        have x := tst_iff.mp (and2_iff.mp x).2
        obtain ⟨y0, h0⟩ := Nat.exists_eq_add_of_le c4
        obtain ⟨y1, h1⟩ := Nat.exists_eq_add_of_le c5
        obtain ⟨y2, h2⟩ := Nat.exists_eq_add_of_le c6
        rw [dn_eq (b0 := a0 - P.e * 1) (b1 := a1 - P.e * 1) (b2 := a2) ?_, dn_eq (b0 := a0 - P.e * 1) (b1 := a1 - P.e * 2) (b2 := a2 - P.e * 1) ?_] at x
        · rw [show P.e * (524288 - P.an) * 2 = P.e * (524288 - P.an) + P.e * (524288 - P.an) by ring, ← Nat.add_assoc]; exact x
        · rw [mul_one, h1, h2, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, show P.e * 2 + y1 - P.e = P.e + y1 by omega]; ring
        · rw [mul_one, h0, h1, Nat.add_sub_cancel_left, show P.e * 2 + y1 - P.e = P.e + y1 by omega]; ring

theorem xfc_le (G : BoxK.Good c0 m l d L) {I0 I1 I2 a0 E0 a1 E1 a2 E2 M : ℕ} (b0 : I0 < 16777216) (b1 : I1 < 16777216) (b2 : I2 < 16777216) (h : BoxK.fc L I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true) {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2)
    (x0 : InF I0 (xs c0 R g0)) (x1 : InF I1 (xs c0 R g1)) (x2 : InF I2 (xs c0 R g2)) :
    2 ^ 16 * (side c0 (-(a0 : ℤ)) (ed E0).1 (ed E0).2.1 (ed E0).2.2 R g0 + side c0 (-(a1 : ℤ)) (ed E1).1 (ed E1).2.1 (ed E1).2.2 R g1
      + side c0 (-(a2 : ℤ)) (ed E2).1 (ed E2).2.1 (ed E2).2.2 R g2) ≤ (M : ℝ) - 1099511627776 := by
  have := BoxK.fc_ok G b0 b1 b2 h _ _ _ _ t x0 x1 x2
  rw [le_div_iff₀ (by norm_num)] at this
  push_cast at this
  linarith

theorem xfk_le (G : BoxK.Good c0 m l d L) {I0 I1 I2 a0 E0 a1 E1 a2 E2 M k k0 k1 k2 : ℕ} (b0 : I0 < 16777216) (b1 : I1 < 16777216) (b2 : I2 < 16777216) (h : BoxK.fk P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M k k0 k1 k2 = true) {R g0 g1 g2 : ℝ} (t : Tile c0 c0 R g0 g1 g2)
    (x0 : InF I0 (xs c0 R g0)) (x1 : InF I1 (xs c0 R g1)) (x2 : InF I2 (xs c0 R g2)) :
    2 ^ 16 * (side c0 (-(a0 : ℤ)) (ed E0).1 (ed E0).2.1 (ed E0).2.2 R g0 + side c0 (-(a1 : ℤ)) (ed E1).1 (ed E1).2.1 (ed E1).2.2 R g1
      + side c0 (-(a2 : ℤ)) (ed E2).1 (ed E2).2.1 (ed E2).2.2 R g2) + P.e * (2 ^ 16 * (k0 * om R g0 + k1 * om R g1 + k2 * om R g2) - P.an * k) ≤ (M : ℝ) - 1099511627776 := by
  unfold BoxK.fk at h
  simp only [fast_force, and2_iff] at h
  obtain ⟨⟨h0, h1, h2⟩, h⟩ := h
  have h0 : P.e * k0 ≤ a0 := Nat.le_of_ble_eq_true h0
  have h1 : P.e * k1 ≤ a1 := Nat.le_of_ble_eq_true h1
  have h2 : P.e * k2 ≤ a2 := Nat.le_of_ble_eq_true h2
  have h : BoxK.fc L I0 I1 I2 (a0 - P.e * k0) E0 (a1 - P.e * k1) E1 (a2 - P.e * k2) E2 (M + P.e * P.an * k) = true := h
  have := xfc_le G b0 b1 b2 h t x0 x1 x2
  rw [side_add h0, side_add h1, side_add h2] at this
  push_cast at this
  linarith

theorem x0_ok (G : BoxK.Good c0 m l d L) {I0 I1 I2 a0 E0 a1 E1 a2 E2 M : ℕ} (b0 : I0 < 16777216) (b1 : I1 < 16777216) (b2 : I2 < 16777216) (h : BoxK.fc L I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true) :
    FBx c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false false false I0 I1 I2 ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t x0 x1 x2
  have k0 := xfc_le G b0 b1 b2 h t x0 x1 x2
  simp only [if_false, Bool.false_eq_true]
  push_cast at k0 ⊢
  linarith

theorem x1_ok (G : BoxK.Good c0 m l d L) {I0 I1 I2 a0 E0 a1 E1 a2 E2 M : ℕ} (b0 : I0 < 16777216) (b1 : I1 < 16777216) (b2 : I2 < 16777216) (h : BoxK.f1 P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true) :
    FBx c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false true false I0 I1 I2 ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t x0 x1 x2
  obtain ⟨h0, h1⟩ := fx_ok (w1 := true) (w2 := false) h
  have k0 := xfc_le G b0 b1 b2 h0 t x0 x1 x2
  simp only [if_true, if_false, Bool.false_eq_true, Int.cast_natCast]
  push_cast
  rcases h1 with e | h1
  · rw [e, Nat.cast_zero]; linarith
  · have k1 := xfk_le G b0 b1 b2 (h1.1 rfl) t x0 x1 x2
    push_cast at k1
    rcases le_total 0 (2 ^ 16 * (om R g0 + om R g1) - (P.an : ℝ)) with s | s
    · rw [max_eq_right s]; linarith
    · rw [max_eq_left s]; linarith

theorem x2_ok (G : BoxK.Good c0 m l d L) {I0 I1 I2 a0 E0 a1 E1 a2 E2 M : ℕ} (b0 : I0 < 16777216) (b1 : I1 < 16777216) (b2 : I2 < 16777216) (h : BoxK.f2 P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true) :
    FBx c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false false true I0 I1 I2 ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t x0 x1 x2
  obtain ⟨h0, h1⟩ := fx_ok (w1 := false) (w2 := true) h
  have k0 := xfc_le G b0 b1 b2 h0 t x0 x1 x2
  simp only [if_true, if_false, Bool.false_eq_true, Int.cast_natCast]
  push_cast
  rcases h1 with e | h1
  · rw [e, Nat.cast_zero]; linarith
  · have k1 := xfk_le G b0 b1 b2 (h1.2.1 rfl) t x0 x1 x2
    push_cast at k1
    rcases le_total 0 (2 ^ 16 * (om R g1 + om R g2) - (P.an : ℝ)) with s | s
    · rw [max_eq_right s]; linarith
    · rw [max_eq_left s]; linarith

theorem x4_ok (G : BoxK.Good c0 m l d L) {I0 I1 I2 a0 E0 a1 E1 a2 E2 M : ℕ} (b0 : I0 < 16777216) (b1 : I1 < 16777216) (b2 : I2 < 16777216) (h : BoxK.f4 P L I0 I1 I2 a0 E0 a1 E1 a2 E2 M = true) :
    FBx c0 P.e P.an (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) false true true I0 I1 I2 ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 t x0 x1 x2
  obtain ⟨h0, h1⟩ := fx_ok (w1 := true) (w2 := true) h
  have k0 := xfc_le G b0 b1 b2 h0 t x0 x1 x2
  simp only [if_true, if_false, Bool.false_eq_true, Int.cast_natCast]
  push_cast
  rcases h1 with e | h1
  · rw [e, Nat.cast_zero]; linarith
  · have k1 := xfk_le G b0 b1 b2 (h1.1 rfl) t x0 x1 x2
    have k2 := xfk_le G b0 b1 b2 (h1.2.1 rfl) t x0 x1 x2
    have k3 := xfk_le G b0 b1 b2 (h1.2.2 rfl rfl) t x0 x1 x2
    push_cast at k1 k2 k3
    rcases le_total 0 (2 ^ 16 * (om R g0 + om R g1) - (P.an : ℝ)) with s | s <;> rcases le_total 0 (2 ^ 16 * (om R g1 + om R g2) - (P.an : ℝ)) with s' | s' <;>
      simp only [max_eq_right s, max_eq_right s', max_eq_left s, max_eq_left s'] <;> linarith

/-! ### Boxes -/
theorem fld_eq (Z p : ℕ) : fld Z p = Z / 2 ^ (24 * p) % 16777216 := by
  show (Z >>> (24 * p)) &&& (2 ^ 24 - 1) = _
  rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]
theorem fld_lt (Z p : ℕ) : fld Z p < 16777216 := by rw [fld_eq]; exact Nat.mod_lt _ (by norm_num)
/-- the edges with the coordinates `X` lie in the box `Z` -/
def InZ (K Z : ℕ) (X : ℕ → ℝ) : Prop := ∀ p < K, InF (fld Z p) (X p)

/-- a number as the fields below `p`, the field `p`, the fields above `p` -/
theorem parts (Z p : ℕ) : Z = Z % 2 ^ (24 * p) + 2 ^ (24 * p) * (fld Z p + 16777216 * (Z / 2 ^ (24 * p) / 16777216)) := by
  rw [fld_eq, Nat.mod_add_div, Nat.mod_add_div]
theorem fld_self {A F B p : ℕ} (hA : A < 2 ^ (24 * p)) (hF : F < 16777216) : fld (A + 2 ^ (24 * p) * (F + 16777216 * B)) p = F := by
  rw [fld_eq, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hF]
theorem fld_other {A F F' B p q : ℕ} (hA : A < 2 ^ (24 * p)) (hF : F < 16777216) (hF' : F' < 16777216) (h : q ≠ p) :
    fld (A + 2 ^ (24 * p) * (F + 16777216 * B)) q = fld (A + 2 ^ (24 * p) * (F' + 16777216 * B)) q := by
  have low (hq : q < p) (X : ℕ) : fld (A + 2 ^ (24 * p) * X) q = A / 2 ^ (24 * q) % 16777216 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hq
    rw [fld_eq, show 2 ^ (24 * (q + r + 1)) * X = 2 ^ (24 * q) * (16777216 * (2 ^ (24 * r) * X)) by
      rw [show 24 * (q + r + 1) = 24 * q + 24 + 24 * r by ring, pow_add, pow_add]; norm_num; ring, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mul_mod_self_left]
  have high (hq : p < q) {F : ℕ} (hF : F < 16777216) : fld (A + 2 ^ (24 * p) * (F + 16777216 * B)) q = B / 2 ^ (24 * (q - p - 1)) % 16777216 := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt hq
    rw [fld_eq, show 24 * (p + r + 1) = 24 * p + (24 + 24 * r) by ring, pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add,
      pow_add, ← Nat.div_div_eq_div_mul, show (2 : ℕ) ^ 24 = 16777216 by norm_num, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hF, Nat.zero_add, show p + r + 1 - p - 1 = r by omega]
  rcases Nat.lt_or_gt_of_ne h with c | c
  · rw [low c, low c]
  · rw [high c hF, high c hF']

theorem cutH_ok {K Z p c : ℕ} {X : ℕ → ℝ} (h : InZ K Z X) (hx : 1024 * X p ≤ c) : InZ K (cutH Z p c) X := by
  have hf := fld_lt Z p
  have e : cutH Z p c = Z % 2 ^ (24 * p) + 2 ^ (24 * p) * ((fld Z p - (fld Z p / 4096 - c) * 4096) + 16777216 * (Z / 2 ^ (24 * p) / 16777216)) := by
    unfold cutH
    rw [fast_force]
    have a : Nat.land (Nat.shiftRight Z (Nat.add (Nat.mul 24 p) 12)) 4095 = fld Z p / 4096 := by
      show (Z >>> (24 * p + 12)) &&& (2 ^ 12 - 1) = _
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, fld_eq, pow_add, ← Nat.div_div_eq_div_mul]; norm_num; omega
    rw [a]
    show Z - (fld Z p / 4096 - c) <<< (24 * p + 12) = _
    rw [Nat.shiftLeft_eq, pow_add]
    have pz := parts Z p
    generalize fld Z p = F at *
    conv_lhs => rw [pz]
    generalize Z / 2 ^ (24 * p) / 16777216 = B at *
    clear pz
    have : (F / 4096 - c) * 4096 ≤ F := by omega
    obtain ⟨y, hy⟩ := Nat.exists_eq_add_of_le this
    rw [show (F / 4096 - c) * (2 ^ (24 * p) * 2 ^ 12) = 2 ^ (24 * p) * ((F / 4096 - c) * 4096) by norm_num; ring]
    generalize (F / 4096 - c) * 4096 = z at *
    subst hy
    rw [Nat.add_sub_cancel_left, show 2 ^ (24 * p) * (z + y + 16777216 * B) = 2 ^ (24 * p) * z + 2 ^ (24 * p) * (y + 16777216 * B) by ring]
    omega
  have hA : Z % 2 ^ (24 * p) < 2 ^ (24 * p) := Nat.mod_lt _ (Nat.two_pow_pos _)
  intro q hq
  by_cases c' : q = p
  · subst c'
    rw [e, fld_self hA (by omega)]
    obtain ⟨h1, h2⟩ := h q hq
    refine ⟨?_, ?_⟩
    · rwa [show (fld Z q - (fld Z q / 4096 - c) * 4096) % 4096 = fld Z q % 4096 by omega]
    · by_cases k : fld Z q / 4096 ≤ c
      · rwa [show (fld Z q - (fld Z q / 4096 - c) * 4096) / 4096 = fld Z q / 4096 by omega]
      · right; rwa [show (fld Z q - (fld Z q / 4096 - c) * 4096) / 4096 = c by omega]
  · rw [e, fld_other hA (by omega) hf c', ← parts Z p]
    exact h q hq

theorem cutL_ok {K Z p c : ℕ} {X : ℕ → ℝ} (h : InZ K Z X) (hc : c ≤ 4095) (hx : (c : ℝ) ≤ 1024 * X p) : InZ K (cutL Z p c) X := by
  have hf := fld_lt Z p
  have e : cutL Z p c = Z % 2 ^ (24 * p) + 2 ^ (24 * p) * ((fld Z p + (c - fld Z p % 4096)) + 16777216 * (Z / 2 ^ (24 * p) / 16777216)) := by
    unfold cutL
    rw [fast_force]
    have a : Nat.land (Nat.shiftRight Z (Nat.mul 24 p)) 4095 = fld Z p % 4096 := by
      show (Z >>> (24 * p)) &&& (2 ^ 12 - 1) = _
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, fld_eq]; norm_num
    rw [a]
    show Z + (c - fld Z p % 4096) <<< (24 * p) = _
    rw [Nat.shiftLeft_eq]
    conv_lhs => rw [parts Z p]
    rw [fld_self (Nat.mod_lt _ (Nat.two_pow_pos _)) hf]
    ring
  have hA : Z % 2 ^ (24 * p) < 2 ^ (24 * p) := Nat.mod_lt _ (Nat.two_pow_pos _)
  intro q hq
  by_cases c' : q = p
  · subst c'
    rw [e, fld_self hA (by omega)]
    obtain ⟨h1, h2⟩ := h q hq
    refine ⟨?_, ?_⟩
    · by_cases k : c ≤ fld Z q % 4096
      · rwa [show (fld Z q + (c - fld Z q % 4096)) % 4096 = fld Z q % 4096 by omega]
      · rwa [show (fld Z q + (c - fld Z q % 4096)) % 4096 = c by omega]
    · rwa [show (fld Z q + (c - fld Z q % 4096)) / 4096 = fld Z q / 4096 by omega]
  · rw [e, fld_other hA (by omega) hf c', ← parts Z p]
    exact h q hq

/-- **A tree is a distinction of cases** -/
theorem tree_ok {α : Type} {f : α → ℕ → Bool} {K : ℕ} {X : ℕ → ℝ} {G : Prop} (hf : ∀ a Z, f a Z = true → InZ K Z X → G) : ∀ (t : Tr α) (Z : ℕ), trOK f t Z = true → InZ K Z X → G
  | .lf a, Z, h, i => hf a Z h i
  | .nd p c a b, Z, h, i => by
    have h : and2 (Nat.ble c 4095) (and2 (force (cutH Z p c) (trOK f a)) (force (cutL Z p c) (trOK f b))) = true := h
    simp only [fast_force, and2_iff] at h
    obtain ⟨h0, h1, h2⟩ := h
    rcases le_total (1024 * X p) c with x | x
    · exact tree_ok hf a _ h1 (cutH_ok i x)
    · exact tree_ok hf b _ h2 (cutL_ok i (Nat.le_of_ble_eq_true h0) x)

theorem full_ok {X : ℕ → ℝ} : ∀ K, (∀ p < K, 0 ≤ X p) → InZ K (full K) X := by
  have key : ∀ K p, p < K → fld (full K) p = 12582912 := by
    intro K
    induction K with
    | zero => intro p hp; omega
    | succ K ih =>
      intro p hp
      have e : full (K + 1) = full K * 16777216 + 12582912 := rfl
      rw [fld_eq, e]
      cases p with
      | zero => norm_num
      | succ p =>
        rw [show 24 * (p + 1) = 24 + 24 * p by ring, pow_add, ← Nat.div_div_eq_div_mul, show (full K * 16777216 + 12582912) / 2 ^ 24 = full K by norm_num; omega, ← fld_eq]
        exact ih p (by omega)
  intro K h p hp
  rw [key K p hp]
  refine ⟨?_, .inl (by norm_num)⟩
  have := h p hp
  norm_num; linarith

variable {nv : ℕ} {T : Atlas nv} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V}

/-! ### One star -/
/-- the coordinates of the edges of a star at the places of a box -/
def XS (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (v u : Fin nv) (p : ℕ) : ℝ :=
  if p % 16 = 0 then xx c0 R g v (lk T v u (p / 16)) else xx c0 R g (lk T v u (p / 16)) (lk T v u (p / 16 + 1))

theorem ls_ok (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {n s : ℕ} {r : BoxK.Ls} {Z : ℕ} (h : BoxK.lsOK P L n s r Z = true) {v u : Fin nv}
    (e : T.edge v u) (hv : (T.nbr v).card = n + 4) (hZ : InZ (16 * (n + 4)) Z (XS T c0 R g v u)) : (s : ℝ) ≤ st T (pc T c0 R g P) v := by
  unfold BoxK.lsOK at h
  simp only [fast_force] at h
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨a, h, ea⟩ := wt_ok h
  obtain ⟨o, h, eo⟩ := wt_ok h
  obtain ⟨hF, k⟩ := and2_iff.mp h
  rw [z0_eq, add_zero] at ea
  rw [z0_eq, zero_add] at eo
  have h0 : lng r.M = n + 4 := Nat.eq_of_beq_eq_true h0
  have hF := all_iff.mp hF
  have hF : ∀ i < n + 4, _ := hF
  have E0 (i : ℕ) (hi : i < n + 4) : InF (fld Z (16 * i)) (xx c0 R g v (lk T v u i)) := by
    have := hZ (16 * i) (by omega)
    unfold XS at this
    rwa [if_pos (by omega), show 16 * i / 16 = i by omega] at this
  have E1 (i : ℕ) (hi : i < n + 4) : InF (fld Z (16 * i + 1)) (xx c0 R g (lk T v u i) (lk T v u (i + 1))) := by
    have := hZ (16 * i + 1) (by omega)
    unfold XS at this
    rwa [if_neg (by omega), show (16 * i + 1) / 16 = i by omega] at this
  have E2 (i : ℕ) (hi : i < n + 4) : InF (fld Z (16 * ((i + 1) % (n + 4)))) (xx c0 R g (lk T v u (i + 1)) v) := by
    have := E0 ((i + 1) % (n + 4)) (Nat.mod_lt _ (by omega))
    rw [← hv, ← lk_mod H.r e, ← H.xr (lk_edge H.r e _)] at this
    rwa [hv] at this
  have key : ∀ i < n + 4, LF T c0 R g P.S P.q P.b P.e P.an (mark T) v (lk T v u i) (lk T v u (i + 1)) ((r.m : ℤ) - 1048576) 0 ((r.m : ℤ) - 1048576) (ed (nth r.W (i % (n + 4)))) (0, (P.q : ℤ), 0)
      (Ed.rev (ed (nth r.W ((i + 1) % (n + 4))))) false true true ((nth r.M i : ℤ) - 1099511627776) := by
    intro i hi
    have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) (hF i hi)
    rw [sd_eq ea, sd_eq eo, sd_eq ea, ed_rv, ed_bd hq] at f
    rw [Nat.mod_eq_of_lt hi]
    exact H.face_box (lk_tri H.r e i) f (E0 i hi) (E1 i hi) (E2 i hi)
  have := H.L_box (b := P.b) (an := P.an) e hv (W := fun i => ed (nth r.W (i % (n + 4)))) (M := fun i => (nth r.M i : ℤ) - 1099511627776) (by simp only [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ed0 _) key
  have k := score_ok k
  have hm : mark T v = if n + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hv]
  rw [hm, lw_eq'] at this
  refine le_trans (k.trans (le_of_eq ?_)) this
  have e2 : ((Nat.add n 4 : ℕ) : ℝ) = n + 4 := by show ((n + 4 : ℕ) : ℝ) = _; push_cast; ring
  rw [e2, sumL_eq, h0]; push_cast
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- **One star** -/
theorem star_box (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {n s : ℕ} {t : Tr BoxK.Ls} (h : BoxK.starOK P L n s t = true) {v : Fin nv}
    (hv : (T.nbr v).card = n + 4) : (s : ℝ) ≤ st T (pc T c0 R g P) v := by
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by omega)
  have e := mem_nbr.mp hu
  unfold BoxK.starOK at h
  rw [fast_force] at h
  refine tree_ok (K := 16 * (n + 4)) (X := XS T c0 R g v u) (fun a Z h i => ls_ok G hq H h e hv i) t _ h (full_ok _ fun p _ => ?_)
  unfold XS; split_ifs
  · exact H.x0 (lk_edge H.r e _)
  · exact H.x0 (lk_tri H.r e _).uy

/-! ### Two adjacent stars -/
/-- the coordinates of the edges of two adjacent stars at the places of a box -/
def XP (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (v x : Fin nv) (p : ℕ) : ℝ :=
  if p = 0 then xx c0 R g v x else if p % 4 = 1 then xx c0 R g v (lk T v x (p / 4 + 1)) else if p % 4 = 2 then xx c0 R g x (lk T x v (p / 4 + 1))
  else if p % 4 = 3 then xx c0 R g (lk T v x (p / 4 + 1)) (lk T v x (p / 4 + 1 + 1)) else xx c0 R g (lk T x v (p / 4 - 1 + 1)) (lk T x v (p / 4 - 1 + 1 + 1))

theorem lp_ok (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {n k' s : ℕ} {r : BoxK.Lp} {Z : ℕ} (h : BoxK.lpOK P L n k' s r Z = true) {v x : Fin nv}
    (e : T.edge v x) (hv : (T.nbr v).card = n + 4) (hx : (T.nbr x).card = k' + 4) (hZ : InZ (4 * (n + k') + 32) Z (XP T c0 R g v x)) : (s : ℝ) ≤ Ds T (pc T c0 R g P) v x := by
  unfold BoxK.lpOK at h
  obtain ⟨a, h, ea⟩ := wt_ok h
  obtain ⟨c, h, ec⟩ := wt_ok h
  obtain ⟨y, h, ey⟩ := wt_ok h
  obtain ⟨o, h, eo⟩ := wt_ok h
  simp only [fast_force, and2_iff, all_iff] at h
  obtain ⟨h0, h1, h2, h3, ⟨l1, l2⟩, k⟩ := h
  rw [z0_eq, add_zero] at ea ec
  rw [z0_eq, zero_add] at eo
  have e' := H.r.rev e
  have l1 : lng r.MV = n + 2 := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MU = k' + 2 := Nat.eq_of_beq_eq_true l2
  have la : lk T x v (k' + 3) = lk T v x 1 := by have := lk_last H.r e; rwa [hx] at this
  have lb : lk T v x (n + 3) = lk T x v 1 := by have := lk_last H.r e'; rwa [hv] at this
  have la' : lk T x v (k' + 3 + 1) = v := by have := lk_card0 H.r e'; rwa [hx] at this
  have lb' : lk T v x (n + 3 + 1) = x := by have := lk_card0 H.r e; rwa [hv] at this
  have E0 : InF (fld Z 0) (xx c0 R g v x) := by have := hZ 0 (by omega); unfold XP at this; rwa [if_pos rfl] at this
  have EV (i : ℕ) (hi : i < n + 3) : InF (fld Z (4 * i + 1)) (xx c0 R g v (lk T v x (i + 1))) := by
    have := hZ (4 * i + 1) (by omega); unfold XP at this
    rwa [if_neg (by omega), if_pos (by omega), show (4 * i + 1) / 4 = i by omega] at this
  have EU (i : ℕ) (hi : i < k' + 3) : InF (fld Z (4 * i + 2)) (xx c0 R g x (lk T x v (i + 1))) := by
    have := hZ (4 * i + 2) (by omega); unfold XP at this
    rwa [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * i + 2) / 4 = i by omega] at this
  have OV (i : ℕ) (hi : i < n + 3) : InF (fld Z (4 * i + 3)) (xx c0 R g (lk T v x (i + 1)) (lk T v x (i + 1 + 1))) := by
    have := hZ (4 * i + 3) (by omega); unfold XP at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), show (4 * i + 3) / 4 = i by omega] at this
  have OU (i : ℕ) (hi : i < k' + 3) : InF (fld Z (4 * i + 4)) (xx c0 R g (lk T x v (i + 1)) (lk T x v (i + 1 + 1))) := by
    have := hZ (4 * i + 4) (by omega); unfold XP at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), show (4 * i + 4) / 4 - 1 = i by omega] at this
  have t0 := lk_tri H.r e' (k' + 3)
  have t1 := lk_tri H.r e (n + 3)
  rw [la'] at t0; rw [lb'] at t1
  have h0 := x1_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h0
  have h1 := x1_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h1
  rw [sd_eq ec, sd_eq ea, sd_eq ey, ed_rv] at h0
  rw [sd_eq ea, sd_eq ec, sd_eq ey, ed_rv, ed_rv] at h1
  have g0 := H.face_box (b := P.b) (an := P.an) t0 h0 (EU (k' + 2) (by omega)) (by rw [la, H.xr (lk_edge H.r e 1)]; exact EV 0 (by omega)) E0
  have g1 := H.face_box (b := P.b) (an := P.an) t1 h1 (EV (n + 2) (by omega)) (by rw [lb, H.xr (lk_edge H.r e' 1)]; exact EU 0 (by omega)) (by rw [H.xr e]; exact E0)
  have := H.D_box (b := P.b) (an := P.an) e (n := n + 2) (k := k' + 2) hv hx (m0 := (r.m0 : ℤ) - 1048576) (m1 := (r.m1 : ℤ) - 1048576) (E := ed r.E)
    (V := fun i => ed (nth r.V (i - 1))) (U := fun i => ed (nth r.U (i - 1))) (M0 := (r.M0 : ℤ) - 1099511627776) (M1 := (r.M1 : ℤ) - 1099511627776)
    (MV := fun i => (nth r.MV (i - 1) : ℤ) - 1099511627776) (MU := fun i => (nth r.MU (i - 1) : ℤ) - 1099511627776)
    (ed0 _) (fun _ _ _ => ed0 _) (fun _ _ _ => ed0 _) g0 g1
    (fun i i1 i2 => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' i1
      have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) (h2 j (by show j < n + 2; omega))
      rw [sd_eq ea, sd_eq eo, sd_eq ea, ed_rv, ed_bd hq] at f
      exact H.face_box (lk_tri H.r e (j + 1)) f (EV j (by omega)) (OV j (by omega)) (by rw [H.xr (lk_edge H.r e _)]; exact EV (j + 1) (by omega)))
    (fun i i1 i2 => by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' i1
      have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) (h3 j (by show j < k' + 2; omega))
      rw [sd_eq ec, sd_eq eo, sd_eq ec, ed_rv, ed_bd hq] at f
      exact H.face_box (lk_tri H.r e' (j + 1)) f (EU j (by omega)) (OU j (by omega)) (by rw [H.xr (lk_edge H.r e' _)]; exact EU (j + 1) (by omega)))
  have k := score_ok k
  have hm : mark T v = if n + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hv]
  have hn : mark T x = if k' + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hx]
  rw [hm, hn, show n + 2 + 2 = n + 4 by ring, show k' + 2 + 2 = k' + 4 by ring, lw_eq', lw_eq'] at this
  refine le_trans (k.trans (le_of_eq ?_)) this
  have s1 : (((sumL r.MV : ℕ)) : ℝ) = ∑ i ∈ range (n + 2), (nth r.MV i : ℝ) := by rw [sumL_eq, l1]; push_cast; rfl
  have s2 : (((sumL r.MU : ℕ)) : ℝ) = ∑ i ∈ range (k' + 2), (nth r.MU i : ℝ) := by rw [sumL_eq, l2]; push_cast; rfl
  have e1 : ((Nat.add (Nat.add r.M0 r.M1) (Nat.add (sumL r.MV) (sumL r.MU)) : ℕ) : ℝ) = r.M0 + r.M1 + (sumL r.MV + sumL r.MU) := by
    show ((r.M0 + r.M1 + (sumL r.MV + sumL r.MU) : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add (Nat.add n k') 6 : ℕ) : ℝ) = n + k' + 6 := by show ((n + k' + 6 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add r.m0 r.m1 : ℕ) : ℝ) = r.m0 + r.m1 := by show ((r.m0 + r.m1 : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (low n) (low k') : ℕ) : ℝ) = low n + low k' := by show ((low n + low k' : ℕ) : ℝ) = _; push_cast; ring
  have e5 : ((Nat.add (lowd n) (lowd k') : ℕ) : ℝ) = lowd n + lowd k' := by show ((lowd n + lowd k' : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4, e5, s1, s2]
  push_cast
  simp only [Nat.add_sub_cancel_left, sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  push_cast; ring

/-- **Two adjacent stars** -/
theorem pair_box (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {n k s : ℕ} {t : Tr BoxK.Lp} (h : BoxK.pairOK P L n k s t = true) {v x : Fin nv}
    (e : T.edge v x) (hv : (T.nbr v).card = n + 4) (hx : (T.nbr x).card = k + 4) : (s : ℝ) ≤ Ds T (pc T c0 R g P) v x := by
  unfold BoxK.pairOK at h
  rw [fast_force] at h
  refine tree_ok (K := 4 * (n + k) + 32) (X := XP T c0 R g v x) (fun a Z h i => lp_ok G hq H h e hv hx i) t _ h (full_ok _ fun p _ => ?_)
  have e' := H.r.rev e
  unfold XP; split_ifs
  · exact H.x0 e
  · exact H.x0 (lk_edge H.r e _)
  · exact H.x0 (lk_edge H.r e' _)
  · exact H.x0 (lk_tri H.r e _).uy
  · exact H.x0 (lk_tri H.r e' _).uy

/-! ### A star with its second ring -/
/-- the coordinates of the edges of a star with its second ring at the places of a box -/
def XR (T : Atlas nv) (c0 : ℝ) (R g : Fin nv → Fin nv → ℝ) (v u : Fin nv) (p : ℕ) : ℝ :=
  if p % 16 = 0 then xx c0 R g v (lk T v u (p / 16)) else if p % 16 = 1 then xx c0 R g (lk T v u (p / 16)) (lk T v u (p / 16 + 1))
  else if p % 16 < 9 then xx c0 R g (lk T v u (p / 16)) (lk T (lk T v u (p / 16)) v (p % 16))
  else xx c0 R g (lk T (lk T v u (p / 16)) v (p % 16 - 7)) (lk T (lk T v u (p / 16)) v (p % 16 - 7 + 1))

theorem lr_ok {d' : List ℕ} (G : BoxK.Good c0 m l d' L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {w : List ℕ} {s : ℕ} {r : BoxK.Lr} {Z : ℕ} (h : BoxK.lrOK P L w s r Z = true) {v u : Fin nv}
    (e : T.edge v u) (hw : Word T v u w) (w6 : ∀ i < w.length, nth w i ≤ 6) (hZ : InZ (16 * w.length) Z (XR T c0 R g v u)) : (s : ℝ) ≤ Rs T (pc T c0 R g P) v := by
  obtain ⟨hd, hw⟩ := hw
  unfold BoxK.lrOK at h
  simp only [fast_force, and2_iff, all_iff, lenLL] at h
  rw [← hd] at w6 hZ
  rw [len_eq w, ← hd] at h
  set d := (T.nbr v).card with hdd
  obtain ⟨⟨d4, l1, l2, l3, l4⟩, hF, k⟩ := h
  have d4 : 4 ≤ d := Nat.le_of_ble_eq_true d4
  have l1 : lng r.m = d := Nat.eq_of_beq_eq_true l1
  have l2 : lng r.MC = d := Nat.eq_of_beq_eq_true l2
  have l3 : lng r.MO = d := Nat.eq_of_beq_eq_true l3
  have l4 : r.MF.length = d := Nat.eq_of_beq_eq_true l4
  have lw' : lng w = d := by rw [len_eq, hd]
  have hn (i : ℕ) : (T.nbr (lk T v u i)).card = nth w (i % d) + 4 := by
    rw [lk_mod H.r e i, nth_eq]; exact hw _ (by rw [← hd]; exact Nat.mod_lt _ (by omega))
  have F (i : ℕ) (hi : i < d) := hF i hi
  have md (i : ℕ) (hi : i < d) : i % d = i := Nat.mod_eq_of_lt hi
  -- the edges of the box
  have E0 (i : ℕ) (hi : i < d) : InF (fld Z (16 * i)) (xx c0 R g v (lk T v u i)) := by
    have := hZ (16 * i) (by omega); unfold XR at this
    rwa [if_pos (by omega), show 16 * i / 16 = i by omega] at this
  have E1 (i : ℕ) (hi : i < d) : InF (fld Z (16 * i + 1)) (xx c0 R g (lk T v u i) (lk T v u (i + 1))) := by
    have := hZ (16 * i + 1) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_pos (by omega), show (16 * i + 1) / 16 = i by omega] at this
  have E2 (i j : ℕ) (hi : i < d) (hj : j ≤ 6) : InF (fld Z (16 * i + (2 + j))) (xx c0 R g (lk T v u i) (lk T (lk T v u i) v (2 + j))) := by
    have := hZ (16 * i + (2 + j)) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_neg (by omega), if_pos (by omega), show (16 * i + (2 + j)) / 16 = i by omega, show (16 * i + (2 + j)) % 16 = 2 + j by omega] at this
  have E3 (i j : ℕ) (hi : i < d) (hj : j < 6) : InF (fld Z (16 * i + (9 + j))) (xx c0 R g (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1))) := by
    have := hZ (16 * i + (9 + j)) (by omega); unfold XR at this
    rwa [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (16 * i + (9 + j)) / 16 = i by omega, show (16 * i + (9 + j)) % 16 - 7 = 2 + j by omega] at this
  have E4 (i : ℕ) (hi : i < d) : InF (fld Z (16 * ((i + 1) % d))) (xx c0 R g (lk T v u (i + 1)) v) := by
    have := E0 ((i + 1) % d) (Nat.mod_lt _ (by omega))
    rwa [← lk_mod H.r e, ← H.xr (lk_edge H.r e _)] at this
  have key : ∀ i < d, LF T c0 R g P.S P.q P.b P.e P.an (mark T) v (lk T v u i) (lk T v u (i + 1)) (((r.m0 : ℤ) - 1048576) + ((nth r.m (i % d) : ℤ) - 1048576))
        (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576)) (((r.m0 : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576))
        (ed (nth r.W (i % d))) (ed (nth r.Z (i % d))) (Ed.rev (ed (nth r.W ((i + 1) % d)))) false false false ((nth r.MC (i % d) : ℤ) - 1099511627776)
      ∧ LF T c0 R g P.S P.q P.b P.e P.an (mark T) (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (nth w (i % d) + 2))
        (((nth r.m (i % d) : ℤ) - 1048576) + ((nth r.m ((i + 1) % d) : ℤ) - 1048576)) ((nth r.m (i % d) : ℤ) - 1048576) ((nth r.m ((i + 1) % d) : ℤ) - 1048576)
        (Ed.rev (ed (nth r.Z (i % d)))) (ed (nth (nthL r.U (i % d)) (nth w (i % d)))) (Ed.rev (ed (nth (nthL r.U ((i + 1) % d)) 0))) false false true ((nth r.MO (i % d) : ℤ) - 1099511627776)
      ∧ lng (nthL r.MF (i % d)) = nth w (i % d)
      ∧ ∀ j < nth w (i % d), LF T c0 R g P.S P.q P.b P.e P.an (mark T) (lk T v u i) (lk T (lk T v u i) v (2 + j)) (lk T (lk T v u i) v (2 + j + 1))
        ((nth r.m (i % d) : ℤ) - 1048576) 0 ((nth r.m (i % d) : ℤ) - 1048576) (ed (nth (nthL r.U (i % d)) j)) (0, (P.q : ℤ), 0) (Ed.rev (ed (nth (nthL r.U (i % d)) (j + 1))))
        false true true ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776) := by
    intro i hi
    have h := F i hi
    unfold BoxK.ringFace at h
    simp only [fast_force] at h
    rw [show Nat.mod (Nat.add i 1) d = (i + 1) % d from rfl] at h
    obtain ⟨a0, h, e0⟩ := wt_ok h
    obtain ⟨a1, h, e1⟩ := wt_ok h
    obtain ⟨a2, h, e2⟩ := wt_ok h
    obtain ⟨ax, h, ex⟩ := wt_ok h
    obtain ⟨ay, h, ey⟩ := wt_ok h
    obtain ⟨o, h, eo⟩ := wt_ok h
    simp only [and2_iff, all_iff] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    rw [z0_eq, add_zero] at ex ey
    rw [z0_eq, zero_add] at eo
    have w6 := w6 i hi
    have hni := hn i
    rw [md i hi] at hni ⊢
    -- the vertex opposite to the centre
    have xe := lk_edge H.r e i
    have e' := H.r.rev xe
    have last : lk T (lk T v u i) v (nth w i + 3) = lk T v u (i + 1) := by
      have := lk_last H.r xe
      rw [hni, lk_succ, lk_zero, show nth w i + 4 - 1 = nth w i + 3 by omega, ← lk_succ] at this
      exact this
    have one : lk T (lk T v u (i + 1)) v 1 = lk T v u i := by
      have := lk_one H.r xe
      rw [show T.turn v (lk T v u i) = lk T v u (i + 1) from (lk_succ i).symm] at this; exact this
    have tO : T.Tri (lk T v u (i + 1)) (lk T v u i) (lk T (lk T v u i) v (nth w i + 2)) := by
      have := lk_tri H.r e' (nth w i + 2)
      rw [show lk T (lk T v u i) v (nth w i + 2 + 1) = lk T v u (i + 1) from last] at this
      exact this.rot.rot
    have two : lk T (lk T v u (i + 1)) v 2 = lk T (lk T v u i) v (nth w i + 2) := by
      show lk T (lk T v u (i + 1)) v (1 + 1) = _
      rw [lk_succ, one]; exact tO.a.next
    have E5 : InF (fld Z (16 * ((i + 1) % d) + 2)) (xx c0 R g (lk T (lk T v u i) v (nth w i + 2)) (lk T v u (i + 1))) := by
      have := E2 ((i + 1) % d) 0 (Nat.mod_lt _ (by omega)) (by omega)
      rw [← lk_mod H.r e] at this
      rw [← two, H.xr (lk_edge H.r (H.r.rev (lk_edge H.r e (i + 1))) 2)]
      exact this
    refine ⟨?_, ?_, Nat.eq_of_beq_eq_true h3, fun j hj => ?_⟩
    · have f := x0_ok (P := P) G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h1
      rw [sd_eq e0, sd_eq e1, sd_eq e2, ed_rv] at f
      exact H.face_box (lk_tri H.r e i) f (E0 i hi) (E1 i hi) (E4 i hi)
    · have f := x2_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) h2
      rw [sd_eq e1, sd_eq ex, sd_eq ey, ed_rv, ed_rv] at f
      exact H.face_box tO f (by rw [H.xr (lk_tri H.r e i).uy]; exact E1 i hi) (by
          have := E2 i (nth w i) hi w6
          show InF (fld Z (16 * i + (2 + nth w i))) _
          rwa [Nat.add_comm 2 (nth w i)] at this ⊢) E5
    · have f := x4_ok G (fld_lt _ _) (fld_lt _ _) (fld_lt _ _) (h4 j hj)
      rw [sd_eq ex, sd_eq eo, sd_eq ex, ed_rv, ed_bd hq] at f
      exact H.face_box (lk_tri H.r e' (2 + j)) f (E2 i j hi (by omega)) (E3 i j hi (by omega))
        (by
          rw [H.xr (lk_edge H.r e' _)]
          have := E2 i (j + 1) hi (by omega)
          show InF (fld Z (16 * i + (3 + j))) _
          rwa [show 3 + j = 2 + (j + 1) by ring])
  have := H.R_box (b := P.b) (an := P.an) e hdd.symm (n := fun i => nth w (i % d)) hn (m0 := (r.m0 : ℤ) - 1048576) (m := fun i => (nth r.m (i % d) : ℤ) - 1048576)
    (W := fun i => ed (nth r.W (i % d))) (Z := fun i => ed (nth r.Z (i % d))) (U := fun i j => ed (nth (nthL r.U (i % d)) j))
    (MC := fun i => (nth r.MC (i % d) : ℤ) - 1099511627776) (MO := fun i => (nth r.MO (i % d) : ℤ) - 1099511627776)
    (MF := fun i j => (nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776)
    (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod]) (by simp only [Nat.mod_self, Nat.zero_mod])
    (fun _ _ => ed0 _) (fun _ _ => ed0 _) (fun _ _ _ _ => ed0 _) (fun i hi => (key i hi).1) (fun i hi => (key i hi).2.1) (fun i hi => (key i hi).2.2.2)
  refine le_trans ?_ this
  have k := score_ok k
  refine k.trans (le_of_eq ?_)
  have hm : mark T v = if (d - 4) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [← hdd, Nat.sub_add_cancel d4]
  have hm' (i : ℕ) : mark T (lk T v u i) = if nth w (i % d) + 4 ≤ 5 then 1 else 0 := by unfold mark; rw [hn i]
  have a1 : lw P.e P.an (mark T v) d = P.e * low (d - 4) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * lowd (d - 4) := by
    have := lw_eq' (P := P) (d - 4)
    rw [Nat.sub_add_cancel d4] at this
    rw [hm, Nat.sub_add_cancel d4]; exact this
  have a2 : ∑ i ∈ range d, lw P.e P.an (mark T (lk T v u i)) (nth w (i % d) + 4) = P.e * (cnt low w : ℕ) * (2 * (2 ^ 16 * Real.pi)) - P.e * P.an * (cnt lowd w : ℕ) := by
    rw [cnt_eq, cnt_eq, lw']
    push_cast
    rw [mul_sum, mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [hm', lw_eq', md i (mem_range.mp hi)]
  have a3 : ∑ i ∈ range d, (((nth r.m (i % d) : ℤ) - 1048576 : ℤ) : ℝ) = (sumL r.m : ℕ) - 1048576 * d := by
    rw [sumL_eq, l1]; push_cast
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun i hi => by rw [md i (mem_range.mp hi)]]; ring
  have a4 : ∑ i ∈ range d, (((P.b : ℤ) : ℝ) + ((nth r.MC (i % d) : ℤ) - 1099511627776 : ℤ) + (((P.b : ℤ) : ℝ) + ((nth r.MO (i % d) : ℤ) - 1099511627776 : ℤ))
      + ∑ j ∈ range (nth w (i % d)), (((P.b : ℤ) : ℝ) + ((nth (nthL r.MF (i % d)) j : ℤ) - 1099511627776 : ℤ)))
      = (2 * d + (sumL w : ℕ)) * (P.b - 1099511627776) + (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    rw [sumLL_eq, l4, sumL_eq w, lw', sumL_eq r.MC, l2, sumL_eq r.MO, l3]
    push_cast
    have t : ∀ i ∈ range d, ((P.b : ℝ) + ((nth r.MC (i % d) : ℝ) - 1099511627776) + ((P.b : ℝ) + ((nth r.MO (i % d) : ℝ) - 1099511627776))
        + ∑ j ∈ range (nth w (i % d)), ((P.b : ℝ) + ((nth (nthL r.MF (i % d)) j : ℝ) - 1099511627776)))
        = 2 * (P.b - 1099511627776) + nth w i * (P.b - 1099511627776) + nth r.MC i + nth r.MO i + (sumL (nthL r.MF i) : ℕ) := fun i hi => by
      have hi := mem_range.mp hi
      have := (key i hi).2.2.1
      rw [md i hi] at this ⊢
      rw [sumL_eq, this]
      push_cast
      rw [sum_add_distrib, sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    rw [sum_congr rfl t]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul]; ring
  rw [a1, a2, a3, a4]
  have e1 : ((Nat.add r.m0 (sumL r.m) : ℕ) : ℝ) = r.m0 + (sumL r.m : ℕ) := by show ((r.m0 + sumL r.m : ℕ) : ℝ) = _; push_cast; ring
  have e2 : ((Nat.add d 1 : ℕ) : ℝ) = d + 1 := by show ((d + 1 : ℕ) : ℝ) = _; push_cast; ring
  have e3 : ((Nat.add (Nat.add (sumL r.MC) (sumL r.MO)) (sumLL r.MF) : ℕ) : ℝ) = (sumL r.MC : ℕ) + (sumL r.MO : ℕ) + (sumLL r.MF : ℕ) := by
    show ((sumL r.MC + sumL r.MO + sumLL r.MF : ℕ) : ℝ) = _; push_cast; ring
  have e4 : ((Nat.add (Nat.mul 2 d) (sumL w) : ℕ) : ℝ) = 2 * d + (sumL w : ℕ) := by show ((2 * d + sumL w : ℕ) : ℝ) = _; push_cast; ring
  have e5 : ((Nat.add (low (Nat.sub d 4)) (cnt low w) : ℕ) : ℝ) = low (d - 4) + (cnt low w : ℕ) := by show ((low (d - 4) + cnt low w : ℕ) : ℝ) = _; push_cast; ring
  have e6 : ((Nat.add (lowd (Nat.sub d 4)) (cnt lowd w) : ℕ) : ℝ) = lowd (d - 4) + (cnt lowd w : ℕ) := by show ((lowd (d - 4) + cnt lowd w : ℕ) : ℝ) = _; push_cast; ring
  rw [e1, e2, e3, e4, e5, e6]
  push_cast; ring

/-- **A star with its second ring**, `w` the degrees of the neighbours minus 4 -/
theorem ring_box (G : BoxK.Good c0 m l d L) (hq : P.q < 65536) (H : Hyp T c0 Y R g P.q P.e (mark T)) {w : List ℕ} {s : ℕ} {t : Tr BoxK.Lr} (h : BoxK.ringOK P L w s t = true) {v u : Fin nv}
    (e : T.edge v u) (hw : Word T v u w) : (s : ℝ) ≤ Rs T (pc T c0 R g P) v := by
  unfold BoxK.ringOK at h
  simp only [fast_force, and2_iff, all_iff] at h
  obtain ⟨h6, h⟩ := h
  rw [len_eq] at h6 h
  refine tree_ok (K := 16 * w.length) (X := XR T c0 R g v u) (fun a Z h i => lr_ok G hq H h e hw (fun i hi => Nat.le_of_ble_eq_true (h6 i hi)) i) t _ h (full_ok _ fun p _ => ?_)
  have xe (i : ℕ) := H.r.rev (lk_edge H.r e i)
  unfold XR; split_ifs
  · exact H.x0 (lk_edge H.r e _)
  · exact H.x0 (lk_tri H.r e _).uy
  · exact H.x0 (lk_edge H.r (xe _) _)
  · exact H.x0 (lk_tri H.r (xe _) _).uy

end Tammes.Star
