import Tammes.FaceBoxK
import Tammes.StarTab
import Tammes.CertBlk

/-! # Box trees for stars: the tables and one face (worker B)

`Good c0 m l d L`: the blocks `L` contain all nodes of the table with the rows `l` (levels in lanes of 42 bits) and the interval tests of the rows `d` of the neighbours. `fc_ok`: an accepted
face is a `BoxBound`, a bound of three sides for all tiles whose sides lie in the three intervals. The interval test of a lane is that of worker F (`Tammes/CertBlk.lean`), the lanes are
those of worker E (`Tammes/StarTab.lean`). -/

noncomputable section
namespace Tammes.BoxK
open FaceK (force and2 nd)
open CertK (and2_iff fast_force Small Dil KF BoxBound idx idx_map keep_KF)
open CertK.Blk (rd cst fl an fl_lt kf_in)
open StarK (ofB ofB_add ofB_mul lane bit41 mg BkOk sv_pack val val_eq ed sum5 fE sv Bk nodes mem_nodes cT lvs lv0 lv1 lv2 lvs_eq lv0_eq lv1_eq lv2_eq)

/-- the nodes of the block `b` are `J` -/
structure BbOk (n : ℕ) (l d : List ℕ) (J : List (ℕ × ℕ × ℕ)) (b : Bb) : Prop where
  k : BkOk n l J b.k
  ra : b.ra = ofB (J.map fun x => rd (d.getD x.1 0) x.2.1)
  rb : b.rb = ofB (J.map fun x => rd (d.getD x.1 0) x.2.2)
  rc : b.rc = ofB (J.map fun x => rd (d.getD x.1 0) (n - 1 - x.2.1 - x.2.2))
  h : b.h35 = 34359738368 * b.k.one
  f : b.fu = 34359869440 * b.k.one
/-- everything about a table with `m` parts that is used -/
structure Good (c0 : ℝ) (m : ℕ) (l d : List ℕ) (L : List Bb) : Prop where
  cov : Grid.Cov c0 m l
  m0 : 0 < m
  sl : Small (m + 1) l
  dil : Dil (m + 1) l d
  bk : ∀ k i j, k < l.length → i + j < m + 1 → ∃ B ∈ L, ∃ J, BbOk (m + 1) l d J B ∧ (k, i, j) ∈ J

variable {c0 : ℝ} {m : ℕ} {l d : List ℕ}
/-! ### The interval test -/
theorem rl {f r i : ℕ} (hf : f < 16777216) : rd r i + cst f * 1 < 4398046511104 := by rw [mul_one]; exact lt_trans (fl_lt hf) (by norm_num)
/-- one more interval keeps the lane of a node that counts -/
theorem an_bit {n : ℕ} {J : List (ℕ × ℕ × ℕ)} {p : ℕ × ℕ × ℕ → ℕ} {R : ℕ} (S : R = ofB (J.map fun x => rd (d.getD x.1 0) (p x))) (H : Dil n l d) {o f q : ℕ}
    (ho : o = ofB (J.map fun _ => 1)) (hf : f < 16777216) {t : ℕ} (ht : t < J.length) (hk : (J[t]).1 < l.length) (hi : p J[t] < n) (K : KF l n (J[t]).1 (p J[t]) f) {b : ℕ}
    (hb : b = 17 ∨ b = 35) (hq : q.testBit (42 * t + b) = true) : (an f o R q).testBit (42 * t + b) = true := by
  unfold an
  cases Nat.beq f 12582912 with
  | true => exact hq
  | false =>
    show (Nat.land q (fl f o R)).testBit _ = true
    have e : fl f o R = ofB (J.map fun x => rd (d.getD x.1 0) (p x) + cst f * 1) := by
      show R + cst f * o = _
      rw [S, ho, ofB_mul, ofB_add]
    have := kf_in H hk hi hf K
    rw [show Nat.land q (fl f o R) = q &&& fl f o R from rfl, Nat.testBit_and, hq, e, lane (fun x _ => rl hf) ht (by omega), mul_one]
    rcases hb with rfl | rfl
    · rw [this.2.1]; rfl
    · rw [this.2.2]; rfl

/-- the highest bit of the lane of a node that counts for the three sides -/
theorem ins_bit {n : ℕ} {J : List (ℕ × ℕ × ℕ)} {B : Bb} (S : BbOk n l d J B) (H : Dil n l d) {f0 f1 f2 : ℕ} (h0 : f0 < 16777216) (h1 : f1 < 16777216) (h2 : f2 < 16777216)
    {t : ℕ} (ht : t < J.length) (K0 : KF l n (J[t]).1 (J[t]).2.1 f0) (K1 : KF l n (J[t]).1 (J[t]).2.2 f1) (K2 : KF l n (J[t]).1 (n - 1 - (J[t]).2.1 - (J[t]).2.2) f2) :
    (ins f0 f1 f2 B).testBit (42 * t + 41) = true := by
  have me := S.k.mem _ (List.getElem_mem ht)
  have fu (b : ℕ) (hb : b = 17 ∨ b = 35) : B.fu.testBit (42 * t + b) = true := by
    rw [S.f, S.k.one, ofB_mul, lane (fun x _ => by norm_num) ht (by omega)]
    rcases hb with rfl | rfl <;> decide
  have key (b : ℕ) (hb : b = 17 ∨ b = 35) : (an f0 B.k.one B.ra (an f1 B.k.one B.rb (an f2 B.k.one B.rc B.fu))).testBit (42 * t + b) = true :=
    an_bit S.ra H S.k.one h0 ht me.1 (by omega) K0 hb (an_bit S.rb H S.k.one h1 ht me.1 (by omega) K1 hb
      (an_bit S.rc H S.k.one h2 ht me.1 (by omega) K2 hb (fu b hb)))
  have hi : B.h35.testBit (42 * t + 35) = true := by
    rw [S.h, S.k.one, ofB_mul, lane (fun x _ => by norm_num) ht (by omega)]; decide
  show (((an f0 B.k.one B.ra (an f1 B.k.one B.rb (an f2 B.k.one B.rc B.fu)) &&& (an f0 B.k.one B.ra (an f1 B.k.one B.rb (an f2 B.k.one B.rc B.fu))) <<< 18) &&& B.h35) <<< 6).testBit _ = true
  rw [Nat.testBit_shiftLeft, show 42 * t + 41 - 6 = 42 * t + 35 by omega, Nat.testBit_and, Nat.testBit_and, hi, key 35 (.inr rfl), Nat.testBit_shiftLeft,
    show 42 * t + 35 - 18 = 42 * t + 17 by omega, key 17 (.inl rfl)]
  simp

variable {L : List Bb}
theorem loop_spec {g : Bk → ℕ} {f0 f1 f2 : ℕ} : ∀ {L : List Bb}, loop g f0 f1 f2 L = true → ∀ B ∈ L, g B.k &&& ins f0 f1 f2 B = 0
  | [], _, B, h => by simp at h
  | k :: L, h, B, hB => by
    have h : (Bool.rec (motive := fun _ => Bool) (and2 (Nat.beq (Nat.land (g k.k) (ins f0 f1 f2 k)) 0) (loop g f0 f1 f2 L)) (loop g f0 f1 f2 L) (Nat.beq (ins f0 f1 f2 k) 0) : Bool) = true := h
    rcases List.mem_cons.mp hB with rfl | hB
    · cases e : Nat.beq (ins f0 f1 f2 B) 0 with
      | true => rw [Nat.eq_of_beq_eq_true e]; exact Nat.and_zero _
      | false => rw [e] at h; exact Nat.eq_of_beq_eq_true (and2_iff.mp h).1
    · refine loop_spec ?_ B hB
      cases e : Nat.beq (ins f0 f1 f2 k) 0 with
      | true => rw [e] at h; exact h
      | false => rw [e] at h; exact (and2_iff.mp h).2

/-- **One face in a box** -/
theorem fc_ok (H : Good c0 m l d L) {f0 f1 f2 a0 E0 a1 E1 a2 E2 M : ℕ} (b0 : f0 < 16777216) (b1 : f1 < 16777216) (b2 : f2 < 16777216)
    (h : fc L f0 f1 f2 a0 E0 a1 E1 a2 E2 M = true) :
    BoxBound c0 f0 f1 f2 (-(a0 : ℤ), ed E0) (-(a1 : ℤ), ed E1) (-(a2 : ℤ), ed E2) ((M : ℤ) - 1099511627776) := by
  intro R g0 g1 g2 tl x0 x1 x2
  refine Grid.box H.cov H.m0 (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    (fun k hk i0 i1 i2 hi K0 K1 K2 => ?_) tl x0.bd x1.bd x2.bd
  have K0 := keep_KF K0
  have K1 := keep_KF K1
  have K2 := keep_KF K2
  have hr := mg hk
  unfold fc at h
  simp only [fast_force, and2_iff] at h
  unfold ed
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
  obtain ⟨⟨A, z⟩, T, h⟩ := h
  have A : sum5 a0 n0 q0 p0 m0 + (sum5 a1 n1 q1 p1 m1 + sum5 a2 n2 q2 p2 m2) < 2097152 := by simpa using A
  have T : 1099511627776 ≤ M + 262144 * (sum5 a0 n0 q0 p0 m0 + (sum5 a1 n1 q1 p1 m1 + sum5 a2 n2 q2 p2 m2)) := Nat.le_of_ble_eq_true T
  have z : p0 * m0 + (p1 * m1 + p2 * m2) = 0 := Nat.eq_of_beq_eq_true z
  obtain ⟨B, hB, J, S', me⟩ := H.bk k i0 i1 hk (by omega)
  have S := S'.k
  obtain ⟨t, ht, et⟩ := List.getElem_of_mem me
  have h := loop_spec h B hB
  have i2e : m + 1 - 1 - i0 - i1 = i2 := by omega
  have bt := ins_bit S' H.dil b0 b1 b2 ht (by rw [et]; exact K0) (by rw [et]; exact K1) (by rw [et]; simp only; rw [i2e]; exact K2)
  generalize hD : Nat.sub 3298534883327 (Nat.add M (Nat.mul 262144 (Nat.add (sum5 a0 n0 q0 p0 m0) (Nat.add (sum5 a1 n1 q1 p1 m1) (sum5 a2 n2 q2 p2 m2))))) = D at h
  have hD : 3298534883327 - (M + 262144 * (sum5 a0 n0 q0 p0 m0 + (sum5 a1 n1 q1 p1 m1 + sum5 a2 n2 q2 p2 m2))) = D := hD
  have o1 : Nat.mul D B.k.one = ofB (J.map fun _ => D * 1) := by rw [S.one]; exact ofB_mul _ _ _
  simp only [o1] at h
  rw [sv_pack S.a, sv_pack S.b, sv_pack S.c] at h
  have b : ∀ x ∈ J, D * 1 + val a0 n0 q0 p0 m0 (l.getD x.1 0) x.2.1 + val a1 n1 q1 p1 m1 (l.getD x.1 0) x.2.2 + val a2 n2 q2 p2 m2 (l.getD x.1 0) (m + 1 - 1 - x.2.1 - x.2.2) < 4398046511104 := fun x hx => by
    obtain ⟨q1', q2'⟩ := S.mem x hx
    have u0 := (val_eq H.sl (mg q1') (show x.2.1 < m + 1 by omega) (a := a0) (u := n0) (q := q0) (x := p0) (y := m0) (by omega)).2
    have u1 := (val_eq H.sl (mg q1') (show x.2.2 < m + 1 by omega) (a := a1) (u := n1) (q := q1) (x := p1) (y := m1) (by omega)).2
    have u2 := (val_eq H.sl (mg q1') (show m + 1 - 1 - x.2.1 - x.2.2 < m + 1 by omega) (a := a2) (u := n2) (q := q2) (x := p2) (y := m2) (by omega)).2
    omega
  have bz := congrArg (fun a => a.testBit (42 * t + 41)) h
  simp only [Nat.testBit_and, bt, Bool.and_true, Nat.zero_testBit] at bz
  rw [lane b ht (by omega)] at bz
  have l0 := b _ (List.getElem_mem ht)
  rw [et] at bz l0
  simp only [i2e] at bz l0
  have nb := mt (bit41 l0).mpr (by rw [bz]; decide)
  have w0 := (val_eq H.sl hr (show i0 < m + 1 by omega) (a := a0) (u := n0) (q := q0) (x := p0) (y := m0) (by omega)).1
  have w1 := (val_eq H.sl hr (show i1 < m + 1 by omega) (a := a1) (u := n1) (q := q1) (x := p1) (y := m1) (by omega)).1
  have w2 := (val_eq H.sl hr (show i2 < m + 1 by omega) (a := a2) (u := n2) (q := q2) (x := p2) (y := m2) (by omega)).1
  omega

/-! ### The kernel check of the tables -/
variable {n e : ℕ}
theorem rd_lt (r i : ℕ) : rd r i < 4398046511104 := by have := fl_lt (r := r) (i := i) (f := 0) (by norm_num); omega
theorem block_ok (n0 : 0 < n) (ne : n ≤ 2 ^ e) (sl : Small n l) (dl : d.length = l.length) {c k0 : ℕ} (hk : k0 + c ≤ l.length) {B : Bb}
    (h : bbOK n e (cT n 0 n) ((l.drop k0).take c) ((d.drop k0).take c) B = true) : BbOk n l d (nodes n k0 c) B := by
  unfold bbOK at h
  simp only [and2_iff] at h
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := h
  have U {lv : (ℕ → ℕ) → ℕ} {p : ℕ × ℕ → ℕ} (hl : ∀ g : ℕ → ℕ, (∀ i < n, g i < 4398046511104) → lv g = ofB ((idx n).map fun x => g (p x))) {t : ℕ}
      (h : Nat.beq t (lvs (cT n 0 n) (fun r => lv (rd r)) ((d.drop k0).take c)) = true) : t = ofB ((nodes n k0 c).map fun x => rd (d.getD x.1 0) (p x.2)) := by
    rw [Nat.eq_of_beq_eq_true h]
    exact lvs_eq (R := d) (v := fun r x => rd r (p x)) (fun r _ => hl _ fun i _ => rd_lt r i) c k0 (by omega)
  exact ⟨StarK.block_ok n0 ne sl hk h0, U (p := fun x => x.1) (fun g _ => lv0_eq n0 ne g) h1, U (p := fun x => x.2) (fun g => lv1_eq n0 ne g) h2,
    U (p := fun x => n - 1 - x.1 - x.2) (fun g => lv2_eq n0 ne g) h3, Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5⟩

/-- the block with the levels from `s q` on is in the list -/
def HasB (n e s : ℕ) (L : List Bb) (l d : List ℕ) (q : ℕ) : Prop := ∃ B ∈ L, bbOK n e (cT n 0 n) ((l.drop (s * q)).take s) ((d.drop (s * q)).take s) B = true
theorem seg_spec {s : ℕ} : ∀ (L : List Bb) (c : ℕ) (l d : List ℕ), seg n e (cT n 0 n) s L c l d = true → ∀ q < c, HasB n e s L l d q
  | [], c, l, d, h, q, hq => by have := Nat.eq_of_beq_eq_true h; omega
  | B :: L, 0, l, d, h, q, hq => by omega
  | B :: L, c + 1, l, d, h, q, hq => by
    have h : and2 (bbOK n e (cT n 0 n) (l.take s) (d.take s) B) (seg n e (cT n 0 n) s L c (l.drop s) (d.drop s)) = true := h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    cases q with
    | zero => exact ⟨B, List.mem_cons_self .., by simpa using h1⟩
    | succ q =>
      obtain ⟨B', m, b⟩ := seg_spec L c _ _ h2 q (by omega)
      refine ⟨B', List.mem_cons_of_mem _ m, ?_⟩
      rwa [List.drop_drop, List.drop_drop, show s + s * q = s * (q + 1) by ring] at b
theorem segs_spec {s a c : ℕ} {L : List Bb} (h : segs n e s L l d a c = true) (b : ∀ q < a, HasB n e s L l d q) : ∀ q < a + c, HasB n e s L l d q := fun q hq => by
  by_cases qa : q < a
  · exact b q qa
  · unfold segs at h
    simp only [fast_force] at h
    obtain ⟨B, m, h⟩ := seg_spec _ _ _ _ h (q - a) (by omega)
    refine ⟨B, List.mem_of_mem_drop m, ?_⟩
    rw [List.drop_drop, List.drop_drop] at h
    rwa [show Nat.mul s a + s * (q - a) = s * q by show s * a + _ = _; rw [← Nat.mul_add]; congr 1; omega] at h
theorem none_yet {s : ℕ} {L : List Bb} : ∀ q < 0, HasB n e s L l d q := fun q h => absurd h (Nat.not_lt_zero q)

/-- **All facts about a table in blocks.** `s`: levels of a block, `Q`: number of blocks -/
theorem good_of {c0 : ℝ} {m s Q : ℕ} {L : List Bb} (cov : Grid.Cov c0 m l) (m0 : 0 < m) (sl : Small (m + 1) l) (dil : Dil (m + 1) l d) (ne : m + 1 ≤ 2 ^ e) (s0 : 0 < s)
    (hQ : l.length ≤ s * Q) (h : ∀ q < Q, HasB (m + 1) e s L l d q) : Good c0 m l d L where
  cov := cov
  m0 := m0
  sl := sl
  dil := dil
  bk := fun k i j hk hij => by
    obtain ⟨B, hB, b⟩ := h (k / s) (Nat.div_lt_of_lt_mul (by omega))
    have e1 : s * (k / s) ≤ k := Nat.mul_div_le k s
    have e2 : k < s * (k / s) + s := by have := Nat.lt_mul_div_succ k s0; rwa [Nat.mul_add, mul_one] at this
    have dl := dil.1
    have tk (R : List ℕ) (hR : R.length = l.length) : (R.drop (s * (k / s))).take s = (R.drop (s * (k / s))).take (min s (l.length - s * (k / s))) := by
      rcases le_total s (l.length - s * (k / s)) with c | c
      · rw [min_eq_left c]
      · rw [min_eq_right c, List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)]
    rw [tk l rfl, tk d dl] at b
    exact ⟨B, hB, _, block_ok (by omega) ne sl dl (by omega) b, mem_nodes.mpr ⟨by simp only; omega, hij⟩⟩

end Tammes.BoxK
