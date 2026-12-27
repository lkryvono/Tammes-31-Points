import Tammes.ColBulkB
import Tammes.ColBulkD
import Tammes.ColBulkJ
import Tammes.BigFound

/-! # The colour test with all faces at once is correct

`never_JC2`: if the prices hold for `T` and if neither `T` nor its mirror image is one of the maps of the list, then the test `JC` accepts no finished state that is `T` or its mirror image.
`found_allC`: the result of all classes together with this test (as `found_all` in Tammes/BigFound.lean). -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option Elab.async false
set_option exponentiation.threshold 20000
noncomputable section
namespace Tammes.ColB
open Finset
open Hull27 Hull27.Atlas Tammes
open Tammes.CertK (gM4)
open Tammes.Packed Tammes.WriteOut Tammes.Big.C
open Tammes.Big.C.Sl (Rep testBit_pack rep_on)
open Tammes.Wide (lb symQ qf col key)
open Tammes.FinCol (Map3 tm)

variable {n nf w C Q VN : ℕ}

/-! ## The entries -/
/-- `R` is the table `Q` after 4096 zeros -/
def Tab (Q R : ℕ) : Prop := ent R 0 = 0 ∧ ∀ k, ent R (4096 + k) = qf Q k
theorem shl_0 (Q : ℕ) {N : ℕ} (h : 32 ≤ N) : (Q <<< N) &&& (2 ^ 32 - 1) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq, pow_add, ← mul_assoc, mul_right_comm, Nat.mul_mod_left]
theorem shl_k (Q N k : ℕ) : (Q <<< N) >>> (N + k) = Q >>> k := by rw [Nat.shiftRight_add, Nat.shiftLeft_shiftRight]
theorem tab_shl (Q : ℕ) : Tab Q (Nat.shiftLeft Q 131072) := by
  refine ⟨?_, fun k => ?_⟩
  · unfold ent; rw [Nat.mul_zero, Nat.shiftRight_zero]; exact shl_0 Q (by norm_num)
  · unfold ent; rw [show 32 * (4096 + k) = 131072 + 32 * k by ring]
    exact congrArg (fun x => x &&& 4294967295) (shl_k Q 131072 (32 * k))

/-- the part of the dart from `x` to `y` -/
def ey (Q n C w j : ℕ) : ℕ := if can n w j then qf Q (kv n C w j) else 0
variable {R : ℕ}
theorem ent_fd (t : Tab Q R) (j : ℕ) : ent R (fd n C w j) = ey Q n C w j := by
  unfold fd ey
  split_ifs
  · exact t.2 _
  · exact t.1

theorem all_places (t : Tab Q R) (h31 : n ≤ 31) : ∑ q ∈ range 1024, ent R (fd n C w (2 * (q % 512) + q / 512)) = ∑ x ∈ Icc 1 n, ∑ y ∈ (Icc 1 n).filter (x < ·), ey Q n C w (32 * y + x) := by
  have e1 : ∑ q ∈ range 1024, ent R (fd n C w (2 * (q % 512) + q / 512)) = ∑ j ∈ range (32 * 32), ey Q n C w j := by
    refine sum_nbij' (fun q => 2 * (q % 512) + q / 512) (fun j => 512 * (j % 2) + j / 2) ?_ ?_ ?_ ?_ fun q _ => ent_fd t _
    all_goals intro q hq; have hq := mem_range.mp hq; try rw [mem_range]
    all_goals try dsimp only
    all_goals omega
  rw [e1, ← sum_rows, sum_comm]
  have z : ∀ x y, x < 32 → y < 32 → ¬((1 ≤ x ∧ x ≤ n) ∧ (1 ≤ y ∧ y ≤ n) ∧ x < y) → ey Q n C w (32 * y + x) = 0 := by
    intro x y hx hy h
    unfold ey
    rw [if_neg]
    rintro ⟨⟨a, b⟩, c⟩
    rw [show (32 * y + x) / 32 = y by omega, show (32 * y + x) % 32 = x by omega] at *
    unfold lab at c
    rw [show (32 * y + x) / 32 = y by omega, show (32 * y + x) % 32 = x by omega] at c
    split_ifs at c with d
    · exact h ⟨d.2, d.1, b⟩
    · omega
  symm
  refine sum_subset_zero_on_sdiff (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
  · have := mem_Icc.mp hx; exact mem_range.mpr (by omega)
  · obtain ⟨h1, h2⟩ := mem_sdiff.mp hx
    exact sum_eq_zero fun y hy => z x y (mem_range.mp h1) (mem_range.mp hy) fun h => h2 (mem_Icc.mpr h.1)
  · have hx := mem_Icc.mp hx
    refine sum_subset_zero_on_sdiff (fun y hy => ?_) (fun y hy => ?_) fun _ _ => rfl
    · have := mem_Icc.mp (mem_filter.mp hy).1; exact mem_range.mpr (by omega)
    · obtain ⟨h1, h2⟩ := mem_sdiff.mp hy
      exact z x y (by omega) (mem_range.mp h1) fun h => h2 (mem_filter.mpr ⟨mem_Icc.mpr h.2.1, h.2.2⟩)

/-! ## The state of a triangulation -/
variable {nv : ℕ} {T : Atlas nv} {φ : ℕ → Fin nv}
/-- the colours in fields of 8 bits, as in the old test -/
def cc (C : ℕ) : ℕ := packSum 8 32 (co C)
theorem col_cc {l : ℕ} (h : l < 32) : col (cc C) (8 * l) = co C l := by
  have r : Rep 8 32 (cc C) (co C) 3 := ⟨rfl, fun _ _ => co_le _ _⟩
  show (cc C >>> (8 * l)) &&& 3 = _
  have g := r.get (by norm_num) h
  have e : (cc C >>> (8 * l)) &&& 3 = ((cc C >>> (8 * l)) &&& (2 ^ 8 - 1)) &&& 3 := by rw [Nat.and_assoc]; rfl
  rw [e, g]
  unfold co
  rw [Nat.and_assoc]; rfl

theorem lab_rd {x y : ℕ} (hx : lb nv x) (hy : lb nv y) (h31 : nv ≤ 31) : lab nv w (32 * y + x) = Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 255 / 8 := by
  have hx' : 1 ≤ x ∧ x ≤ nv := hx
  have hy' : 1 ≤ y ∧ y ≤ nv := hy
  unfold lab
  rw [show (32 * y + x) / 32 = y by omega, show (32 * y + x) % 32 = x by omega, if_pos ⟨hy', hx'⟩]
  show _ = ((w >>> (32 * (8 * y) + 8 * x)) &&& 255) / 8
  rw [show (255 : ℕ) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, show 8 * (32 * y + x) + 3 = (32 * (8 * y) + 8 * x) + 3 by ring, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 3]
  generalize w >>> (32 * (8 * y) + 8 * x) = u
  omega

theorem third (h31 : nv ≤ 31) (F : Map3 T (fun p => Nat.land (Nat.shiftRight w p) 255) φ) {x y z : ℕ} (hx : lb nv x) (hy : lb nv y) (hz : lb nv z) (t : T.Tri (φ x) (φ y) (φ z)) : lab nv w (32 * y + x) = z := by
  obtain ⟨z', hz', e, t'⟩ := F.tri x y hx hy ((F.edge x y hx hy).mp t.xu)
  have e : Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 255 = 8 * z' := e
  rw [lab_rd hx hy h31, e, Nat.mul_div_cancel_left _ (by norm_num)]
  exact F.inj _ _ hz' hz (t'.a.next.symm.trans t.a.next)

theorem ey_tm (h31 : nv ≤ 31) (r : T.Regular) (F : Map3 T (fun p => Nat.land (Nat.shiftRight w p) 255) φ) {x y : ℕ} (hx : lb nv x) (hy : lb nv y) (lt : x < y) :
    ey Q nv C w (32 * y + x) = tm (fun p => Nat.land (Nat.shiftRight w p) 255) Q (cc C) (8 * x) (8 * y) := by
  have hx' : 1 ≤ x ∧ x ≤ nv := hx
  have hy' : 1 ≤ y ∧ y ≤ nv := hy
  have rd8 : ∀ a b, lb nv a → lb nv b → Nat.land (Nat.shiftRight w (32 * (8 * b) + 8 * a)) 255 = 8 * lab nv w (32 * b + a) := by
    intro a b ha hb
    rw [lab_rd ha hb h31]
    by_cases h : Nat.land (Nat.shiftRight w (32 * (8 * b) + 8 * a)) 255 = 0
    · rw [h]
    · obtain ⟨z, _, e, _⟩ := F.tri a b ha hb h
      have e : Nat.land (Nat.shiftRight w (32 * (8 * b) + 8 * a)) 255 = 8 * z := e
      rw [e, Nat.mul_div_cancel_left _ (by norm_num)]
  have r0 : (fun p => Nat.land (Nat.shiftRight w p) 255) (32 * (8 * y) + 8 * x) = 8 * lab nv w (32 * y + x) := rd8 x y hx hy
  unfold ey tm
  have ed : (32 * y + x) / 32 = y := by omega
  have em : (32 * y + x) % 32 = x := by omega
  by_cases c : x < lab nv w (32 * y + x)
  swap
  · rw [if_neg fun h => c (by have := h.2; rwa [em] at this), if_neg (by rw [r0]; omega)]
  have cn : can nv w (32 * y + x) := ⟨⟨by omega, by omega⟩, by rwa [em]⟩
  rw [if_pos cn, if_pos (by rw [r0]; omega)]
  dsimp only
  have n0 : Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 255 ≠ 0 := by rw [rd8 x y hx hy]; omega
  obtain ⟨z, hz, e, t⟩ := F.tri x y hx hy n0
  have hz' : 1 ≤ z ∧ z ≤ nv := hz
  have ez : lab nv w (32 * y + x) = z := third h31 F hx hy hz t
  have e2 : lab nv w (32 * z + y) = x := third h31 F hy hz hx t.rot
  have e3 : lab nv w (32 * x + z) = y := third h31 F hz hx hy t.rot.rot
  have l := fun j => lab_lt nv w j
  rw [rd8 x y hx hy, ez, rd8 z y hz hy, rd8 x z hx hz, rd8 y x hy hx, col_cc (by omega), col_cc (l _), col_cc (by omega), col_cc (l _), col_cc (by omega), col_cc (l _)]
  congr 1
  unfold kv cE cT
  rw [ed, em, ez, show Sl.sg (32 * y + x) = 32 * x + y from Sl.sg_eq (by omega), show Sl.sg (32 * z + x) = 32 * x + z from Sl.sg_eq (by omega), show Sl.sg (32 * y + z) = 32 * z + y from Sl.sg_eq (by omega), e2, e3]
  show _ = 16 * (16 * (4 * co C x + co C (lab nv w (32 * y + z))) + (4 * co C y + co C (lab nv w (32 * z + x)))) + (4 * co C z + co C (lab nv w (32 * x + y)))
  ring

/-- **The colour test never accepts `T`.** -/
theorem colB_no {V : ℕ → ℤ} {V0 a b c d F : ℕ} (h31 : nv ≤ 31) (n0 : 0 < nf) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (w0 : qf VN 0 = V0) (w1 : qf VN 1 = a + V0) (w2 : qf VN 2 = b + V0) (w3 : c = qf VN 3 + V0) (hd : d = qf VN 1 + qf VN 2) (t : Tab Q R)
    (h : colB (ct nv nf) nv nf R V0 a b c d C F w = true) (S : Map3 T (fun p => Nat.land (Nat.shiftRight w p) 255) φ) : False := by
  obtain ⟨m, rfl⟩ : ∃ m, nf = m + 1 := ⟨nf - 1, by omega⟩
  obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨X, h3, rX⟩ := keys_rep h2
  have lt := vtest_ok (w := qf VN) h31 w0 w1 w2 w3 hd h3
  have le := tsum_le (Q := R) rX h1
  rw [all_places t h31] at le
  have p := S.price (c := cc C) pr r sy hV
  have e1 : ∑ x ∈ Icc 1 nv, ∑ y ∈ (Icc 1 nv).filter (x < ·), ey Q nv C w (32 * y + x) = ∑ x ∈ Icc 1 nv, ∑ y ∈ (Icc 1 nv).filter (x < ·), tm (fun p => Nat.land (Nat.shiftRight w p) 255) Q (cc C) (8 * x) (8 * y) :=
    sum_congr rfl fun x hx => sum_congr rfl fun y hy => ey_tm h31 r S (mem_Icc.mp hx) (mem_Icc.mp (mem_filter.mp hy).1) (mem_filter.mp hy).2
  have e2 : ∑ x ∈ Icc 1 nv, qf VN (col (cc C) (8 * x)) = ∑ x ∈ Icc 1 nv, qf VN (co C x) := sum_congr rfl fun x hx => by rw [col_cc (by have := (mem_Icc.mp hx).2; omega)]
  rw [e1] at le
  rw [e2] at p
  omega

/-! ## The class -/
open Tammes.Big (Never Shape JB)
open Tammes.Big.W
variable {newF : ℕ → ℕ → ℕ → Bool} {old : List ℕ → ℕ → Bool} {HB : ℕ → ℕ} {nH V0 a b c d : ℕ} {V : ℕ → ℤ}

/-- the weights of the four colours in the form of the kernel test -/
def Wts (VN V0 a b c d : ℕ) : Prop := (qf VN 0 = V0 ∧ qf VN 1 = a + V0 ∧ qf VN 2 = b + V0) ∧ c = qf VN 3 + V0 ∧ d = qf VN 1 + qf VN 2
theorem wts_of (h1 : V0 = qf VN 0) (h2 : a = qf VN 1 - qf VN 0) (h3 : b = qf VN 2 - qf VN 0) (h4 : c = qf VN 3 + qf VN 0) (h5 : d = qf VN 1 + qf VN 2) (l1 : qf VN 0 ≤ qf VN 1) (l2 : qf VN 0 ≤ qf VN 2) : Wts VN V0 a b c d :=
  ⟨⟨h1.symm, by omega, by omega⟩, by omega, h5⟩

theorem never_JC (n31 : nv ≤ 31) (n0 : 0 < nf) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (wt : Wts VN V0 a b c d) (t : Tab Q R)
    (hF : ∀ C F w, newF C F w = true → colB (ct nv nf) nv nf R V0 a b c d C F w = true) (ho : Never old T) : Never (JC newF old) T := by
  intro D w φ h S
  match D, h with
  | [], h => exact absurd h (by simp [JC])
  | [_], h => exact absurd h (by simp [JC])
  | [C, F], h => exact colB_no n31 n0 r sy hV pr wt.1.1 wt.1.2.1 wt.1.2.2 wt.2.1 wt.2.2 t (hF C F w h) S.map3
  | x :: y :: z :: l, h => exact ho (x :: y :: z :: l) w φ h S

variable [NeZero nv]
/-- **The test for the class, for `T` and for its mirror image.** -/
theorem never_JC2 (n31 : nv ≤ 31) (n4 : 4 ≤ nv) (n0 : 0 < nf) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodB nv HB nH) (wt : Wts VN V0 a b c d) (t : Tab Q R)
    (hF : ∀ C F w, newF C F w = true → colB (ct nv nf) nv nf R V0 a b c d C F w = true)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (Wide.mapOf nv (Gen.hullB nv HB k)) ∧ ¬Shows T.flip σ (Wide.mapOf nv (Gen.hullB nv HB k))) :
    Never (JC newF (JB nv Q VN HB nH)) T ∧ Never (JC newF (JB nv Q VN HB nH)) (Wide.flip T) :=
  have N := never_JB2 n31 n4 r deg sy hV pr good no
  ⟨never_JC n31 n0 r sy hV pr wt t hF N.1, never_JC n31 n0 (Wide.flip_regular r r.pure) sy hV (Wide.prices_flip r sy pr) wt t hF N.2⟩

/-- **All classes together**, with the new test for the finished states -/
theorem found_allC {P : Atlas nv → Prop} {L : List (List ℕ)} (n31 : nv ≤ 31) (n4 : 4 ≤ nv) (n0 : 0 < nf) (wt : Wts VN V0 a b c d) (t : Tab Q R)
    (hF : ∀ C F w, newF C F w = true → colB (ct nv nf) nv nf R V0 a b c d C F w = true)
    (all : ∀ N ∈ L, ShutP nv (JC newF (JB nv Q VN HB nH)) P N) (cov : ∀ a b c d, a + b + c + d = nv → 2 * a + b = 12 + d → [a, b, c, d] ∈ L)
    (good : GoodB nv HB nH) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (hP : ∀ T, P T → Prices4 T V (gM4 Q))
    (T : Atlas nv) (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (pp : P T) : ∃ l ∈ Gen.mapsB nv HB 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  obtain ⟨a', b', c', d', e, h1, h2⟩ := Wide.cnts_eq deg reg
  have S := all _ (e ▸ cov a' b' c' d' h1 h2) T sph conn cl reg (Wide.cnts_ok T) pp
  by_contra k
  have no : ∀ k < nH, ∀ σ, ¬Shows T σ (Wide.mapOf nv (Gen.hullB nv HB k)) ∧ ¬Shows T.flip σ (Wide.mapOf nv (Gen.hullB nv HB k)) := fun j hj σ =>
    have m : Wide.mapOf nv (Gen.hullB nv HB j) ∈ Gen.mapsB nv HB 0 nH := Gen.mem_mapsB.mpr ⟨j, hj, by rw [Nat.zero_add]; rfl⟩
    ⟨fun h => k ⟨_, m, σ, Or.inl h⟩, fun h => k ⟨_, m, σ, Or.inr h⟩⟩
  have N := never_JC2 n31 n4 n0 sph.toRegular deg sy hV (hP T pp) good wt t hF no
  exact S N.1 N.2
end Tammes.ColB
