import Tammes.CertBoxSub
import Tammes.CertRowLane

/-! # A box inside an excluded box, all intervals in one comparison (worker F)

`subL n X Z` tests the same as `subB n X Z` (`Tammes/CertBoxSub.lean`): the first `n` intervals of the box `X` lie in those of `Z`. The numbers of a box stand in lanes of 24 bits, the lower end in the bits 0 to 11 and the upper
end in the bits 12 to 23. The lower ends of all intervals are compared by one subtraction, the upper ends by another one: in every lane `2^12` is added first, and the bit 12 of the difference says that nothing was borrowed. -/

namespace Tammes.CertK
open FaceK (force and2)
/-- 1 in each of `n` lanes of 24 bits -/
noncomputable def oneL (n : Nat) : Nat := Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 24 n)) 1) 16777215
/-- in every lane `q ≤ p`; `G` is `2^12` in every lane -/
noncomputable def geL (p q G : Nat) : Bool := Nat.beq (Nat.land (Nat.sub (Nat.add p G) q) G) G
/-- the first `n` fields of `X` lie in those of `Z` -/
noncomputable def subL (n X Z : Nat) : Bool :=
  force (oneL n) fun J => force (Nat.mul 4095 J) fun A => force (Nat.mul 4096 J) fun G => force X fun X => force Z fun Z =>
  force (Nat.land (Nat.shiftRight Z 12) A) fun z => and2 (geL (Nat.land X A) (Nat.land Z A) G) (and2 (geL z (Nat.land (Nat.shiftRight X 12) A) G) (geL (Nat.mul 3072 J) z G))

theorem oneL_eq (n : ℕ) : oneL n = Row.lan 24 n fun _ => 1 := by
  have h : ∀ n : ℕ, 2 ^ (24 * n) = 16777215 * Row.lan 24 n (fun _ => 1) + 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [show 24 * (n + 1) = 24 * n + 24 by ring, pow_add, ih]; show _ = 16777215 * (1 + 2 ^ 24 * Row.lan 24 n fun _ => 1) + 1; ring
  show (2 ^ (24 * n) - 1) / 16777215 = _
  rw [h n, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by norm_num)]
theorem lan_ge {n : ℕ} {p q : ℕ → ℕ} (hp : ∀ i < n, p i ≤ 4095) (hq : ∀ i < n, q i ≤ 4095) (h : geL (Row.lan 24 n p) (Row.lan 24 n q) (Row.lan 24 n fun _ => 4096) = true) : ∀ i < n, q i ≤ p i := by
  intro i hi
  have h : (Row.lan 24 n p + (Row.lan 24 n fun _ => 4096) - Row.lan 24 n q) &&& (Row.lan 24 n fun _ => 4096) = Row.lan 24 n fun _ => 4096 := Nat.eq_of_beq_eq_true h
  have hw : ∀ i < n, p i + 4096 - q i < 2 ^ 24 := fun i hi => by have := hp i hi; norm_num; omega
  have hG : ∀ i < n, (fun _ : ℕ => 4096) i < 2 ^ 24 := fun _ _ => by norm_num
  rw [Row.lan_add, Row.lan_sub (fun i hi => by have := hq i hi; omega)] at h
  have b := congrArg (fun W => W.testBit (24 * i + 12)) h
  simp only [Nat.testBit_and, Row.lan_bit hw hi (show 12 < 24 by norm_num), Row.lan_bit hG hi (show 12 < 24 by norm_num)] at b
  rw [show Nat.testBit 4096 12 = true by decide, Bool.and_true] at b
  have := Nat.ge_two_pow_of_testBit b
  have := hq i hi
  omega

theorem subL_fld {n X Z : ℕ} (h : subL n X Z = true) : ∀ i < n, subF (fld X i) (fld Z i) = true := by
  unfold subL at h
  simp only [force_id, and2_iff] at h
  obtain ⟨h1, h2, h3⟩ := h
  have mu : ∀ c, Nat.mul c (oneL n) = Row.lan 24 n fun _ => c := fun c => by show c * _ = _; rw [oneL_eq, Row.lan_mul]; simp
  have la : ∀ W, Nat.land W (Nat.mul 4095 (oneL n)) = Row.lan 24 n fun i => (W >>> (24 * i)) &&& 4095 := fun W => by rw [mu]; exact Row.lan_and W fun _ _ => by norm_num
  have lt : ∀ W i : ℕ, i < n → (W >>> (24 * i)) &&& 4095 ≤ 4095 := fun W i _ => Nat.and_le_right
  simp only [la] at h1 h2 h3
  rw [mu] at h1 h2 h3
  rw [mu] at h3
  intro i hi
  have k1 := lan_ge (lt X) (lt Z) h1 i hi
  have k2 := lan_ge (lt _) (lt _) h2 i hi
  have k3 := lan_ge (fun _ _ => by norm_num) (lt _) h3 i hi
  have lo : ∀ W : ℕ, (W >>> (24 * i)) &&& 4095 = fld W i % 4096 := fun W => by
    show _ = W >>> (24 * i) % 16777216 % 4096
    rw [show (4095 : ℕ) = 2 ^ 12 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; norm_num
  have up : ∀ W : ℕ, (Nat.shiftRight W 12 >>> (24 * i)) &&& 4095 = fld W i / 4096 := fun W => by
    show (W >>> 12) >>> (24 * i) &&& 4095 = W >>> (24 * i) % 16777216 / 4096
    rw [← Nat.shiftRight_add, add_comm, Nat.shiftRight_add, Nat.shiftRight_eq_div_pow _ 12, show (4095 : ℕ) = 2 ^ 12 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; norm_num; omega
  rw [lo, lo] at k1
  rw [up, up] at k2
  rw [up] at k3
  unfold subF
  refine and2_iff.mpr ⟨Nat.ble_eq_true_of_le k1, ?_⟩
  cases e : Nat.beq (Nat.div (fld Z i) 4096) 3072 with
  | true => rfl
  | false =>
    have e : fld Z i / 4096 ≠ 3072 := Nat.ne_of_beq_eq_false e
    exact and2_iff.mpr ⟨Nat.ble_eq_true_of_le k2, Nat.ble_eq_true_of_le (show fld X i / 4096 + 1 ≤ 3072 by omega)⟩

variable {N : ℕ} {c0 : ℝ}
/-- a configuration in a box is in every larger box -/
theorem Rz.of_subL {t : List (Triple N)} {X Z n : ℕ} (hn : N * (N - 1) / 2 + 1 ≤ n) (h : subL n X Z = true) {Y : Fin N → V} {σ : Equiv.Perm (Fin N)} (k : Rz c0 t X Y σ) : Rz c0 t Z Y σ := by
  obtain ⟨T, R, g, r, M, S, hX⟩ := k
  refine ⟨T, R, g, r, M, S, inX_iff.mpr fun u v he => ?_⟩
  exact subF_sound (subL_fld h _ (lt_of_lt_of_le (ix_le u.isLt v.isLt) hn)) (inX_iff.mp hX u v he)
/-- **a box inside an excluded box is excluded** -/
theorem Dead.of_subL {t : List (Triple N)} {X Z n : ℕ} (d : Dead c0 t Z) (hn : N * (N - 1) / 2 + 1 ≤ n) (h : subL n X Z = true) : Dead c0 t X := fun Y σ s k => d Y σ s (k.of_subL hn h)
/-- a box inside one of the boxes that are left -/
theorem Into.of_subL {t : List (Triple N)} {X Z n : ℕ} {Xs : List ℕ} (hZ : Z ∈ Xs) (hn : N * (N - 1) / 2 + 1 ≤ n) (h : subL n X Z = true) : Into c0 t X Xs := fun _ σ _ k => ⟨Z, hZ, σ, k.of_subL hn h⟩
end Tammes.CertK
#print axioms Tammes.CertK.Dead.of_subL
#print axioms Tammes.CertK.Into.of_subL
