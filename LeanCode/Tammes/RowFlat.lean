import Tammes.RowFlatK
import Tammes.CertSplit
import Tammes.MainTree

/-! # A part of a tree of boxes as one number: what the kernel function proves (worker F)

`part_into`: if `Flat.part` accepts the number `D` for the box `X` and the list `L`, then every configuration in `X` is in one of the boxes `L`; without boxes in `L` the box `X` is excluded. The way in which a certificate is read from `D`
needs no theorem. -/

namespace Tammes.CertK.Flat
open FaceK (force and2)
open Row (Rw Mr T8 salt)
variable {N : ℕ} {c0 : ℝ}

theorem row_ex {n E H D : ℕ} {f : Rw → ℕ → Bool} (h : row n E H D f = true) : ∃ C R, f C R = true := by
  have lx : ∀ (c x : ℕ) (l : List ℕ) (k : List ℕ → Bool), lst c x l k = true → ∃ l', k l' = true := by
    intro c
    induction c with
    | zero => intro x l k h; exact ⟨l, h⟩
    | succ c ih => intro x l k h; exact ih _ _ k h
  unfold row col at h
  simp only [force_eq] at h
  obtain ⟨l, h⟩ := lx _ _ _ _ h
  exact ⟨_, _, h⟩

/-- the bit of a side -/
theorem dm_dart {u v : ℕ} (hu : u < 32) (hv : v < 32) : ∀ n F, (dm n F).testBit (32 * u + v) = true → dartF u v n F = true := by
  intro n
  induction n with
  | zero => intro F h; simp [dm] at h
  | succ n ih =>
    intro F h
    change ((1 <<< (32 * (F % 32) + (F >>> 5) % 32) ||| 1 <<< (32 * ((F >>> 5) % 32) + (F >>> 10) % 32)) ||| (1 <<< (32 * ((F >>> 10) % 32) + F % 32) ||| dm n (F >>> 15))).testBit (32 * u + v) = true at h
    have bit : ∀ a b : ℕ, b < 32 → (1 <<< (32 * a + b)).testBit (32 * u + v) = true → u = a ∧ v = b := by
      intro a b hb h
      rw [Nat.one_shiftLeft, Nat.testBit_two_pow] at h
      have h := of_decide_eq_true h
      omega
    have l1 : F % 32 < 32 := Nat.mod_lt _ (by norm_num)
    have l2 : (F >>> 5) % 32 < 32 := Nat.mod_lt _ (by norm_num)
    have l3 : (F >>> 10) % 32 < 32 := Nat.mod_lt _ (by norm_num)
    have beq : ∀ a : ℕ, Nat.beq a a = true := fun a => Nat.beq_refl a
    show Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (Bool.rec (motive := fun _ => Bool) (dartF u v n (F >>> 15)) true
      (and2 (Nat.beq u ((F >>> 10) % 32)) (Nat.beq v (F % 32)))) true (and2 (Nat.beq u ((F >>> 5) % 32)) (Nat.beq v ((F >>> 10) % 32)))) true (and2 (Nat.beq u (F % 32)) (Nat.beq v ((F >>> 5) % 32))) = true
    simp only [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with (h | h) | (h | h)
    · obtain ⟨rfl, rfl⟩ := bit _ _ l2 h
      rw [beq, beq]; rfl
    · obtain ⟨rfl, rfl⟩ := bit _ _ l3 h
      rw [beq, beq]
      cases (and2 (Nat.beq ((F >>> 5) % 32) (F % 32)) (Nat.beq ((F >>> 10) % 32) ((F >>> 5) % 32))) <;> rfl
    · obtain ⟨rfl, rfl⟩ := bit _ _ l1 h
      rw [beq, beq]
      cases (and2 (Nat.beq ((F >>> 10) % 32) (F % 32)) (Nat.beq (F % 32) ((F >>> 5) % 32))) <;> cases (and2 (Nat.beq ((F >>> 10) % 32) ((F >>> 5) % 32)) (Nat.beq (F % 32) ((F >>> 10) % 32))) <;> rfl
    · rw [ih _ h]
      cases (and2 (Nat.beq u (F % 32)) (Nat.beq v ((F >>> 5) % 32))) <;> cases (and2 (Nat.beq u ((F >>> 5) % 32)) (Nat.beq v ((F >>> 10) % 32))) <;> cases (and2 (Nat.beq u ((F >>> 10) % 32)) (Nat.beq v (F % 32))) <;> rfl

theorem gt_lt (D o w : ℕ) : gt D o w < 2 ^ w := lt_of_le_of_lt Nat.and_le_right (Nat.pred_lt (Nat.two_pow_pos w).ne')
theorem gt_bit {G p : ℕ} (h : Nat.beq (gt G p 1) 1 = true) : G.testBit p = true := by
  have h : (G >>> p) &&& 1 = 1 := Nat.eq_of_beq_eq_true h
  rw [Nat.and_comm, Nat.one_and_eq_mod_two] at h
  simp [Nat.testBit, Nat.one_and_eq_mod_two, h]

section
variable [NeZero N] {F : ℕ} {Aut : List (ℕ × ℕ × ℕ)}

omit [NeZero N] in
theorem cut_ex {G D X : ℕ} {pa : ℕ → ℕ → ℕ → ℕ} {f : ℕ → ℕ → ℕ → Bool} (hG : G = dm (2 * N - 4) F) (h : cut N G D X pa f = true) :
    ∃ u v s c R, (u < N ∧ v < N ∧ c < 4096 ∧ dartF u v (2 * N - 4) F = true) ∧
      f R (pa u v (Bool.rec (motive := fun _ => ℕ) (high (fld X (ix u v)) c) (low (fld X (ix u v)) c) (Nat.beq s 1)))
        (put X (ix u v) (Bool.rec (motive := fun _ => ℕ) (low (fld X (ix u v)) c) (high (fld X (ix u v)) c) (Nat.beq s 1))) = true := by
  unfold cut at h
  simp only [force_eq] at h
  obtain ⟨h0, h⟩ := and2_iff.mp h
  obtain ⟨h1, h2⟩ := and2_iff.mp h0
  obtain ⟨hu, hv⟩ := and2_iff.mp h1
  obtain ⟨hc, hb⟩ := and2_iff.mp h2
  refine ⟨_, _, _, _, _, ⟨Nat.le_of_ble_eq_true hu, Nat.le_of_ble_eq_true hv, Nat.le_of_ble_eq_true hc, ?_⟩, h⟩
  exact dm_dart (gt_lt D 2 5) (gt_lt D 7 5) _ _ (hG ▸ gt_bit hb)

omit [NeZero N] in
theorem splitB_mk {n : ℕ} {A : List ℕ} {X u v s c : ℕ} (lab : labOK N n F = true) (hu : u < N) (hv : v < N) (hc : c < 4096) (d : dartF u v n F = true) :
    splitB N n F A X u v s c (putO X n F u v (Bool.rec (motive := fun _ => ℕ) (high (fld X (ix u v)) c) (low (fld X (ix u v)) c) (Nat.beq s 1)) A)
      (put X (ix u v) (Bool.rec (motive := fun _ => ℕ) (low (fld X (ix u v)) c) (high (fld X (ix u v)) c) (Nat.beq s 1))) = true := by
  unfold splitB
  simp only [force_eq]
  refine and2_iff.mpr ⟨and2_iff.mpr ⟨lab, and2_iff.mpr ⟨Nat.ble_eq_true_of_le hc, and2_iff.mpr ⟨Nat.ble_eq_true_of_le hu, and2_iff.mpr ⟨Nat.ble_eq_true_of_le hv, d⟩⟩⟩⟩,
    and2_iff.mpr ⟨Nat.beq_refl _, Nat.beq_refl _⟩⟩

variable {T : T8} {P : Mr} {E : ℕ}

theorem walk_into (ok : ∀ C Z s0, Row.one T P C (salt Z s0) = true → Dead c0 (triples N F) Z) (lab : labOK N (2 * N - 4) F = true) (auts : autsOK N (2 * N - 4) F Aut = true)
    {G : ℕ} (hG : G = dm (2 * N - 4) F) : ∀ (k D X : ℕ) (L : List ℕ) (c : ℕ → List ℕ → Bool), walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D X L c = true →
      ∃ L1 L2 D', L = L1 ++ L2 ∧ Into c0 (triples N F) X L1 ∧ c D' L2 = true := by
  intro k
  induction k with
  | zero => intro D X L c h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro D X L c h
    have two : ∀ {pa : ℕ → ℕ → ℕ → ℕ} {A : List ℕ}, (A = Aut.map Prod.fst ∨ A = []) → (∀ u v r, pa u v r = putO X (2 * N - 4) F u v r A) →
        cut N G D X pa (fun D Xa Xo => walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D Xa L fun D L => walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D Xo L c) = true →
        ∃ L1 L2 D', L = L1 ++ L2 ∧ Into c0 (triples N F) X L1 ∧ c D' L2 = true := by
      intro pa A sub hpa h
      obtain ⟨u, v, s, b, R, ⟨hu, hv, hb, hd⟩, h⟩ := cut_ex hG h
      obtain ⟨A1, A2, D1, e1, da, h⟩ := ih _ _ _ _ h
      obtain ⟨B1, B2, D2, e2, d2, h⟩ := ih _ _ _ _ h
      rw [hpa] at da
      exact ⟨A1 ++ B1, B2, D2, by rw [e1, e2, List.append_assoc], Into.split (split_sound auts sub (splitB_mk lab hu hv hb hd)) da d2, h⟩
    change force (Nat.land D 3) (fun g => Bool.rec (motive := fun _ => Bool)
      (Bool.rec (motive := fun _ => Bool)
        (Bool.rec (motive := fun _ => Bool)
          (cut N G D X (fun u v r => putO X (2 * N - 4) F u v r (Aut.map Prod.fst)) fun D Xa Xo => walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D Xa L fun D L => walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D Xo L c)
          (List.rec (motive := fun _ => Bool) false (fun Z l _ => and2 (Nat.beq X Z) (force (Nat.shiftRight D 2) fun D => c D l)) L)
          (Nat.beq g 2))
        (cut N G D X (fun u v r => put X (ix u v) r) fun D Xa Xo => walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D Xa L fun D L => walk T P N (2 * N - 4) E F G (Aut.map Prod.fst) k D Xo L c)
        (Nat.beq g 0))
      (row N E (2 * N - 4) D fun C R => and2 (force (salt X (Nat.add C.W C.M)) fun Y => Row.one T P C Y) (force R fun D => c D L))
      (Nat.beq g 1)) = true at h
    rw [force_eq] at h
    cases h1 : Nat.beq (Nat.land D 3) 1 with
    | true =>
      rw [h1] at h
      obtain ⟨C, R, h⟩ := row_ex h
      obtain ⟨h, h'⟩ := and2_iff.mp h
      exact ⟨[], L, R, rfl, .empty (ok C X _ h), h'⟩
    | false =>
      rw [h1] at h
      cases h0 : Nat.beq (Nat.land D 3) 0 with
      | true => rw [h0] at h; exact two (Or.inr rfl) (fun _ _ _ => rfl) h
      | false =>
        rw [h0] at h
        cases h2 : Nat.beq (Nat.land D 3) 2 with
        | false => rw [h2] at h; exact two (Or.inl rfl) (fun _ _ _ => rfl) h
        | true =>
          rw [h2] at h
          cases L with
          | nil => exact absurd h Bool.false_ne_true
          | cons Z l =>
            change and2 (Nat.beq X Z) (force (Nat.shiftRight D 2) fun D => c D l) = true at h
            have hc := (and2_iff.mp h).2
            have hX := Nat.eq_of_beq_eq_true (and2_iff.mp h).1
            exact ⟨[Z], l, _, rfl, hX ▸ Into.leaf, hc⟩

/-- **The number `D` leads from the box `X` to the boxes `L`**: every configuration in `X` is, with another numbering, in one of them. -/
theorem part_into (ok : ∀ C Z s0, Row.one T P C (salt Z s0) = true → Dead c0 (triples N F) Z) (lab : labOK N (2 * N - 4) F = true) (auts : autsOK N (2 * N - 4) F Aut = true)
    {k D X : ℕ} {L : List ℕ} (h : part T P N (2 * N - 4) E F (Aut.map Prod.fst) k D X L = true) : Into c0 (triples N F) X L := by
  unfold part at h
  rw [force_eq, force_eq] at h
  obtain ⟨L1, L2, D', e, i, h⟩ := walk_into ok lab auts rfl k D X L _ h
  cases L2 with
  | nil => rwa [e, List.append_nil]
  | cons a l => exact absurd (and2_iff.mp h).2 Bool.false_ne_true
end
variable {t : List (Triple N)} {X : ℕ} {L Xs : List ℕ}
/-- the boxes of the list are followed further -/
theorem into_all (h : Into c0 t X L) (hL : ∀ Z ∈ L, Into c0 t Z Xs) : Into c0 t X Xs := fun Y σ s k => by
  obtain ⟨Z, m, σ', k⟩ := h Y σ s k; exact hL Z m Y σ' s k
theorem all_nil : ∀ Z ∈ ([] : List ℕ), Into c0 t Z Xs := fun _ h => absurd h List.not_mem_nil
theorem all_cons (h : Into c0 t X Xs) (hL : ∀ Z ∈ L, Into c0 t Z Xs) : ∀ Z ∈ X :: L, Into c0 t Z Xs := fun Z hZ => by
  rcases List.mem_cons.mp hZ with rfl | hZ
  exacts [h, hL Z hZ]
/-- a box that another theorem excludes -/
theorem into_dead (h : Dead c0 t X) : Into c0 t X Xs := fun Y σ s k => absurd k (h Y σ s)
/-- a box that is left -/
theorem into_left (h : X ∈ Xs) : Into c0 t X Xs := fun _ σ _ k => ⟨X, h, σ, k⟩
end Tammes.CertK.Flat
#print axioms Tammes.CertK.Flat.part_into
#print axioms Tammes.CertK.Flat.into_all
