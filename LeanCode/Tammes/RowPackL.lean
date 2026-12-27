import Tammes.RowPackK
import Tammes.RowFlat

/-! # A part of a tree of boxes as one number, shorter form: what the kernel function proves (worker F)

`part_into` as in `Tammes/RowFlat.lean`; `step`, `alln`, `allc`: the parts of a tree one after the other. -/

namespace Tammes.CertK.Pack
open FaceK (force and2)
open Row (Rw Mr T8 salt)
open Flat (gt dm bx cut cut_ex splitB_mk)
section
variable {N : ℕ} [NeZero N] {c0 : ℝ} {F : ℕ} {Aut : List (ℕ × ℕ × ℕ)}

theorem row_ex {P : Mr} {n E H D : ℕ} {f : Rw → ℕ → Bool} (h : row P n E H D f = true) : ∃ C R, f C R = true := by
  have lx : ∀ (c x : ℕ) (l : List ℕ) (k : List ℕ → Bool), Flat.lst c x l k = true → ∃ l', k l' = true := by
    intro c
    induction c with
    | zero => intro x l k h; exact ⟨l, h⟩
    | succ c ih => intro x l k h; exact ih _ _ k h
  have nx : ∀ (w c x V : ℕ) (k : ℕ → Bool), nz w c x V k = true → ∃ V', k V' = true := by
    intro w c
    induction c with
    | zero => intro x V k h; exact ⟨V, h⟩
    | succ c ih => intro x V k h; exact ih _ _ k h
  unfold row Flat.col at h
  simp only [force_eq] at h
  obtain ⟨V, h⟩ := nx _ _ _ _ _ h
  obtain ⟨l, h⟩ := lx _ _ _ _ h
  exact ⟨_, _, h⟩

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
      (row P N E (2 * N - 4) D fun C R => and2 (force (salt X (Nat.add C.W C.M)) fun Y => Row.one T P C Y) (force R fun D => c D L))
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
variable {N : ℕ} [NeZero N] {c0 : ℝ} {t : List (Triple N)} {X : ℕ} {L Xs : List ℕ}
theorem bxs_eq (B Z E : ℕ) : ∀ L, bxs B Z E L = L.map (bx B Z E)
  | [] => rfl
  | y :: L => congrArg (bx B Z E y :: ·) (bxs_eq B Z E L)
omit [NeZero N] in
/-- the boxes of the list are followed further -/
theorem step {B Z E y : ℕ} (h : Into c0 t (bx B Z E y) (bxs B Z E L)) (hL : ∀ z ∈ L, Into c0 t (bx B Z E z) Xs) : Into c0 t (bx B Z E y) Xs :=
  Flat.into_all h fun Z' m => by
    rw [bxs_eq] at m
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp m
    exact hL z hz
theorem alln (P : ℕ → Prop) : ∀ z ∈ ([] : List ℕ), P z := fun _ h => absurd h List.not_mem_nil
theorem allc (P : ℕ → Prop) (y : ℕ) (L : List ℕ) (h : P y) (hL : ∀ z ∈ L, P z) : ∀ z ∈ y :: L, P z := List.forall_mem_cons.mpr ⟨h, hL⟩
end Tammes.CertK.Pack
#print axioms Tammes.CertK.Pack.part_into
#print axioms Tammes.CertK.Pack.step
