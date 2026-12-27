import Tammes.LaneC7
import Tammes.WideBank

/-! # One lane: a real state is not dead -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {a b c x y z d p : ℕ} {H L : List ℕ}

theorem Full.grow {t : St} (h : Full s) (c : t.c = s.c) (l : ∀ x, (lab s.l).testBit x = true → (lab t.l).testBit x = true) : Full t := fun x hx => l x (h x (by rw [← c]; exact hx))
theorem lab_grow {l l' : ℕ → ℕ} (h : ∀ d < 4, ∀ x, (l d).testBit x = true → (l' d).testBit x = true) (x : ℕ) (hx : (lab l).testBit x = true) : (lab l').testBit x = true := by
  unfold lab at hx ⊢
  simp only [or_bit] at hx ⊢
  exact hx.imp (Or.imp (h 0 (by norm_num) x) (h 1 (by norm_num) x)) (Or.imp (h 2 (by norm_num) x) (h 3 (by norm_num) x))
theorem Full.pass (h : Full s) (n : ℕ → ℕ) : Full (Lane.pass 1 K s n) := h.grow rfl (lab_grow fun d _ x hx => (or_bit _ _ x).mpr (Or.inl hx))
theorem Full.cnt (h : Full s) : Full (Lane.cnt 1 s) := h
theorem Full.degS (h : Full s) (X : ℕ) (m : ℕ → ℕ) : Full (Lane.degS 1 s X m) := h.grow rfl (lab_grow fun d _ x hx => (or_bit _ _ x).mpr (Or.inl hx))
theorem Full.splS (h : Full s) (n P f : ℕ) : Full (Lane.splS 1 n s P f) := h

theorem zero_of {X : ℕ} (h : ∀ y, ¬X.testBit y = true) : X = 0 := Nat.eq_of_testBit_eq fun y => by rw [Nat.zero_testBit]; exact Bool.eq_false_iff.mpr (h y)
theorem nz_zero {X : ℕ} (h : ∀ y, ¬X.testBit y = true) : Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW 1)) 31) 1) = 0 := by
  rw [zero_of h]; rfl

theorem dead_ok (E : Env T K) (conn : Linked (relation T) (support (relation T))) (h : Good T v0 s) (fu : Full s) : dead 1 K s = 0 := by
  obtain ⟨V, φ, Hs, W, R⟩ := Weak.iff.mp h.1
  have M := W.real
  have lb := lab_bit W R
  have ll := lab_lt W R
  have clo : ∀ x, s.c.testBit x = true → V.lab x = deg T (φ x) ∧ V.kn x = V.lab x := fun x hx => by
    obtain ⟨i, o⟩ := (R.c x).mp hx
    have := M.lab x i ((lb x).mp (fu x hx)).2
    exact ⟨this, by rw [this, closed_deg M E.ht i o]⟩
  -- no contradiction in the known degrees
  have b : ∀ y, ¬(Nat.lor (Nat.lor (Nat.land s.c (Nat.xor (Nat.mul F 1) (lab s.l))) (Nat.land (Nat.land s.u (Nat.xor (Nat.mul F 1) (lab s.l))) (Nat.xor (Nat.mul F 1) (Nat.lor (Nat.lor (op 1 K s s.n 0) (op 1 K s s.n 1)) (Nat.lor (op 1 K s s.n 2) (op 1 K s s.n 3))))))
      (orN (fun d => Nat.land (s.l d) (Nat.lor (s.g (Nat.add d 5)) (Nat.land s.c (Nat.xor (Nat.mul F 1) (s.g (Nat.add d 4)))))) 4)).testBit y = true := fun y hy => by
    rw [or_bit, or_bit, an_bit, an_bit, an_bit, no_bi ll, orN_bit] at hy
    rcases hy with (⟨h1, -, h2⟩ | ⟨⟨h1, y32, h2⟩, h3⟩) | ⟨d, hd, h1⟩
    · exact h2 (fu y h1)
    · have i := (R.u y).mp h1
      have l0 : V.lab y = 0 := by by_contra k; exact h2 ((lb y).mpr ⟨i, k⟩)
      obtain ⟨d, hd, -, k⟩ := op_true E W R i l0
      have := no_bit' (Nat.lor (Nat.lor (op 1 K s s.n 0) (op 1 K s s.n 1)) (Nat.lor (op 1 K s s.n 2) (op 1 K s s.n 3))) y32
      rw [this, Bool.not_eq_true', Bool.eq_false_iff] at h3
      refine h3 ?_
      rw [or_bit, or_bit, or_bit]
      interval_cases d
      exacts [Or.inl (Or.inl k), Or.inl (Or.inr k), Or.inr (Or.inl k), Or.inr (Or.inr k)]
    · rw [an_bit, or_bit, an_bit, R.l d hd] at h1
      obtain ⟨⟨i, e⟩, h1⟩ := h1
      have k1 := M.lab y i (by omega)
      have k2 := Real.kn_le M E.ht i
      rcases h1 with h1 | ⟨h1, h2⟩
      · have := ((R.g (d + 5) (by omega) (by omega) y).mp h1).2; omega
      · have g := (R.g (d + 4) (by omega) (by omega) y).mpr ⟨i, by have := (clo y h1).2; omega⟩
        have := no_bit' (s.g (d + 4)) (id_lt R i)
        rw [show Nat.add d 4 = d + 4 from rfl, this, g] at h2
        exact absurd h2 (by simp)
  -- no degree is used too often
  have m : orN (fun d => gt 1 (s.n d) (K.nd d)) 4 = 0 := zero_of fun y hy => by
    obtain ⟨d, hd, k⟩ := (orN_bit _ _ _).mp hy
    have n1 : s.n d ≤ K.nd d := by
      rw [E.nd d hd]
      refine (R.n d hd).trans ((cd_mono (L := V.lab) (M := fun x => if V.id x then V.lab x else 0) fun x i k => by rw [if_pos i]; exact k).trans (cd_le M.map (fun x hx => ?_) (by omega : d + 4 ≠ 0)))
      by_cases i : V.id x
      · simp only [if_pos i] at hx ⊢; exact ⟨i, M.lab x i hx⟩
      · exact absurd (if_neg i) hx
    have := n_31 R hd; have := E.nd31 d hd
    rw [gt_eq (by omega) (by omega), fl_bit] at k
    exact absurd k.1 (by omega)
  have u1 : Nat.land (Nat.xor (Nat.mul F 1) (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight (Nat.xor s.c s.u) 1) (Nat.mul LOW 1)) 31) 1)))
      (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight (Nat.xor s.u (Nat.mul K.all 1)) 1) (Nat.mul LOW 1)) 31) 1)) = 0 := by
    by_cases k : ∃ x ∈ Hs.flatten, True
    · obtain ⟨x, hx, -⟩ := k
      have i := M.flat_id hx
      have cu : ∃ y, 1 ≤ y ∧ (Nat.xor s.c s.u).testBit y = true := ⟨x, i.1, by rw [xo_bit, R.c, R.u]; exact fun k => (k.mpr i).2 hx⟩
      have cl : Lt s.c := lt_of_bit fun y hy => id_lt R ((R.c y).mp hy).1
      rw [nz_eq (xor_lt cl (u_lt R)), no_flag, show flag (¬∃ y, 1 ≤ y ∧ (Nat.xor s.c s.u).testBit y = true) = 0 from if_neg (not_not.mpr cu)]
      exact Nat.zero_and _
    · have e : Hs.flatten = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => k ⟨x, hx, trivial⟩
      have M0 : Wide.Real T z0 V 0 (fun _ => False) [] φ := M.holes (by simp) (by
        have : (Hs.flatMap ring).map Prod.fst = [] := by rw [flat_fst, e]
        rw [List.map_eq_nil_iff.mp this]; simp)
      have n := (M0.done E.ht conn (by have := W.root.2.1; omega)).1
      rw [nz_zero (X := Nat.xor s.u (Nat.mul K.all 1)) fun y hy => ?_]
      · exact Nat.and_zero _
      · rw [xo_bit, R.u, show Nat.mul K.all 1 = K.all from Nat.mul_one _, E.all, all_bit] at hy
        exact hy (by unfold View.id; rw [n])
  show Nat.lor (Nat.lor (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight _ 1) (Nat.mul LOW 1)) 31) 1)) (orN (fun d => gt 1 (s.n d) (K.nd d)) 4)) _ = 0
  rw [nz_zero b, m]
  exact (Nat.zero_or _).trans u1
end Tammes.Lane
