import Tammes.RepRead

/-! # The rule of the representative: the two sums and the comparison of the opposite degrees -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {w : ℕ} {V : View} {φ : ℕ → Fin nv} {i j g n e a d D : ℕ} {K : ℕ → Bool} {Tb : Tr}

/-- weight of the star `v`, read from `u`: the bits 0 to 23 of the entry -/
def wt (Tb : Tr) (T : Atlas nv) (v u : Fin nv) : ℕ := Nat.land (ent Tb T v u) 0xffffff

theorem D_eq (hD : D = 192 + 8 * d) (p : ℕ) : Nat.beq (192 + 8 * p) D = decide (p = d) := by
  rw [nbeq, hD]; exact decide_eq_decide.mpr (by omega)

theorem root_byte (R : Rd T w V φ) (id1 : V.id 1) (hi : i ≤ 31) : Nat.land (Nat.shiftRight w (Nat.add 256 (8 * i))) 255 = 8 * V.τ i 1 := R.third hi id1

/-- The sum over the ring of `j` contains the weights of all neighbours of another degree that are no neighbours of the root. -/
theorem left_ok (R : Rd T w V φ) (r : T.Regular) (t1 : rget Tb 1 = 0) (hD : D = 192 + 8 * d) (id1 : V.id 1) (hj : V.id j) (F : Full T V φ j) :
    ∀ n u i s, V.id i → φ i = u → T.edge (φ j) u →
    left Tb w (Nat.land w low0) D (8 * j) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) K n (8 * i) s = true →
    ∃ s', K s' = true ∧ s + ∑ k ∈ (range n).filter (fun k => deg T (T.ringAt (φ j) u k) ≠ d ∧ ¬T.edge (φ 1) (T.ringAt (φ j) u k)), wt Tb T (T.ringAt (φ j) u k) (φ j) ≤ s'
  | 0, _, _, s, _, _, _, h => ⟨s, h, by simp⟩
  | n + 1, u, i, s, id, hu, ed, h => by
    obtain ⟨Bd, M⟩ := R.map
    have i31 := (R.id31 id).2
    change @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool)
        (left Tb w (Nat.land w low0) D (8 * j) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) K n
          (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) (8 * i)) 255) s)
        (addL Tb w (Nat.land w low0) (8 * i) (8 * j) s (left Tb w (Nat.land w low0) D (8 * j) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) K n
          (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) (8 * i)) 255)))
        (Nat.beq (Nat.land (Nat.shiftRight w (Nat.add 256 (8 * i))) 255) 0))
      (left Tb w (Nat.land w low0) D (8 * j) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) K n
        (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * j))) low) (8 * i)) 255) s)
      (Nat.beq (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * i)) 255) D) = true at h
    rw [R.enc.row_eq (R.id31 hj).1 (R.id31 hj).2 i31, root_byte R id1 i31] at h
    -- the next neighbour
    obtain ⟨x, h1, h2, h3, h4, h5⟩ := F u ed
    have xi : x = i := M.inj _ _ h1 id (h3.trans hu.symm)
    subst xi
    have idm := (M.dom _ _ h4).2.2
    have em : φ (V.τ x j) = T.turn u (φ j) := by rw [← (M.edge _ _ h4).2, hu]
    have edm : T.edge (φ j) (T.turn u (φ j)) := r.post (r.rev ed)
    have ih := fun s h => left_ok R r t1 hD id1 hj F n (T.turn u (φ j)) _ s idm em edm h
    have nx : ∀ k, T.ringAt (φ j) u (k + 1) = T.ringAt (φ j) (T.turn u (φ j)) k := fun k => Function.iterate_succ_apply _ _ _
    have split : ∑ k ∈ (range (n + 1)).filter (fun k => deg T (T.ringAt (φ j) u k) ≠ d ∧ ¬T.edge (φ 1) (T.ringAt (φ j) u k)), wt Tb T (T.ringAt (φ j) u k) (φ j) =
        (∑ k ∈ (range n).filter (fun k => deg T (T.ringAt (φ j) (T.turn u (φ j)) k) ≠ d ∧ ¬T.edge (φ 1) (T.ringAt (φ j) (T.turn u (φ j)) k)),
          wt Tb T (T.ringAt (φ j) (T.turn u (φ j)) k) (φ j)) + if deg T u ≠ d ∧ ¬T.edge (φ 1) u then wt Tb T u (φ j) else 0 := by
      rw [sum_filter, sum_range_succ', sum_filter]
      simp only [nx]; rfl
    rw [split]
    have dgx : Nat.land (Nat.shiftRight (Nat.land w low0) (8 * x)) 255 = 192 + 8 * deg T (φ x) := by
      rcases R.dg i31 with z | ⟨-, -, -, z⟩
      · exfalso
        rw [low0_byt i31, if_neg (by have := id.1; omega), R.enc.lab x id.1 i31, code, if_neg h2] at z
        omega
      · exact z
    rw [dgx, D_eq hD, hu, brec, brec, nbeq] at h
    simp only [decide_eq_true_eq] at h
    split_ifs at h with c1 c2
    · obtain ⟨s', k, le⟩ := ih s h
      exact ⟨s', k, by rw [if_neg (by simp [c1])]; simpa using le⟩
    · obtain ⟨-, -, h⟩ := addL_ok R r t1 i31 (R.id31 hj).2 (u := φ j) (fun _ => rfl) h
      obtain ⟨s', k, le⟩ := ih _ h
      refine ⟨s', k, ?_⟩
      rw [hu] at le
      have : (if deg T u ≠ d ∧ ¬T.edge (φ 1) u then wt Tb T u (φ j) else 0) ≤ wt Tb T u (φ j) := by split_ifs <;> simp
      unfold wt at *
      omega
    · obtain ⟨s', k, le⟩ := ih s h
      refine ⟨s', k, ?_⟩
      have : T.edge (φ 1) u := by
        rw [← hu]; exact r.rev (M.edge x 1 (by omega)).1
      rw [if_neg (by simp [this])]; simpa using le

/-- The second sum: only weights of neighbours of the root of another degree that are no neighbours of `j`. -/
theorem right_ok (R : Rd T w V φ) (r : T.Regular) (t1 : rget Tb 1 = 0) (hD : D = 192 + 8 * d) (id1 : V.id 1) (hj : V.id j) (F : Full T V φ j) :
    ∀ n Q p s, right Tb w (Nat.land w low0) D (8 * j) K n Q p s = true →
    ∃ A : Finset ℕ, (∀ i ∈ A, p < 8 * i ∧ V.id i ∧ deg T (φ i) ≠ d ∧ T.edge (φ 1) (φ i) ∧ ¬T.edge (φ j) (φ i)) ∧ K (s + ∑ i ∈ A, wt Tb T (φ i) (φ 1)) = true
  | 0, _, _, s, h => ⟨∅, by simp, by rw [sum_empty]; exact h⟩
  | n + 1, Q, p, s, h => by
    obtain ⟨Bd, M⟩ := R.map
    obtain ⟨i, i31, q⟩ := land248 Q
    change @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false
        (addL Tb w (Nat.land w low0) (Nat.land Q 248) 8 s (right Tb w (Nat.land w low0) D (8 * j) K n (Nat.shiftRight Q 8) (Nat.land Q 248)))
        (Nat.beq (Nat.land (Nat.shiftRight w (Nat.add (Nat.mul 32 (8 * j)) (Nat.land Q 248))) 255) 0)) false
        (Nat.beq (Nat.land (Nat.shiftRight w (Nat.add 256 (Nat.land Q 248))) 255) 0)) false
        (Nat.beq (Nat.land (Nat.shiftRight (Nat.land w low0) (Nat.land Q 248)) 255) D)) false (Nat.ble (Nat.land Q 248) p)) (K s) (Nat.beq (Nat.land Q 248) 0) = true at h
    rw [q, root_byte R id1 i31, R.third i31 hj] at h
    simp only [brec, nbeq, nble, decide_eq_true_eq] at h
    split_ifs at h with c1 c2 c3 c4 c5
    · exact ⟨∅, by simp, by simpa using h⟩
    · obtain ⟨id, z, h⟩ := addL_ok R r t1 i31 (show 1 ≤ 31 by norm_num) (u := φ 1) (fun _ => rfl) h
      obtain ⟨A, hA, k⟩ := right_ok R r t1 hD id1 hj F n _ _ _ h
      have ni : i ∉ A := fun hi => by have := (hA i hi).1; omega
      refine ⟨insert i A, fun x hx => ?_, ?_⟩
      · rcases mem_insert.mp hx with rfl | hx
        · refine ⟨by omega, id, fun c => c3 (by rw [z, hD, c]), r.rev (M.edge x 1 (by omega)).1, fun c => ?_⟩
          obtain ⟨y, h1, -, h3, h4, -⟩ := F _ c
          have := M.inj _ _ h1 id h3
          subst this; omega
        · obtain ⟨k1, k2⟩ := hA x hx; exact ⟨by omega, k2⟩
      · rw [sum_insert ni, ← add_assoc]; exact k

/-- the opposite degree in the orientation `g` -/
theorem opp_ok (R : Rd T w V φ) (r : T.Regular) (hi : V.id i) (hj : V.id j) (h : opp w (Nat.land w low0) g (8 * i) (8 * j) ≠ 0) :
    opp w (Nat.land w low0) g (8 * i) (8 * j) = 192 + 8 * deg T ((Ori g T).turn (φ i) (φ j)) := by
  have e : opp w (Nat.land w low0) g (8 * i) (8 * j) = Nat.land (Nat.shiftRight (Nat.land w low0) (8 * τg V g i j)) 255 := by
    show Nat.land (Nat.shiftRight (Nat.land w low0) (nxt w (8 * j) g (8 * i))) 255 = _
    rw [R.nxt hi hj]
  rw [e] at h ⊢
  rcases R.dg (R.τg31 hi hj) with z | ⟨id, -, -, z⟩
  · exact absurd z h
  · obtain ⟨-, -, -, -, t⟩ := R.go r (show τg V g i j ≠ 0 by have := id.1; omega)
    rw [z, t]

theorem ahead_ok (R : Rd T w V φ) (r : T.Regular) (id1 : V.id 1) (hj : V.id j) : ∀ n i m, V.id i → V.id m →
    ahead w (Nat.land w low0) (8 * j) g n (8 * i) (8 * m) = true → oppl (Ori g T) (φ j) n (φ i) < oppl T (φ 1) n (φ m)
  | 0, _, _, _, _, h => absurd h (by simp [ahead])
  | n + 1, i, m, hi, hm, h => by
    change @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool)
        (Nat.blt (opp w (Nat.land w low0) g (8 * i) (nxt w (8 * j) g (8 * i))) (opp w (Nat.land w low0) 0 (8 * m) (nxt w (8 * 1) 0 (8 * m))))
        (ahead w (Nat.land w low0) (8 * j) g n (nxt w (8 * j) g (8 * i)) (nxt w (8 * 1) 0 (8 * m)))
        (Nat.beq (opp w (Nat.land w low0) g (8 * i) (nxt w (8 * j) g (8 * i))) (opp w (Nat.land w low0) 0 (8 * m) (nxt w (8 * 1) 0 (8 * m))))) false
        (Nat.beq (opp w (Nat.land w low0) g (8 * i) (nxt w (8 * j) g (8 * i))) 0)) false (Nat.beq (nxt w (8 * 1) 0 (8 * m)) 0)) false (Nat.beq (nxt w (8 * j) g (8 * i)) 0) = true at h
    rw [R.nxt hi hj, R.nxt hm id1] at h
    simp only [brec, nbeq, decide_eq_true_eq] at h
    split_ifs at h with c1 c2 c3 c4
    · obtain ⟨-, -, a1, -, a2⟩ := R.go r (show τg V g i j ≠ 0 by omega)
      obtain ⟨-, -, b1, -, b2⟩ := R.go r (show τg V 0 m 1 ≠ 0 by omega)
      have o1 := opp_ok R r hi a1 c3
      have o2 := opp_ok R r hm b1 (g := 0) (by rw [← c4]; exact c3)
      have ih := ahead_ok R r id1 hj n _ _ a1 b1 h
      rw [o1, o2, a2, b2] at c4
      rw [a2, b2] at ih
      rw [oppl, oppl, Ori.deg]
      have e0 : Ori 0 T = T := rfl
      rw [e0] at ih c4
      exact List.cons_lt_cons_iff.mpr (Or.inr ⟨by omega, ih⟩)
    · obtain ⟨-, -, a1, -, a2⟩ := R.go r (show τg V g i j ≠ 0 by omega)
      obtain ⟨-, -, b1, -, b2⟩ := R.go r (show τg V 0 m 1 ≠ 0 by omega)
      have h := Nat.ble_eq.mp h
      have o1 := opp_ok R r hi a1 c3
      have o2 := opp_ok R r hm b1 (g := 0) (by omega)
      rw [o1, o2, a2, b2] at h
      rw [oppl, oppl, Ori.deg]
      have e0 : Ori 0 T = T := rfl
      rw [e0] at h
      exact List.cons_lt_cons_iff.mpr (Or.inl (by omega))

theorem words_ok (R : Rd T w V φ) (r : T.Regular) (id1 : V.id 1) (id2 : V.id 2) (hj : V.id j) {u f : ℕ} (hu : V.id u)
    (h : words w (Nat.land w low0) (8 * j) g (8 * u) n a f = true) : a < f ∨ a = f ∧ oppl (Ori g T) (φ j) n (φ u) < oppl T (φ 1) n (φ 2) := by
  change @Bool.rec (fun _ => Bool) (@Bool.rec (fun _ => Bool) false (ahead w (Nat.land w low0) (8 * j) g n (8 * u) (8 * 2)) (Nat.beq a f)) true (Nat.blt a f) = true at h
  simp only [brec, nbeq, decide_eq_true_eq] at h
  split_ifs at h with c1 c2
  · exact Or.inl (Nat.ble_eq.mp c1)
  · exact Or.inr ⟨c2, ahead_ok R r id1 hj n u 2 hu id2 h⟩

end Tammes.Big.Rep
