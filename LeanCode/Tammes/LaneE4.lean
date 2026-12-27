import Tammes.LaneE3

/-! # The ends of the lanes: no own lane is left -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B

variable {W G : St → Prop} {R : Rt}

/-- What is proved about the prices: a lane without an error in its stars has a sum of `foldS`, and the mark says that this sum is above the budget. -/
def PriceOk : Prop := ∀ (K : Cas) (rs : ℕ) (Bs : ℕ → ℕ) (d : Tr) (s : St) (S : Sd) (I L L' m j : ℕ), K.n ≤ 32 → j < L → Cm s → ln j (price (ones L) K rs Bs d s S I L' m).a = 0 →
  (∀ c l, c < 4 → (foldS K rs (s.ln j) d c l ⟨0, 0, 0, 0⟩).e = 0 → gt 1 (foldS K rs (s.ln j) d c l ⟨0, 0, 0, 0⟩).sum (Bs c) = 0) → ln j (price (ones L) K rs Bs d s S I L' m).b = 0

theorem ends_of (pz : PriceOk) (sem : Sem R W G) (B : Blk) (J : ℕ) (r : Rs) (L j : ℕ) (h : atEnd R B J R.T r (ones L) L = true) (cl : Cm r.s) (cx : Cx (r.s.ln j)) (hj : j + (1 - B.v) < L)
    (hG : G (r.s.ln j)) (hk : ln j r.k = 0) : False := by
  have hj' : j < L := by omega
  unfold atEnd at h
  dsimp only at h
  obtain ⟨h1, h⟩ := and_tt h
  obtain ⟨m32, hL⟩ := and_tt h1
  obtain ⟨_, h⟩ := and_tt h
  obtain ⟨h2, h3⟩ := and_tt h
  obtain ⟨h4, h5⟩ := and_tt h2
  have hL : L ≤ 2 ^ B.m := by have := ble_ok hL; rwa [show Nat.shiftLeft 1 B.m = 2 ^ B.m from Nat.one_shiftLeft _] at this
  have hd : ln j (dead (ones L) R.K r.s) = 0 := by rw [dead_ln hj' sem.all.1 sem.all.2 cl]; exact sem.dead _ hG
  have h4 := congrArg (ln j) (Nat.eq_of_beq_eq_true h4)
  rw [ln_land, ln_no hj', hd, ln_zero, show Nat.xor (Nat.mul F 1) 0 = F from by decide, land_F (ln_lt _ _)] at h4
  have h6 := shut_ok h5 hj hk hd
    (pz _ _ _ _ _ _ _ _ _ _ _ sem.n32 hj' cl h4 fun c l hc he => sem.price _ c l hG hc he)
  obtain ⟨a, b, h7⟩ := sing_ok sem.hm32 (blt_ok m32) hL hj' h6 cx h3
  exact absurd (h7.symm.trans (sem.test _ b a hG)) (by decide)
end Tammes.Lane.B
