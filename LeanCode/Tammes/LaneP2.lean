import Tammes.LaneP1

/-! # Prices, second part: one lane of a star -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L j : ℕ}

/-! ## The pieces of `starC` for any number of lanes -/
def nxG (O : ℕ) (s : St) (n v X : ℕ) : ℕ :=
  Nat.land (Nat.land (Nat.land (Nat.land (Nat.land (Nat.mul 0xfffffffe O) (Nat.xor (Nat.mul (pat 4) O) (nzf O (Nat.land (sel O (s.p 4) v n) X)))) (Nat.xor (Nat.mul (pat 3) O) (nzf O (Nat.land (sel O (s.p 3) v n) X))))
    (Nat.xor (Nat.mul (pat 2) O) (nzf O (Nat.land (sel O (s.p 2) v n) X)))) (Nat.xor (Nat.mul (pat 1) O) (nzf O (Nat.land (sel O (s.p 1) v n) X)))) (Nat.xor (Nat.mul (pat 0) O) (nzf O (Nat.land (sel O (s.p 0) v n) X)))
def xG (O : ℕ) (s : St) (n v u k : ℕ) : ℕ := Nat.rec u (fun _ X => nxG O s n v X) k
def cdG (O a b c X k : ℕ) : ℕ := Nat.lor (Nat.land (nzf O (Nat.land X a)) (Nat.shiftLeft O k)) (Nat.lor (Nat.land (nzf O (Nat.land X b)) (Nat.shiftLeft O (Nat.add k 1))) (Nat.land (nzf O (Nat.land X c)) (Nat.shiftLeft O (Nat.add k 2))))
def wdG (O : ℕ) (s : St) (v : ℕ) (x : ℕ → ℕ) : ℕ :=
  Nat.lor (orN (fun k => cdG O (Nat.lor (s.l 1) (s.l 3)) (Nat.lor (s.l 2) (s.l 3)) (lab s.l) (x k) (Nat.mul 3 k)) 7)
    (Nat.lor (Nat.lor (Nat.land (nzf O (Nat.land v (Nat.lor (s.l 1) (s.l 3)))) (Nat.shiftLeft O 21)) (Nat.land (nzf O (Nat.land v (Nat.lor (s.l 2) (s.l 3)))) (Nat.shiftLeft O 22)))
      (Nat.lor (Nat.land (nzf O (Nat.land v (s.q 1))) (Nat.shiftLeft O 23)) (Nat.land (nzf O (Nat.land v (no O (Nat.lor (s.q 1) (Nat.mul 2 O))))) (Nat.shiftLeft O 24))))
def knG (O Q : ℕ) : ℕ := Nat.land Q (Nat.mul 0x124924 O)
def q1G (O Q wd : ℕ) : ℕ :=
  Nat.lor (Nat.land (Nat.xor wd Q) (Nat.lor (Nat.mul 7 (Nat.shiftRight (knG O Q) 2)) (Nat.mul 0x1e00000 O)))
    (Nat.lor (Nat.land (Nat.land (Nat.land (Nat.land wd (Nat.mul 0x124924 O)) (no O Q)) (no O (Nat.lor (Nat.shiftLeft wd 1) (Nat.shiftLeft wd 2)))) (no O (spf O 25 Q)))
      (Nat.land (Nat.land (Nat.land (Nat.land wd (Nat.mul 0x124924 O)) (no O Q)) (Nat.land (Nat.shiftLeft wd 1) (Nat.shiftLeft wd 2))) (no O (spf O 26 Q))))
def enG (O h0 h1 : ℕ) (x : ℕ → ℕ) : ℕ :=
  Nat.lor (Nat.land (no O (nzf O (x 3))) (no O (Nat.lor h0 h1))) (Nat.lor (Nat.land (no O (nzf O (x 4))) (Nat.land h0 (no O h1))) (Nat.lor (Nat.land (no O (nzf O (x 5))) (Nat.land h1 (no O h0))) (Nat.land (no O (nzf O (x 6))) (Nat.land h0 h1))))
def stG (O : ℕ) (K : Cas) (s : St) (Q : ℕ) : ℕ := Nat.lor (Nat.land (av O K s.n 0) (no O (spf O 25 Q))) (Nat.land (av O K s.n 3) (no O (spf O 26 Q)))
def fuG (s : St) : ℕ := orN (fun d => Nat.land (s.l d) (s.g (Nat.add d 4))) 4
def prG (O act c0 V : ℕ) : ℕ := Nat.land (Nat.lor (Nat.land V (no O c0)) (Nat.land (Nat.shiftRight V 16) c0)) (Nat.land act (Nat.mul 0x7fff O))

theorem starC_eqG (O : ℕ) (K : Cas) (rs : ℕ) (s : St) (act c0 W Q V : ℕ) (z : Ss) (a : ℕ) : starC O K rs s act c0 W Q V z a =
    ⟨a, Nat.lor z.e (Nat.land act (Nat.lor (Nat.lor (no O (nzf O (Nat.land (oh O W 1) (fuG s)))) (nzf O (Nat.shiftLeft (q1G O Q (wdG O s (oh O W 1) (xG O s K.n (oh O W 1) (oh O W 6)))) 1)))
      (Nat.lor (Nat.lor (enG O (nzf O (Nat.land (oh O W 1) (Nat.lor (s.l 1) (s.l 3)))) (nzf O (Nat.land (oh O W 1) (Nat.lor (s.l 2) (s.l 3)))) (xG O s K.n (oh O W 1) (oh O W 6))) (stG O K s Q)) (nzf O (Nat.land z.seen (oh O W 1)))))),
      Nat.lor z.seen (oh O W 1), Nat.add z.sum (prG O act c0 V)⟩ := rfl

/-! ## Their lanes -/
theorem pat_lt (i : ℕ) : pat i < 2 ^ 32 := lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)
theorem ln_shlO {k : ℕ} (hj : j < L) (hk : k < 32) : ln j (Nat.shiftLeft (ones L) k) = Nat.shiftLeft 1 k := by
  have h1 : 1 < 2 ^ (32 - k) := Nat.one_lt_two_pow (by omega)
  rw [ln_shl (by omega) (by rw [ln_O hj]; exact h1) fun i hi => by rw [ln_O (by omega)]; exact h1, ln_O hj]
theorem orN_congr' {f g : ℕ → ℕ} : ∀ n, (∀ i, i < n → f i = g i) → orN f n = orN g n
  | 0, _ => rfl
  | n + 1, h => by show Nat.lor (orN f n) (f n) = Nat.lor (orN g n) (g n); rw [orN_congr' n fun i hi => h i (by omega), h n (by omega)]
theorem orN_lt' {f : ℕ → ℕ} {m : ℕ} : ∀ n, (∀ i, i < n → f i < 2 ^ m) → orN f n < 2 ^ m
  | 0, _ => Nat.two_pow_pos m
  | n + 1, h => Nat.or_lt_two_pow (orN_lt' n fun i hi => h i (by omega)) (h n (by omega))

section
variable {s : St} (cl : Cm s) {n : ℕ} (hn : n ≤ 32)
include cl

theorem nxG_free (v X : ℕ) : Free (nxG (ones L) s n v X) := (((((free_start L).land_l _).land_l _).land_l _).land_l _).land_l _
omit cl in
theorem xG_free {u : ℕ} (hu : Free u) (v : ℕ) (k : ℕ) (cl : Cm s) : Free (xG (ones L) s n v u k) := by
  cases k with
  | zero => exact hu
  | succ k => exact nxG_free cl _ _

include hn
theorem nxG_ln (hj : j < L) (v X : ℕ) : ln j (nxG (ones L) s n v X) = nxG 1 (s.ln j) n (ln j v) (ln j X) := by
  have fr : ∀ b, Free (Nat.land (sel (ones L) (s.p b) v n) X) := fun b => (Free.sel (cl.p b) _ _ _).land_l _
  unfold nxG
  simp only [ln_land, ln_xor, ln_con hj (pat_lt _), ln_con hj (show 0xfffffffe < 2 ^ 32 by decide), ln_nz hj (fr _), ln_sel hj hn]
  rfl
theorem xG_ln (hj : j < L) (v u : ℕ) : ∀ k, ln j (xG (ones L) s n v u k) = xG 1 (s.ln j) n (ln j v) (ln j u) k
  | 0 => rfl
  | k + 1 => by
    show ln j (nxG (ones L) s n v (xG (ones L) s n v u k)) = nxG 1 (s.ln j) n (ln j v) (xG 1 (s.ln j) n (ln j v) (ln j u) k)
    rw [nxG_ln cl hn hj, xG_ln hj v u k]
end

theorem cdG_ln (hj : j < L) {a b c X k : ℕ} (hX : Free X) (hk : k + 2 < 32) : ln j (cdG (ones L) a b c X k) = cdG 1 (ln j a) (ln j b) (ln j c) (ln j X) k := by
  unfold cdG
  simp only [ln_land, ln_lor, ln_nz hj (hX.land_l _), ln_shlO hj (show k < 32 by omega), ln_shlO hj (show Nat.add k 1 < 32 by show k + 1 < 32; omega), ln_shlO hj (show Nat.add k 2 < 32 from hk)]

theorem wdG_ln (hj : j < L) (s : St) {v : ℕ} (hv : Free v) {x : ℕ → ℕ} (hx : ∀ k, Free (x k)) : ln j (wdG (ones L) s v x) = wdG 1 (s.ln j) (ln j v) (fun k => ln j (x k)) := by
  have h1 : ln j (orN (fun k => cdG (ones L) (Nat.lor (s.l 1) (s.l 3)) (Nat.lor (s.l 2) (s.l 3)) (lab s.l) (x k) (Nat.mul 3 k)) 7) =
      orN (fun k => cdG 1 (Nat.lor (ln j (s.l 1)) (ln j (s.l 3))) (Nat.lor (ln j (s.l 2)) (ln j (s.l 3))) (lab fun d => ln j (s.l d)) (ln j (x k)) (Nat.mul 3 k)) 7 := by
    rw [ln_orN]
    refine orN_congr' 7 fun k hk => ?_
    beta_reduce
    rw [cdG_ln (k := Nat.mul 3 k) hj (hx k) (show 3 * k + 2 < 32 by omega), ln_lor, ln_lor, lab_ln]
  unfold wdG
  simp only [ln_lor, h1, ln_land, ln_nz hj (hv.land_l _), ln_no hj, ln_con hj (show 2 < 2 ^ 32 by decide), ln_shlO hj (show 21 < 32 by decide), ln_shlO hj (show 22 < 32 by decide), ln_shlO hj (show 23 < 32 by decide), ln_shlO hj (show 24 < 32 by decide)]
  rfl

theorem shl1_lt {k m : ℕ} (h : k < m) (a : ℕ) : Nat.land a (Nat.shiftLeft 1 k) < 2 ^ m := by
  refine land_lt_right ?_
  show 1 <<< k < 2 ^ m
  rw [Nat.one_shiftLeft]; exact Nat.pow_lt_pow_right (by decide) h
theorem wdG_lt (s : St) (v : ℕ) (x : ℕ → ℕ) : wdG 1 s v x < 2 ^ 25 := by
  have o : ∀ {a b : ℕ}, a < 2 ^ 25 → b < 2 ^ 25 → Nat.lor a b < 2 ^ 25 := fun h h' => Nat.or_lt_two_pow h h'
  refine o (orN_lt' 7 fun k hk => ?_) (o (o (shl1_lt (by decide) _) (shl1_lt (by decide) _)) (o (shl1_lt (by decide) _) (shl1_lt (by decide) _)))
  exact o (shl1_lt (show 3 * k < 25 by omega) _) (o (shl1_lt (show 3 * k + 1 < 25 by omega) _) (shl1_lt (show 3 * k + 2 < 25 by omega) _))

end Tammes.Lane.B
