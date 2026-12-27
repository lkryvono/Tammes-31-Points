import Tammes.SlimLane
import Tammes.SlimTab

/-! # The comparison of all faces at all levels and parts is right (worker A)

`core_ok`: if the test `core` of Tammes/SlimK.lean accepts, then for every known face, every level `r` and all parts `i + j + k = m` the sum of the values of its three sides is at most the lane of `Z`. -/

noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open Tammes.Packed
open CertK (up lw)

/-! ## Numbers in numbers -/
theorem pack_flat (w g : ℕ) (F : ℕ → ℕ) : ∀ N, packSum w (N * g) F = packSum (w * g) N fun k => packSum w g fun z => F (k * g + z)
  | 0 => by simp
  | N + 1 => by
    have e : packSum (w * g) (N + 1) (fun k => packSum w g fun z => F (k * g + z)) = packSum (w * g) N (fun k => packSum w g fun z => F (k * g + z)) + (packSum w g fun z => F (N * g + z)) * 2 ^ (w * g * N) := by
      unfold packSum; rw [sum_range_succ]
    rw [e, ← pack_flat w g F N, packSum_split w (N * g) ((N + 1) * g) F (by rw [Nat.succ_mul]; omega), show (N + 1) * g - N * g = g by rw [Nat.succ_mul]; omega, mul_comm (2 ^ _), show w * (N * g) = w * g * N by ring]
    congr 2; exact packSum_congr _ _ fun j _ => by rw [add_comm]
theorem pack_mul (w g N : ℕ) (g0 : 0 < g) (a t : ℕ → ℕ) : packSum (w * g) N a * packSum w g t = packSum w (N * g) fun q => a (q / g) * t (q % g) := by
  rw [pack_flat, mul_comm, ← packSum_mul]
  refine packSum_congr _ _ fun k _ => ?_
  rw [mul_comm, ← packSum_mul]
  exact packSum_congr _ _ fun z hz => by rw [Nat.mul_comm k g, Nat.mul_add_div g0, Nat.div_eq_of_lt hz, Nat.mul_add_mod, Nat.mod_eq_of_lt hz, add_zero]
theorem pkL_eq (f : ℕ → ℕ) : ∀ (L : List ℕ) (g : ℕ), L.length ≤ g → pkL f L = packSum 50 g fun z => (L.map f).getD z 0
  | [], g, _ => by simp [pkL, packSum]
  | r :: L, 0, h => by simp at h
  | r :: L, g + 1, h => by
    have e : pkL f (r :: L) = f r + 1125899906842624 * pkL f L := rfl
    rw [e, packSum_succ, pkL_eq f L g (by simpa using h)]; rfl

/-! ## The values of a side -/
/-- the eight tables -/
def tf (c r i : ℕ) : ℕ := match c with
  | 0 => up 0 r i | 1 => lw 1 r i | 2 => up 4 r i | 3 => lw 5 r i | 4 => up 6 r i | 5 => lw 7 r i | 6 => up 2 r i | _ => lw 3 r i
/-- `v c k`: the factor of the table `c` in the lane `k` -/
def cval (v : ℕ → ℕ → ℕ) (k r i : ℕ) : ℕ := ∑ c ∈ range 8, v c k * tf c r i
def lvt (c : ℕ) (L : List ℕ) (i z : ℕ) : ℕ := (L.map fun r => tf c r i).getD z 0
def cvl (v : ℕ → ℕ → ℕ) (L : List ℕ) (i k z : ℕ) : ℕ := ∑ c ∈ range 8, v c k * lvt c L i z
theorem lvt_le {L : List ℕ} {i : ℕ} (h : ∀ r ∈ L, ∀ c, tf c r i ≤ 524287) (c z : ℕ) : lvt c L i z ≤ 524287 := by
  unfold lvt
  rcases Nat.lt_or_ge z L.length with a | a
  · rw [List.getD_eq_getElem _ _ (by simpa using a), List.getElem_map]; exact h _ (List.getElem_mem _) c
  · rw [List.getD_eq_default _ _ (by simpa using a)]; omega
theorem cvl_le {v : ℕ → ℕ → ℕ} {L : List ℕ} {i k : ℕ} (h : ∀ r ∈ L, ∀ c, tf c r i ≤ 524287) (z : ℕ) : cvl v L i k z ≤ 524287 * ∑ c ∈ range 8, v c k := by
  unfold cvl; rw [mul_sum]; exact sum_le_sum fun c _ => by rw [mul_comm]; exact Nat.mul_le_mul_right _ (lvt_le h c z)
theorem cvl_eq {v : ℕ → ℕ → ℕ} {L : List ℕ} {i k z : ℕ} (hz : z < L.length) : cvl v L i k z = cval v k L[z] i := by
  unfold cvl cval lvt; exact sum_congr rfl fun c _ => by rw [List.getD_eq_getElem _ _ (by simpa using hz), List.getElem_map]

/-- the factors as numbers -/
structure Fac (g n : ℕ) (V : T8) (v : ℕ → ℕ → ℕ) (b : ℕ) : Prop where
  AU : Rep (50 * g) (3 * n) V.AU (v 0) b
  AL : Rep (50 * g) (3 * n) V.AL (v 1) b
  NU : Rep (50 * g) (3 * n) V.NU (v 2) b
  NL : Rep (50 * g) (3 * n) V.NL (v 3) b
  QU : Rep (50 * g) (3 * n) V.QU (v 4) b
  QL : Rep (50 * g) (3 * n) V.QL (v 5) b
  XU : Rep (50 * g) (3 * n) V.XU (v 6) b
  XL : Rep (50 * g) (3 * n) V.XL (v 7) b

variable {g n nf m b i : ℕ} {V : T8} {v : ℕ → ℕ → ℕ} {L : List ℕ} {B : List (List ℕ)}
theorem blk_ok (g0 : 0 < g) (F : Fac g n V v b) (hL : L.length ≤ g) (h : ∀ r ∈ L, ∀ c, tf c r i ≤ 524287) (hv : ∀ k < 3 * n, ∑ c ∈ range 8, v c k ≤ 268435456) :
    Rep 50 (3 * (n * g)) (blk V (tb L i)) (fun q => cvl v L i (q / g) (q % g)) 140737488355328 := by
  refine ⟨?_, fun q hq => (cvl_le h _).trans ?_⟩
  · have e : ∀ c < 8, ∀ X, Rep (50 * g) (3 * n) X (v c) b → X * pkL (fun r => tf c r i) L = packSum 50 (3 * (n * g)) fun q => v c (q / g) * lvt c L i (q % g) := fun c _ X r => by
      rw [r.eq, pkL_eq _ L g hL, pack_mul _ _ _ g0, mul_assoc]; rfl
    have t : blk V (tb L i) = ∑ c ∈ range 8, packSum 50 (3 * (n * g)) fun q => v c (q / g) * lvt c L i (q % g) := by
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]
      rw [← e 0 (by norm_num) _ F.AU, ← e 1 (by norm_num) _ F.AL, ← e 2 (by norm_num) _ F.NU, ← e 3 (by norm_num) _ F.NL, ← e 4 (by norm_num) _ F.QU, ← e 5 (by norm_num) _ F.QL, ← e 6 (by norm_num) _ F.XU,
        ← e 7 (by norm_num) _ F.XL]
      unfold blk tb tf; simp only [Nat.add_eq, Nat.mul_eq]; ring
    rw [t, ← packSum_sum]; rfl
  · have := hv (q / g) (Nat.div_lt_of_lt_mul (by rw [mul_comm g, mul_assoc]; exact hq)); omega

variable {s N Z : ℕ} {h : ℕ → ℕ}
theorem mapR_eq (h : List T8 → ℕ) (T : List (List T8)) : mapR h T = T.map h := by
  induction T with
  | nil => rfl
  | cons a T ih => rw [List.map_cons, ← ih]; rfl
theorem revR_eq (T : List (List T8)) : revR T = T.reverse := by
  have : ∀ T R : List (List T8), (List.rec (motive := fun _ => List (List T8) → List (List T8)) (fun R => R) (fun a _ ih R => ih (List.cons a R)) T R : List (List T8)) = T.reverse ++ R := by
    intro T
    induction T with
    | nil => intro R; rfl
    | cons a T ih => intro R; exact (ih (a :: R)).trans (by simp)
  exact (this T []).trans (List.append_nil _)
theorem join_ok {X Y l : ℕ} {F G : ℕ → ℕ} (hs : s = 50 * N) (q : Rep 50 (l * N) Y F b) (r : Rep 50 N X G b) :
    Rep 50 ((l + 1) * N) (Y <<< s + X) (fun q => if q < N then G q else F (q - N)) b := by
  refine ⟨?_, fun k hk => ?_⟩
  · rw [packSum_split 50 N ((l + 1) * N) _ (by rw [Nat.succ_mul]; omega), show (l + 1) * N - N = l * N by rw [Nat.succ_mul]; omega, Nat.shiftLeft_eq, r.eq, q.eq, hs, add_comm, mul_comm (packSum _ _ _)]
    congr 1
    · exact packSum_congr _ _ fun j hj => (if_pos hj).symm
    · congr 1; exact packSum_congr _ _ fun j _ => by rw [if_neg (by omega), Nat.add_sub_cancel]
  · split_ifs with a
    · exact r.le k a
    · exact q.le _ (by rw [Nat.succ_mul] at hk; omega)
theorem rowS_ok (N0 : 0 < N) (hs : s = 50 * N) {G : List ℕ → ℕ → ℕ} : ∀ B : List (List ℕ), (∀ L ∈ B, Rep 50 N (h (blk V (tb L i))) (G L) b) →
    Rep 50 (B.length * N) (rowS s h V (B.map fun L => tb L i)) (fun q => G (B.getD (q / N) []) (q % N)) b
  | [], _ => ⟨by simp [rowS], fun j hj => by simp at hj⟩
  | L :: B, H => by
    have := join_ok hs (rowS_ok N0 hs B fun L hL => H L (List.mem_cons_of_mem _ hL)) (H L (List.mem_cons_self ..))
    refine this.congr fun q _ => ?_
    split_ifs with a
    · rw [Nat.div_eq_of_lt a, Nat.mod_eq_of_lt a]; rfl
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + N := ⟨q - N, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_div_right _ N0, Nat.add_mod_right]; rfl
theorem rep_ok (N0 : 0 < N) (hs : s = 50 * N) {F : ℕ → ℕ} (H : Rep 50 N Z F b) : ∀ R : List T8, Rep 50 (R.length * N) (rep s Z R) (fun q => F (q % N)) b
  | [] => ⟨by simp [rep], fun j hj => by simp at hj⟩
  | L :: B => by
    have := join_ok hs (rep_ok N0 hs H B) H
    refine this.congr fun q _ => ?_
    split_ifs with a
    · rw [Nat.mod_eq_of_lt a]
    · obtain ⟨k, rfl⟩ : ∃ k, q = k + N := ⟨q - N, by omega⟩
      rw [Nat.add_sub_cancel, Nat.add_mod_right]

/-! ## The pairs -/
theorem prs_ok {H z : ℕ} : ∀ (R : List ℕ) (acc : ℕ) (bs : List ℕ), has (prs z R acc bs) H = true → has acc H = true ∧ ∀ j < R.length, j < bs.length → has (z - (bs.getD j 0 + R.getD j 0)) H = true
  | [], acc, bs, h => ⟨h, fun j hj => by simp at hj⟩
  | c :: R, acc, [], h => ⟨h, fun j _ hj => by simp at hj⟩
  | c :: R, acc, b :: bs, h => by
    obtain ⟨h1, h2⟩ := prs_ok R (acc &&& (z - (b + c))) bs h
    obtain ⟨h3, h4⟩ := has_and h1
    refine ⟨h3, fun j hj hb => ?_⟩
    cases j with
    | zero => exact h4
    | succ j => exact h2 j (by simpa using hj) (by simpa using hb)
theorem prss_ok {H : ℕ} {Bs : List ℕ} : ∀ (Zs : List ℕ) (acc : ℕ) (Cs : List ℕ), has (prss Bs Zs acc Cs) H = true →
    has acc H = true ∧ ∀ i < Zs.length, ∀ j < Bs.length, i + j < Cs.length → has (Zs.getD i 0 - (Bs.getD j 0 + Cs.getD (i + j) 0)) H = true
  | [], acc, Cs, h => ⟨h, fun i hi => by simp at hi⟩
  | z :: Zs, acc, [], h => ⟨h, fun i _ j _ hj => by simp at hj⟩
  | z :: Zs, acc, c :: Cs, h => by
    obtain ⟨h1, h2⟩ := prss_ok Zs (prs z (c :: Cs) acc Bs) Cs h
    obtain ⟨h3, h4⟩ := prs_ok _ _ _ h1
    refine ⟨h3, fun i hi j hj hc => ?_⟩
    cases i with
    | zero => rw [zero_add] at hc ⊢; exact h4 j hc hj
    | succ i =>
      have := h2 i (by simpa using hi) j hj (by simp at hc; omega)
      rw [show i + 1 + j = (i + j) + 1 by ring]; exact this

/-- **The comparison.** `n`: number of lanes of a side, `nf ≤ n` faces are tested -/
theorem core_ok (g0 : 0 < g) (n0 : 0 < n) (hB : ∀ L ∈ B, L.length ≤ g) (hT : ∀ L ∈ B, ∀ r ∈ L, ∀ i ≤ m, ∀ c, tf c r i ≤ 524287) (F : Fac g n V v b) (hv : ∀ k < 3 * n, ∑ c ∈ range 8, v c k ≤ 268435456)
    {R0 : List T8} (hR : R0.length = B.length) (hn : nf ≤ n) {s Z H o1 on1 : ℕ} {z : ℕ → ℕ} (hs : s = 50 * g * n) (rZ : Rep (50 * g) n Z z 562949953421311)
    (hz : ∀ i < n, 262144 * ((∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (n + i)) + ∑ c ∈ range 8, v c (2 * n + i)) ≤ z i) (r1 : Rep (50 * g) n o1 (fun _ => 1) 1) (r2 : Rep (50 * g) nf on1 (fun _ => 1) 1)
    (h : core (tabs m B) R0 s (2 ^ s - 1) ((Z + o1 * 492581209243648) * on 50 g) (on1 * 562949953421312 * on 50 g) V.AU V.AL V.NU V.NL V.QU V.QL V.XU V.XL = true) :
    ∀ i < nf, ∀ L ∈ B, ∀ r ∈ L, ∀ i0 i1 i2, i0 + i1 + i2 = m → cval v i r i0 + cval v (n + i) r i1 + cval v (2 * n + i) r i2 + 70368744177664 ≤ z i := by
  intro i hi L hL r hr i0 i1 i2 him
  have N0 : 0 < n * g := Nat.mul_pos n0 g0
  have hs' : s = 50 * (n * g) := by rw [hs]; ring
  -- the numbers of the rows
  have sd := fun (L : List ℕ) (hL : L ∈ B) (i : ℕ) (hi : i ≤ m) => (blk_ok g0 F (hB L hL) (fun r hr => hT L hL r hr i hi) hv).side (by norm_num)
  have dv : ∀ a q : ℕ, (a * (n * g) + q) / g = a * n + q / g ∧ (a * (n * g) + q) % g = q % g := fun a q => by
    rw [← mul_assoc, mul_comm (a * n) g]; exact ⟨Nat.mul_add_div g0 _ _, Nat.mul_add_mod _ _ _⟩
  have ra : ∀ i ≤ m, _ := fun i hi => rowS_ok (V := V) (h := fun P => Nat.land P (2 ^ s - 1)) (i := i) (G := fun L q => cvl v L i (q / g) (q % g)) N0 hs' B fun L hL => by rw [hs']; exact (sd L hL i hi).1
  have rb : ∀ i ≤ m, _ := fun i hi => rowS_ok (V := V) (h := fun P => Nat.land (Nat.shiftRight P s) (2 ^ s - 1)) (i := i) (G := fun L q => cvl v L i (n + q / g) (q % g)) N0 hs' B fun L hL => by
    rw [hs']; exact (sd L hL i hi).2.1.congr fun q _ => by have := dv 1 q; rw [one_mul, one_mul] at this; rw [this.1, this.2]
  have rc : ∀ i ≤ m, _ := fun i hi => rowS_ok (V := V) (h := fun P => Nat.shiftRight P (Nat.mul 2 s)) (i := i) (G := fun L q => cvl v L i (2 * n + q / g) (q % g)) N0 hs' B fun L hL => by
    rw [hs']; exact (sd L hL i hi).2.2.congr fun q _ => by have := dv 2 q; rw [this.1, this.2]
  -- the bound in all blocks
  have o50 := rep_on (W := 50) (by norm_num) g
  have cp : ∀ {k : ℕ} {X c : ℕ} {f : ℕ → ℕ}, Rep (50 * g) k X f c → Rep 50 (k * g) (X * on 50 g) (fun q => f (q / g)) c := fun {k X c f} r =>
    ⟨by rw [r.eq, o50.eq, pack_mul _ _ _ g0]; exact packSum_congr _ _ fun _ _ => mul_one _, fun q hq => r.le _ (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hq))⟩
  have rX := rep_ok N0 hs' ((cp (rZ.add (r1.cst 492581209243648)))) R0
  have rH : Rep 50 (n * g) (on1 * 562949953421312 * on 50 g) (fun q => if q / g < nf then 2 ^ 49 else 0) 562949953421312 := by
    have a := cp (r2.cst 562949953421312)
    refine ⟨?_, fun q _ => by split_ifs <;> norm_num⟩
    have le : nf * g ≤ n * g := Nat.mul_le_mul_right _ hn
    rw [a.eq, packSum_split 50 (nf * g) (n * g) _ le]
    have e0 : (packSum 50 (n * g - nf * g) fun j => if (j + nf * g) / g < nf then 2 ^ 49 else 0) = 0 := by
      unfold packSum; refine sum_eq_zero fun j _ => ?_
      dsimp only
      rw [if_neg (by rw [mul_comm nf g, Nat.add_mul_div_left _ _ g0]; exact Nat.not_lt.mpr (Nat.le_add_left _ _)), zero_mul]
    rw [e0, mul_zero, add_zero]
    exact packSum_congr _ _ fun j hj => (if_pos (Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hj))).symm
  have rH' := rep_ok N0 hs' rH R0
  rw [hR] at rX rH'
  -- the pairs
  have im : i0 ≤ m ∧ i1 ≤ m ∧ i2 ≤ m := by omega
  have tl : (tabs m B).length = m + 1 := by simp [tabs]
  have tg : ∀ (f : List T8 → ℕ) (i : ℕ), i ≤ m → ((tabs m B).map f).getD i 0 = f (B.map fun L => tb L i) := fun f i hi => by
    rw [List.getD_eq_getElem _ _ (by simp [tabs]; omega), List.getElem_map]; simp [tabs]
  have tr : ∀ (f : List T8 → ℕ), (((tabs m B).reverse).map f).getD (i0 + i1) 0 = f (B.map fun L => tb L i2) := fun f => by
    rw [List.getD_eq_getElem _ _ (by simp [tabs]; omega), List.getElem_map, List.getElem_reverse]
    simp only [tabs, List.getElem_map, List.getElem_range, List.length_map, List.length_range]
    rw [show m + 1 - 1 - (i0 + i1) = i2 by omega]
  have h : has (prss (mapR (rowS s (fun P => Nat.land (Nat.shiftRight P s) (2 ^ s - 1)) V) (tabs m B)) (mapR (fun R => Nat.sub (rep s ((Z + o1 * 492581209243648) * on 50 g) R0) (rowS s (fun P => Nat.land P (2 ^ s - 1)) V R)) (tabs m B))
      (rep s (on1 * 562949953421312 * on 50 g) R0) (mapR (rowS s (fun P => Nat.shiftRight P (Nat.mul 2 s)) V) (revR (tabs m B)))) (rep s (on1 * 562949953421312 * on 50 g) R0) = true := h
  rw [mapR_eq, mapR_eq, mapR_eq, revR_eq] at h
  have h := (prss_ok _ _ _ h).2 i0 (by simp [tl]; omega) i1 (by simp [tl]; omega) (by simp [tl]; omega)
  rw [tg _ i0 im.1, tg _ i1 im.2.1, tr] at h
  -- one lane
  have fb : ∀ (k : ℕ) (L : List ℕ) (i z : ℕ), L ∈ B ∨ L = [] → i ≤ m → cvl v L i k z ≤ 524287 * ∑ c ∈ range 8, v c k := fun k L i z hL hi =>
    cvl_le (fun r hr c => by rcases hL with hL | rfl; exacts [hT L hL r hr i hi c, absurd hr (by simp)]) z
  have mb : ∀ q, B.getD q [] ∈ B ∨ B.getD q [] = [] := fun q => by
    rcases Nat.lt_or_ge q B.length with a | a
    · rw [List.getD_eq_getElem _ _ a]; exact .inl (List.getElem_mem _)
    · exact .inr (List.getD_eq_default _ _ a)
  have r1 := rb i1 im.2.1
  have r2 := rc i2 im.2.2
  have r0 := ra i0 im.1
  have rs := r1.add r2
  have ab : ∀ q < B.length * (n * g), cvl v (B.getD (q / (n * g)) []) i0 (q % (n * g) / g) (q % (n * g) % g) + (cvl v (B.getD (q / (n * g)) []) i1 (n + q % (n * g) / g) (q % (n * g) % g)
      + cvl v (B.getD (q / (n * g)) []) i2 (2 * n + q % (n * g) / g) (q % (n * g) % g)) ≤ z (q % (n * g) / g) + 492581209243648 := fun q _ => by
    have l : q % (n * g) / g < n := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm g n]; exact Nat.mod_lt _ N0)
    have a0 := fb (q % (n * g) / g) _ i0 (q % (n * g) % g) (mb (q / (n * g))) im.1
    have a1 := fb (n + q % (n * g) / g) _ i1 (q % (n * g) % g) (mb (q / (n * g))) im.2.1
    have a2 := fb (2 * n + q % (n * g) / g) _ i2 (q % (n * g) % g) (mb (q / (n * g))) im.2.2
    have b0 := hv (q % (n * g) / g) (by omega)
    have b1 := hv (n + q % (n * g) / g) (by omega)
    have b2 := hv (2 * n + q % (n * g) / g) (by omega)
    have := hz _ l
    generalize q % (n * g) / g = k at *
    generalize ∑ c ∈ range 8, v c k = S0 at *
    generalize ∑ c ∈ range 8, v c (n + k) = S1 at *
    generalize ∑ c ∈ range 8, v c (2 * n + k) = S2 at *
    omega
  have rd := (rX.sub r0 fun q hq => by have := ab q hq; omega).sub rs fun q hq => by have := ab q hq; omega
  obtain ⟨p, hp, eL⟩ := List.getElem_of_mem hL
  obtain ⟨t, ht, er⟩ := List.getElem_of_mem hr
  have tg' : t < g := lt_of_lt_of_le ht (hB L hL)
  let q := p * (n * g) + (i * g + t)
  have q1 : i * g + t < n * g := by have : (i + 1) * g ≤ n * g := Nat.mul_le_mul_right _ (by omega); rw [Nat.succ_mul] at this; omega
  have q2 : q < B.length * (n * g) := by have : (p + 1) * (n * g) ≤ B.length * (n * g) := Nat.mul_le_mul_right _ hp; rw [Nat.succ_mul] at this; show p * (n * g) + _ < _; omega
  have q3 : q / (n * g) = p := by show (p * (n * g) + _) / _ = _; rw [mul_comm p, Nat.mul_add_div N0, Nat.div_eq_of_lt q1, add_zero]
  have q4 : q % (n * g) = i * g + t := by show (p * (n * g) + _) % _ = _; rw [mul_comm p, Nat.mul_add_mod, Nat.mod_eq_of_lt q1]
  have q5 : (i * g + t) / g = i := by rw [mul_comm i, Nat.mul_add_div g0, Nat.div_eq_of_lt tg', add_zero]
  have q6 : (i * g + t) % g = t := by rw [mul_comm i, Nat.mul_add_mod, Nat.mod_eq_of_lt tg']
  have q7 : (50 * q + 49) / 50 = q := by omega
  have q8 : (50 * q + 49) % 50 = 49 := by omega
  have bt := has_bit (i := 50 * q + 49) h (by
    rw [rH'.eq, testBit_pack (by norm_num) (rH'.lt (by norm_num)), q7, q8, q4, q5, if_pos hi, Nat.testBit_two_pow_self]; simp; omega)
  have rd' := rd.lt (by norm_num)
  have hq := ab q q2
  have bt := (congrArg (fun x => Nat.testBit x (50 * q + 49)) rd.eq).symm.trans bt
  rw [testBit_pack (by norm_num) rd', q7, q8] at bt
  have bt := (Bool.and_eq_true_iff.mp bt).2
  have hd := rd' q q2
  rw [q3, q4, q5, q6, List.getD_eq_getElem _ _ hp, eL, cvl_eq ht, cvl_eq ht, cvl_eq ht, er] at bt hq hd
  have hzz := rZ.le i (by omega)
  have ge : 2 ^ 49 ≤ z i + 492581209243648 - cval v i r i0 - (cval v (n + i) r i1 + cval v (2 * n + i) r i2) := Nat.ge_two_pow_of_testBit bt
  omega
end Tammes.Big.C.Sl
