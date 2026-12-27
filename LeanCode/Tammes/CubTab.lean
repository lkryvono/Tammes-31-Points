import Tammes.CubAs
import Tammes.CubTabK

/-! # Masks, vertex tables and the weighted sum

`Stat`: what is checked once for a map. `sum_eq`: the fields of the weighted sum are the value of the row plus the bias. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace Tammes.Cub
open CertK.Row Finset

/-- the number of terms with a property -/
theorem q4_eq (x : ℕ) : q4 x = L 4 fun _ => x := by
  unfold q4; rw [nmul]; simp only [L, lan]; norm_num; ring
theorem pat_eq (x : ℕ) : ∀ l : List ℕ, pat x l = lan 384 l.length fun c => if l.getD c 0 = x then 1 else 0
  | [] => rfl
  | a :: l => by
    show (Bool.rec 0 1 (Nat.beq a x) : ℕ) + (pat x l) <<< 384 = (if (a :: l).getD 0 0 = x then 1 else 0) + 2 ^ 384 * lan 384 l.length _
    rw [pat_eq x l, Nat.shiftLeft_eq, mul_comm]
    congr 1
    · rw [List.getD_cons_zero]; by_cases h : a = x
      · subst h; simp
      · rw [if_neg h, show Nat.beq a x = false from by rw [Bool.eq_false_iff]; exact fun e => h (Nat.eq_of_beq_eq_true e)]
theorem rpat_eq : ∀ l : List ℕ, rpat l = lan 384 l.length fun c => if 1 ≤ l.getD c 0 then 1 else 0
  | [] => rfl
  | a :: l => by
    show (Bool.rec 0 1 (Nat.ble 1 a) : ℕ) + (rpat l) <<< 384 = (if 1 ≤ (a :: l).getD 0 0 then 1 else 0) + 2 ^ 384 * lan 384 l.length _
    rw [rpat_eq l, Nat.shiftLeft_eq, mul_comm]
    congr 1
    · rw [List.getD_cons_zero]; by_cases h : 1 ≤ a
      · rw [if_pos h, Nat.ble_eq_true_of_le h]
      · rw [if_neg h, show Nat.ble 1 a = false from by rw [Bool.eq_false_iff]; exact fun e => h (Nat.le_of_ble_eq_true e)]

/-- blocks of `n` fields -/
theorem lan_blk {b n : ℕ} (hn : 0 < n) : ∀ (m : ℕ) (g : ℕ → ℕ → ℕ), lan (b * n) m (fun j => lan b n (g j)) = lan b (m * n) fun k => g (k / n) (k % n)
  | 0, _ => by simp [lan]
  | m + 1, g => by
    rw [show (m + 1) * n = n + m * n by ring, lan_split n (m * n)]
    show lan b n (g 0) + 2 ^ (b * n) * lan (b * n) m (fun j => lan b n (g (j + 1))) = _
    rw [lan_blk hn m]
    congr 1
    · exact lan_congr fun i hi => by rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · congr 1; exact lan_congr fun i _ => by rw [Nat.add_div_right _ hn, Nat.add_mod_right]
theorem lan_mul' {b : ℕ} (c n : ℕ) (f : ℕ → ℕ) : lan b n f * c = lan b n fun i => f i * c := by rw [mul_comm, lan_mul]; exact lan_congr fun i _ => mul_comm _ _
/-- a pattern of chunks, four fields each -/
theorem pq_eq (S x : ℕ) (P : ℕ → ℕ) : lan 384 S P * q4 x = L (4 * S) fun i => P (i / 4) * x := by
  rw [q4_eq, lan_mul']
  refine Eq.trans ?_ (lan_quad (b := 96) S fun i => P (i / 4) * x).symm
  refine lan_congr fun p _ => ?_
  rw [L, lan_mul]
  exact lan_congr fun s hs => by rw [show (4 * p + s) / 4 = p by omega]
theorem rp_eq {n : ℕ} (hn : 0 < n) : rp n = lan (96 * n) 16 fun _ => 1 := by
  unfold rp
  rw [ndiv, nsub, npow, nmul, nmul, nsub, npow, nmul, show 96 * (16 * n) = 96 * n * 16 by ring, ← ones_mul]
  exact Nat.mul_div_cancel _ (by have : 2 ^ 1 ≤ 2 ^ (96 * n) := Nat.pow_le_pow_right (by norm_num) (by omega); omega)
theorem rep_eq {n : ℕ} (hn : 0 < n) (f : ℕ → ℕ) : L n f * rp n = L (16 * n) fun k => f (k % n) := by
  rw [rp_eq hn, lan_mul]
  simp only [mul_one]
  exact lan_blk hn 16 fun _ => f

theorem mask_eq {n : ℕ} {f : ℕ → ℕ} {P : ℕ → Bool} (hf : ∀ i < n, f i < 2 ^ 96) : L n f &&& L n (fun i => if P i then 2 ^ 96 - 1 else 0) = L n fun i => if P i then f i else 0 := lan_mask hf
section stat
variable {S : ℕ} (hS : 0 < S)
include hS
theorem mk1_eq {l : List ℕ} (hl : l.length = S) (x : ℕ) : mk1 (4 * S) x l = L (16 * (4 * S)) fun k => if decide (l.getD (k % (4 * S) / 4) 0 = x) = true then 2 ^ 96 - 1 else 0 := by
  unfold mk1
  rw [nmul, nmul, pat_eq, hl, pq_eq, rep_eq (by omega)]
  exact L_congr fun k _ => by simp only [decide_eq_true_eq]; split <;> norm_num
theorem bs_eq {l0 l1 l2 : List ℕ} (h0 : l0.length = S) (h1 : l1.length = S) (h2 : l2.length = S) (x : ℕ) : bs (4 * S) x l0 l1 l2 = L (17 * (4 * S)) fun k => if k < 16 * (4 * S) then 0 else
    2 ^ 49 * ((if l0.getD (k % (4 * S) / 4) 0 = x then 1 else 0) + ((if l1.getD (k % (4 * S) / 4) 0 = x then 1 else 0) + if l2.getD (k % (4 * S) / 4) 0 = x then 1 else 0)) := by
  have u := up_eq (n := 16 * (4 * S)) (m := 4 * S) (f := fun i => ((if l0.getD (i / 4) 0 = x then 1 else 0) + ((if l1.getD (i / 4) 0 = x then 1 else 0) + if l2.getD (i / 4) 0 = x then 1 else 0)) * 562949953421312)
  unfold up at u
  unfold bs
  rw [nadd, nadd, pat_eq, pat_eq, pat_eq, h0, h1, h2, lan_add, lan_add, nmul, pq_eq, nmul 16, u, show 16 * (4 * S) + 4 * S = 17 * (4 * S) by ring]
  refine L_congr fun k hk => ?_
  split
  · rfl
  · rw [show k % (4 * S) = k - 16 * (4 * S) by rw [Nat.mod_eq_sub_mul_div, show k / (4 * S) = 16 from Nat.div_eq_of_lt_le (by omega) (by omega)]; omega]
    rw [mul_comm]; norm_num
theorem kst_eq {l0 : List ℕ} (h0 : l0.length = S) : kst (4 * S) l0 = L (17 * (4 * S)) fun k => (if 1 ≤ l0.getD (k % (4 * S) / 4) 0 then 1 else 0) * (if k < 16 * (4 * S) then 6 * 2 ^ 79 else 3 * 2 ^ 79) := by
  have u := up_eq (n := 16 * (4 * S)) (m := 4 * S) (f := fun i => (if 1 ≤ l0.getD (i / 4) 0 then 1 else 0) * 1813388729421943762059264)
  unfold up at u
  rw [nshl, Nat.shiftLeft_eq] at u
  unfold kst
  rw [nmul, nmul, nadd, nmul, rpat_eq, h0, pq_eq, mul_add, nshl, Nat.shiftLeft_eq, one_mul, nmul 16, nmul 96 (16 * (4 * S))]
  rw [nmul 96] at u
  rw [u, show 16 * (4 * S) + 4 * S = 17 * (4 * S) by ring, mul_left_comm, rep_eq (by omega), lan_mul, ← L, ext_eq (show 16 * (4 * S) ≤ 17 * (4 * S) by omega), L, L, lan_add]
  refine lan_congr fun k hk => ?_
  by_cases h : k < 16 * (4 * S)
  · simp only [h, if_true, add_zero]; split <;> norm_num
  · simp only [h, if_false, zero_add]
    rw [show k % (4 * S) = k - 16 * (4 * S) by rw [Nat.mod_eq_sub_mul_div, show k / (4 * S) = 16 from Nat.div_eq_of_lt_le (by omega) (by omega)]; omega]
    split <;> norm_num

/-- the vertex of a corner -/
def ix (l : List ℕ) (S k : ℕ) : ℕ := l.getD (k % (4 * S) / 4) 0
/-- the fields of a vertex table -/
def tf (S : ℕ) (l0 l1 l2 : List ℕ) (ζ0 ζ1 ζ2 : ℕ → ℕ) (x k : ℕ) : ℕ :=
  if k < 16 * (4 * S) then (if ix l0 S k = x then ζ0 k else 0) + (if ix l1 S k = x then ζ1 k else 0) + (if ix l2 S k = x then ζ2 k else 0)
  else 2 ^ 49 * ((if ix l0 S k = x then 1 else 0) + ((if ix l1 S k = x then 1 else 0) + if ix l2 S k = x then 1 else 0))
theorem tbv_eq {l0 l1 l2 : List ℕ} (h0 : l0.length = S) (h1 : l1.length = S) (h2 : l2.length = S) {ζ0 ζ1 ζ2 : ℕ → ℕ} (b0 : ∀ k < 16 * (4 * S), ζ0 k < 2 ^ 96) (b1 : ∀ k < 16 * (4 * S), ζ1 k < 2 ^ 96)
    (b2 : ∀ k < 16 * (4 * S), ζ2 k < 2 ^ 96) (x : ℕ) :
    tbv (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2) (mk4 (4 * S) l0 l1 l2 x) = L (17 * (4 * S)) (tf S l0 l1 l2 ζ0 ζ1 ζ2 x) := by
  show Nat.add (Nat.add (Nat.land _ (mk1 (4 * S) x l0)) (Nat.land _ (mk1 (4 * S) x l1))) (Nat.add (Nat.land _ (mk1 (4 * S) x l2)) (bs (4 * S) x l0 l1 l2)) = _
  rw [mk1_eq hS h0, mk1_eq hS h1, mk1_eq hS h2, bs_eq hS h0 h1 h2, nland, nland, nland, mask_eq b0, mask_eq b1, mask_eq b2]
  have e := fun f : ℕ → ℕ => ext_eq (n := 16 * (4 * S)) (m := 17 * (4 * S)) (f := f) (by omega)
  rw [e, e, e, add_eq, add_eq, add_eq]
  refine L_congr fun k _ => ?_
  unfold tf ix
  by_cases h : k < 16 * (4 * S)
  · simp only [h, if_true, decide_eq_true_eq, add_zero]
  · simp only [h, if_false, zero_add]
omit hS in
theorem tbs_eq (z0 z1 z2 : ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) : tbs z0 z1 z2 ms = ms.map (tbv z0 z1 z2) := by
  induction ms with
  | nil => rfl
  | cons m ms ih => exact congrArg (List.cons _) ih
omit hS in
/-- the weighted sum, field by field -/
theorem dot_eq {N : ℕ} {k : ℕ → ℕ} : ∀ (l : List ℕ) (m : ℕ → ℕ → ℕ) (W : ℕ), (∀ v < l.length, l.getD v 0 = L N (m v)) → dot (L N k) l W = L N fun i => k i + ∑ v ∈ range l.length, (W >>> (31 * v) % 2 ^ 31) * m v i
  | [], _, _, _ => L_congr fun i _ => by simp
  | a :: l, m, W, h => by
    have h0 : a = L N (m 0) := h 0 (by simp)
    have ih := dot_eq (k := k) l (fun v => m (v + 1)) (W >>> 31) fun v hv => h (v + 1) (by simpa using hv)
    show Nat.add (Nat.mul (Nat.land W 2147483647) a) (dot (L N k) l (W >>> 31)) = _
    rw [ih, h0, nland, show (2147483647 : ℕ) = 2 ^ 31 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, mul_eq, add_eq]
    refine L_congr fun i _ => ?_
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [mul_zero, Nat.shiftRight_zero, ← Nat.shiftRight_add, show ∀ v, 31 + 31 * v = 31 * (v + 1) from fun v => by ring]
    ring
/-- the weight of a vertex, `1 .. nv` -/
def wt (W a : ℕ) : ℕ := W >>> (31 * (a - 1)) % 2 ^ 31
omit hS in
theorem pick {nv W a : ℕ} (h : 1 ≤ a) (h' : a ≤ nv) (z : ℕ) : ∑ v ∈ range nv, (W >>> (31 * v) % 2 ^ 31) * (if a = v + 1 then z else 0) = wt W a * z := by
  rw [Finset.sum_eq_single (a - 1)]
  · rw [if_pos (by omega), wt]
  · intro v _ hv; rw [if_neg (by omega), mul_zero]
  · intro hv; exact absurd (mem_range.mpr (by omega)) hv
/-- the bias of a chunk -/
def cc (W a0 a1 a2 : ℕ) : ℕ := 2 ^ 49 * (wt W a0 + wt W a1 + wt W a2 + 3 * 2 ^ 30)

omit hS in
theorem tbs_get (z0 z1 z2 : ℕ) {nv : ℕ} (g : ℕ → ℕ × ℕ × ℕ × ℕ) {v : ℕ} (hv : v < nv) : (tbs z0 z1 z2 ((List.range nv).map g)).getD v 0 = tbv z0 z1 z2 (g v) := by
  rw [tbs_eq, List.map_map, List.getD_eq_getElem _ _ (by simpa using hv), List.getElem_map, List.getElem_range]; rfl
/-- the constant of a pass -/
theorem k0_eq {l0 : List ℕ} (h0 : l0.length = S) {ζ0 ζ1 ζ2 : ℕ → ℕ} (b0 : ∀ k < 16 * (4 * S), ζ0 k < 2 ^ 50) (b1 : ∀ k < 16 * (4 * S), ζ1 k < 2 ^ 50) (b2 : ∀ k < 16 * (4 * S), ζ2 k < 2 ^ 50)
    (pad : ∀ k < 16 * (4 * S), l0.getD (k % (4 * S) / 4) 0 = 0 → ζ0 k = 0 ∧ ζ1 k = 0 ∧ ζ2 k = 0) :
    k0 (kst (4 * S) l0) (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2) = L (17 * (4 * S)) fun k =>
      (if 1 ≤ ix l0 S k then 1 else 0) * (if k < 16 * (4 * S) then 6 * 2 ^ 79 else 3 * 2 ^ 79) - 2 ^ 30 * (if k < 16 * (4 * S) then ζ0 k + (ζ1 k + ζ2 k) else 0) := by
  have e1 : ∀ x : ℕ, Nat.mul 1073741824 x = Nat.mul (2 ^ 30) x := fun x => by norm_num
  unfold k0
  rw [kst_eq hS h0, add_eq, add_eq, e1, mul_eq, ext_eq (n := 16 * (4 * S)) (m := 17 * (4 * S)) (by omega), sub_eq fun k hk => ?_]
  · refine L_congr fun k _ => ?_
    unfold ix
    by_cases h : k < 16 * (4 * S)
    · simp only [h, if_true]
    · simp only [h, if_false, mul_zero]
  · by_cases h : k < 16 * (4 * S)
    · simp only [h, if_true]
      have := b0 k h; have := b1 k h; have := b2 k h
      by_cases a : 1 ≤ l0.getD (k % (4 * S) / 4) 0
      · rw [if_pos a]; omega
      · obtain ⟨p0, p1, p2⟩ := pad k h (by omega)
        rw [p0, p1, p2]; simp
    · simp only [h, if_false]; exact Nat.zero_le _

/-- the fields of the constant, and of the weighted sum -/
def kf (S : ℕ) (l0 : List ℕ) (ζ0 ζ1 ζ2 : ℕ → ℕ) (k : ℕ) : ℕ :=
  (if 1 ≤ ix l0 S k then 1 else 0) * (if k < 16 * (4 * S) then 6 * 2 ^ 79 else 3 * 2 ^ 79) - 2 ^ 30 * (if k < 16 * (4 * S) then ζ0 k + (ζ1 k + ζ2 k) else 0)
def uf (S nv : ℕ) (l0 l1 l2 : List ℕ) (ζ0 ζ1 ζ2 : ℕ → ℕ) (W k : ℕ) : ℕ := kf S l0 ζ0 ζ1 ζ2 k + ∑ v ∈ range nv, (W >>> (31 * v) % 2 ^ 31) * tf S l0 l1 l2 ζ0 ζ1 ζ2 (v + 1) k

/-- **The weighted sum.** -/
theorem sum_eq {nv : ℕ} {l0 l1 l2 : List ℕ} (h0 : l0.length = S) (h1 : l1.length = S) (h2 : l2.length = S)
    {ζ0 ζ1 ζ2 : ℕ → ℕ} (b0 : ∀ k < 16 * (4 * S), ζ0 k < 2 ^ 50) (b1 : ∀ k < 16 * (4 * S), ζ1 k < 2 ^ 50) (b2 : ∀ k < 16 * (4 * S), ζ2 k < 2 ^ 50)
    (pad : ∀ k < 16 * (4 * S), l0.getD (k % (4 * S) / 4) 0 = 0 → ζ0 k = 0 ∧ ζ1 k = 0 ∧ ζ2 k = 0) (W : ℕ) :
    dot (k0 (kst (4 * S) l0) (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2)) (tbs (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2)
        ((List.range nv).map fun v => mk4 (4 * S) l0 l1 l2 (v + 1))) W = L (17 * (4 * S)) (uf S nv l0 l1 l2 ζ0 ζ1 ζ2 W) := by
  have g96 : ∀ {ζ : ℕ → ℕ}, (∀ k < 16 * (4 * S), ζ k < 2 ^ 50) → ∀ k < 16 * (4 * S), ζ k < 2 ^ 96 := fun h k hk => lt_trans (h k hk) (by norm_num)
  have ek : k0 (kst (4 * S) l0) (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2) = L (17 * (4 * S)) (kf S l0 ζ0 ζ1 ζ2) := k0_eq hS h0 b0 b1 b2 pad
  have et : ∀ v < nv, (tbs (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2) ((List.range nv).map fun v => mk4 (4 * S) l0 l1 l2 (v + 1))).getD v 0 = L (17 * (4 * S)) (tf S l0 l1 l2 ζ0 ζ1 ζ2 (v + 1)) :=
    fun v hv => (tbs_get _ _ _ _ hv).trans (tbv_eq hS h0 h1 h2 (g96 b0) (g96 b1) (g96 b2) (v + 1))
  have len : (tbs (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2) ((List.range nv).map fun v => mk4 (4 * S) l0 l1 l2 (v + 1))).length = nv := by rw [tbs_eq]; simp
  rw [ek]
  generalize tbs (L (16 * (4 * S)) ζ0) (L (16 * (4 * S)) ζ1) (L (16 * (4 * S)) ζ2) ((List.range nv).map fun v => mk4 (4 * S) l0 l1 l2 (v + 1)) = l at et len ⊢
  subst len
  exact dot_eq l (fun v => tf S l0 l1 l2 ζ0 ζ1 ζ2 (v + 1)) W et

omit hS in
theorem ix_at {l : List ℕ} {g c s : ℕ} (hc : c < S) (hs : s < 4) : ix l S (g * (4 * S) + (4 * c + s)) = l.getD c 0 := by
  unfold ix; rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega), show (4 * c + s) / 4 = c by omega]
omit hS in
theorem at_lt {g c s : ℕ} (hg : g < 16) (hc : c < S) (hs : s < 4) : g * (4 * S) + (4 * c + s) < 16 * (4 * S) := by
  have : g * (4 * S) ≤ 15 * (4 * S) := Nat.mul_le_mul_right _ (by omega)
  omega
section fields
variable {nv c s : ℕ} {l0 l1 l2 : List ℕ} {ζ0 ζ1 ζ2 : ℕ → ℕ} (hc : c < S) (hs : s < 4) (W : ℕ)
omit hS
include hc hs
/-- a place without a chunk -/
theorem uf_pad (a0 : l0.getD c 0 = 0) (a1 : l1.getD c 0 = 0) (a2 : l2.getD c 0 = 0) : ∀ g < 17, uf S nv l0 l1 l2 ζ0 ζ1 ζ2 W (g * (4 * S) + (4 * c + s)) = 0 := fun g _ => by
  unfold uf kf tf
  simp only [ix_at hc hs, a0, a1, a2]
  have z : ∀ v : ℕ, ¬ (0 = v + 1) := fun v => by omega
  simp [z]
omit hc hs in
theorem pick3 {a0 a1 a2 : ℕ} (h0 : 1 ≤ a0 ∧ a0 ≤ nv) (h1 : 1 ≤ a1 ∧ a1 ≤ nv) (h2 : 1 ≤ a2 ∧ a2 ≤ nv) (B : ℕ) :
    ∑ v ∈ range nv, (W >>> (31 * v) % 2 ^ 31) * (B * ((if a0 = v + 1 then 1 else 0) + ((if a1 = v + 1 then 1 else 0) + if a2 = v + 1 then 1 else 0))) = wt W a0 * B + (wt W a1 * B + wt W a2 * B) := by
  have e : ∀ a v : ℕ, B * (if a = v + 1 then 1 else 0) = if a = v + 1 then B else 0 := fun a v => by split_ifs <;> simp
  rw [← pick h0.1 h0.2 B, ← pick h1.1 h1.2 B, ← pick h2.1 h2.2 B, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_add B, mul_add B, e, e, e, mul_add, mul_add]
/-- the bias of a chunk -/
theorem uf_hi (a0 : 1 ≤ l0.getD c 0 ∧ l0.getD c 0 ≤ nv) (a1 : 1 ≤ l1.getD c 0 ∧ l1.getD c 0 ≤ nv) (a2 : 1 ≤ l2.getD c 0 ∧ l2.getD c 0 ≤ nv) :
    uf S nv l0 l1 l2 ζ0 ζ1 ζ2 W (16 * (4 * S) + (4 * c + s)) = cc W (l0.getD c 0) (l1.getD c 0) (l2.getD c 0) := by
  have n16 : ¬ 16 * (4 * S) + (4 * c + s) < 16 * (4 * S) := by omega
  have e : uf S nv l0 l1 l2 ζ0 ζ1 ζ2 W (16 * (4 * S) + (4 * c + s)) = 3 * 2 ^ 79 + ∑ v ∈ range nv, (W >>> (31 * v) % 2 ^ 31) * (2 ^ 49 * ((if l0.getD c 0 = v + 1 then 1 else 0) + ((if l1.getD c 0 = v + 1 then 1 else 0) + if l2.getD c 0 = v + 1 then 1 else 0))) := by
    unfold uf
    congr 1
    · unfold kf; rw [if_neg n16, if_neg n16, ix_at hc hs, if_pos a0.1, mul_zero, Nat.sub_zero, one_mul]
    · refine Finset.sum_congr rfl fun v _ => ?_
      unfold tf; rw [if_neg n16, ix_at hc hs, ix_at hc hs, ix_at hc hs]
  rw [e, pick3 W a0 a1 a2, cc]
  ring
/-- the fields of a chunk: bias plus value -/
theorem uf_lo (a0 : 1 ≤ l0.getD c 0 ∧ l0.getD c 0 ≤ nv) (a1 : 1 ≤ l1.getD c 0 ∧ l1.getD c 0 ≤ nv) (a2 : 1 ≤ l2.getD c 0 ∧ l2.getD c 0 ≤ nv) {g : ℕ} (hg : g < 16)
    (b0 : ζ0 (g * (4 * S) + (4 * c + s)) < 2 ^ 50) (b1 : ζ1 (g * (4 * S) + (4 * c + s)) < 2 ^ 50) (b2 : ζ2 (g * (4 * S) + (4 * c + s)) < 2 ^ 50) :
    (uf S nv l0 l1 l2 ζ0 ζ1 ζ2 W (g * (4 * S) + (4 * c + s)) : ℤ) = cc W (l0.getD c 0) (l1.getD c 0) (l2.getD c 0)
      + (((wt W (l0.getD c 0) : ℤ) - 2 ^ 30) * ((ζ0 (g * (4 * S) + (4 * c + s)) : ℤ) - 2 ^ 49) + ((wt W (l1.getD c 0) : ℤ) - 2 ^ 30) * ((ζ1 (g * (4 * S) + (4 * c + s)) : ℤ) - 2 ^ 49)
        + ((wt W (l2.getD c 0) : ℤ) - 2 ^ 30) * ((ζ2 (g * (4 * S) + (4 * c + s)) : ℤ) - 2 ^ 49)) := by
  have lt := at_lt hg hc hs
  have e : uf S nv l0 l1 l2 ζ0 ζ1 ζ2 W (g * (4 * S) + (4 * c + s)) = 6 * 2 ^ 79 - 2 ^ 30 * (ζ0 (g * (4 * S) + (4 * c + s)) + (ζ1 (g * (4 * S) + (4 * c + s)) + ζ2 (g * (4 * S) + (4 * c + s))))
      + (wt W (l0.getD c 0) * ζ0 (g * (4 * S) + (4 * c + s)) + wt W (l1.getD c 0) * ζ1 (g * (4 * S) + (4 * c + s)) + wt W (l2.getD c 0) * ζ2 (g * (4 * S) + (4 * c + s))) := by
    unfold uf
    congr 1
    · unfold kf; rw [if_pos lt, if_pos lt, ix_at hc hs, if_pos a0.1, one_mul]
    · rw [← pick a0.1 a0.2, ← pick a1.1 a1.2, ← pick a2.1 a2.2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      unfold tf; rw [if_pos lt, ix_at hc hs, ix_at hc hs, ix_at hc hs, mul_add, mul_add]
  rw [e, cc]
  generalize ζ0 (g * (4 * S) + (4 * c + s)) = x0 at *
  generalize ζ1 (g * (4 * S) + (4 * c + s)) = x1 at *
  generalize ζ2 (g * (4 * S) + (4 * c + s)) = x2 at *
  generalize wt W (l0.getD c 0) = w0
  generalize wt W (l1.getD c 0) = w1
  generalize wt W (l2.getD c 0) = w2
  rw [Nat.cast_add, Nat.cast_sub (by omega)]
  push_cast; ring
end fields
end stat
end Tammes.Cub
