import Tammes.CubRow
import Tammes.CubAsK

/-! # From the columns to the tables: every field at its new place

`zz_eq`: the number `zz` has in block `g` the fields `4 g + s` of the columns, one column after another. -/
set_option linter.unusedSimpArgs false
namespace Tammes.Cub
open CertK.Row Finset

section gen
variable {b n : ℕ} {f : ℕ → ℕ}
theorem lan_mask {P : ℕ → Bool} (hf : ∀ i < n, f i < 2 ^ b) : lan b n f &&& lan b n (fun i => if P i then 2 ^ b - 1 else 0) = lan b n fun i => if P i then f i else 0 := by
  have p := Nat.two_pow_pos b
  rw [lan_and _ fun i _ => by split <;> omega]
  refine lan_congr fun i hi => ?_
  split
  · rw [Nat.and_two_pow_sub_one_eq_mod, lan_get hf hi]
  · exact Nat.and_zero _
theorem lan_shr {δ : ℕ} (hf : ∀ i < n, f i < 2 ^ b) (h : δ ≤ n) : lan b n f >>> (b * δ) = lan b n fun i => if i + δ < n then f (i + δ) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  have e : ∀ k (g : ℕ → ℕ), lan b m g = lan b (m + k) fun i => if i < m then g i else 0 := fun k g => by
    rw [lan_split m k, lan_congr (n := k) (g := fun _ => 0) (fun i _ => by simp), lan_zero, mul_zero, add_zero]
    exact lan_congr fun i hi => by simp [hi]
  rw [Nat.shiftRight_eq_div_pow, lan_split δ m, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (lan_lt fun i hi => hf i (by omega)), zero_add, e δ, add_comm m δ]
  exact lan_congr fun i _ => by simp only [show i < m ↔ i + δ < δ + m by omega]
theorem lan_shl {δ : ℕ} (hz : ∀ i < n, n ≤ i + δ → f i = 0) : lan b n f <<< (b * δ) = lan b n fun i => if δ ≤ i then f (i - δ) else 0 := by
  have e : lan b n f <<< (b * δ) = lan b (δ + n) fun i => if δ ≤ i then f (i - δ) else 0 := by
    rw [Nat.shiftLeft_eq, lan_split δ n, lan_congr (n := δ) (g := fun _ => 0) (fun i hi => by simp [not_le.mpr hi]), lan_zero, zero_add, mul_comm]
    congr 1; exact lan_congr fun i _ => by simp
  rw [e, add_comm δ n, lan_split n δ, lan_congr (n := δ) (g := fun _ => 0) (fun i hi => ?_), lan_zero, mul_zero, add_zero]
  split
  · exact hz _ (by omega) (by omega)
  · rfl
/-- a permutation of the fields in three parts: `A` stays, `C` moves down, `G` moves up -/
theorem mix {δ : ℕ} {A C G : ℕ → Bool} {σ : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ b) (hδ : δ ≤ n) (out : ∀ p < n, n ≤ p + δ → G p = false)
    (h : ∀ p < n, (A p = true ∧ (p + δ < n → C (p + δ) = false) ∧ (δ ≤ p → G (p - δ) = false) ∧ σ p = p) ∨
      (A p = false ∧ p + δ < n ∧ C (p + δ) = true ∧ (δ ≤ p → G (p - δ) = false) ∧ σ p = p + δ) ∨
      (A p = false ∧ (p + δ < n → C (p + δ) = false) ∧ δ ≤ p ∧ G (p - δ) = true ∧ σ p = p - δ)) :
    (lan b n f &&& lan b n fun i => if A i then 2 ^ b - 1 else 0) + ((lan b n f &&& lan b n fun i => if C i then 2 ^ b - 1 else 0) >>> (b * δ))
      + ((lan b n f &&& lan b n fun i => if G i then 2 ^ b - 1 else 0) <<< (b * δ)) = lan b n fun p => f (σ p) := by
  rw [lan_mask hf, lan_mask hf, lan_mask hf, lan_shr (fun i hi => by split; exacts [hf i hi, Nat.two_pow_pos b]) hδ, lan_shl fun i hi h' => by rw [out i hi h']; rfl, lan_add, lan_add]
  refine lan_congr fun p hp => ?_
  rcases h p hp with ⟨a, c, g, e⟩ | ⟨a, c, c', g, e⟩ | ⟨a, c, g, g', e⟩
  · rw [e, a]
    have c1 : (if p + δ < n then if C (p + δ) = true then f (p + δ) else 0 else 0) = 0 := by split; · rw [c ‹_›]; rfl
                                                                                             · rfl
    have g1 : (if δ ≤ p then if G (p - δ) = true then f (p - δ) else 0 else 0) = 0 := by split; · rw [g ‹_›]; rfl
                                                                                         · rfl
    rw [c1, g1]; simp
  · rw [e, a, if_pos c, c']
    have g1 : (if δ ≤ p then if G (p - δ) = true then f (p - δ) else 0 else 0) = 0 := by split; · rw [g ‹_›]; rfl
                                                                                         · rfl
    rw [g1]; simp
  · rw [e, a, if_pos g, g']
    have c1 : (if p + δ < n then if C (p + δ) = true then f (p + δ) else 0 else 0) = 0 := by split; · rw [c ‹_›]; rfl
                                                                                             · rfl
    rw [c1]; simp
/-- four fields as one -/
theorem lan_quad {b : ℕ} : ∀ (n : ℕ) (f : ℕ → ℕ), lan b (4 * n) f = lan (4 * b) n fun p => lan b 4 fun s => f (4 * p + s)
  | 0, _ => rfl
  | n + 1, f => by
    rw [show 4 * (n + 1) = 4 + 4 * n by ring, lan_split 4 (4 * n), lan_quad n]
    show _ = lan b 4 (fun s => f (4 * 0 + s)) + 2 ^ (4 * b) * lan (4 * b) n fun i => lan b 4 fun s => f (4 * (i + 1) + s)
    simp only [mul_zero, zero_add, show ∀ i s, 4 * (i + 1) + s = 4 * i + s + 4 from fun i s => by ring, mul_comm b 4]
end gen

/-- the two bits of a piece -/
def gb (d p : ℕ) : Bool := p / d % 2 == 1
def cb (d p : ℕ) : Bool := p / (16 * d) % 2 == 1
def Es (d p : ℕ) : Bool := gb d p == cb d p
def Cs (d p : ℕ) : Bool := !gb d p && cb d p
def Gs (d p : ℕ) : Bool := gb d p && !cb d p
def sg (d p : ℕ) : ℕ := if Es d p then p else if gb d p then p + 15 * d else p - 15 * d
def bits : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | _ => 8
theorem masks : ∀ j < 4, mE j (bits j) = lan 384 256 (fun p => if Es (bits j) p then 2 ^ 384 - 1 else 0) ∧ mC j (bits j) = lan 384 256 (fun p => if Cs (bits j) p then 2 ^ 384 - 1 else 0) ∧
    mG j (bits j) = lan 384 256 (fun p => if Gs (bits j) p then 2 ^ 384 - 1 else 0) := by decide +kernel
def Mv (d p : ℕ) : Prop := (Es d p = true ∧ (p + 15 * d < 256 → Cs d (p + 15 * d) = false) ∧ (15 * d ≤ p → Gs d (p - 15 * d) = false) ∧ sg d p = p) ∨
      (Es d p = false ∧ p + 15 * d < 256 ∧ Cs d (p + 15 * d) = true ∧ (15 * d ≤ p → Gs d (p - 15 * d) = false) ∧ sg d p = p + 15 * d) ∨
      (Es d p = false ∧ (p + 15 * d < 256 → Cs d (p + 15 * d) = false) ∧ 15 * d ≤ p ∧ Gs d (p - 15 * d) = true ∧ sg d p = p - 15 * d)
instance (d p : ℕ) : Decidable (Mv d p) := by unfold Mv; infer_instance
theorem moves : ∀ j < 4, 15 * bits j ≤ 256 ∧ (∀ p < 256, 256 ≤ p + 15 * bits j → Gs (bits j) p = false) ∧ ∀ p < 256, Mv (bits j) p := by decide +kernel
theorem sg_lt : ∀ j < 4, ∀ p < 256, sg (bits j) p < 256 := by decide +kernel
theorem sg_all : ∀ p < 256, sg 1 (sg 2 (sg 4 (sg 8 p))) = 16 * (p % 16) + p / 16 := by decide +kernel
theorem stp_eq {j : ℕ} (hj : j < 4) {f : ℕ → ℕ} (hf : ∀ i < 256, f i < 2 ^ 384) : stp j (bits j) (lan 384 256 f) = lan 384 256 fun p => f (sg (bits j) p) := by
  obtain ⟨m1, m2, m3⟩ := masks j hj
  obtain ⟨a, b, c⟩ := moves j hj
  unfold stp
  rw [m1, m2, m3, nadd, nadd, nland, nland, nland, nshr, nshl, nmul, show 5760 * bits j = 384 * (15 * bits j) by ring]
  exact mix hf a b c
theorem trs_eq {f : ℕ → ℕ} (hf : ∀ i < 1024, f i < 2 ^ 96) : trs (L 1024 f) = L 1024 fun k => f (4 * (16 * (k / 4 % 16) + k / 64) + k % 4) := by
  have q : ∀ g : ℕ → ℕ, L 1024 g = lan 384 256 fun p => lan 96 4 fun s => g (4 * p + s) := fun g => lan_quad (b := 96) 256 g
  have b : ∀ p < 256, (lan 96 4 fun s => f (4 * p + s)) < 2 ^ 384 := fun p hp => lan_lt (b := 96) (n := 4) fun i hi => hf _ (by omega)
  unfold trs
  rw [q f]
  have s0 := stp_eq (j := 0) (by norm_num) b
  have s1 := stp_eq (j := 1) (by norm_num) (f := fun p => lan 96 4 fun s => f (4 * sg 1 p + s)) fun p hp => b _ (sg_lt 0 (by norm_num) p hp)
  have s2 := stp_eq (j := 2) (by norm_num) (f := fun p => lan 96 4 fun s => f (4 * sg 1 (sg 2 p) + s)) fun p hp => b _ (sg_lt 0 (by norm_num) _ (sg_lt 1 (by norm_num) p hp))
  have s3 := stp_eq (j := 3) (by norm_num) (f := fun p => lan 96 4 fun s => f (4 * sg 1 (sg 2 (sg 4 p)) + s)) fun p hp => b _ (sg_lt 0 (by norm_num) _ (sg_lt 1 (by norm_num) _ (sg_lt 2 (by norm_num) p hp)))
  simp only [bits] at s0 s1 s2 s3
  rw [s0, s1, s2, s3, q]
  refine lan_congr fun p hp => lan_congr fun s hs => ?_
  rw [sg_all p hp, show (4 * p + s) / 4 = p by omega, show (4 * p + s) / 64 = p / 16 by omega, show (4 * p + s) % 4 = s by omega]

/-! ## numbers one after another -/
theorem cat_eq {n : ℕ} : ∀ {l : List ℕ} {f : ℕ → ℕ → ℕ}, (∀ i < l.length, l.getD i 0 = L n (f i)) → cat (96 * n) l = L (l.length * n) fun k => f (k / n) (k % n)
  | [], _, _ => by simp [cat, L, lan]
  | a :: l, f, h => by
    have h0 := h 0 (by simp)
    have ih := cat_eq (n := n) (l := l) (f := fun i => f (i + 1)) fun i hi => h (i + 1) (by simpa using hi)
    show a + (cat (96 * n) l) <<< (96 * n) = _
    rw [ih, Nat.shiftLeft_eq, show a = L n (f 0) from h0, List.length_cons, show (l.length + 1) * n = n + l.length * n by ring, L, L, L, lan_split n, mul_comm (lan 96 (l.length * n) _)]
    congr 1
    · exact lan_congr fun i hi => by rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]
    · congr 1
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [lan]
      · exact lan_congr fun i _ => by rw [Nat.add_div_right _ hn, Nat.add_mod_right]
theorem blk_eq {g : ℕ} (hg : g < 16) {ys : List ℕ} {y : ℕ → ℕ → ℕ} (h : ∀ t < ys.length, ys.getD t 0 = L 1024 (y t)) (hy : ∀ t < ys.length, ∀ i < 1024, y t i < 2 ^ 96) :
    blk ys g = L (ys.length * 64) fun k => y (k / 64) (64 * g + k % 64) := by
  have e : blk ys g = cat (96 * 64) (ys.map (bk g)) := by
    clear h hy
    induction ys with
    | nil => rfl
    | cons a ys ih => show Nat.add (bk g a) (Nat.shiftLeft (blk ys g) 6144) = Nat.add (bk g a) (Nat.shiftLeft (cat (96 * 64) (ys.map (bk g))) (96 * 64)); rw [ih]
  rw [e, cat_eq (n := 64) (f := fun t i => y t (64 * g + i)), List.length_map]
  intro t ht
  rw [List.length_map] at ht
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getElem_map, ← List.getD_eq_getElem _ 0 ht, h t ht]
  have d := dr_eq (n := 64 * g) (m := 1024) (f := y t) (fun i hi => hy t ht i (by omega)) (by omega)
  have l := lo_eq (n := 64) (m := 1024 - 64 * g) (f := fun i => y t (i + 64 * g)) (fun i hi => hy t ht _ (by omega)) (by omega)
  rw [← d] at l
  exact l.trans (L_congr fun i _ => by rw [add_comm])

/-- **The sorted columns.** `cs`: `T` lists of sixteen columns; column `c` has the fields `a c`. -/
theorem zz_eq {T : ℕ} {cs : List (List ℕ)} {a : ℕ → ℕ → ℕ} (hT : cs.length = T) (h16 : ∀ t < T, (cs.getD t []).length = 16)
    (hc : ∀ t < T, ∀ j < 16, (cs.getD t []).getD j 0 = L 64 (a (16 * t + j))) (ha : ∀ c < 16 * T, ∀ i < 64, a c i < 2 ^ 96) :
    zz (96 * (T * 64)) cs = L (16 * (T * 64)) fun k => a (k % (T * 64) / 4) (4 * (k / (T * 64)) + k % (T * 64) % 4) := by
  have tl : (List.rec (motive := fun _ => List Nat) [] (fun c _ ih => List.cons (trs (cat 6144 c)) ih) cs : List ℕ) = cs.map fun c => trs (cat 6144 c) := by
    clear hT h16 hc
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg (List.cons _) ih
  have ty : ∀ t < T, (cs.map fun c => trs (cat 6144 c)).getD t 0 = L 1024 fun k => a (16 * t + k / 4 % 16) (4 * (k / 64) + k % 4) := fun t ht => by
    rw [List.getD_eq_getElem _ _ (by simpa [hT] using ht), List.getElem_map, ← List.getD_eq_getElem _ [] (by omega), show (6144 : ℕ) = 96 * 64 by norm_num, cat_eq (n := 64) (f := fun j => a (16 * t + j)) fun j hj => hc t ht j (by rwa [h16 t ht] at hj), h16 t ht,
      show 16 * 64 = 1024 by norm_num, trs_eq fun i hi => ha _ (by omega) _ (by omega)]
    refine L_congr fun k hk => ?_
    rw [show (4 * (16 * (k / 4 % 16) + k / 64) + k % 4) / 64 = k / 4 % 16 by omega, show (4 * (16 * (k / 4 % 16) + k / 64) + k % 4) % 64 = 4 * (k / 64) + k % 4 by omega]
  have bl : ∀ g < 16, blk (cs.map fun c => trs (cat 6144 c)) g = L (T * 64) fun k => a (k / 4) (4 * g + k % 4) := fun g hg => by
    rw [blk_eq hg (y := fun t k => a (16 * t + k / 4 % 16) (4 * (k / 64) + k % 4)) (fun t ht => ty t (by simpa [hT] using ht)) (fun t ht i hi => ha _ (by simp [hT] at ht; omega) _ (by omega)), List.length_map, hT]
    refine L_congr fun k hk => ?_
    rw [show 16 * (k / 64) + (64 * g + k % 64) / 4 % 16 = k / 4 by omega, show 4 * ((64 * g + k % 64) / 64) + (64 * g + k % 64) % 4 = 4 * g + k % 4 by omega]
  unfold zz srt
  rw [tl]
  have r : (List.rec (motive := fun _ => List Nat) [] (fun g _ ih => List.cons (blk (cs.map fun c => trs (cat 6144 c)) g) ih) r16 : List ℕ) = r16.map (blk (cs.map fun c => trs (cat 6144 c))) := rfl
  rw [r, cat_eq (n := T * 64) (f := fun g k => a (k / 4) (4 * g + k % 4))]
  · rfl
  · intro g hg
    have hg : g < 16 := by simpa [r16] using hg
    rw [← bl g hg]
    interval_cases g <;> rfl
end Tammes.Cub
