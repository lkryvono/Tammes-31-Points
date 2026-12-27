import Tammes.CubStep

/-! # A pass: many rows of one box give a smaller box -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace Tammes.Cub
open CertK.Row Finset

/-- a number with fields of 48 bits -/
structure Bx (n x : ℕ) (l : ℕ → ℕ) : Prop where
  eq : x = lan 48 n l
  lt : ∀ e < n, l e < 2 ^ 48

theorem fe_eq {n x : ℕ} {l : ℕ → ℕ} (b : Bx n x l) {e : ℕ} (he : e < n) : fe x e = l e := by
  show Nat.land (x >>> (48 * e)) 281474976710655 = _
  rw [show (281474976710655 : ℕ) = 2 ^ 48 - 1 by norm_num]
  rw [show Nat.land (x >>> (48 * e)) (2 ^ 48 - 1) = (x >>> (48 * e)) &&& (2 ^ 48 - 1) from rfl, Nat.and_two_pow_sub_one_eq_mod, b.eq, lan_shr b.lt he.le]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [lan, Nat.add_mul_mod_self_left, Nat.zero_add, if_pos he]
  exact Nat.mod_eq_of_lt (b.lt e he)
theorem lan_single {n q : ℕ} (hq : q < n) (g : ℕ) : g <<< (48 * q) = lan 48 n fun i => if i = q then g else 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = q + (1 + k) := ⟨n - q - 1, by omega⟩
  rw [lan_split q, lan_split 1, lan_congr (n := q) (g := fun _ => 0) (fun i hi => by rw [if_neg (by omega)]), lan_congr (n := k) (g := fun _ => 0) (fun i hi => by rw [if_neg (by omega)]), lan_zero, lan_zero,
    Nat.shiftLeft_eq]
  simp [lan, mul_comm]
theorem lo8_eq {n m : ℕ} {f : ℕ → ℕ} (hf : ∀ i < n, f i < 2 ^ 48) : lo8 n (lan 48 (n + m) f) = lan 48 n f := by
  show (lan 48 (n + m) f) &&& (2 ^ (48 * n) - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, lan_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (lan_lt hf)]

theorem nd_iff {a b : Bool} : nd a b = true ↔ a = true ∧ b = true := by cases a <;> cases b <;> decide

/-- all gains, field by field: `B q` bounds the gain at the place `q` -/
theorem acc_eq {K : ℕ} {l : List ℕ} {S h ch Lo Hi : ℕ} {B : ℕ → ℝ} (h0 : ∀ q, 0 ≤ B q) (one : ∀ t g W q, rk S h ch Lo Hi t g (dot K l W) q = true → q < S ∧ (g : ℝ) ≤ B q) :
    ∀ (rs : List ℕ) (q : ℕ), chk K l S h ch Lo Hi rs q = true → ∃ f : ℕ → ℕ, acc rs q = lan 48 S f ∧ (∀ i, (f i : ℝ) ≤ B i) ∧ ∀ i < q, f i = 0
  | [], q, _ => ⟨fun _ => 0, (lan_zero _).symm, fun i => by simpa using h0 i, fun _ _ => rfl⟩
  | r :: rs, q, c => by
    obtain ⟨c1, c2⟩ := nd_iff.mp (show nd (rk S h ch Lo Hi (rT r) (rG r) (dot K l (rW r)) (q + rD r)) (chk K l S h ch Lo Hi rs (q + rD r + 1)) = true from c)
    obtain ⟨f, e, b, z⟩ := acc_eq h0 one rs (q + rD r + 1) c2
    obtain ⟨lt, g1⟩ := one _ _ _ _ c1
    have u : acc (r :: rs) q = rG r <<< (48 * (q + rD r)) + acc rs (q + rD r + 1) := rfl
    rw [u, e]
    refine ⟨fun i => if i = q + rD r then rG r else f i, ?_, fun i => ?_, fun i hi => ?_⟩
    · rw [lan_single lt, lan_add]
      refine lan_congr fun i _ => ?_
      split
      · next hi => rw [hi, z _ (by omega), add_zero]
      · rw [zero_add]
    · dsimp only; split
      · next hi => rw [hi]; exact g1
      · exact b i
    · dsimp only; rw [if_neg (by omega)]; exact z i (by omega)

/-- the place of `X e` in the interval -/
noncomputable def pl (l u : ℕ → ℕ) (X : ℕ → ℝ) (e : ℕ) : ℝ := (X e - l e) / (u e - l e)

section pass
variable {h T nv : ℕ} {l0 l1 l2 : List ℕ} (K : Chunks h T nv l0 l1 l2) {z0 z1 z2 : ℕ} {a0 a1 a2 : ℕ → ℕ → ℕ} (A0 : Cols h T l0 z0 a0) (A1 : Cols h T l0 z1 a1) (A2 : Cols h T l0 z2 a2)
  {ch : ℕ} (hch : 72 * 2 ^ 30 * (real h l0).card ≤ ch) {Lo Hi : ℕ} {l u : ℕ → ℕ} (bl : Bx h Lo l) (bu : Bx h Hi u) {X : ℕ → ℝ} (hX : ∀ e < h, (l e : ℝ) ≤ X e ∧ X e ≤ u e)
  (rel : ∀ W, Rel h l0 l1 l2 a0 a1 a2 (pl l u X) W)
include K A0 A1 A2 hch bl bu hX rel

/-- **A pass.** -/
theorem pass_ok (rs : List ℕ) (ck : chk (k0 (kst (4 * (2 * h)) l0) z0 z1 z2) (tbs z0 z1 z2 ((List.range nv).map fun v => mk4 (4 * (2 * h)) l0 l1 l2 (v + 1))) (2 * h) h ch Lo Hi rs 0 = true) {G : ℕ} (hG : G = acc rs 0) :
    ∃ l' u' : ℕ → ℕ, Bx h (nLo h Lo G) l' ∧ Bx h (nHi h Hi G) u' ∧ ∀ e < h, (l' e : ℝ) ≤ X e ∧ X e ≤ u' e := by
  have wid : ∀ e < h, l e ≤ u e := fun e he => by have := hX e he; exact_mod_cast this.1.trans this.2
  have p01 : ∀ e < h, 0 ≤ pl l u X e ∧ pl l u X e ≤ 1 := fun e he => by
    obtain ⟨a, b⟩ := hX e he
    unfold pl
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩
  have wE : ∀ e < h, wd Lo Hi e = u e - l e := fun e he => by show fe Hi e - fe Lo e = _; rw [fe_eq bl he, fe_eq bu he]
  have pE : ∀ e < h, ((u e - l e : ℕ) : ℝ) * pl l u X e = X e - l e := fun e he => by
    obtain ⟨a, b⟩ := hX e he
    rw [Nat.cast_sub (wid e he), pl]
    rcases eq_or_ne ((u e : ℝ) - l e) 0 with z | z
    · rw [z, zero_mul]; linarith
    · field_simp
  have g0 : ∀ ob t g U w, gk (2 * h) h ch ob t g U w = true → w * 2 ^ t ≤ 2475880078570760549798248448 ∧ g ≤ gn (2 * h) h ch ob t U := fun ob t g U w c => by
    obtain ⟨c1, c2⟩ := nd_iff.mp c
    refine ⟨by rw [← Nat.shiftLeft_eq]; exact Nat.le_of_ble_eq_true c1, g_le_gn ?_⟩
    rw [← Nat.shiftLeft_eq (3 * g) t]; exact Nat.le_of_ble_eq_true c2
  let B : ℕ → ℝ := fun q => if q < h then X q - l q else if q < 2 * h then u (q - h) - X (q - h) else 0
  have B0 : ∀ q, 0 ≤ B q := fun q => by
    dsimp only [B]; split_ifs with a b
    · have := (hX q a).1; linarith
    · have := (hX (q - h) (by omega)).2; linarith
    · exact le_rfl
  obtain ⟨f, e, b, -⟩ := acc_eq (K := k0 (kst (4 * (2 * h)) l0) z0 z1 z2) (l := tbs z0 z1 z2 ((List.range nv).map fun v => mk4 (4 * (2 * h)) l0 l1 l2 (v + 1))) (S := 2 * h) (h := h) (ch := ch) (Lo := Lo) (Hi := Hi) B0
    (fun t g W q c => by
      rcases Nat.lt_or_ge q h with a | a
      · have e1 : rk (2 * h) h ch Lo Hi t g (Uw h T nv l0 l1 l2 z0 z1 z2 W) q = gk (2 * h) h ch (og t (wd Lo Hi q) q) t g (Uw h T nv l0 l1 l2 z0 z1 z2 W) (wd Lo Hi q) := by
          unfold rk; rw [show Nat.blt q h = true from Nat.ble_eq_true_of_le a]
        have B1 : B q = X q - l q := if_pos a
        obtain ⟨s1, s2⟩ := g0 _ _ _ _ _ (e1.symm.trans c)
        refine ⟨by omega, le_trans (Nat.cast_le.mpr s2) ?_⟩
        rw [wE q a] at s1 ⊢
        rw [B1, og_eq a, ← pE q a]
        exact gn_le K A0 A1 A2 hch p01 a (p := fun s => s) (fun s hs => by omega) (rel W) s1 (p01 q a).1 (be_lin _)
      · have e1 : rk (2 * h) h ch Lo Hi t g (Uw h T nv l0 l1 l2 z0 z1 z2 W) q = nd (Nat.blt q (2 * h)) (gk (2 * h) h ch (oh t (wd Lo Hi (q - h)) (q - h)) t g (Uw h T nv l0 l1 l2 z0 z1 z2 W) (wd Lo Hi (q - h))) := by
          unfold rk
          rw [show Nat.blt q h = false from Bool.eq_false_iff.mpr fun c => by have := Nat.le_of_ble_eq_true c; omega]; rfl
        obtain ⟨c0, c⟩ := nd_iff.mp (e1.symm.trans c)
        have hq : q < 2 * h := Nat.le_of_ble_eq_true c0
        obtain ⟨r, rfl⟩ : ∃ r, q = h + r := ⟨q - h, by omega⟩
        have hr : r < h := by omega
        rw [Nat.add_sub_cancel_left] at c
        have B1 : B (h + r) = u r - X r := by dsimp only [B]; rw [if_neg (by omega), if_pos hq, Nat.add_sub_cancel_left]
        obtain ⟨s1, s2⟩ := g0 _ _ _ _ _ c
        refine ⟨hq, le_trans (Nat.cast_le.mpr s2) ?_⟩
        rw [wE r hr] at s1 ⊢
        have : (u r : ℝ) - X r = ((u r - l r : ℕ) : ℝ) * (1 - pl l u X r) := by rw [mul_sub, pE r hr, Nat.cast_sub (wid r hr)]; ring
        rw [B1, oh_eq hr, this]
        exact gn_le K A0 A1 A2 hch p01 hr (p := fun s => 3 - s) (fun s hs => by omega) (rel W) s1 (by have := (p01 r hr).2; linarith) (by
          have t1 := be_lin (pl l u X r)
          have t2 := be_sum (pl l u X r)
          simp [Finset.sum_range_succ] at t1 t2 ⊢
          linarith))
    rs 0 ck
  rw [← hG] at e
  have fl : ∀ r < h, l r + f r ≤ u r := fun r hr => by
    have h1 := b r
    rw [show B r = X r - l r from if_pos hr] at h1
    have := (hX r hr).2
    have : (l r : ℝ) + f r ≤ u r := by linarith
    exact_mod_cast this
  have fu : ∀ r < h, l r + f (r + h) ≤ u r := fun r hr => by
    have h1 := b (r + h)
    rw [show B (r + h) = u r - X r by dsimp only [B]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]] at h1
    have := (hX r hr).1
    have : (l r : ℝ) + f (r + h) ≤ u r := by linarith
    exact_mod_cast this
  have f48 : ∀ i < 2 * h, f i < 2 ^ 48 := fun i hi => by
    rcases Nat.lt_or_ge i h with a | a
    · have := fl i a; have := bu.lt i a; omega
    · have := fu (i - h) (by omega); have t := bu.lt (i - h) (by omega); have q : i - h + h = i := Nat.sub_add_cancel a; rw [q] at this; omega
  refine ⟨fun r => l r + f r, fun r => u r - f (r + h), ⟨?_, fun r hr => by have := fl r hr; have := bu.lt r hr; omega⟩, ⟨?_, fun r hr => by have := bu.lt r hr; omega⟩, fun r hr => ⟨?_, ?_⟩⟩
  · show Lo + lo8 h G = _
    rw [e, show 2 * h = h + h by ring, lo8_eq fun i hi => f48 i (by omega), bl.eq, ← lan_add]
  · show Hi - G >>> (48 * h) = _
    rw [e, lan_shr f48 (by omega), show 2 * h = h + h by ring, lan_split h h, lan_congr (n := h) (g := fun _ => 0) (f := fun i => if i + h + h < h + h then f (i + h + h) else 0) (fun i hi => by rw [if_neg (by omega)]), lan_zero, mul_zero, add_zero, bu.eq,
      lan_congr (n := h) (g := fun i => f (i + h)) (f := fun i => if i + h < h + h then f (i + h) else 0) (fun i hi => by rw [if_pos (by omega)])]
    exact lan_sub fun i hi => by have := fu i hi; omega
  · have h1 := b r
    rw [show B r = X r - l r from if_pos hr] at h1
    push_cast; linarith
  · have h1 := b (r + h)
    rw [show B (r + h) = u r - X r by dsimp only [B]; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]] at h1
    rw [Nat.cast_sub (by have := fu r hr; omega)]; linarith

/-- **Exclusion.** -/
theorem pass_ex {W : ℕ} (hx : ex (2 * h) h ch (dot (k0 (kst (4 * (2 * h)) l0) z0 z1 z2) (tbs z0 z1 z2 ((List.range nv).map fun v => mk4 (4 * (2 * h)) l0 l1 l2 (v + 1))) W) = true) : False :=
  ex_ok K A0 A1 A2 hch (lam := pl l u X) (fun e he => by
    obtain ⟨a, b⟩ := hX e he
    unfold pl
    exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩) (rel W) hx
end pass
end Tammes.Cub
