import Tammes.CubFace
import Tammes.TaySide
import Tammes.TayAnch

/-! # The tables of a pass are correct (worker B)
`face_line`: the kernel tests of the three chunks of a face give the statement `FaceLine` of `Tammes/CubFace.lean`. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.Cub
open Tammes.Tay Tammes.TayK Finset

/-! ## Factors -/
def nuP (p q r : Bool) (i j k : ℕ) : ℕ := (if p then i else 0) + (if q then j else 0) + (if r then k else 0)
def nuN (p q r : Bool) (i j k : ℕ) : ℕ := if nuP p q r i j k = 0 then i else if p then i else 0
def nuD (p q r : Bool) (i j k : ℕ) : ℕ := if nuP p q r i j k = 0 then i + j + k else nuP p q r i j k
theorem fr_nu (p q r : Bool) (i j k : ℕ) : Tay.fr p q r i j k = (nuN p q r i j k : ℝ) / (nuD p q r i j k : ℝ) := by
  have e : Tay.fr p q r i j k = if nuP p q r i j k = 0 then (i : ℝ) / ((i + j + k : ℕ) : ℝ) else ((if p then i else 0 : ℕ) : ℝ) / ((nuP p q r i j k : ℕ) : ℝ) := rfl
  rw [e]; unfold nuN nuD; split <;> rfl
def ex3 : Fin 10 → ℕ × ℕ × ℕ := ![(1, 0, 0), (2, 0, 0), (1, 1, 0), (1, 0, 1), (3, 0, 0), (2, 1, 0), (2, 0, 1), (1, 2, 0), (1, 1, 1), (1, 0, 2)]
def kn : Fin 10 → ℕ := ![24, 12, 12, 12, 24, 6, 6, 24, 6, 24]
def Fb (x y z : ℕ) : ℕ := Nat.land (Nat.shiftRight FT (Nat.mul 80 (Nat.add x (Nat.add (Nat.mul 2 y) (Nat.mul 4 z))))) 1208925819614629174706175
theorem Fb_ok : ∀ p q r : Bool, ∀ m : Fin 10, fld 8 (Fb p.toNat q.toNat r.toNat) m * nuD p q r (ex3 m).1 (ex3 m).2.1 (ex3 m).2.2 = kn m * nuN p q r (ex3 m).1 (ex3 m).2.1 (ex3 m).2.2
    ∧ 0 < nuD p q r (ex3 m).1 (ex3 m).2.1 (ex3 m).2.2 ∧ fld 8 (Fb p.toNat q.toNat r.toNat) m ≤ 24 := by decide +kernel
/-- preferred edge -/
def pb (pf e : ℕ) : Bool := decide (bt pf e = 1)
theorem pb_nat (pf e : ℕ) : (pb pf e).toNat = bt pf e := by
  have h : bt pf e = Nat.shiftRight pf e % 2 := Nat.and_one_is_mod _
  unfold pb
  rcases Nat.mod_two_eq_zero_or_one (Nat.shiftRight pf e) with k | k <;> rw [h, k] <;> rfl
theorem Fa_ok (pf a b c : ℕ) (m : Fin 10) : (fld 8 (Fa pf a b c) m : ℝ) = ka m * FR (pb pf a) (pb pf b) (pb pf c) m ∧ fld 8 (Fa pf a b c) m ≤ 24 := by
  have e : Fa pf a b c = Fb (pb pf a).toNat (pb pf b).toNat (pb pf c).toNat := by rw [pb_nat, pb_nat, pb_nat]; rfl
  rw [e]
  generalize pb pf a = p; generalize pb pf b = q; generalize pb pf c = r
  obtain ⟨h1, h2, h3⟩ := Fb_ok p q r m
  refine ⟨?_, h3⟩
  have k1 : ka m = kn m := by fin_cases m <;> simp [ka, kn]
  have k2 : FR p q r m = Tay.fr p q r (ex3 m).1 (ex3 m).2.1 (ex3 m).2.2 := by fin_cases m <;> rfl
  have h2' : (0:ℝ) < nuD p q r (ex3 m).1 (ex3 m).2.1 (ex3 m).2.2 := by exact_mod_cast h2
  rw [k1, k2, fr_nu, ← mul_div_assoc, eq_div_iff h2'.ne']
  exact_mod_cast h1

/-! ## The integers of an edge -/
def dE (t an e : ℕ) : ℤ := (f6e an e : ℤ) - 2 ^ 14 * fe t e
def lE (an x e : ℕ) : ℤ := 2 ^ 14 * (fe x e : ℤ) - f6e an e
theorem f14_eq (x e : ℕ) : f14 x e = 2 ^ 14 * fe x e := by unfold f14; rw [mul_comm]; exact Nat.shiftLeft_eq _ _
theorem fe_lt (x e : ℕ) : fe x e < 2 ^ 48 := by
  have : fe x e = Nat.shiftRight x (Nat.mul 48 e) % 2 ^ 48 := Nat.and_two_pow_sub_one_eq_mod _ 48
  rw [this]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem ds_int (x y : ℕ) : ((TayK.ds x y : ℕ) : ℤ) = |(x : ℤ) - y| := by have := ds_real x y; exact_mod_cast this
theorem mx2_le {x y : ℕ} : x ≤ mx2 x y ∧ y ≤ mx2 x y := by
  have : mx2 x y = x + (y - x) := rfl
  omega
theorem rad_ge (t an Lo Hi e : ℕ) : |dE t an e| + 1 ≤ rad t an Lo Hi e ∧ |dE t an e + lE an Lo e| + 1 ≤ rad t an Lo Hi e ∧ |dE t an e + lE an Hi e| + 1 ≤ rad t an Lo Hi e := by
  have r : rad t an Lo Hi e = mx2 (TayK.ds (f6e an e) (f14 t e)) (mx2 (TayK.ds (f14 Lo e) (f14 t e)) (TayK.ds (f14 Hi e) (f14 t e))) + 1 := rfl
  have h1 := mx2_le (x := TayK.ds (f6e an e) (f14 t e)) (y := mx2 (TayK.ds (f14 Lo e) (f14 t e)) (TayK.ds (f14 Hi e) (f14 t e)))
  have h2 := mx2_le (x := TayK.ds (f14 Lo e) (f14 t e)) (y := TayK.ds (f14 Hi e) (f14 t e))
  have g : ∀ {u v m : ℕ}, TayK.ds u v ≤ m → |(u : ℤ) - v| ≤ m := fun h => by rw [← ds_int]; exact_mod_cast h
  have a1 := g h1.1; have a2 := g (h2.1.trans h1.2); have a3 := g (h2.2.trans h1.2)
  rw [r]; clear r h1 h2 g
  generalize mx2 (TayK.ds (f6e an e) (f14 t e)) (mx2 (TayK.ds (f14 Lo e) (f14 t e)) (TayK.ds (f14 Hi e) (f14 t e))) = M at *
  rw [f14_eq] at a1; rw [f14_eq, f14_eq] at a2 a3
  push_cast at a1 a2 a3 ⊢
  unfold dE lE; rw [show (2:ℤ) ^ 14 = 16384 by norm_num]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [show (f6e an e : ℤ) - 16384 * fe t e + (16384 * fe Lo e - f6e an e) = 16384 * fe Lo e - 16384 * fe t e by ring]; linarith
  · rw [show (f6e an e : ℤ) - 16384 * fe t e + (16384 * fe Hi e - f6e an e) = 16384 * fe Hi e - 16384 * fe t e by ring]; linarith
theorem en_int {an x e : ℕ} (h : |lE an x e| ≤ 2 ^ 53) : (en an x e : ℤ) = lE an x e + 2 ^ 53 := by
  have r : en an x e = f14 x e + 2 ^ 53 - f6e an e := rfl
  have k := (abs_le.mp h).1
  unfold lE at k ⊢
  rw [r, Nat.cast_sub (by rw [f14_eq]; zify; linarith), f14_eq]; push_cast; ring
theorem dl_res (t an e : ℕ) (N : ℕ) (hN : N = 2 ^ 768) : ((dl t an e : ℕ) : ZMod N) = dE t an e := by
  have r : dl t an e = Nat.land (f6e an e + 2 ^ 768 - f14 t e) (msk 768) := rfl
  have l : f14 t e ≤ f6e an e + 2 ^ 768 := by
    have := fe_lt t e
    rw [f14_eq]; exact (Nat.mul_le_mul_left _ this.le).trans ((by norm_num : 2 ^ 14 * 2 ^ 48 ≤ 2 ^ 768).trans (Nat.le_add_left _ _))
  have z : ((2:ZMod N)) ^ 768 = 0 := by have := ZMod.natCast_self N; rw [hN] at this ⊢; rw [← this, Nat.cast_pow, Nat.cast_ofNat]
  rw [r, cland hN, Nat.cast_sub l, f14_eq, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, z, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold dE; rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]; ring

/-! ## The tests of a chunk -/
structure CkD (t an pf Lo Hi a b c : ℕ) : Prop where
  r : rad t an Lo Hi a ≤ 2 ^ 52
  s : sqOk (qD t a b c) (sD t a b c) = true
  d : CenD (fe t a) (fe t b) (fe t c)
  f : fcOk t an Lo Hi a b c = true
  l : tailOk (xC t a b c) (fC t an Lo Hi a b c) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c) = true
  z : ∀ i < 3, fok (zc t an pf Lo Hi a b c i) = true
theorem ckD {t an pf Lo Hi i a b c : ℕ} (h : ck1 t an pf Lo Hi (.mk i a b c) = true) : CkD t an pf Lo Hi a b c := by
  obtain ⟨h1, h⟩ := nd_iff.mp h; obtain ⟨h2, h⟩ := nd_iff.mp h; obtain ⟨h3, h⟩ := nd_iff.mp h; obtain ⟨h4, h⟩ := nd_iff.mp h; obtain ⟨h5, h⟩ := nd_iff.mp h; obtain ⟨h6, h⟩ := nd_iff.mp h; obtain ⟨h7, h8⟩ := nd_iff.mp h
  refine ⟨(Nat.le_of_ble_eq_true h1).trans (by norm_num), h2, cenD_of h3, h4, h5, fun i hi => ?_⟩
  interval_cases i
  · exact h6
  · exact h7
  · exact h8

/-! ## The reals of an edge -/
def trR (t e : ℕ) : ℝ := (fe t e : ℕ) / 2 ^ 42
def drR (t an e : ℕ) : ℝ := (dE t an e : ℤ) / 2 ^ 56
def lrR (an x e : ℕ) : ℝ := (lE an x e : ℤ) / 2 ^ 56
def xrR (t an Lo Hi e : ℕ) : ℝ := (rad t an Lo Hi e : ℕ) / 2 ^ 56

theorem box_x {a X : ℝ} (h : 1 / 4 ≤ 1 - a ^ 2) (_hX : 0 ≤ X) (hP : |Tay.mu a| * X + Vv a X ≤ 1 / 2) : |a| + X < 1 := by
  have r0 : 0 < 1 - a ^ 2 := by linarith
  have k1 : (1 - a ^ 2) * (|Tay.mu a| * X) = 2 * |a| * X := by unfold Tay.mu; rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr r0), abs_two]; field_simp
  have k2 : (1 - a ^ 2) * Vv a X = X ^ 2 := by unfold Vv; field_simp
  have m := mul_le_mul_of_nonneg_left hP r0.le
  rw [mul_add, k1, k2] at m
  have : (|a| + X) ^ 2 < 1 := by nlinarith [sq_abs a]
  nlinarith [abs_nonneg a]

/-- the entry `j` of the column `i` of a chunk -/
def Te (t an pf Lo Hi a b c i j : ℕ) : ℤ := Tg (zc t an pf Lo Hi a b c i) j

theorem zc_eq (t an pf Lo Hi a b c : ℕ) {i : ℕ} (hi : i < 3) : zc t an pf Lo Hi a b c i =
    Nat.add (TayK.ctl (Fa pf a b c) (cN t an a b c) i (en an Lo a) (en an Hi a) (en an Lo b) (en an Hi b) (en an Lo c) (en an Hi c))
      (sl (kk (fe t a) (fe t b) (fe t c) (xC t a b c) (fC t an Lo Hi a b c) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c) (en an Lo a) (en an Hi a) i) 9216) := by
  interval_cases i
  · rw [kk0]; rfl
  · rw [kk1]; rfl
  · rw [kk2]; rfl

theorem tailP {x f X Y Z : ℕ} (h : tailOk x f X Y Z = true) : gP x X ≤ 2 ^ 63 := (Nat.le_of_ble_eq_true (nd_iff.mp h).1).trans (by norm_num)

/-- **the tables of a chunk** -/
theorem chunk_side {t an pf Lo Hi a b c : ℕ} (h1 : CkD t an pf Lo Hi a b c) (h2 : CkD t an pf Lo Hi b c a) (h3 : CkD t an pf Lo Hi c a b) :
    (∀ i < 3, fin (zc t an pf Lo Hi a b c i) < 2 ^ (96 * 64) ∧ ∀ j < 64, dg 96 (fin (zc t an pf Lo Hi a b c i)) j < 2 ^ 50) ∧
    Side (2 ^ 50) (pb pf a) (pb pf b) (pb pf c) (trR t a) (trR t b) (trR t c) (drR t an a) (drR t an b) (drR t an c) (lrR an Lo a) (lrR an Hi a) (lrR an Lo b) (lrR an Hi b) (lrR an Lo c) (lrR an Hi c)
      (xrR t an Lo Hi a) (xrR t an Lo Hi b) (xrR t an Lo Hi c)
      (fun s h k => (Te t an pf Lo Hi a b c 0 (s + 4 * h + 12 * k), Te t an pf Lo Hi a b c 1 (s + 4 * h + 12 * k), Te t an pf Lo Hi a b c 2 (s + 4 * h + 12 * k)))
      (fun s m => (Te t an pf Lo Hi a b c 0 (36 + (s + 4 * m)), Te t an pf Lo Hi a b c 1 (36 + (s + 4 * m)), Te t an pf Lo Hi a b c 2 (36 + (s + 4 * m)))) ∧
    q1 (trR t a) (trR t b) (trR t c) (xrR t an Lo Hi a) (xrR t an Lo Hi b) (xrR t an Lo Hi c) + q2 (trR t a) (trR t b) (trR t c) (xrR t an Lo Hi a) (xrR t an Lo Hi b) (xrR t an Lo Hi c)
      + q3 (trR t a) (trR t b) (trR t c) (xrR t an Lo Hi a) (xrR t an Lo Hi b) (xrR t an Lo Hi c) ≤ 3 / 4 ∧
    |Tay.mu (trR t a)| * xrR t an Lo Hi a + Vv (trR t a) (xrR t an Lo Hi a) ≤ 1 / 2 := by
  have A1 : Aux (xC t a b c) (fe t a) (fe t b) (fe t c) := aux_spec h1.d h1.s
  have A2 : Aux (xC t b c a) (fe t b) (fe t c) (fe t a) := aux_spec h2.d h2.s
  have A3 : Aux (xC t c a b) (fe t c) (fe t a) (fe t b) := aux_spec h3.d h3.s
  obtain ⟨Q, hf⟩ := fac_spec (f1_ub (X := rad t an Lo Hi a) (Y := rad t an Lo Hi b) (Z := rad t an Lo Hi c) A1 A2 A3) (f2_ub A1) (f3_ub A1) (Nat.le_of_ble_eq_true h1.f)
  have hP : gP (xC t a b c) (rad t an Lo Hi a) ≤ 2 ^ 63 := tailP h1.l
  have sz : ∀ {e : ℕ}, rad t an Lo Hi e ≤ 2 ^ 52 → |dE t an e| ≤ 2 ^ 53 ∧ |lE an Lo e| ≤ 2 ^ 53 ∧ |lE an Hi e| ≤ 2 ^ 53 := fun {e} h => by
    obtain ⟨r1, r2, r3⟩ := rad_ge t an Lo Hi e
    zify at h
    rw [← le_sub_iff_add_le, abs_le] at r1 r2 r3
    refine ⟨abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩, abs_le.mpr ⟨?_, ?_⟩⟩ <;> linarith [r1.1, r1.2, r2.1, r2.2, r3.1, r3.2]
  obtain ⟨sa1, sa2, sa3⟩ := sz h1.r; obtain ⟨sb1, sb2, sb3⟩ := sz h2.r; obtain ⟨sc1, sc2, sc3⟩ := sz h3.r
  have hs1 : sqOk (Nat.div (Nat.pow 2 318) (gram (fe t a) (fe t b) (fe t c))) (sD t a b c) = true := h1.s
  have n1 := fun (m : Fin 10) {i : ℕ} (hi : i < 3) => cen_near h1.d hs1 m hi
  have hz : ∀ i < 3, zc t an pf Lo Hi a b c i = Nat.add (TayK.ctl (Fa pf a b c) (shf (cen (fe t a) (fe t b) (fe t c) (sD t a b c) (gram (fe t a) (fe t b) (fe t c))) (dl t an a) (dl t an b) (dl t an c)) i (en an Lo a) (en an Hi a) (en an Lo b) (en an Hi b) (en an Lo c) (en an Hi c))
      (sl (kk (fe t a) (fe t b) (fe t c) (xC t a b c) (fC t an Lo Hi a b c) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c) (en an Lo a) (en an Hi a) i) 9216) := fun i hi => zc_eq t an pf Lo Hi a b c hi
  obtain ⟨S1, S2⟩ := side_ok h1.d A1 hf h1.l (cen_lt _ _ _ _ _) n1 (dl_res t an a) (dl_res t an b) (dl_res t an c) sa1 sb1 sc1
    (fun m => (Fa_ok pf a b c m).1) (fun m => (Fa_ok pf a b c m).2) (en_int sa2) (en_int sa3) (en_int sb2) (en_int sb3) (en_int sc2) (en_int sc3) sa2 sa3 sb2 sb3 sc2 sc3 hz h1.z
  refine ⟨S1, S2, Q, ?_⟩
  have := (gP_ub (X := rad t an Lo Hi a) A1).1.2
  have hP' : (gP (xC t a b c) (rad t an Lo Hi a) : ℝ) ≤ 2 ^ 63 := by exact_mod_cast hP
  unfold trR xrR; linarith

theorem be_eq (L : ℝ) (s : Fin 4) : Cub.be s L = Tay.be L s := by
  fin_cases s <;> simp [Cub.be, Tay.be, Nat.choose]

theorem rad_real (t an Lo Hi e : ℕ) : |drR t an e| ≤ xrR t an Lo Hi e ∧ |drR t an e + lrR an Lo e| ≤ xrR t an Lo Hi e ∧ |drR t an e + lrR an Hi e| ≤ xrR t an Lo Hi e
    ∧ ∀ A : ℝ, |2 ^ 56 * A - f6e an e| ≤ 1 → |A - trR t e| ≤ xrR t an Lo Hi e ∧ |drR t an e - (A - trR t e)| ≤ 1 / 2 ^ 56 := by
  obtain ⟨r1, r2, r3⟩ := rad_ge t an Lo Hi e
  have p : (0:ℝ) < 2 ^ 56 := by positivity
  have c : ∀ {z : ℤ}, |z| + 1 ≤ rad t an Lo Hi e → |(z : ℝ)| + 1 ≤ (rad t an Lo Hi e : ℕ) := fun h => by exact_mod_cast h
  have k1 := c r1; have k2 := c r2; have k3 := c r3
  have d : ∀ {z : ℝ}, |z| + 1 ≤ (rad t an Lo Hi e : ℕ) → |z / 2 ^ 56| ≤ xrR t an Lo Hi e := fun h => by
    unfold xrR; rw [abs_div, abs_of_pos p]; exact div_le_div_of_nonneg_right (by linarith) p.le
  refine ⟨d k1, ?_, ?_, fun A hA => ?_⟩
  · have := d k2; rwa [Int.cast_add, add_div] at this
  · have := d k3; rwa [Int.cast_add, add_div] at this
  · have ed : drR t an e = ((f6e an e : ℕ) - 2 ^ 14 * (fe t e : ℕ)) / 2 ^ 56 := by
      unfold drR dE; rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Int.cast_natCast]
    have e1 : drR t an e - (A - trR t e) = -(2 ^ 56 * A - f6e an e) / 2 ^ 56 := by rw [ed]; unfold trR; field_simp; ring
    have b : |drR t an e - (A - trR t e)| ≤ 1 / 2 ^ 56 := by rw [e1, abs_div, abs_neg, abs_of_pos p]; exact div_le_div_of_nonneg_right hA p.le
    refine ⟨?_, b⟩
    have k : |drR t an e| ≤ xrR t an Lo Hi e - 1 / 2 ^ 56 := by
      unfold drR xrR; rw [abs_div, abs_of_pos p, ← sub_div]; exact div_le_div_of_nonneg_right (by linarith) p.le
    rw [abs_le] at b k ⊢
    constructor <;> linarith [b.1, b.2, k.1, k.2]

theorem cl_eq (t an pf Lo Hi r o a b c : ℕ) : cl t an pf Lo Hi r (.mk o a b c) = fin (zc t an pf Lo Hi a b c (ro r o)) := rfl

/-- the value for the weights in the own order of the corners -/
theorem va_dot (t an pf Lo Hi a b c : ℕ) (w : ℕ → ℤ) (j : ℕ) :
    (va t an pf Lo Hi a b c w 0 j : ℝ) = Tay.dot (w 0) (w 1) (w 2) (Te t an pf Lo Hi a b c 0 j, Te t an pf Lo Hi a b c 1 j, Te t an pf Lo Hi a b c 2 j) ∧
    (va t an pf Lo Hi a b c w 1 j : ℝ) = Tay.dot (w 1) (w 2) (w 0) (Te t an pf Lo Hi b c a 0 j, Te t an pf Lo Hi b c a 1 j, Te t an pf Lo Hi b c a 2 j) ∧
    (va t an pf Lo Hi a b c w 2 j : ℝ) = Tay.dot (w 2) (w 0) (w 1) (Te t an pf Lo Hi c a b 0 j, Te t an pf Lo Hi c a b 1 j, Te t an pf Lo Hi c a b 2 j) := by
  have e : ∀ o r i a' b' c' : ℕ, chk3 a b c o = .mk o a' b' c' → ro r o = i → ((ent t an pf Lo Hi a b c o r j : ℕ) : ℤ) - 2 ^ 49 = Te t an pf Lo Hi a' b' c' i j := fun o r i a' b' c' h k => by
    unfold ent Te Tg; rw [h, cl_eq, k]
  have s : ∀ o, va t an pf Lo Hi a b c w o j = w 0 * ((ent t an pf Lo Hi a b c o 0 j : ℕ) - 2 ^ 49) + w 1 * ((ent t an pf Lo Hi a b c o 1 j : ℕ) - 2 ^ 49) + w 2 * ((ent t an pf Lo Hi a b c o 2 j : ℕ) - 2 ^ 49) := fun o => by
    unfold va; rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [s, e 0 0 0 a b c rfl rfl, e 0 1 1 a b c rfl rfl, e 0 2 2 a b c rfl rfl]; unfold Tay.dot; push_cast; ring
  · rw [s, e 1 0 2 b c a rfl rfl, e 1 1 0 b c a rfl rfl, e 1 2 1 b c a rfl rfl]; unfold Tay.dot; push_cast; ring
  · rw [s, e 2 0 1 c a b rfl rfl, e 2 1 2 c a b rfl rfl, e 2 2 0 c a b rfl rfl]; unfold Tay.dot; push_cast; ring

/-- **The tables of a face are correct.** -/
theorem face_line {t an pf Lo Hi a b c : ℕ} {A : ℕ → ℝ} (h : FaceOk t an pf Lo Hi a b c A) : FaceLine t an pf Lo Hi a b c A := by
  obtain ⟨hk, hA⟩ := h
  have C1 : CkD t an pf Lo Hi a b c := ckD (hk 0 (by norm_num))
  have C2 : CkD t an pf Lo Hi b c a := ckD (hk 1 (by norm_num))
  have C3 : CkD t an pf Lo Hi c a b := ckD (hk 2 (by norm_num))
  obtain ⟨z1, S1, Q, P1⟩ := chunk_side C1 C2 C3
  obtain ⟨z2, S2, -, P2⟩ := chunk_side C2 C3 C1
  obtain ⟨z3, S3, -, P3⟩ := chunk_side C3 C1 C2
  constructor
  · intro o ho r hr
    have rl : ro r o < 3 := Nat.mod_lt _ (by norm_num)
    interval_cases o
    · exact z1 _ rl
    · exact z2 _ rl
    · exact z3 _ rl
  · intro x la hx w hw m hm
    have ra := C1.d.ra; have rb := C1.d.rb; have rc := C1.d.rc
    have X0 : ∀ e, 0 ≤ xrR t an Lo Hi e := fun e => by unfold xrR; positivity
    have bx : Box (trR t a) (trR t b) (trR t c) (xrR t an Lo Hi a) (xrR t an Lo Hi b) (xrR t an Lo Hi c) :=
      ⟨C1.d.pos, box_x ra (X0 a) P1, box_x rb (X0 b) P2, box_x rc (X0 c) P3, by linarith⟩
    obtain ⟨a1, a2, a3, a4⟩ := rad_real t an Lo Hi a
    obtain ⟨b1, b2, b3, b4⟩ := rad_real t an Lo Hi b
    obtain ⟨c1, c2, c3, c4⟩ := rad_real t an Lo Hi c
    obtain ⟨a5, a6⟩ := a4 _ (hA 0 (by norm_num)); obtain ⟨b5, b6⟩ := b4 _ (hA 1 (by norm_num)); obtain ⟨c5, c6⟩ := c4 _ (hA 2 (by norm_num))
    have wb : ∀ r < 3, |((w r : ℤ) : ℝ)| ≤ 2 ^ 30 := fun r hr => by exact_mod_cast hw r hr
    have pt : ∀ (e : ℕ) (y l : ℝ), 2 ^ 42 * y = (fe Lo e : ℕ) + l * ((fe Hi e : ℕ) - (fe Lo e : ℕ)) → trR t e + (drR t an e + (lrR an Lo e + l * (lrR an Hi e - lrR an Lo e))) = y := fun e y l h => by
      have h' : y = ((fe Lo e : ℕ) + l * ((fe Hi e : ℕ) - (fe Lo e : ℕ))) / 2 ^ 42 := by rw [← h]; field_simp
      rw [h']; unfold trR drR lrR dE lE
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast]; field_simp; ring
    obtain ⟨l0, l0', x0⟩ := hx 0 (by norm_num); obtain ⟨l1, l1', x1⟩ := hx 1 (by norm_num); obtain ⟨l2, l2', x2⟩ := hx 2 (by norm_num)
    have F := face_anchor bx S1 S2 S3 a1 a2 a3 b1 b2 b3 c1 c2 c3 a5 b5 c5 a6 b6 c6 Q P1 P2 P3 ra rb rc C1.d.rd (wb 0 (by norm_num)) (wb 1 (by norm_num)) (wb 2 (by norm_num)) ⟨l0, l0'⟩ ⟨l1, l1'⟩ ⟨l2, l2'⟩
      (fun s => (m 0 s : ℤ)) (fun s => (m 1 s : ℤ)) (fun s => (m 2 s : ℤ))
      (fun s h k => by have := hm 0 (by norm_num) s s.2 (h + 3 * k) (by omega); rw [show 4 * ((h:ℕ) + 3 * k) + s = s + 4 * h + 12 * k by ring] at this; rw [← (va_dot t an pf Lo Hi a b c w _).1]; exact_mod_cast this)
      (fun s h k => by have := hm 1 (by norm_num) s s.2 (h + 3 * k) (by omega); rw [show 4 * ((h:ℕ) + 3 * k) + s = s + 4 * h + 12 * k by ring] at this; rw [← (va_dot t an pf Lo Hi a b c w _).2.1]; exact_mod_cast this)
      (fun s h k => by have := hm 2 (by norm_num) s s.2 (h + 3 * k) (by omega); rw [show 4 * ((h:ℕ) + 3 * k) + s = s + 4 * h + 12 * k by ring] at this; rw [← (va_dot t an pf Lo Hi a b c w _).2.2]; exact_mod_cast this)
    rw [pt a (x 0) (la 0) x0, pt b (x 1) (la 1) x1, pt c (x 2) (la 2) x2, add_sub_cancel, add_sub_cancel, add_sub_cancel] at F
    refine le_trans (le_of_eq ?_) F
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Finset.sum_range, Finset.sum_range, Finset.sum_range]
    have T : ∀ (o : ℕ) (s : Fin 4), ((∑ r ∈ range 7, |va t an pf Lo Hi a b c w o (4 * (9 + r) + s)| : ℤ) : ℝ) = ∑ r : Fin 7, |(va t an pf Lo Hi a b c w o (36 + (s + 4 * r)) : ℝ)| := fun o s => by
      rw [Finset.sum_range, Int.cast_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [Int.cast_abs, show 4 * (9 + (r:ℕ)) + s = 36 + (s + 4 * r) by ring]
    congr 1
    · congr 1
      · exact Finset.sum_congr rfl fun s _ => by rw [be_eq, Int.cast_sub, T]; unfold Tail; simp only [(va_dot t an pf Lo Hi a b c w _).1]
      · exact Finset.sum_congr rfl fun s _ => by rw [be_eq, Int.cast_sub, T]; unfold Tail; simp only [(va_dot t an pf Lo Hi a b c w _).2.1]
    · exact Finset.sum_congr rfl fun s _ => by rw [be_eq, Int.cast_sub, T]; unfold Tail; simp only [(va_dot t an pf Lo Hi a b c w _).2.2]

end Tammes.Cub
