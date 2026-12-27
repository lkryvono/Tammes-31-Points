import Tammes.CubConf
import Tammes.LocSum
import Tammes.TaySh
import Tammes.GeoHalf

/-! # The anchor (worker B)
An anchor is given by integers `u, v` and a sign for each vertex: stereographic coordinates in units 2^-56, so its points are exactly on the sphere. `ancB` checks in the kernel: all faces have the same orientation, the corners
at each vertex go around once, and the packed number `an` has the products of the edges up to one unit of 2^-56. `anc_of`: then `an` is an anchor, `Anc M an`. -/

noncomputable section
set_option exponentiation.threshold 10000
set_option linter.unusedSimpArgs false
namespace Tammes.Cub
open Tammes.TayK

/-! ## Kernel; residues modulo 2^512 -/
def M5 : ℕ := msk 512
def r5 (x : ℕ) : ℕ := Nat.land x M5
/-- fields of a vertex: `u + 2^56`, `v + 2^56` (60 bits each), sign bit; 128 bits for each vertex -/
def pf6 (P k : ℕ) : ℕ := Nat.land (Nat.shiftRight P k) (msk 60)
def aU (P v : ℕ) : ℕ := r5 (Nat.add (pf6 P (Nat.mul 128 v)) (Nat.mul (Nat.pow 2 56) M5))
def aV (P v : ℕ) : ℕ := r5 (Nat.add (pf6 P (Nat.add (Nat.mul 128 v) 60)) (Nat.mul (Nat.pow 2 56) M5))
def aS (P v : ℕ) : ℕ := Nat.add 1 (Nat.mul (Nat.land (Nat.shiftRight P (Nat.add (Nat.mul 128 v) 120)) 1) (Nat.mul 2 M5))
def aQ (P v : ℕ) : ℕ := Nat.add (r5 (Nat.mul (aU P v) (aU P v))) (r5 (Nat.mul (aV P v) (aV P v)))
def aN (P v : ℕ) : ℕ := Nat.add (Nat.pow 2 112) (aQ P v)
def aX (P v : ℕ) : ℕ := r5 (Nat.mul (Nat.pow 2 57) (aU P v))
def aY (P v : ℕ) : ℕ := r5 (Nat.mul (Nat.pow 2 57) (aV P v))
def aZ (P v : ℕ) : ℕ := r5 (Nat.mul (aS P v) (Nat.add (Nat.pow 2 112) (Nat.mul (aQ P v) M5)))
def aI (P i j : ℕ) : ℕ := r5 (Nat.add (Nat.mul (aX P i) (aX P j)) (Nat.add (Nat.mul (aY P i) (aY P j)) (Nat.mul (aZ P i) (aZ P j))))
def mnr (x y x' y' : ℕ) : ℕ := r5 (Nat.add (Nat.mul x y') (Nat.mul (r5 (Nat.mul y x')) M5))
def aD (P s i j k : ℕ) : ℕ := r5 (Nat.mul (Nat.add 1 (Nat.mul s (Nat.mul 2 M5))) (Nat.add (Nat.mul (aX P i) (mnr (aY P j) (aZ P j) (aY P k) (aZ P k)))
  (Nat.add (Nat.mul (aY P i) (mnr (aZ P j) (aX P j) (aZ P k) (aX P k))) (Nat.mul (aZ P i) (mnr (aX P j) (aY P j) (aX P k) (aY P k))))))
def tD (P s i j k : ℕ) : Bool := nd (Nat.blt 0 (aD P s i j k)) (Nat.blt (aD P s i j k) (Nat.pow 2 511))
def tE (P i j A : ℕ) : Bool := Nat.ble (r5 (Nat.add (Nat.mul (Nat.pow 2 56) (aI P i j)) (Nat.mul (Nat.mul (aN P i) (aN P j)) (Nat.add 1 (Nat.mul A M5))))) (Nat.mul 2 (Nat.mul (aN P i) (aN P j)))
/-- the class of an angle: 3, 4, 6 = below 90, 120, 180 degrees; `A` = product opposite to the corner -/
def cB (B C : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add B 1) (Nat.add C 1)) (Nat.pow 2 56)
def cT (A B C : ℕ) : ℕ := Nat.sub (cB B C) (Nat.mul (Nat.pow 2 56) A)
def cR' (B : ℕ) : ℕ := Nat.sub (Nat.pow 2 112) (Nat.mul (Nat.add B 1) (Nat.add B 1))
def k3 (p q : Bool) : ℕ := Bool.rec (motive := fun _ => ℕ) (Bool.rec (motive := fun _ => ℕ) 6 4 q) 3 p
def kC (A B C : ℕ) : ℕ := k3 (Nat.blt (cB B C) (Nat.mul (Nat.pow 2 56) A)) (Nat.blt (Nat.mul 4 (Nat.mul (cT A B C) (cT A B C))) (Nat.mul (cR' B) (cR' C)))
theorem k3_or : ∀ p q : Bool, (p = true ∧ k3 p q = 3) ∨ (q = true ∧ k3 p q = 4) ∨ k3 p q = 6 := by decide
theorem k3_6 : ∀ p q : Bool, k3 p q ≤ 6 := by decide
def fL (P s : ℕ) (fs : List Fc) : Bool := List.rec (motive := fun _ => Bool) true (fun f _ ih => nd (tD P s f.v0 f.v1 f.v2) ih) fs
def eL (P an : ℕ) (es : List (ℕ × ℕ)) : ℕ → Bool := List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun e _ ih k => nd (tE P e.1 e.2 (f6e an k)) (ih (Nat.add k 1))) es
def cnt1 (an : ℕ) (f : Fc) : ℕ := Nat.add (Nat.shiftLeft (kC (f6e an f.a) (f6e an f.b) (f6e an f.c)) (Nat.mul 16 f.v0))
  (Nat.add (Nat.shiftLeft (kC (f6e an f.b) (f6e an f.c) (f6e an f.a)) (Nat.mul 16 f.v1)) (Nat.shiftLeft (kC (f6e an f.c) (f6e an f.a) (f6e an f.b)) (Nat.mul 16 f.v2)))
def cntL (an : ℕ) (fs : List Fc) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun f _ ih => Nat.add (cnt1 an f) ih) fs
def vL (q nv : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun v ih => nd (Nat.ble (Nat.land (Nat.shiftRight q (Nat.mul 16 v)) 65535) 24) ih) nv
/-- **the check of an anchor** -/
def ancB (nv : ℕ) (fs : List Fc) (es : List (ℕ × ℕ)) (P s an : ℕ) : Bool := nd (Nat.ble s 1) (nd (fL P s fs) (nd (eL P an es 0) (vL (cntL an fs) nv)))

/-! ## The integers -/
def uZ (P v : ℕ) : ℤ := (pf6 P (Nat.mul 128 v) : ℤ) - 2 ^ 56
def vZ (P v : ℕ) : ℤ := (pf6 P (Nat.add (Nat.mul 128 v) 60) : ℤ) - 2 ^ 56
def sZ (P v : ℕ) : ℤ := 1 - 2 * (Nat.land (Nat.shiftRight P (Nat.add (Nat.mul 128 v) 120)) 1 : ℕ)
def qZ (P v : ℕ) : ℤ := uZ P v ^ 2 + vZ P v ^ 2
def nZ (P v : ℕ) : ℤ := 2 ^ 112 + qZ P v
def XZ (P v : ℕ) : ℤ := 2 ^ 57 * uZ P v
def YZ (P v : ℕ) : ℤ := 2 ^ 57 * vZ P v
def ZZ (P v : ℕ) : ℤ := sZ P v * (2 ^ 112 - qZ P v)
def IZ (P i j : ℕ) : ℤ := XZ P i * XZ P j + YZ P i * YZ P j + ZZ P i * ZZ P j
def dZ (P i j k : ℕ) : ℤ := XZ P i * (YZ P j * ZZ P k - ZZ P j * YZ P k) + YZ P i * (ZZ P j * XZ P k - XZ P j * ZZ P k) + ZZ P i * (XZ P j * YZ P k - YZ P j * XZ P k)

theorem zres {N x : ℕ} {z : ℤ} (hN : N = 2 ^ 512) (hx : x < 2 ^ 512) (h : ((x : ℕ) : ZMod N) = ((z : ℤ) : ZMod N)) (h1 : |z| < 2 ^ 511) (hh : x < 2 ^ 511 ∨ 0 ≤ z) : (x : ℤ) = z := by
  have d : (N : ℤ) ∣ z - x := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]; exact_mod_cast h
  have hN' : (N : ℤ) = 2 ^ 511 + 2 ^ 511 := by rw [hN]; norm_num
  obtain ⟨a1, a2⟩ := abs_lt.mp h1
  have x0 : (0:ℤ) ≤ x := Int.natCast_nonneg _
  have hx' : (x:ℤ) < 2 ^ 511 + 2 ^ 511 := by rw [← hN', hN]; exact_mod_cast hx
  have hh' : x < 2 ^ 511 → (x:ℤ) < 2 ^ 511 := fun h => by exact_mod_cast h
  have : |z - x| < N := by
    rw [hN', abs_lt]
    generalize (2:ℤ) ^ 511 = E at *
    rcases hh with h | h
    · have h' : (x:ℤ) < E := hh' h
      constructor <;> linarith
    · constructor <;> linarith
  have := Int.eq_zero_of_abs_lt_dvd d this
  linarith

section
variable {N : ℕ} (hN : N = 2 ^ 512)
include hN
theorem r5_c (x : ℕ) : ((r5 x : ℕ) : ZMod N) = x := cland hN x
theorem M5_c : ((M5 : ℕ) : ZMod N) = -1 := cmsk hN
omit hN
theorem pw_c (k : ℕ) : ((Nat.pow 2 k : ℕ) : ZMod N) = 2 ^ k := by rw [Nat.pow_eq, Nat.cast_pow, Nat.cast_ofNat]
theorem r5_lt (x : ℕ) : r5 x < 2 ^ 512 := by unfold r5 M5; rw [land_msk]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
include hN
variable (P v : ℕ)
theorem aU_c : ((aU P v : ℕ) : ZMod N) = (uZ P v : ℤ) := by
  unfold aU uZ; simp only [r5_c hN, c_add, c_mul, M5_c hN, pw_c, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]; ring
theorem aV_c : ((aV P v : ℕ) : ZMod N) = (vZ P v : ℤ) := by
  unfold aV vZ; simp only [r5_c hN, c_add, c_mul, M5_c hN, pw_c, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]; ring
theorem aS_c : ((aS P v : ℕ) : ZMod N) = (sZ P v : ℤ) := by
  unfold aS sZ; simp only [c_add, c_mul, M5_c hN, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat]; ring
theorem aQ_c : ((aQ P v : ℕ) : ZMod N) = (qZ P v : ℤ) := by
  unfold aQ qZ; simp only [r5_c hN, c_add, c_mul, aU_c hN, aV_c hN, Int.cast_add, Int.cast_pow]; ring
theorem aX_c : ((aX P v : ℕ) : ZMod N) = (XZ P v : ℤ) := by
  unfold aX XZ; simp only [r5_c hN, c_mul, aU_c hN, pw_c, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
theorem aY_c : ((aY P v : ℕ) : ZMod N) = (YZ P v : ℤ) := by
  unfold aY YZ; simp only [r5_c hN, c_mul, aV_c hN, pw_c, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
theorem aZ_c : ((aZ P v : ℕ) : ZMod N) = (ZZ P v : ℤ) := by
  unfold aZ ZZ; simp only [r5_c hN, c_mul, c_add, aS_c hN, aQ_c hN, M5_c hN, pw_c, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_ofNat]; ring
theorem aI_c (i j : ℕ) : ((aI P i j : ℕ) : ZMod N) = (IZ P i j : ℤ) := by
  unfold aI IZ; simp only [r5_c hN, c_mul, c_add, aX_c hN, aY_c hN, aZ_c hN, Int.cast_mul, Int.cast_add]; ring
theorem aD_c (s i j k : ℕ) : ((aD P s i j k : ℕ) : ZMod N) = (((1 - 2 * (s:ℤ)) * dZ P i j k : ℤ) : ZMod N) := by
  unfold aD mnr dZ; simp only [r5_c hN, c_mul, c_add, M5_c hN, aX_c hN, aY_c hN, aZ_c hN, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_one, Int.cast_natCast, Int.cast_ofNat, Nat.cast_one, Nat.cast_ofNat]; ring
end

/-! ## Sizes -/
theorem bz_sub {x y A B : ℤ} (h : |x| ≤ A) (k : |y| ≤ B) : |x - y| ≤ A + B := (abs_sub _ _).trans (add_le_add h k)
theorem bz_num (n : ℕ) [n.AtLeastTwo] : |(OfNat.ofNat n : ℤ)| ≤ OfNat.ofNat n := le_of_eq (abs_of_nonneg (Int.ofNat_nonneg n))
macro "bnv" : tactic => `(tactic| repeat' (with_reducible first | assumption | exact bz_num _ | apply bz_add | apply bz_sub | apply bz_mul | apply bz_pow))
theorem pf6_bd (P k : ℕ) : |(pf6 P k : ℤ) - 2 ^ 56| ≤ 2 ^ 60 := by
  have h : pf6 P k < 2 ^ 60 := by unfold pf6; rw [land_msk]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have h' : (pf6 P k : ℤ) < 2 ^ 60 := by exact_mod_cast h
  have h0 : (0:ℤ) ≤ pf6 P k := Int.natCast_nonneg _
  have e : (2:ℤ) ^ 56 ≤ 2 ^ 60 := by norm_num
  have e0 : (0:ℤ) ≤ 2 ^ 56 := by norm_num
  rw [abs_le]; constructor <;> linarith
theorem uZ_bd (P v : ℕ) : |uZ P v| ≤ 2 ^ 60 := pf6_bd _ _
theorem vZ_bd (P v : ℕ) : |vZ P v| ≤ 2 ^ 60 := pf6_bd _ _
theorem sZ_sq (P v : ℕ) : sZ P v = 1 ∨ sZ P v = -1 := by
  unfold sZ
  have h : Nat.land (Nat.shiftRight P (Nat.add (Nat.mul 128 v) 120)) 1 = Nat.shiftRight P (Nat.add (Nat.mul 128 v) 120) % 2 := Nat.and_one_is_mod _
  rcases Nat.mod_two_eq_zero_or_one (Nat.shiftRight P (Nat.add (Nat.mul 128 v) 120)) with k | k <;> rw [h, k] <;> norm_num
theorem qZ_bd (P v : ℕ) : 0 ≤ qZ P v ∧ |qZ P v| ≤ 2 ^ 121 := ⟨by unfold qZ; positivity, by
  have h1 := uZ_bd P v; have h2 := vZ_bd P v
  unfold qZ; exact bz_fin (by bnv) (by norm_num)⟩
theorem nZ_pos (P v : ℕ) : 0 < nZ P v := by have := (qZ_bd P v).1; unfold nZ; positivity
theorem nZ_bd (P v : ℕ) : |nZ P v| ≤ 2 ^ 122 := by have := (qZ_bd P v).2; unfold nZ; exact bz_fin (by bnv) (by norm_num)
theorem XZ_bd (P v : ℕ) : |XZ P v| ≤ 2 ^ 122 := by have := uZ_bd P v; unfold XZ; exact bz_fin (by bnv) (by norm_num)
theorem YZ_bd (P v : ℕ) : |YZ P v| ≤ 2 ^ 122 := by have := vZ_bd P v; unfold YZ; exact bz_fin (by bnv) (by norm_num)
theorem ZZ_bd (P v : ℕ) : |ZZ P v| ≤ 2 ^ 122 := by
  have h := (qZ_bd P v).2
  have s : |sZ P v| = 1 := by rcases sZ_sq P v with h | h <;> rw [h] <;> rfl
  unfold ZZ; rw [abs_mul, s, one_mul]; exact bz_fin (by bnv) (by norm_num)
theorem IZ_bd (P i j : ℕ) : |IZ P i j| ≤ 2 ^ 246 := by
  have a := XZ_bd P i; have b := YZ_bd P i; have c := ZZ_bd P i; have a' := XZ_bd P j; have b' := YZ_bd P j; have c' := ZZ_bd P j
  unfold IZ; exact bz_fin (by bnv) (by norm_num)
theorem dZ_bd (P i j k : ℕ) : |dZ P i j k| ≤ 2 ^ 370 := by
  have a := XZ_bd P i; have b := YZ_bd P i; have c := ZZ_bd P i; have a' := XZ_bd P j; have b' := YZ_bd P j; have c' := ZZ_bd P j; have a'' := XZ_bd P k; have b'' := YZ_bd P k; have c'' := ZZ_bd P k
  unfold dZ; exact bz_fin (by bnv) (by norm_num)

theorem aN_z (P v : ℕ) : (aN P v : ℤ) = nZ P v := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 512 := ⟨_, rfl⟩
  have k : ∀ {x : ℕ} {z : ℤ}, ((x : ℕ) : ZMod N) = (z : ℤ) → |z| ≤ 2 ^ 60 → (r5 (Nat.mul x x) : ℤ) = z ^ 2 := fun {x z} h b =>
    zres hN (r5_lt _) (by rw [r5_c hN, c_mul, h, Int.cast_pow]; ring) (lt_of_le_of_lt (bz_pow 2 b) (by norm_num)) (.inr (sq_nonneg _))
  have e : (aN P v : ℤ) = 2 ^ 112 + ((r5 (Nat.mul (aU P v) (aU P v)) : ℤ) + (r5 (Nat.mul (aV P v) (aV P v)) : ℤ)) := by
    rw [show aN P v = 2 ^ 112 + (r5 (Nat.mul (aU P v) (aU P v)) + r5 (Nat.mul (aV P v) (aV P v))) from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  rw [e, k (aU_c hN P v) (uZ_bd P v), k (aV_c hN P v) (vZ_bd P v)]; rfl

/-- the test of a face -/
theorem tD_z {P s i j k : ℕ} (hs : s ≤ 1) (h : tD P s i j k = true) : 0 < (1 - 2 * (s:ℤ)) * dZ P i j k := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 512 := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := nd_iff.mp h
  have h1 : 0 < aD P s i j k := Nat.le_of_ble_eq_true h1
  have h2 : aD P s i j k < 2 ^ 511 := Nat.le_of_ble_eq_true h2
  have b : |(1 - 2 * (s:ℤ)) * dZ P i j k| < 2 ^ 511 := by
    have : |1 - 2 * (s:ℤ)| = 1 := by interval_cases s <;> rfl
    rw [abs_mul, this, one_mul]; exact lt_of_le_of_lt (dZ_bd P i j k) (by norm_num)
  rw [← zres hN (r5_lt _) (aD_c hN P s i j k) b (.inl h2)]; exact_mod_cast h1

/-- the test of an edge -/
theorem tE_z {P i j A : ℕ} (hA : A < 2 ^ 64) (h : tE P i j A = true) : |2 ^ 56 * IZ P i j - A * (nZ P i * nZ P j)| ≤ nZ P i * nZ P j := by
  obtain ⟨N, hN⟩ : ∃ N, N = 2 ^ 512 := ⟨_, rfl⟩
  have hA' : |(A:ℤ)| ≤ 2 ^ 64 := by rw [abs_of_nonneg (Int.natCast_nonneg _)]; exact_mod_cast hA.le
  have h : r5 (Nat.add (Nat.mul (Nat.pow 2 56) (aI P i j)) (Nat.mul (Nat.mul (aN P i) (aN P j)) (Nat.add 1 (Nat.mul A M5)))) ≤ 2 * (aN P i * aN P j) := Nat.le_of_ble_eq_true h
  have b1 := IZ_bd P i j; have b2 := nZ_bd P i; have b3 := nZ_bd P j
  have p1 := nZ_pos P i; have p2 := nZ_pos P j
  have hz : (r5 (Nat.add (Nat.mul (Nat.pow 2 56) (aI P i j)) (Nat.mul (Nat.mul (aN P i) (aN P j)) (Nat.add 1 (Nat.mul A M5)))) : ℤ) ≤ 2 * (nZ P i * nZ P j) := by
    rw [← aN_z, ← aN_z]; exact_mod_cast h
  have sm : 2 * (nZ P i * nZ P j) < 2 ^ 511 := lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt (by bnv) (by norm_num))
  have cN : ∀ v, ((aN P v : ℕ) : ZMod N) = (nZ P v : ℤ) := fun v => by rw [← aN_z, Int.cast_natCast]
  have r := zres (x := r5 (Nat.add (Nat.mul (Nat.pow 2 56) (aI P i j)) (Nat.mul (Nat.mul (aN P i) (aN P j)) (Nat.add 1 (Nat.mul A M5))))) (z := 2 ^ 56 * IZ P i j - A * (nZ P i * nZ P j) + nZ P i * nZ P j) hN (r5_lt _) (by
      rw [r5_c hN]; simp only [c_add, c_mul, pw_c, aI_c hN, cN, M5_c hN, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, Int.cast_natCast, Nat.cast_one]; ring)
    (lt_of_le_of_lt (by bnv) (by norm_num)) (.inl (by have := lt_of_le_of_lt hz sm; exact_mod_cast this))
  have r0 : (0:ℤ) ≤ r5 (Nat.add (Nat.mul (Nat.pow 2 56) (aI P i j)) (Nat.mul (Nat.mul (aN P i) (aN P j)) (Nat.add 1 (Nat.mul A M5)))) := Int.natCast_nonneg _
  rw [r] at hz r0
  rw [abs_le]; constructor <;> linarith

end Tammes.Cub
