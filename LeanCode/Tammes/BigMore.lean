import Tammes.BigFound

/-! # A longer list of maps: units that were closed with the first blocks of a list stay closed with the whole list -/

namespace Tammes.Big.W
open Tammes.Wide hiding Cls ent End hook isEnd Never Shape
open Hull27 Hull27.Atlas
variable {nv : ℕ} {J J' K : List ℕ → ℕ → Bool} {C : Big.Cls} {N r : List ℕ} {Q VN nH nH' : ℕ} {HB HB' : ℕ → ℕ}

/-- a test that accepts more excludes more -/
theorem Never.mono (h : ∀ d w, J d w = true → J' d w = true) {T : Atlas nv} (no : Never J' T) : Never J T := fun d w φ e => no d w φ (h d w e)

theorem Closed.mono (h : ∀ d w, J d w = true → J' d w = true) (c : Closed nv C J K N r) : Closed nv C J' K N r :=
  fun T s v0 X cap S num no nc => c T s v0 X cap S num (Never.mono h no) nc

/-- the first `B` blocks of two lists agree -/
theorem jb_mono {B : ℕ} (eq : ∀ b < B, HB b = HB' b) (hB : nH ≤ 128 * B) (le : nH ≤ nH') :
    ∀ d w, JB nv Q VN HB nH d w = true → JB nv Q VN HB' nH' d w = true := by
  intro d w h
  match d with
  | [] => exact h
  | [_] => exact h
  | [_, _] => exact h
  | [_, _, _] => exact h
  | [m, P, Q', k] =>
    simp only [JB, hullJB, Bool.and_eq_true] at h ⊢
    have hk : k < nH := by simpa [Nat.blt_eq] using h.1
    have e : Tammes.Gen.hullB nv HB k = Tammes.Gen.hullB nv HB' k := by
      unfold Tammes.Gen.hullB
      rw [eq _ (by have : Nat.shiftRight k 7 = k / 128 := Nat.shiftRight_eq_div_pow k 7; omega)]
    rw [← e]
    exact ⟨by simpa [Nat.blt_eq] using lt_of_lt_of_le hk le, h.2⟩
  | _ :: _ :: _ :: _ :: _ :: _ => exact h
/-- the same for all roots of a group -/
theorem Shuts.mono {R : List (List ℕ)} (h : ∀ d w, J d w = true → J' d w = true) (c : Shuts nv C J K N R) : Shuts nv C J' K N R := fun r hr => (c r hr).mono h
end Tammes.Big.W
