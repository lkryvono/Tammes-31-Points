import Tammes.LaneE1
import Tammes.LaneE4

/-! # A chain of accepted blocks closes a root -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas
open Tammes.Big.Rep (ClosedR mix)

variable {nv : ℕ} {C : Big.Cls} {J K R : List ℕ → ℕ → Bool} {N r : List ℕ} {Q : Rt}

theorem tst_ok (e : Tammes.Big.End) (w : ℕ) (s : St) (h : tst J (mix K R) e w s = true) :
    (∃ d, e = .fin d ∧ s.c = s.u ∧ J d w = true) ∨ ∃ d, e = .cut d ∧ mix K R d (Lane.clr w) = true := by
  cases e with
  | fin d =>
    have h : and (Nat.beq s.c s.u) (J d w) = true := h
    rw [Bool.and_eq_true] at h
    exact Or.inl ⟨d, rfl, Nat.eq_of_beq_eq_true h.1, h.2⟩
  | cut d => exact Or.inr ⟨d, rfl, h⟩
  | _ => exact Bool.noConfusion (show false = true from h)

/-- **A chain of accepted blocks closes the root** of the class. -/
theorem closed_lanes (pz : B.PriceOk) (hQ : RtOk nv C J K R N r Q) {Bs : List Blk} (h : Chain Q Bs) : ClosedR nv C J K R N r :=
  fun T s v0 X cap S hN no nc nr e hd => B.lanes_false' (sem_ok hQ X cap S hN no nc nr e hd) (B.ends_of pz (sem_ok hQ X cap S hN no nc nr e hd)) h

theorem Link.last {B : Blk} (h : Raw.chk Q B = true) (v : B.v = 1) : Link Q B [] := ⟨by rw [← raw_chk]; exact h, v⟩
theorem Link.cons {B B' : Blk} {Bs : List Blk} (h : Raw.chk Q B = true) (v : B.v = 0) (e : B.lst = B'.fst) (l : Link Q B' Bs) : Link Q B (B' :: Bs) := ⟨by rw [← raw_chk]; exact h, v, e, l⟩
theorem Dict.more {d : Tr} {i n : ℕ} (D : Dict C d i) (h : Raw.dictOk C d i n = true) : Dict C d (i + n) := D.step (by rw [← raw_dict]; exact h)
end Tammes.Lane
