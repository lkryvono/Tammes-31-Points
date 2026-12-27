module
public import Tammes.LaneCopy

/-! # Many lanes of 32 bits: copies of lanes

`Cs f`: every lane of `f X` is a fixed lane of `X`, or it is 0 for every `X`. This holds for every operation that moves lanes, whatever its control numbers are; so nothing has
to be known about these numbers. The number of the source is read off by moving the numbers of the lanes, counted from 1 on: 0 is a lane without a source. -/

@[expose] public section
set_option autoImplicit false
namespace Tammes.Lane.B
open CAP (slot slot_lt slot_eq)
open CAP.Lanes (bt bt_slot slot_testBit)
variable {L l j : ℕ}

/-- All bits of a lane, or none. -/
def Ms (M : ℕ) : Prop := ∀ l, slot 32 M l = 0 ∨ slot 32 M l = F

def Cs (f : ℕ → ℕ) : Prop := ∀ l, (∃ k, ∀ X, slot 32 (f X) l = slot 32 X k) ∨ ∀ X, slot 32 (f X) l = 0

theorem Cs.id : Cs fun X => X := fun l => Or.inl ⟨l, fun _ => rfl⟩

theorem Cs.comp {f g : ℕ → ℕ} (hg : Cs g) (hf : Cs f) : Cs fun X => g (f X) := fun l => by
  rcases hg l with ⟨k, hk⟩ | h
  · rcases hf k with ⟨m, hm⟩ | h
    · exact Or.inl ⟨m, fun X => (hk _).trans (hm X)⟩
    · exact Or.inr fun X => (hk _).trans (h X)
  · exact Or.inr fun X => h _

theorem Cs.zero {f : ℕ → ℕ} (hf : Cs f) (l : ℕ) : slot 32 (f 0) l = 0 := by
  rcases hf l with ⟨k, hk⟩ | h
  · rw [hk, CAP.Lanes.slot_zero]
  · exact h 0

/-! ## Masks -/

theorem ms_mul (Z L : ℕ) : Ms (Nat.mul F (Nat.land Z (ones L))) := fun l => by
  have h := CAP.Lanes.slot_sp_all (ω := 32) (L := L) Z 0 l (by decide)
  have e : CAP.Lanes.sp 32 (CAP.ones 32 L) 0 Z = Nat.mul F (Nat.land Z (ones L)) := by rw [ones_eq, F_eq]; rfl
  rw [e, ← F_eq] at h
  rw [h]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem land_F {a : ℕ} (h : a < 2 ^ 32) : Nat.land a F = a := by rw [F_pow, land_pow, Nat.mod_eq_of_lt h]

theorem Ms.shr {M : ℕ} (h : Ms M) (k : ℕ) : Ms (Nat.shiftRight M (Nat.shiftLeft 32 k)) := fun l => by
  rw [shl_eq, CAP.Lanes.slot_shr]; exact h _

theorem Ms.land {M N : ℕ} (h : Ms M) (h' : Ms N) : Ms (Nat.land M N) := fun l => by
  rw [CAP.Lanes.slot_land]
  rcases h l with e | e <;> rcases h' l with e' | e' <;> rw [e, e'] <;> decide

theorem ms_all (L : ℕ) : Ms (Nat.mul F (ones L)) := fun l => by
  by_cases hl : l < L
  · exact Or.inr (slot_con (by decide) hl)
  · exact Or.inl (slot_above (con_lt (by decide) L) (not_lt.mp hl))

theorem xor_zero' (a : ℕ) : Nat.xor a 0 = a := Nat.xor_zero a
theorem land_zero' (a : ℕ) : Nat.land a 0 = 0 := Nat.and_zero a

theorem xor_land_F {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : Nat.xor a (Nat.land (Nat.xor a b) F) = b := by
  have h : Nat.xor a b < 2 ^ 32 := Nat.xor_lt_two_pow ha hb
  rw [land_F h]
  show a ^^^ (a ^^^ b) = b
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- A lane keeps its value, or it takes that of `Y`. -/
theorem slot_mux {M : ℕ} (h : Ms M) (X Y l : ℕ) :
    slot 32 (Nat.xor X (Nat.land (Nat.xor X Y) M)) l = if slot 32 M l = 0 then slot 32 X l else slot 32 Y l := by
  rw [CAP.Lanes.slot_xor, CAP.Lanes.slot_land, CAP.Lanes.slot_xor]
  rcases h l with e | e
  · rw [if_pos e, e, land_zero', xor_zero']
  · rw [if_neg (by rw [e]; decide), e, xor_land_F (slot_lt 32 X l) (slot_lt 32 Y l)]

theorem Cs.mask {M : ℕ} (h : Ms M) : Cs fun X => Nat.land X M := fun l => by
  rcases h l with e | e
  · exact Or.inr fun X => by rw [CAP.Lanes.slot_land, e]; exact Nat.and_zero _
  · exact Or.inl ⟨l, fun X => by rw [CAP.Lanes.slot_land, e, land_F (slot_lt 32 X l)]⟩

/-! ## The moves -/

/-- One stage upwards. -/
theorem Cs.up {M : ℕ} (h : Ms M) (k : ℕ) : Cs fun X => Nat.xor X (Nat.land (Nat.xor X (Nat.shiftLeft X (Nat.shiftLeft 32 k))) M) := fun l => by
  have e : ∀ X, slot 32 (Nat.shiftLeft X (Nat.shiftLeft 32 k)) l = if 2 ^ k ≤ l then slot 32 X (l - 2 ^ k) else 0 := fun X => by
    rw [shl_eq, CAP.Lanes.slot_shl]
  by_cases h0 : slot 32 M l = 0
  · exact Or.inl ⟨l, fun X => by rw [slot_mux h, if_pos h0]⟩
  · by_cases h1 : 2 ^ k ≤ l
    · exact Or.inl ⟨l - 2 ^ k, fun X => by rw [slot_mux h, if_neg h0, e, if_pos h1]⟩
    · exact Or.inr fun X => by rw [slot_mux h, if_neg h0, e, if_neg h1]

/-- One stage downwards. -/
theorem Cs.dn {M : ℕ} (h : Ms M) (k : ℕ) : Cs fun X => Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft 32 k))) M) := fun l => by
  have e : ∀ X, slot 32 (Nat.shiftRight X (Nat.shiftLeft 32 k)) l = slot 32 X (l + 2 ^ k) := fun X => by
    rw [shl_eq, CAP.Lanes.slot_shr]
  by_cases h0 : slot 32 M l = 0
  · exact Or.inl ⟨l, fun X => by rw [slot_mux h, if_pos h0]⟩
  · exact Or.inl ⟨l + 2 ^ k, fun X => by rw [slot_mux h, if_neg h0, e]⟩

theorem cs_net (C L : ℕ) : ∀ m, Cs (net (ones L) C m)
  | 0 => Cs.id
  | k + 1 => (cs_net C L k).comp (Cs.up (ms_mul (Nat.shiftRight C k) L) k)

theorem cs_down : ∀ (l : List ℕ) (k : ℕ), (∀ b ∈ l, Ms b) → Cs fun X => (List.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ X => X)
    (fun b _ ih k X => ih (Nat.succ k) (Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft 32 k))) b))) l k X : ℕ)
  | [], _, _ => Cs.id
  | b :: l, k, h => (cs_down l (Nat.succ k) fun b' h' => h b' (List.mem_cons_of_mem _ h')).comp (Cs.dn (h b List.mem_cons_self) k)

theorem ms_ctl (m C L : ℕ) : ∀ b ∈ ctl (ones L) m C, Ms b := by
  have key : ∀ (n C : ℕ), ∀ b ∈ (Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun j ih C =>
      List.cons (Nat.shiftRight (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L))) (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j)))
        (ih (Nat.lor (Nat.land C (Nat.xor (Nat.mul F (ones L)) (Nat.lor (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L)))
          (Nat.shiftRight (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L))) (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j))))))
          (Nat.shiftRight (Nat.land C (Nat.mul F (Nat.land (Nat.shiftRight C (Nat.sub (Nat.pred m) j)) (ones L)))) (Nat.shiftLeft 32 (Nat.sub (Nat.pred m) j)))))) n C : List ℕ), Ms b := by
    intro n
    induction n with
    | zero => intro C b h; exact absurd h List.not_mem_nil
    | succ n ih =>
      intro C b h
      rcases List.mem_cons.mp h with rfl | h
      · exact (ms_mul _ L).shr _
      · exact ih _ b h
  exact key m C

/-- The chosen lanes are moved down. -/
theorem cs_choose (m C L : ℕ) : Cs (down (ctl (ones L) m C)) := cs_down _ 0 (ms_ctl m C L)

/-- Exchange of lanes at distance `2 ^ k`, for a mask that never has both lanes of a chain. -/
theorem cs_swp {k M : ℕ} (h : Ms M) (h2 : ∀ i, slot 32 M i = 0 ∨ slot 32 M (i + 2 ^ k) = 0) : Cs (swp k M) := fun l => by
  have e : ∀ X, slot 32 (swp k M X) l = Nat.xor (Nat.xor (slot 32 X l) (Nat.land (Nat.xor (slot 32 X l) (slot 32 X (l + 2 ^ k))) (slot 32 M l)))
      (if 2 ^ k ≤ l then Nat.land (Nat.xor (slot 32 X (l - 2 ^ k)) (slot 32 X l)) (slot 32 M (l - 2 ^ k)) else 0) := fun X => by
    show slot 32 (Nat.xor (Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft 32 k))) M)) (Nat.shiftLeft (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft 32 k))) M)
      (Nat.shiftLeft 32 k))) l = _
    rw [CAP.Lanes.slot_xor, CAP.Lanes.slot_xor, shl_eq, CAP.Lanes.slot_shl, CAP.Lanes.slot_land, CAP.Lanes.slot_xor, CAP.Lanes.slot_shr]
    congr 1
    split_ifs with hk
    · rw [CAP.Lanes.slot_land, CAP.Lanes.slot_xor, CAP.Lanes.slot_shr, Nat.sub_add_cancel hk]
    · rfl
  have xx : ∀ a b : ℕ, a < 2 ^ 32 → b < 2 ^ 32 → Nat.xor a (Nat.land (Nat.xor a b) F) = b := fun _ _ => xor_land_F
  have x0 : ∀ a : ℕ, Nat.xor a 0 = a := xor_zero'
  have l0 : ∀ a : ℕ, Nat.land a 0 = 0 := land_zero'
  have xc : ∀ a b : ℕ, Nat.xor a b = Nat.xor b a := Nat.xor_comm
  by_cases hk : 2 ^ k ≤ l ∧ slot 32 M (l - 2 ^ k) ≠ 0
  · have hm : slot 32 M l = 0 := by
      rcases h2 (l - 2 ^ k) with h3 | h3
      · exact absurd h3 hk.2
      · rwa [Nat.sub_add_cancel hk.1] at h3
    have hm' : slot 32 M (l - 2 ^ k) = F := (h _).resolve_left hk.2
    exact Or.inl ⟨l - 2 ^ k, fun X => by rw [e, hm, l0, x0, if_pos hk.1, hm', xc (slot 32 X (l - 2 ^ k)), xx _ _ (slot_lt 32 X _) (slot_lt 32 X _)]⟩
  · have hz : ∀ X, (if 2 ^ k ≤ l then Nat.land (Nat.xor (slot 32 X (l - 2 ^ k)) (slot 32 X l)) (slot 32 M (l - 2 ^ k)) else 0) = 0 := fun X => by
      split_ifs with h3
      · rw [not_not.mp fun h4 => hk ⟨h3, h4⟩, l0]
      · rfl
    rcases h l with h3 | h3
    · exact Or.inl ⟨l, fun X => by rw [e, hz, h3, l0, x0, x0]⟩
    · exact Or.inl ⟨l + 2 ^ k, fun X => by rw [e, hz, h3, x0, xx _ _ (slot_lt 32 X _) (slot_lt 32 X _)]⟩

/-! ## The number of the source -/

/-- **The parents.** The lanes of a level are copies of the lanes `0, .., L0 - 1` of the level before, in this order and with every lane used, if the numbers (from 1 on) pass the test:
the first is 1, each next one is the same or, at a lane marked in `P`, larger by 1, and the last one is `L0`. -/
theorem parents {G : ℕ → ℕ} (hG : Cs G) {L0 L m P : ℕ} (hL : 0 < L) (h0 : L0 + 1 < 2 ^ 32) (hm : 2 ^ m < 2 ^ 32)
    (hJ : Nat.beq (G (pre (ones L0) m (ones L0))) (Nat.add (Nat.land (Nat.shiftLeft (G (pre (ones L0) m (ones L0))) 32) (Nat.mul F (ones L))) (Nat.land P (ones L))) = true)
    (h1 : Nat.beq (Nat.land (G (pre (ones L0) m (ones L0))) F) 1 = true) (ht : Nat.beq (top L (G (pre (ones L0) m (ones L0)))) L0 = true) :
    ∃ par : ℕ → ℕ, par 0 = 0 ∧ par (L - 1) + 1 = L0 ∧ (∀ l, l < L → par l < L0 ∧ ∀ X, slot 32 (G X) l = slot 32 X (par l)) ∧
      ∀ l, l + 1 < L → par (l + 1) = par l + if bt 32 P (l + 1) 0 then 1 else 0 := by
  have hs : ∀ l, slot 32 (G (pre (ones L0) m (ones L0))) l = 0 ∨ ∃ k, k < L0 ∧ (∀ X, slot 32 (G X) l = slot 32 X k) ∧
      slot 32 (G (pre (ones L0) m (ones L0))) l = min (k + 1) (2 ^ m) := fun l => by
    rcases hG l with ⟨k, hk⟩ | h
    · by_cases hk0 : k < L0
      · exact Or.inr ⟨k, hk0, hk, by rw [hk, slot_num m hm hk0]⟩
      · exact Or.inl (by rw [hk, num_above m (not_lt.mp hk0)])
    · exact Or.inl (h _)
  generalize hJJ : G (pre (ones L0) m (ones L0)) = J at hs hJ h1 ht
  have hle : ∀ l, slot 32 J l ≤ L0 := fun l => by
    rcases hs l with h | ⟨k, h2, _, h3⟩ <;> omega
  have hP : ∀ l, l < L → slot 32 (Nat.land P (ones L)) l = if bt 32 P l 0 then 1 else 0 := fun l hl => slot_one (X := P) (i := 0) hl (by decide)
  have hst : ∀ l, l < L → slot 32 J l = (if 1 ≤ l then slot 32 J (l - 1) else 0) + if bt 32 P l 0 then 1 else 0 := by
    have h2 : ∀ l, l < L → slot 32 (Nat.land (Nat.shiftLeft J 32) (Nat.mul F (ones L))) l = if 1 ≤ l then slot 32 J (l - 1) else 0 := fun l hl => by
      rw [CAP.Lanes.slot_land, slot_con (by decide) hl, land_F (slot_lt 32 _ l), show Nat.shiftLeft J 32 = Nat.shiftLeft J (32 * 1) from rfl, CAP.Lanes.slot_shl]
    intro l hl
    conv_lhs => rw [Nat.eq_of_beq_eq_true hJ]
    rw [CAP.Lanes.slot_add, h2 l hl, hP l hl]
    intro i hi
    rw [h2 i (hi.trans_lt hl), hP i (hi.trans_lt hl)]
    have := hle (i - 1)
    split_ifs <;> omega
  have hj0 : slot 32 J 0 = 1 := by
    have h2 := Nat.eq_of_beq_eq_true h1
    rw [F_pow, land_pow] at h2
    rw [slot_eq, Nat.mul_zero, pow_zero, Nat.div_one, h2]
  have hpos : ∀ l, l < L → 1 ≤ slot 32 J l := by
    intro l
    induction l with
    | zero => intro _; omega
    | succ l ih => intro hl; rw [hst (l + 1) hl, if_pos (by omega), Nat.add_sub_cancel]; have := ih (by omega); omega
  have hend : slot 32 J (L - 1) = L0 := by
    have h2 : J / 2 ^ (32 * (L - 1)) = L0 := by
      have := Nat.eq_of_beq_eq_true ht
      have e : top L J = J >>> (32 * (L - 1)) := rfl
      rwa [e, Nat.shiftRight_eq_div_pow] at this
    rw [slot_eq, h2, Nat.mod_eq_of_lt (by omega)]
  have hm' : L0 ≤ 2 ^ m := by
    rcases hs (L - 1) with h | ⟨k, _, _, h3⟩
    · have := hpos (L - 1) (by omega); omega
    · omega
  refine ⟨fun l => slot 32 J l - 1, by show slot 32 J 0 - 1 = 0; omega, ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have := hpos (L - 1) (by omega)
    show slot 32 J (L - 1) - 1 + 1 = L0; omega
  · have := hpos l hl
    rcases hs l with h | ⟨k, h2, h3, h4⟩
    · omega
    · have e : slot 32 J l - 1 = k := by omega
      exact ⟨by show slot 32 J l - 1 < L0; omega, fun X => by show _ = slot 32 X (slot 32 J l - 1); rw [e]; exact h3 X⟩
  · have := hpos l (by omega)
    show slot 32 J (l + 1) - 1 = slot 32 J l - 1 + _
    rw [hst (l + 1) hl, if_pos (by omega), Nat.add_sub_cancel]; omega

end Tammes.Lane.B
