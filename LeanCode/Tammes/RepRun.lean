import Tammes.RepStep
import Tammes.FastPlainRun

/-! # The bank and the loop with a chosen first neighbour of the root (see Tammes/RepStep.lean) -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed Tammes.Big.W
open Hull27 Hull27.Atlas Finset
open scoped Classical

open Tammes.Fast (step0 Keeps runs0 loops loops_sound step0_tail splitF_eq thr0G_eq step3_eq hookF hookF_eq)
variable {nv : ℕ} {T : Atlas nv} {s : ℕ → Fin nv → ℕ} {v0 : Fin nv × Fin nv} {C0 : Wide.Cls} {C : Big.Cls} {V : View} {φ : ℕ → Fin nv} {G : ℕ → ℕ → List ℕ → Prop}
  {w b x v h B a c d : ℕ} {hs os : List ℕ} {Hs Os : List (List ℕ)} {r e : Ag} {ok : ℕ → ℕ → ℕ → List ℕ → Bool}

theorem Inv.marked (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (hz : Inv s v0 b V φ) (hx : V.id x) (hm : V.mark x = 0) {ε : ℕ → ℕ}
    (h : ∀ j < 4, ε j ≤ s j (φ x)) :
    Wide.Real T z0 { V with mark := Function.update V.mark x 1 } 0 (fun _ => False) Hs φ ∧
      Inv s v0 (Nat.add b (pk ε)) { V with mark := Function.update V.mark x 1 } φ := by
  refine ⟨R.marked hx hm (r := 0) (Nat.zero_le _), hz.1, hz.2.1, ?_⟩
  obtain ⟨-, -, β, rfl, k⟩ := hz
  refine ⟨fun j => β j + ε j, (packSum_add 16 4 _ _).symm, fun j hj => ?_⟩
  have := mark_sum hx hm fun y => s j (φ y)
  have k := k j hj; have h := h j hj
  show β j + ε j ≤ ∑ y ∈ (Icc 1 V.n).filter (Function.update V.mark x 1 · ≠ 0), s j (φ y)
  rw [this]; omega

/-- No lane of the bank is above its budget. -/
theorem Inv.budget (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (hz : Inv s v0 b V φ) {B : ℕ → ℕ} (hB : ∀ j < 4, ∑ v, s j v ≤ B j) :
    ∃ β, b = pk β ∧ ∀ j < 4, β j ≤ B j := by
  obtain ⟨-, -, β, e, k⟩ := hz
  refine ⟨β, e, fun j hj => (k j hj).trans (le_trans ?_ (hB j hj))⟩
  rw [← sum_image (f := s j) (g := φ) fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) e]
  exact sum_le_sum_of_subset (subset_univ _)

theorem bank_ok (t : Tr) (X : Ctx T z0 C0) (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (E : Enc w V) (hz : Inv s v0 b V φ)
    (hB : ∃ B : ℕ → ℕ, c = pk (fun j => 32767 - B j) ∧ (∀ j < 4, B j ≤ 32767) ∧ ∀ j < 4, ∑ v, s j v ≤ B j)
    {i u : ℕ} (hi : i ≤ 31) (hu : u ≤ 31) (tab : V.id i → TabOk t (deg T (φ i)))
    (le : V.id i → ∀ j < 4, ∀ u, T.edge (φ i) u → tabVal4 t 3 (deg T (φ i)) (wnum (letters T (φ i) (deg T (φ i)) u)) j ≤ s j (φ i)) (r : Ag) :
    (bank t c (8 * i) (8 * u) w b (Hs.map hole) r).has (St T s v0) := by
  have S : St T s v0 w b (Hs.map hole) := ⟨V, φ, Hs, R, E, rfl, hz⟩
  have n28 := E.n28
  unfold bank
  rw [at_mk, by_eq, by_eq, sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : byt w (1088 + i) = 0
  swap
  · rw [if_neg (by simpa using h1)]; exact S.keep r
  rw [if_pos (by simpa using h1)]
  by_cases h2 : byt w i = 0
  · rw [if_pos (by simpa using h2)]; exact S.keep r
  rw [if_neg (by simpa using h2)]
  have i1 : 1 ≤ i := by rcases Nat.eq_zero_or_pos i with rfl | h; exacts [absurd h1 E.mark1.1, h]
  have i28 : i ≤ 31 := hi
  rw [E.lab i i1 i28, code] at h2
  have l0 : V.lab i ≠ 0 := fun h => h2 (by rw [if_pos h])
  have ii : V.id i := ⟨i1, by by_contra k; exact l0 (E.blank i (by omega)).1⟩
  have i23 : i ≤ 31 := ii.2.trans E.n28
  have m0 : V.mark i = 0 := by rw [← E.mark i i1 i28]; exact h1
  have hl := R.lab i ii l0
  have tab := tab ii
  have le := le ii
  obtain ⟨d4, d7⟩ := X.reg (φ i)
  have le28 : ∀ a b, V.τ a b ≤ 31 := fun a b => by
    by_cases k : V.τ a b = 0
    · omega
    · have := (R.map.dom _ _ k).2.2.2; omega
  have t0 : ∀ b, V.τ 0 b = 0 := fun b => by by_contra k; have := (R.map.dom _ _ k).1.1; omega
  obtain ⟨ε, ev, hv⟩ : ∃ ε : ℕ → ℕ, val t (sts w) (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (byt w i) (8 * u) = pk ε ∧
      ∀ j < 4, ε j ≤ s j (φ i) := by
    rw [E.lab i i1 i28, code, if_neg l0, hl]
    obtain ⟨n, hn⟩ : ∃ n, deg T (φ i) = n + 4 := ⟨deg T (φ i) - 4, by omega⟩
    have en : Nat.sub (Nat.shiftRight (192 + 8 * deg T (φ i)) 3) 25 = n + 3 := by
      rw [show 192 + 8 * deg T (φ i) = 8 * (24 + deg T (φ i)) by ring, shr3]; show 24 + _ - 25 = _; omega
    unfold val
    rw [en]
    rcases Nat.lt_or_ge 31 u with u29 | u28
    · -- no label
      have st : wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (ent t (sts w) (192 + 8 * deg T (φ i))) (n + 3) (8 * u) 0 =
          wrd (Nat.land w low) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (ent t (sts w) (192 + 8 * deg T (φ i))) (n + 2)
            (Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (8 * u)) 255) (Nat.add (dig (Nat.land w low) (8 * u)) (Nat.mul 5 0)) := rfl
      have z : Nat.land (Nat.shiftRight (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * i))) low) (8 * u)) 255 = 0 := by
        rw [by_eq, low_eq, byt_low (by omega), show Nat.mul 32 (8 * i) = 8 * (32 * i) by show 32 * (8 * i) = _; ring, shr, byt_div, E.third u i hu i1 i23,
          (R.zero (by omega)).1]
      rw [st, z, wrd_zero E t0 i1 i23]
      exact ⟨fun _ => 0, pk_zero.symm, fun _ _ => Nat.zero_le _⟩
    · have := E.word_val le28 t0 i1 i23 (ent t (sts w) (192 + 8 * deg T (φ i))) (n + 3) u 0 u28
      rw [mul_zero] at this
      rw [this]
      by_cases wz : V.walk i (n + 3) u = 0
      · rw [if_pos wz]; exact ⟨fun _ => 0, pk_zero.symm, fun _ _ => Nat.zero_le _⟩
      rw [if_neg wz, ent_eq E _ d4 d7]
      refine ⟨_, rfl, fun j hj => ?_⟩
      have u0 : V.τ u i ≠ 0 := fun h => wz (by rw [View.walk, h, R.walk_zero])
      have iu := (R.map.dom _ _ u0).1
      have F := R.word (x := i) X.reg (n + 3) u iu wz
      have e : T.edge (φ i) (φ u) := X.ht.rev (R.map.edge _ _ u0).1
      refine le_trans ?_ (le j hj _ e)
      have := tab j hj (stat V) (stat3 V) (V.word i (n + 3 + 1) u) (letters T (φ i) (n + 3 + 1) (φ u))
        (by rw [letters_len]; omega) (F.imp fun p d ⟨h1, h2, h3⟩ => ⟨h1, h2, h3.imp_right fun ⟨h4, h5⟩ => ⟨h4, fun k => by
          subst k; unfold stat; rw [if_neg (by omega)]; split_ifs <;> omega, fun k => by
          subst k; unfold stat; rw [if_neg (show ¬V.q 7 = 0 by omega)]; split_ifs <;> omega⟩⟩)
      rw [hn] at this ⊢
      exact this
  obtain ⟨R2, hz2⟩ := hz.marked R ii m0 hv
  obtain ⟨B, hc, hB1, hB2⟩ := hB
  obtain ⟨β, e, bd⟩ := hz2.budget R2 hB2
  unfold bank1
  rw [ev, e, lanes_ok bd hB1 hc, sel_eq, if_pos (by rfl), ← e]
  refine Or.inl ⟨_, φ, Hs, R2, ?_, rfl, hz2⟩
  have := E.one_mark ii.1 ii.2 m0
  convert this using 1
  show w + Nat.shiftLeft 1 (Nat.add 8704 (8 * i)) = _
  rw [at_mk, shl]

theorem bankT_ok (X : Ctx T z0 C0) (K : Slk T s v0.1 C) (S : St T s v0 w b hs) {i u : ℕ} (hi : i ≤ 31) (hu : u ≤ 31) (r : Ag) :
    (bankT C (8 * i) (8 * u) w b hs r).has (St T s v0) := by
  obtain ⟨V, φ, Hs, R, E, rfl, hz⟩ := S
  have go := fun t => bank_ok t X R E hz K.bud hi hu
  unfold bankT
  rw [sel_eq, nbeq, sel_eq, nbeq]
  by_cases h1 : i = 1
  · subst h1
    rw [if_pos (by simp)]
    refine go _ (fun _ => by rw [hz.1, K.d0]; exact K.tab0) (fun _ => ?_) r
    rw [hz.1, K.d0]; exact K.le0
  rw [if_neg (by simp; omega)]
  have reg := X.reg (φ i)
  split_ifs with h2
  · exact go _ (fun _ => K.tab2 _ reg.1 reg.2) (fun _ j hj u e => K.le2 j hj _ u e) r
  · refine go _ (fun _ => K.tab1 _ reg.1 reg.2) (fun _ j hj u e => K.le1 j hj _ u ?_ e) r
    have h2 : ¬byt w (32 * 1 + i) = 0 := fun h => h2 (by
      rw [show Nat.add 256 (8 * i) = 8 * (32 * 1 + i) by show 256 + 8 * i = _; ring, by_eq, h]; rfl)
    rw [E.third i 1 hi le_rfl (by norm_num)] at h2
    have := (R.map.edge i 1 (by omega)).1
    rwa [hz.1] at this

theorem step0_ok (X : Big.Ctx T z0 C0) (K : Slk T s v0.1 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs)
    (S : St T s v0 w b hs) (t : ℕ) (r : Ag) : (step0 C ok t w b hs r).has (St T s v0) := by
  obtain ⟨i, hi, e1⟩ := land248 t
  obtain ⟨j, hj, e2⟩ := land248 (Nat.shiftRight t 5)
  unfold step0
  rw [splitF_eq, thr0G_eq, step3_eq]
  refine has_sel ?_ (has_sel ?_ (has_sel ?_ (has_sel ?_ ?_)))
  · show (Big.thr C.m _ (Nat.land (Nat.shiftRight t 5) 248) _ w b r _).has _
    rw [e2, K.m]; exact Rep.thr_ok X S 0 _ _
  · show (Big.split (Nat.land t 248) w b hs r).has _
    rw [e1]; exact Rep.split_ok X S hi r
  · show (Big.bankT C (Nat.land t 248) (Nat.land (Nat.shiftRight t 5) 248) w b hs r).has _
    rw [e1, e2]; exact Rep.bankT_ok X K S hi hj r
  · show (Big.thr C.m (nth _ hs) (Nat.land (Nat.shiftRight t 5) 248) (del _ hs) w b r (Ag.cons w b hs r)).has _
    rw [e2, K.m]; exact Rep.thr_ok X S _ _ _
  · rw [K.m]; exact Rep.fin_ok X hok S _ _

theorem step0_keeps (X : Big.Ctx T z0 C0) (K : Slk T s v0.1 C) (hok : ∀ i w b hs, ok i w b hs = true → ¬St T s v0 w b hs) : Keeps (step0 C ok) (St T s v0) :=
  ⟨fun t _ _ _ r S => step0_ok X K hok S t r, fun t _ _ _ _ hr => step0_tail hr t⟩

end Tammes.Big.Rep
