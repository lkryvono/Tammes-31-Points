import Tammes.LaneR11
import Tammes.LaneD2

/-! # The ends of the lanes: the lanes that are closed one by one -/

set_option autoImplicit false
noncomputable section
namespace Tammes.Lane.B

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
variable {L j : ℕ} {K : Cas} {s : St}

theorem hidS_ln (hj : j < L) (b : ℕ) (s : St) : (hidS (ones L) b s).ln j = hidS 1 (ln j b) (s.ln j) := by
  refine St.eq (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun d => ?_) (fun d => ?_) rfl (fun _ => rfl) rfl
  · show ln j (Nat.land (s.l d) (no (ones L) b)) = Nat.land (ln j (s.l d)) (no 1 (ln j b))
    rw [ln_land, ln_no hj]
  · show ln j (pop (ones L) (Nat.land (s.l d) (no (ones L) b))) = pop 1 (Nat.land (ln j (s.l d)) (no 1 (ln j b)))
    rw [ln_pop hj, ln_land, ln_no hj]

/-- the numbers of the lanes, from 1 on -/
theorem ids_num {m : ℕ} (hm : 2 ^ m < 2 ^ 32) (h : L ≤ 2 ^ m) (l : ℕ) : CAP.slot 32 (Nat.add (ids (ones L) m) (ones L)) l = if l < L then l + 1 else 0 := by
  have h1 : ∀ i, i < L → CAP.slot 32 (pre (ones L) m (ones L)) i = i + 1 := fun i hi => by rw [slot_num m hm hi]; omega
  have hle : ones L ≤ pre (ones L) m (ones L) := by
    have e1 := CAP.packSum_slot 32 L (ones L) (O_lt L)
    have e2 := CAP.packSum_slot 32 L (pre (ones L) m (ones L)) (land_lt_right (con_lt (by decide) L))
    have e3 : CAP.packSum 32 L (CAP.slot 32 (ones L)) ≤ CAP.packSum 32 L (CAP.slot 32 (pre (ones L) m (ones L))) := packSum_mono 32 L fun i hi => by rw [slot_O hi, h1 i hi]; omega
    rwa [e1, e2] at e3
  have e : Nat.add (ids (ones L) m) (ones L) = pre (ones L) m (ones L) := Nat.sub_add_cancel hle
  rw [e]
  split_ifs with hl
  · exact h1 l hl
  · exact num_above m (not_lt.mp hl)

/-- the loop over the lanes that are closed one by one: every marked lane is one of them, and its test is accepted -/
theorem sing_loop (T' : Tammes.Big.End → ℕ → Bool) (J H X S : ℕ) : ∀ (n i o M : ℕ) (E : List Tammes.Big.End),
    (Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List Tammes.Big.End → Bool) (fun _ _ M _ => Nat.beq M S) (fun _ ih i o M E =>
      let h := Nat.land (Nat.shiftRight H (Nat.shiftLeft i 4)) 0xffff
      let M1 := Nat.lor M (Nat.shiftLeft 1 (Nat.mul 32 (ln i J)))
      Nat.rec (motive := fun _ => Bool) (List.rec (motive := fun _ => Bool) false (fun a E _ => and (T' a i) (ih (Nat.succ i) o M1 E)) E)
        (fun _ _ => and (T' (.cut [Nat.land (Nat.shiftRight X o) (Nat.sub (Nat.shiftLeft 1 h) 1)]) i) (ih (Nat.succ i) (Nat.add o h) M1 E)) h) n i o M E : Bool) = true →
    ∀ x, M.testBit x = false → S.testBit x = true → ∃ i' a, x = 32 * ln i' J ∧ T' a i' = true
  | 0, i, o, M, E, h, x, h1, h2 => by
    have h3 : M = S := Nat.eq_of_beq_eq_true h
    rw [h3, h2] at h1; exact absurd h1 (by decide)
  | n + 1, i, o, M, E, h, x, h1, h2 => by
    have key : ∀ (a : Tammes.Big.End) (o' : ℕ) (E' : List Tammes.Big.End), T' a i = true → _ = true → ∃ i' a, x = 32 * ln i' J ∧ T' a i' = true := fun a o' E' g g' => by
      by_cases hx : x = 32 * ln i J
      · exact ⟨i, a, hx, g⟩
      · refine sing_loop T' J H X S n (Nat.succ i) o' (Nat.lor M (Nat.shiftLeft 1 (Nat.mul 32 (ln i J)))) E' g' x ?_ h2
        show (M ||| 1 <<< (32 * ln i J)).testBit x = false
        rw [Nat.testBit_or, h1, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.false_or]
        exact decide_eq_false fun k => hx k.symm
    dsimp only at h
    generalize Nat.land (Nat.shiftRight H (Nat.shiftLeft i 4)) 0xffff = c at h
    cases c with
    | zero =>
      cases E with
      | nil => exact Bool.noConfusion (show false = true from h)
      | cons a E => obtain ⟨g, g'⟩ := and_tt h; exact key a _ E g g'
    | succ c => obtain ⟨g, g'⟩ := and_tt h; exact key _ _ E g g'

theorem cs_low {G : ℕ → ℕ} (e : ℕ) (X : ℕ) : Nat.land (G X) (Nat.mul F (ones (2 ^ e))) < 2 ^ (32 * 2 ^ e) := land_lt_right (con_lt (by decide) _)

theorem pop_low (n X : ℕ) : pop (ones n) X < 2 ^ (32 * n) := by unfold pop pop2 pop3; exact land_lt_right (con_lt (by decide) n)

theorem fits_hid {G : ℕ → ℕ} {e : ℕ} (hG : ∀ X, G X < 2 ^ (32 * 2 ^ e)) (b : ℕ) (s : St) : Rec.Fits e (hidS (ones (2 ^ e)) b (mapS 32 G s)) := by
  have h : ∀ (f : ℕ → ℕ) i, (Bool.rec (motive := fun _ => ℕ) 0 (G (f i)) (Nat.blt i 32) : ℕ) < 2 ^ (32 * 2 ^ e) := fun f i => by
    cases Nat.blt i 32
    · exact Nat.two_pow_pos _
    · exact hG _
  exact ⟨h s.q, h s.t, fun b _ => h (s.p b), fun _ _ => hG _, fun _ _ => land_lt_left (hG _), hG _, fun _ _ k => (pop_le _ k).trans_lt (by decide), fun _ _ => pop_low _ _⟩

theorem Cx.map {s : St} (h : Cx (s.ln j)) : mapS 32 (fun X => X) (s.ln j) = s.ln j := mapS_same h fun i hi => by
  by_contra hc
  have := Nat.testBit_lt_two_pow ((ln_lt j s.u).trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hc)))
  exact absurd (hi.symm.trans this) (by decide)

/-- **A marked lane is closed by the test of its record.** -/
theorem sing_ok {n e hm m sg Hs H X : ℕ} {T : Tammes.Big.End → ℕ → St → Bool} {E : List Tammes.Big.End} (hm0 : hm < 2 ^ 32) (hm1 : m < 32) (hL : L ≤ 2 ^ m) (hj : j < L)
    (hsg : ln j sg = F) (cx : Cx (s.ln j)) (h : sing (ones L) sg n e hm m K s T Hs H X E = true) :
    ∃ a b, T a (recS K (hidS 1 (Nat.land b hm) (s.ln j))) (hidS 1 (Nat.land b hm) (s.ln j)) = true := by
  have hm2 : 2 ^ m < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hm1
  have he : Nat.shiftLeft 1 e = 2 ^ e := Nat.one_shiftLeft e
  unfold sing at h
  dsimp only at h
  rw [he] at h
  generalize hC : Nat.land (Nat.sub (Nat.add (ids (ones L) m) (ones L)) (pre (ones L) m (Nat.land sg (ones L)))) sg = C at h
  let G : ℕ → ℕ := fun X => Nat.land (down (ctl (ones L) m C) X) (Nat.mul F (ones (2 ^ e)))
  have hG : Cs G := (Cs.mask (ms_all _)).comp (cs_choose m C L)
  let s1 := hidS (ones (2 ^ e)) (Nat.land Hs (Nat.mul hm (ones (2 ^ e)))) (mapS 32 G s)
  have hb : (Nat.shiftLeft (Nat.land sg (ones L)) 32).testBit (32 * (j + 1)) = true := by
    show ((Nat.land sg (ones L)) <<< 32).testBit (32 * (j + 1)) = true
    rw [Nat.testBit_shiftLeft, show 32 * (j + 1) - 32 = 32 * j + 0 by omega, decide_eq_true (by omega), Bool.true_and]
    show CAP.Lanes.bt 32 (Nat.land sg (ones L)) j 0 = true
    rw [← tb_ln (by decide), ln_land, hsg, ln_O hj]; decide
  obtain ⟨i, a, h1, h2⟩ := sing_loop (fun a i => T a (asm (rowR (ones (2 ^ e)) e K s1) i) (s1.ln i)) (G (Nat.add (ids (ones L) m) (ones L))) H X _ n 0 0 0 E h (32 * (j + 1)) (Nat.zero_testBit _) hb
  have h3 : ln i (G (Nat.add (ids (ones L) m) (ones L))) = j + 1 := by omega
  have h4 : ∀ X, ln i (G X) = ln j X := by
    rcases hG i with ⟨k, hk⟩ | hk
    · have h5 := h3
      rw [ln_slot, hk, ids_num hm2 hL] at h5
      split_ifs at h5
      · have : k = j := by omega
        subst this; intro X; rw [ln_slot, ln_slot, hk]
    · rw [ln_slot, hk] at h3; exact absurd h3 (by omega)
  have hi : i < 2 ^ e := by
    by_contra hc
    rw [ln_high (land_lt_right (con_lt (by decide) _)) (not_lt.mp hc)] at h3
    exact absurd h3 (by omega)
  refine ⟨a, ln i Hs, ?_⟩
  have h5 : s1.ln i = hidS 1 (Nat.land (ln i Hs) hm) (s.ln j) := by
    show (hidS (ones (2 ^ e)) (Nat.land Hs (Nat.mul hm (ones (2 ^ e)))) (mapS 32 G s)).ln i = _
    rw [hidS_ln hi, ln_land, ln_con hi hm0, mapS_ln h4, cx.map, show Nat.mul hm 1 = hm from Nat.mul_one hm]
  have h6 := Rec.asm_lane (s := s1) (K := K) (fun X _ i hi => ln_pop hi X) (fits_hid (fun X => cs_low (G := down (ctl (ones L) m C)) e X) _ s) hi
  have h2 : T a (asm (rowR (ones (2 ^ e)) e K s1) i) (s1.ln i) = true := h2
  rw [h6, h5] at h2
  exact h2

/-- every own lane is killed, impossible, too dear or closed one by one -/
theorem shut_ok {v p sg : ℕ} {r : Rs} (h : shut (ones L) L v K r p sg = true) (hj : j + (1 - v) < L) (h1 : ln j r.k = 0) (h2 : ln j (dead (ones L) K r.s) = 0) (h3 : ln j p = 0) : ln j sg = F := by
  have h4 := Nat.eq_of_beq_eq_true h
  have h5 : ln j (no (ones L) (Nat.lor (Nat.lor r.k (dead (ones L) K r.s)) (Nat.lor p sg))) = 0 := by
    generalize no (ones L) (Nat.lor (Nat.lor r.k (dead (ones L) K r.s)) (Nat.lor p sg)) = Y at h4
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.zero_testBit]
    show ((Y >>> (32 * j)) &&& F).testBit i = false
    rw [Nat.testBit_and, F_bit, Nat.testBit_shiftRight]
    by_cases hi : i < 32
    · have h5 : ((1 <<< (32 * (L - (1 - v))) - 1) &&& Y).testBit (32 * j + i) = false := by
        rw [show (1 <<< (32 * (L - (1 - v))) - 1) &&& Y = 0 from h4]; exact Nat.zero_testBit _
      rw [Nat.testBit_and, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one] at h5
      have h6 : 32 * j + i < 32 * (L - (1 - v)) := by omega
      rw [decide_eq_true h6, Bool.true_and] at h5
      rw [h5, Bool.false_and]
    · simp [hi]
  rw [ln_no (by omega), ln_lor, ln_lor, ln_lor, h1, h2, h3] at h5
  have h6 : Nat.mul F 1 = Nat.lor (Nat.lor 0 0) (Nat.lor 0 (ln j sg)) := xor_iff.mp h5
  rw [show Nat.lor (Nat.lor 0 0) (Nat.lor 0 (ln j sg)) = ln j sg from by show (0 ||| 0) ||| (0 ||| ln j sg) = _; simp] at h6
  exact h6.symm.trans (Nat.mul_one F)
end Tammes.Lane.B
