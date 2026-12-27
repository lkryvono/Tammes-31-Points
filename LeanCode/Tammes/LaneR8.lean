import Tammes.LaneR7

/-! # The second half of a slot: the stage -/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
noncomputable section
namespace Tammes.Lane.B
open scoped Classical

local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X

variable {L l : ℕ} {K : Cas} {r : Rs}

/-- **One lane**: from the tests to the conditions. `n`, `U`: the rows and the labels of this slot. -/
theorem tf_of {K0 : Cas} {n U : ℕ} (hn : n ≤ 32) (hU : U < 2 ^ 32) {s : St} (hs : Lt' s) (hu : ∀ i, s.u.testBit i = true → i < n)
    {t w v : ℕ} {own : Prop} (ht : t < 2 ^ 16) (ht0 : t % 2 = 0) (hcn : ∀ i, (set1 (t / 2048 % 32)).testBit i = true → i < n)
    (hf : ∀ g : Fl → ℕ, g = Fl.qx ∨ g = Fl.tx ∨ g = Fl.qy ∨ g = Fl.h ∨ g = Fl.a → g (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))) < 2 ^ 32)
    (E1 : Nat.land (set1 (t / 64 % 32)) (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).qx = 0)
    (E2 : Nat.land (Nat.lor (set1 (t / 2 % 32)) (Nat.lor (set1 (t / 64 % 32)) (set1 (t / 2048 % 32)))) (Nat.xor F U) = 0)
    (E3 : Nat.land (set1 (t / 64 % 32)) (no 1 (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).tx) = 0)
    (E4 : Nat.land (set1 (t / 2 % 32)) (no 1 (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).qy) = 0)
    (E5 : Nat.land (Nat.lor (set1 (t / 2 % 32)) (set1 (t / 64 % 32))) (no 1 (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).h) = 0)
    (E6 : Nat.land (set1 (t / 2048 % 32)) (no 1 (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).a) = 0)
    (E7 : Nat.land (fl (t / 2 % 32 ≠ 0 ∧ ¬ t / 2048 % 32 ≠ 0)) (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).a = 0)
    (E8 : Nat.land (Nat.land w (fl (t / 2048 % 32 ≠ 0))) (Nat.land (blw 1 (set1 (t / 2048 % 32))) (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).a) = 0)
    (E9 : own → v = F → t / 2048 % 32 ≠ 0 → Nat.land (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).a (no 1 (Nat.lor (blw 1 (set1 (t / 2048 % 32))) (set1 (t / 2048 % 32)))) = 0) :
    (Us U n (t / 2 % 32) ∧ Us U n (t / 64 % 32) ∧ Us U n (t / 2048 % 32)) ∧ filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32)) = filS K0 s (t / 2 % 32) (t / 64 % 32) ∧ TF K0 n s t w v own := by
  have hx : t / 2 % 32 < 32 := Nat.mod_lt _ (by decide)
  have hy : t / 64 % 32 < 32 := Nat.mod_lt _ (by decide)
  have hc : t / 2048 % 32 < 32 := Nat.mod_lt _ (by decide)
  have hw := tword ht ht0
  have ha := hf Fl.a (by simp)
  have hh := hf Fl.h (by simp)
  have htx := hf Fl.tx (by simp)
  have hqy := hf Fl.qy (by simp)
  have q0 : ∀ g : ℕ → ℕ, selU U 1 g (set1 0) n = 0 := fun g => by rw [set1_zero]; exact selU_zero U n g
  -- the labels
  have uu : ∀ z, z < 32 → Nat.land (set1 z) (Nat.xor F U) = 0 → z = 0 ∨ U.testBit z = true := fun z hz h => by
    rcases dis_iff.mp h with h | h
    · exact Or.inl h
    · right
      have h' : (F ^^^ U).testBit z = false := h
      rw [Nat.testBit_xor, F_test hz] at h'; simpa using h'
  have E2' := lor_land_zero.mp E2
  have E2'' := lor_land_zero.mp E2'.2
  have E5' := lor_land_zero.mp E5
  have hb : ∀ z, z < 32 → Nat.land (set1 z) (no 1 (filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32))).h) = 0 → z = 0 ∨ z < n := fun z hz h => by
    rcases (sub_iff hh hz).mp h with h | h
    · exact Or.inl h
    · exact Or.inr (hu z (hset_sub 1 s _ z h))
  have mk : ∀ z, (z = 0 ∨ z < n) → (z = 0 ∨ U.testBit z = true) → Us U n z := fun z h1 h2 => by
    by_cases h : z = 0
    · exact Or.inl h
    · exact Or.inr ⟨h1.resolve_left h, h2.resolve_left h⟩
  have ux := mk _ (hb _ hx E5'.1) (uu _ hx E2'.1)
  have uy := mk _ (hb _ hy E5'.2) (uu _ hy E2''.1)
  have uc : Us U n (t / 2048 % 32) := mk _ (by
    by_cases h : t / 2048 % 32 = 0
    · exact Or.inl h
    · exact Or.inr (hcn _ ((set1_bit _ _).mpr ⟨h, rfl⟩))) (uu _ hc E2''.2)
  have hx0y : t / 2 % 32 = 0 → t / 64 % 32 = 0 := fun h => by
    have h1 := (sub_iff htx hy).mp E3
    rcases h1 with h1 | h1
    · exact h1
    · have h2 : (selU U 1 s.t (set1 (t / 2 % 32)) n).testBit (t / 64 % 32) = true := h1
      rw [h, q0, Nat.zero_testBit] at h2; exact absurd h2 (by decide)
  have hy0x : t / 64 % 32 = 0 → t / 2 % 32 = 0 := fun h => by
    have h1 := (sub_iff hqy hx).mp E4
    rcases h1 with h1 | h1
    · exact h1
    · have h2 : (selU U 1 s.q (set1 (t / 64 % 32)) n).testBit (t / 2 % 32) = true := h1
      rw [h, q0, Nat.zero_testBit] at h2; exact absurd h2 (by decide)
  have h00 : t / 2 % 32 = 0 → t = 0 := fun h => by
    have h1 := hx0y h
    have h2 : t / 2048 % 32 = 0 := by
      rcases (sub_iff ha hc).mp E6 with h3 | h3
      · exact h3
      · rw [h, h1, set1_zero, filt_zero, Nat.zero_testBit] at h3; exact absurd h3 (by decide)
    omega
  have hxy : t ≠ 0 → 1 ≤ t / 2 % 32 ∧ 1 ≤ t / 64 % 32 := fun h => by
    constructor
    · by_contra h1; exact h (h00 (by omega))
    · by_contra h1; exact h (h00 (hy0x (by omega)))
  have ef : filt U 1 ⟨n, K0.all, K0.nd⟩ s (set1 (t / 2 % 32)) (set1 (t / 64 % 32)) = filS K0 s (t / 2 % 32) (t / 64 % 32) := filt_more hn hs ux uy
  refine ⟨⟨ux, uy, uc⟩, ef, ?_⟩
  rw [ef] at E1 E3 E4 E6 E7 E8 E9 E5' ha hh htx hqy
  refine ⟨hxy, ?_, fun h => ((sub_iff ha hc).mp E6).resolve_left h, fun h h' => ?_, fun h i h1 h2 => ?_, fun ho h i h1 h2 => ?_⟩
  · simp only [Loc, show ¬ 1 % 2 = 0 by decide, if_false]
    intro h
    obtain ⟨h1, h2⟩ := hxy h
    exact ⟨h1, h2, (dis_iff.mp E1).resolve_left (by omega), ((sub_iff htx hy).mp E3).resolve_left (by omega), ((sub_iff hqy hx).mp E4).resolve_left (by omega),
      ((sub_iff hh hx).mp E5'.1).resolve_left (by omega), ((sub_iff hh hy).mp E5'.2).resolve_left (by omega)⟩
  · have h1 : t / 2 % 32 ≠ 0 ∧ ¬ t / 2048 % 32 ≠ 0 := ⟨by have := (hxy h).1; omega, not_not.mpr h'⟩
    rw [fl_F.mpr h1, land_F' ha] at E7; exact E7
  · have h3 : t / 2048 % 32 ≠ 0 := by omega
    rw [h, fl_F.mpr h3, land_F' F_lt, land_F' (land_lt_right ha)] at E8
    exact land_zero_iff.mp E8 i ((blw_set1 (by omega) hc i).mpr ⟨h1, h2⟩)
  · have h3 := E9 ho h h1
    by_contra h4
    rw [Bool.not_eq_false] at h4
    have h5 := land_zero_iff.mp h3 i h4
    have hi : i < 32 := by
      by_contra hh
      rw [Nat.testBit_lt_two_pow (ha.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.mp hh)))] at h4; exact absurd h4 (by decide)
    have hbl : blw 1 (set1 (t / 2048 % 32)) < 2 ^ 32 := by
      refine Tammes.Lane.lt_of_bit fun j hj => ?_
      have := (blw_set1 (by omega) hc j).mp hj; omega
    rw [no_bit' (lor_lt hbl (set1_lt hc))] at h5
    have h6 : (blw 1 (set1 (t / 2048 % 32))).testBit i = true ∨ (set1 (t / 2048 % 32)).testBit i = true := by
      by_cases hb : (blw 1 (set1 (t / 2048 % 32))).testBit i = true
      · exact Or.inl hb
      · right
        rw [Bool.not_eq_true] at hb
        have h7 : (blw 1 (set1 (t / 2048 % 32))).testBit i = false → (set1 (t / 2048 % 32)).testBit i = true := by simpa [hi] using h5
        exact h7 hb
    rcases h6 with h6 | h6
    · have := (blw_set1 (by omega) hc i).mp h6; omega
    · have := (set1_bit _ _).mp h6; omega

/-- **The second half of a slot.** -/
theorem evT_Stg {v d T U : ℕ} (hd : ¬ d % 2 = 0) (hK : K.n ≤ 32) {K0 : Cas} (hK0 : K = ⟨K.n, K0.all, K0.nd⟩) (ha : K.all < 2 ^ 32) (ha0 : K.all.testBit 0 = false) (hU : U < 2 ^ 32)
    (hT : TrOk L T) (h : Cm r.s) (hg : ∀ l, l < L → (r.s.ln l).g 0 = 0xfffffffe) (hfg : ∀ l, l + 1 < L → Fg (ln l r.v))
    (hfin : Fin' L v K.n (evT U (ones L) K r T)) :
    Stg K0 L v d (fun l => ln l T) r { evT U (ones L) K r T with s := cnt (ones L) (evT U (ones L) K r T).s } ∧ Fin' L v K.n r ∧ Cm (evT U (ones L) K r T).s := by
  have hfc := filt_cm (L := L) h U ha ha0 (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))
  have hXF := oh_free' (L := L) T (nat_lit 1)
  have hYF := oh_free' (L := L) T (nat_lit 6)
  have hCF := oh_free' (L := L) T (nat_lit 11)
  have fil : ∀ l, l < L → _ := fun l hl => fil_ln (r := r) hU hK ha ha0 h (T := T) (l := l) hl
  have oX : ∀ l, l < L → ln l (oh (ones L) T (nat_lit 1)) = set1 (ln l T / 2 % 32) := fun l hl => oh_one hl (by decide)
  have oY : ∀ l, l < L → ln l (oh (ones L) T (nat_lit 6)) = set1 (ln l T / 64 % 32) := fun l hl => oh_one hl (by decide)
  have oC : ∀ l, l < L → ln l (oh (ones L) T (nat_lit 11)) = set1 (ln l T / 2048 % 32) := fun l hl => oh_one hl (by decide)
  have oB : ∀ l, l < L → ln l (blw (ones L) (oh (ones L) T (nat_lit 11))) = blw 1 (set1 (ln l T / 2048 % 32)) := fun l hl => blw_ln hl (by decide)
  have nX : ∀ l, l < L → ln l (nzf (ones L) (oh (ones L) T (nat_lit 1))) = fl (ln l T / 2 % 32 ≠ 0) := fun l hl => by rw [ln_nz hl hXF, oX l hl, nz_set _ (Nat.mod_lt _ (by decide))]
  have nC : ∀ l, l < L → ln l (nzf (ones L) (oh (ones L) T (nat_lit 11))) = fl (ln l T / 2048 % 32 ≠ 0) := fun l hl => by rw [ln_nz hl hCF, oC l hl, nz_set _ (Nat.mod_lt _ (by decide))]
  have hkf : ∀ l, l < L → ln l (kF (ones L) (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 11))) = fl (ln l T / 2 % 32 ≠ 0 ∧ ¬ ln l T / 2048 % 32 ≠ 0) := fun l hl => by
    rw [kF, ln_land, ln_no hl, nX l hl, nC l hl, fl_no, fl_land]
  have hUF : Nat.xor F U < 2 ^ 32 := Nat.xor_lt_two_pow F_lt hU
  have hu : ∀ l, l < L → ∀ i, (ln l r.s.u).testBit i = true → i < K.n := fun l hl i hi => by
    refine hfin.u l hl i ?_
    show (ln l (Nat.lor r.s.u _)).testBit i = true
    rw [ln_lor]; show (ln l r.s.u ||| _).testBit i = true
    rw [Nat.testBit_or, hi, Bool.true_or]
  have hucn : ∀ l, l < L → ∀ i, (set1 (ln l T / 2048 % 32)).testBit i = true → i < K.n := fun l hl i hi => by
    refine hfin.u l hl i ?_
    show (ln l (Nat.lor r.s.u (oh (ones L) T (nat_lit 11)))).testBit i = true
    rw [ln_lor, oC l hl]; show (ln l r.s.u ||| _).testBit i = true
    rw [Nat.testBit_or, hi, Bool.or_true]
  have fqx : ∀ l, l < L → ln l (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))).qx = _ := fun l hl => congrArg Fl.qx (fil l hl)
  have ftx : ∀ l, l < L → ln l (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))).tx = _ := fun l hl => congrArg Fl.tx (fil l hl)
  have fqy : ∀ l, l < L → ln l (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))).qy = _ := fun l hl => congrArg Fl.qy (fil l hl)
  have fh : ∀ l, l < L → ln l (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))).h = _ := fun l hl => congrArg Fl.h (fil l hl)
  have fa : ∀ l, l < L → ln l (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))).a = _ := fun l hl => congrArg Fl.a (fil l hl)
  have hhi : ∀ l, l < L → ln l (hiF (ones L) (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))) (oh (ones L) T (nat_lit 11))) =
      Nat.land (filt U 1 K (r.s.ln l) (set1 (ln l T / 2 % 32)) (set1 (ln l T / 64 % 32))).a (no 1 (Nat.lor (blw 1 (set1 (ln l T / 2048 % 32))) (set1 (ln l T / 2048 % 32)))) := fun l hl => by
    rw [hiF, ln_land, ln_no hl, ln_lor, fa l hl, oB l hl, oC l hl]
  have hcon : ∀ l, l < L → ln l (Nat.mul (Nat.xor F U) (ones L)) = Nat.xor F U := fun l hl => (ln_con hl hUF).trans (Nat.mul_one _)
  -- the error words
  have ee1 : ∀ l, l < L → _ := fun l hl => by
    have h1 := hfin.e1 l hl
    rw [evT_eq] at h1
    simp only [ln_lor, ln_land, ln_no hl, lor_zero, hcon l hl, fqx l hl, ftx l hl, fqy l hl, fh l hl, fa l hl, oX l hl, oY l hl, oC l hl, oB l hl, nX l hl, nC l hl, hkf l hl] at h1
    exact h1
  have ee2 : ∀ l, l < L → (l + 1 < L ∨ v = 1) → _ := fun l hl ho => by
    have h1 := hfin.e2 l hl ho
    rw [evT_eq] at h1
    simp only [ln_lor, ln_land, ln_no hl, lor_zero, hhi l hl, nC l hl] at h1
    exact h1
  have key : ∀ l, l < L → (Us U K.n (ln l T / 2 % 32) ∧ Us U K.n (ln l T / 64 % 32) ∧ Us U K.n (ln l T / 2048 % 32)) ∧
      filt U 1 K (r.s.ln l) (set1 (ln l T / 2 % 32)) (set1 (ln l T / 64 % 32)) = filS K0 (r.s.ln l) (ln l T / 2 % 32) (ln l T / 64 % 32) ∧
      TF K0 K.n (r.s.ln l) (ln l T) (ln l r.w) (ln l r.v) (l + 1 < L ∨ v = 1) := fun l hl => by
    obtain ⟨h0, ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩, h6, h7, h8⟩⟩ := ee1 l hl
    have := tf_of (K0 := K0) (n := K.n) (U := U) hK hU (ln_Lt l r.s) (hu l hl) (t := ln l T) (w := ln l r.w) (v := ln l r.v) (own := l + 1 < L ∨ v = 1) (hT.lt l) (hT.even l) (hucn l hl)
      (by
        rw [← hK0]
        rintro g (rfl | rfl | rfl | rfl | rfl)
        · rw [← fqx l hl]; exact ln_lt _ _
        · rw [← ftx l hl]; exact ln_lt _ _
        · rw [← fqy l hl]; exact ln_lt _ _
        · rw [← fh l hl]; exact ln_lt _ _
        · rw [← fa l hl]; exact ln_lt _ _)
      (by rw [← hK0]; exact h1) h2 (by rw [← hK0]; exact h3) (by rw [← hK0]; exact h4) (by rw [← hK0]; exact h5) (by rw [← hK0]; exact h6) (by rw [← hK0]; exact h7) (by rw [← hK0]; exact h8)
      (by
        rw [← hK0]
        intro ho hv hc
        have h9 := (ee2 l hl ho).2.1
        rw [hv, fl_F.mpr hc, land_F' F_lt, land_F' (land_lt_left (by rw [← fa l hl]; exact ln_lt _ _))] at h9; exact h9)
    rw [← hK0] at this; exact this
  have a1 : ∀ w, (rul K0).act d w ↔ w ≠ 0 := fun w => by simp only [rul, hd, if_false]
  have a2 : ∀ w, (rul K0).foc d w = (w / 2 % 32, w / 64 % 32) := fun w => by simp only [rul, hd, if_false]
  have a3 : ∀ w, (rul K0).cho d w = w / 2048 % 32 := fun w => by simp only [rul, hd, if_false]
  have a4 : ∀ s φ i, (rul K0).adm d s φ i ↔ 1 ≤ i ∧ i ≤ 31 ∧ (filS K0 s φ.1 φ.2).a.testBit i = true := fun s φ i => by simp only [rul, hd, if_false]
  have hvv : ∀ l, l + 1 < L → _ := fun l hl => nowF_ln (r := r) (E := T) (l := l) (L := L) (by omega) hT.free (hfg l hl)
  refine ⟨⟨fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun l hl h1 => ?_, fun l hl h1 => ?_, fun l hl h1 h' => ?_, fun l hl hv hs hne => ?_, fun l hl ho hv => ?_, fun l hl hw => ?_, fun l hl h1 => ?_⟩,
    ⟨fun l hl => (ee1 l hl).1, fun l hl ho => (ee2 l hl ho).1, hu⟩, ?_⟩
  · -- the state
    obtain ⟨⟨ux, uy, uc⟩, k2, k3⟩ := key l hl
    show (cnt (ones L) (tri U (ones L) K.n r.s (filt U (ones L) K r.s (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6))) (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 6)) (oh (ones L) T (nat_lit 11)) T)).ln l = _
    rw [cnt_ln hl, tri_ln hl hU hK h hfc hXF hYF hCF, fil l hl, oX l hl, oY l hl, oC l hl, Rules.upd]
    by_cases ht : ln l T = 0
    · rw [if_neg (by rw [a1]; exact not_not.mpr ht)]
      rw [ht]
      simp only [Nat.zero_div, Nat.zero_mod]
      rw [set1_zero, tri_zero U K.n (hg l hl)]
      simp only [rul, hd, if_false]
    · rw [if_pos ((a1 _).mpr ht), tri_more hU hK (ln_Lt l r.s) _ ux uy uc, k2, a2, a3]
      simp only [rul, hd, if_false, triS]
      rw [tword (hT.lt l) (hT.even l)]
  · have := (key l hl).2.2.loc
    simp only [Loc, hd, show ¬ 1 % 2 = 0 by decide, if_false] at this ⊢; exact this
  · show ln l (Nat.lor r.v (nowF (ones L) r.v T)) = _
    rw [ln_lor, hvv l hl]
    rcases hfg l hl with h1 | h1
    · rw [h1, zero_lor]; unfold fl; simp only [F_ne.symm, false_or, and_true]
    · rw [h1, lor_F (fl_lt _), if_pos (Or.inl rfl)]
  · show ln l (Nat.lor r.v (nowF (ones L) r.v T)) = _
    rw [ln_lor, h1]; exact lor_F (ln_lt _ _)
  · show ln l (Nat.lor r.w _) = _
    rw [ln_lor, h1]; exact lor_F (ln_lt _ _)
  · show ln (l + 1) (Nat.lor r.w (Nat.shiftLeft (nowF (ones L) r.v T) (nat_lit 32))) = _
    have h3 : ln (l + 1) (Nat.shiftLeft (nowF (ones L) r.v T) (nat_lit 32)) = ln l (nowF (ones L) r.v T) := by
      have := ln_prev (j := l + 1) (nowF (ones L) r.v T)
      rw [if_pos (by omega)] at this; exact this
    rw [ln_lor, h3, hvv l hl, fl_F.mpr ⟨h', h1⟩, show ∀ a b, Nat.lor a b = Nat.lor b a from Nat.lor_comm]
    exact lor_F (ln_lt _ _)
  · -- the first difference
    have hl0 : l < L := by omega
    obtain ⟨_, k2, k3⟩ := key l hl0
    obtain ⟨_, _, k3'⟩ := key (l + 1) hl
    have ab : (filt U 1 K (r.s.ln l) (set1 (ln l T / 2 % 32)) (set1 (ln l T / 64 % 32))).a < 2 ^ 32 := by rw [← fa l hl0]; exact ln_lt _ _
    have h9 := (ee2 l hl0 (Or.inl hl)).2.2
    rw [hvv l hl, fl_F.mpr ⟨hne, hv⟩] at h9
    have dl : ∀ a b, Nat.land F (Nat.lor a b) = 0 ↔ Nat.land F a = 0 ∧ Nat.land F b = 0 := fun a b => by
      show F &&& (a ||| b) = 0 ↔ F &&& a = 0 ∧ F &&& b = 0
      rw [Nat.and_or_distrib_left, Nat.or_eq_zero_iff]
    simp only [dl, ln_nx, oB _ hl, oC _ hl, oB _ hl0, oC _ hl0, ln_xor] at h9
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := h9
    rw [fl_no, land_F' (fl_lt _), fl_zero, not_not] at m1
    rw [land_F' (land_lt_left (land_lt_left ab))] at m2
    rw [land_F' (land_lt_left (set1_lt (Nat.mod_lt _ (by decide))))] at m3
    rw [show ln l (Nat.mul (nat_lit 0x7fe) (ones L)) = 0x7fe from ln_con hl0 (by decide), land_F' (land_lt_right (by decide))] at m4
    obtain ⟨ex, ey⟩ := and7fe m4
    have ht : ln l T ≠ 0 := fun h => m1 (by rw [h])
    have hx := (k3.xy ht).1
    have ht' : ln (l + 1) T ≠ 0 := fun h => by rw [ex, h] at hx; exact absurd hx (by decide)
    have ha' := k3.a m1
    have hc' : ln (l + 1) T / 2048 % 32 ≠ 0 := fun h => by
      have := k3'.k ht' h
      rw [← hs, ← ex, ← ey] at this
      rw [this, Nat.zero_testBit] at ha'; exact absurd ha' (by decide)
    have hlt : ln l T / 2048 % 32 < ln (l + 1) T / 2048 % 32 := by
      have h1 := (dis_iff.mp m3).resolve_left hc'
      by_contra h2
      have h3 : (blw 1 (set1 (ln l T / 2048 % 32)) ||| set1 (ln l T / 2048 % 32)).testBit (ln (l + 1) T / 2048 % 32) = true := by
        rw [Nat.testBit_or, Bool.or_eq_true]
        rcases Nat.lt_or_ge (ln (l + 1) T / 2048 % 32) (ln l T / 2048 % 32) with h3 | h3
        · exact Or.inl ((blw_set1 (by omega) (Nat.mod_lt _ (by decide)) _).mpr ⟨by omega, h3⟩)
        · exact Or.inr ((set1_bit _ _).mpr ⟨m1, by omega⟩)
      have h4 : (blw 1 (set1 (ln l T / 2048 % 32)) ||| set1 (ln l T / 2048 % 32)).testBit (ln (l + 1) T / 2048 % 32) = false := h1
      rw [h3] at h4; exact absurd h4 (by decide)
    refine ⟨(a1 _).mpr ht, (a1 _).mpr ht', ?_, ?_, fun i h1 h2 => ?_⟩
    · rw [a2, a2, ex, ey]
    · rw [a3, a3]; exact hlt
    · rw [a3] at h1 h2
      rw [a4, a2]
      rintro ⟨h3, h4, h5⟩
      have h6 := land_zero_iff.mp m2 i
      rw [k2, (blw_set1 (by omega) (Nat.mod_lt _ (by decide)) i).mpr ⟨h3, h2⟩] at h6
      refine absurd (h6 ?_) (by decide)
      show ((filS K0 (r.s.ln l) (ln l T / 2 % 32) (ln l T / 64 % 32)).a &&& _).testBit i = true
      have hbl : blw 1 (set1 (ln l T / 2048 % 32)) < 2 ^ 32 := by rw [← oB l hl0]; exact ln_lt _ _
      rw [Nat.testBit_and, h5, no_bit' (lor_lt hbl (set1_lt (Nat.mod_lt _ (by decide)))), Bool.true_and]
      have h7 : (blw 1 (set1 (ln l T / 2048 % 32)) ||| set1 (ln l T / 2048 % 32)).testBit i = false := by
        rw [Nat.testBit_or, Bool.or_eq_false_iff]
        constructor
        · by_contra h8; rw [Bool.not_eq_false] at h8
          have := (blw_set1 (by omega) (Nat.mod_lt _ (by decide)) i).mp h8; omega
        · by_contra h8; rw [Bool.not_eq_false] at h8
          have := (set1_bit _ _).mp h8; omega
      have h8 : (Nat.lor (blw 1 (set1 (ln l T / 2048 % 32))) (set1 (ln l T / 2048 % 32))).testBit i = false := h7
      rw [h8]; simp only [decide_eq_true_eq, Bool.not_false, Bool.and_true]; omega
  · intro ht i h1
    rw [a1] at ht
    rw [a3] at h1
    rw [a4, a2]
    rintro ⟨h3, h4, h5⟩
    obtain ⟨_, _, k3⟩ := key l hl
    by_cases hc : ln l T / 2048 % 32 = 0
    · rw [k3.k ht hc, Nat.zero_testBit] at h5; exact absurd h5 (by decide)
    · rw [k3.hi ho hv i hc h1] at h5; exact absurd h5 (by decide)
  · intro ht i h1
    rw [a3] at h1
    rw [a4, a2]
    rintro ⟨h3, h4, h5⟩
    rw [(key l hl).2.2.lo hw i h3 h1] at h5; exact absurd h5 (by decide)
  · have h2 : ln l (Nat.lor r.k (kF (ones L) (oh (ones L) T (nat_lit 1)) (oh (ones L) T (nat_lit 11)))) ≠ 0 := h1
    rw [ln_lor, hkf l hl] at h2
    by_cases h3 : ln l r.k = 0
    · right
      rw [h3, zero_lor, ne_eq, fl_zero, not_not] at h2
      have ht : ln l T ≠ 0 := fun h => h2.1 (by rw [h])
      refine ⟨(a1 _).mpr ht, fun i => ?_⟩
      rw [a4, a2, (key l hl).2.2.k ht (not_not.mp h2.2), Nat.zero_testBit]
      rintro ⟨_, _, h⟩; exact absurd h (by decide)
    · exact Or.inl h3
  · exact h.tri U K.n hfc hXF hYF hCF T

end Tammes.Lane.B
