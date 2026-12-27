import Tammes.OctCutK
import Tammes.CutAngleO
import Tammes.BiggCuts
import Tammes.BigCutAng8
import Tammes.OctEnd

/-! # The cut ANGLE in a search with degrees 4 to 8 and a hub of degree 8 or 9 is sound (worker E)

`cutO t` is the test (Tammes/OctCutK.lean). `nocutO`: it never applies to a part of a triangulation of a hull whose degrees are 4 to 8 (`t = 8`), or 4 to 8 but for one vertex of degree 9
(`t = 9`); this is `Tammes.Bigg.Oct.NoCut`, the hypothesis of the units and roots. `nocutsO`: the same for the triangulation and its mirror image. `foundK`: as `Tammes.Bigg.Oct.found`, for
a search with cuts. Written by work/e/octcut/mk.py from Tammes/BiggCutLem.lean, BiggCutAng.lean, BigCutAng8.lean. -/

noncomputable section
namespace Tammes.Big.C.L32.O
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt code)
open Tammes.Packed
open Tammes.Bigg (fld)
open Tammes.Cut (Part fc dl ve NN op com sd av av_neg Slot)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

theorem five_iff {p : ℕ → Bool} : five p = true ↔ ∀ j < 5, p j = true := by
  unfold five; rw [an_iff, an_iff, an_iff, an_iff]
  constructor
  · rintro ⟨a, b, c, d, e⟩ j hj
    interval_cases j <;> assumption
  · exact fun h => ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num), h 4 (by norm_num)⟩
theorem mx5_le {f : ℕ → ℕ} {j : ℕ} (hj : j < 5) : f j ≤ mx5 f := by
  unfold mx5; rw [mx_eq, mx_eq, mx_eq, mx_eq]; interval_cases j <;> omega
theorem sm5_eq (f : ℕ → ℕ) : sm5 f = f 0 + f 1 + f 2 + f 3 + f 4 := by
  show f 0 + (f 1 + (f 2 + (f 3 + f 4))) = _; ring

/-! ## Reading the state -/
/-- `S` shows the view `V`: the number of a state divided by 8 -/
structure Rd (S : ℕ) (V : View) : Prop where
  n28 : V.n ≤ 32
  n : nn S = V.n
  dg : ∀ x, 1 ≤ x → x ≤ 32 → dg S x = V.lab x
  kn : ∀ x, 1 ≤ x → x ≤ V.n → kn S x = V.kn x
  qu : ∀ j < 5, qu S j = V.q (j + 4)
  th : ∀ x y, 1 ≤ x → x ≤ 32 → 1 ≤ y → y ≤ 32 → th S x y = V.τ x y
  lab : ∀ x, 1 ≤ x → x ≤ 32 → V.lab x ≤ 8

theorem rd_ok {w : ℕ} {V : View} (E : Bigg.Oct.Enc w V) : Rd (Nat.shiftRight w 3) V := by
  have e : Nat.shiftRight w 3 = w / 8 := Nat.shiftRight_eq_div_pow w 3
  have f : ∀ k, fld w k = 8 * bt (Nat.shiftRight w 3) k := fun k => by rw [e, bt_eq]; rfl
  have E28 := E.n28
  refine ⟨E28, ?_, fun x h1 h2 => ?_, fun x h1 h2 => ?_, fun j hj => ?_, fun x y h1 h2 h3 h4 => ?_, fun x h1 h2 => ?_⟩
  · have := E.n; rw [f] at this; show bt _ 0 = _; omega
  · have := E.lab x h1 h2
    rw [f] at this
    show bt _ x - 24 = _
    unfold code at this
    rcases E.lab7 x h1 h2 with h | h
    · rw [if_pos h] at this; omega
    · rw [if_neg (by omega)] at this; omega
  · have := E.kn x h1 (by omega)
    rw [f, if_pos h2] at this
    show bt _ (1056 + x) - 24 = _; omega
  · have a := E.q (j + 4) (by omega) (by omega)
    have b := E.q28 (j + 4)
    rw [f, show Bigg.cnt (j + 4) = 1185 + j by unfold Bigg.cnt; omega] at a
    show 63 - bt _ (1185 + j) = _; omega
  · have := E.third x y h1 h2 h3 h4
    rw [f] at this
    show bt _ (32 * y + x) = _; omega
  · rcases E.lab7 x h1 h2 with h | h <;> omega

variable {nv : ℕ} {T : Atlas nv} {S FL st nf : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {s : Fin nv → ℕ} {b t : ℕ}

theorem fac_ok (E : Rd S V) (R : Wide.Map T V b' φ) (h : ordK S FL st nf = true) {f : ℕ × ℕ × ℕ} (hf : f ∈ Fs S FL st nf) :
    f.1 < f.2.1 ∧ f.1 < f.2.2 ∧ f.2.2 = V.τ f.1 f.2.1 ∧ f.2.2 ≠ 0 ∧ V.id f.1 ∧ V.id f.2.1 ∧ V.id f.2.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf
  obtain ⟨-, a, c⟩ := ord_facts h hi
  have l := cd_lt FL st i
  have e : (fac S FL st i).2.2 = V.τ (fac S FL st i).1 (fac S FL st i).2.1 := by
    have : 0 < (fac S FL st i).2.1 := by omega
    exact E.th _ _ (show 1 ≤ cd FL st i % 32 + 1 by omega) (show cd FL st i % 32 + 1 ≤ 32 by omega) this (show cd FL st i / 32 + 1 ≤ 32 by omega)
  have nz : (fac S FL st i).2.2 ≠ 0 := by omega
  have d := R.dom _ _ (e ▸ nz)
  exact ⟨a, c, e, nz, d.1, d.2.1, e ▸ d.2.2⟩

theorem pre_ok {P0 : ℕ → Prop} (E : Rd S V) (R : Bigg.Oct.Real T s V b P0 Hs φ) (h : ordK S FL st nf = true) : Cut.H8.Pre T V.n φ (Fs S FL st nf) := by
  refine ⟨fun x y a b c d => R.map.inj x y ⟨a, b⟩ ⟨c, d⟩, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have e1 : cd FL st i % 32 + 1 = cd FL st j % 32 + 1 := congrArg Prod.fst e
    have e2 : cd FL st i / 32 + 1 = cd FL st j / 32 + 1 := congrArg (fun p => p.2.1) e
    rcases lt_trichotomy i j with l | l | l
    · have := ord_mono h i j l hj; omega
    · exact l
    · have := ord_mono h j i l hi; omega
  · have := fac_ok E R.map h hf; exact ⟨this.1, this.2.1⟩
  · obtain ⟨-, -, -, -, a, b, c⟩ := fac_ok E R.map h hf; exact ⟨a.1, b.2, c.2⟩
  · obtain ⟨-, -, e, nz, a, b, c⟩ := fac_ok E R.map h hf
    have t1 : V.τ f.1 f.2.1 ≠ 0 := e ▸ nz
    have r1 := R.map.rot _ _ t1
    rw [← e] at r1
    have t2 : V.τ f.2.1 f.2.2 ≠ 0 := by rw [r1]; have := a.1; omega
    have r2 := R.map.rot _ _ t2
    rw [r1] at r2
    have t3 : V.τ f.2.2 f.1 ≠ 0 := by rw [r2]; have := b.1; omega
    have m1 := R.map.edge _ _ t1
    have m2 := R.map.edge _ _ t2
    have m3 := R.map.edge _ _ t3
    rw [← e] at m1
    rw [r1] at m2
    rw [r2] at m3
    exact ⟨⟨m1.1, m1.2⟩, ⟨m2.1, m2.2⟩, ⟨m3.1, m3.2⟩⟩
theorem cnt_ok (E : Rd S V) (P : Cut.H8.Pre T V.n φ (Fs S FL st nf)) (r : T.Regular) (reg : ∀ v, (T.nbr v).card ≤ 9) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ V.n) : bt (cnt S FL st nf) x = fc (Fs S FL st nf) x := by
  have n31 := E.n28
  have mem : ∀ a ∈ (Fs S FL st nf).flatMap ve, 1 ≤ a ∧ a ≤ V.n := fun a ha => by
    obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp ha
    have l := P.lab f hf
    have t := P.lt f hf
    simp only [ve, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl <;> omega
  have small : ∀ k < 33, ((Fs S FL st nf).flatMap ve).count k < 2 ^ 8 := fun k _ => by
    by_cases c : 1 ≤ k ∧ k ≤ V.n
    · have a := fc_le8 P r c.1 c.2
      have b := reg (φ k)
      unfold fc at a; omega
    · rw [List.count_eq_zero.mpr fun h => c (mem k h)]; norm_num
  have e := slot_packSum 8 33 (fun k => ((Fs S FL st nf).flatMap ve).count k) small x (by omega)
  rw [bt_eq, cnt_eq, pow_list _ fun a ha => by have := mem a ha; omega]
  rw [slot_eq, pow_mul] at e
  exact e
theorem drt_ok (E : Rd S V) (P : Cut.H8.Pre T V.n φ (Fs S FL st nf)) {x y : ℕ} (x1 : 1 ≤ x) (hx : x ≤ 32) (y1 : 1 ≤ y) (hy : y ≤ 32) :
    bit (drt S FL st nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL st nf).flatMap dl := by
  have n31 := E.n28
  have p2 (a b : ℕ) : (2 ^ a).testBit b = true ↔ a = b := by rw [Nat.testBit_two_pow]; simp
  rw [bit_iff]
  unfold drt
  rw [orr_bit, List.mem_flatMap]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨fac S FL st i, mem_Fs.mpr ⟨i, hi, rfl⟩, ?_⟩
    have l := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have t := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    rw [fa_eq] at h
    simp only [pw_eq] at h
    rw [show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, p2, p2, p2] at h
    simp only [Nat.add_eq, Nat.mul_eq] at h
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    omega
  · rintro ⟨f, hf, k⟩
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf
    refine ⟨i, hi, ?_⟩
    rw [fa_eq]
    simp only [pw_eq]
    rw [show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, Nat.testBit_lor, Nat.testBit_lor, Bool.or_eq_true, Bool.or_eq_true, p2, p2, p2]
    simp only [Nat.add_eq, Nat.mul_eq]
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    omega
/-- the labels with the true degree of the hub -/
def h8 (t : ℕ) (V : View) (i : ℕ) : ℕ := if i = 1 ∧ 8 < t then t else V.lab i
theorem h8_iff {V : View} (l1 : 8 < t → V.lab 1 ≠ 0) (i : ℕ) : h8 t V i = 0 ↔ V.lab i = 0 := by
  unfold h8; split_ifs with c
  · have := l1 c.2; obtain ⟨rfl, c⟩ := c; omega
  · rfl
theorem part_ok8 {P0 : ℕ → Prop} (E : Rd S V) (R : Bigg.Oct.Real T s V b P0 Hs φ) (n1 : 8 < t → 1 ≤ V.n) (l1 : 8 < t → V.lab 1 ≠ 0) (c8 : 8 < t → (T.nbr (φ 1)).card = t)
    (reg : ∀ v, (8 < t → v ≠ φ 1) → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) (h : ordK S FL st nf = true) :
    Cut.O8.Part T V.n φ (Fs S FL st nf) (h8 t V) V.q := by
  have P := pre_ok E R h
  have fr : ∀ v, Cut.Free V.n φ (h8 t V) v ↔ Cut.Free V.n φ V.lab v := fun v =>
    ⟨fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mp e), fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mpr e)⟩
  have rf : ∀ v, Cut.Free V.n φ (h8 t V) v → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v hv => reg v fun t8 e => hv 1 le_rfl (n1 t8) (fun k => l1 t8 ((h8_iff l1 1).mp k)) e.symm
  have dgF : ∀ v, Cut.Free V.n φ V.lab v → Bigg.Oct.deg T v = (T.nbr v).card := fun v hv => min_eq_left (rf v ((fr v).mpr hv)).2
  refine ⟨P.inj, P.nd, P.lt, P.lab, P.tri, fun i i1 i2 h0 => ?_, rf, fun j j4 j7 => ?_⟩
  · unfold h8 at h0 ⊢
    split_ifs at h0 ⊢ with c
    · rw [c.1]; exact c8 c.2
    · have := reg (φ i) fun t8 e => c ⟨R.map.inj i 1 ⟨i1, i2⟩ ⟨le_rfl, n1 t8⟩ e, t8⟩
      rw [R.lab i ⟨i1, i2⟩ h0]; exact (min_eq_left this.2).symm
  · have q := R.q j j4 j7
    have n : Bigg.Oct.num T j = (univ.filter fun v => Bigg.Oct.deg T v = j).card := by unfold Bigg.Oct.num; rfl
    rw [n] at q
    have im : ((Icc 1 V.n).filter (V.lab · = j)).card = (((Icc 1 V.n).filter (V.lab · = j)).image φ).card := (card_image_of_injOn fun x hx y hy e => by
      have hx := mem_Icc.mp (mem_filter.mp hx).1
      have hy := mem_Icc.mp (mem_filter.mp hy).1
      exact R.map.inj x y hx hy e).symm
    have sp : (univ.filter fun v => Bigg.Oct.deg T v = j) = (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 t V) v) ∪ ((Icc 1 V.n).filter (V.lab · = j)).image φ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_Icc]
      constructor
      · intro hv
        by_cases c : Cut.Free V.n φ V.lab v
        · exact Or.inl ⟨by rw [← dgF v c]; exact hv, (fr v).mpr c⟩
        · unfold Cut.Free at c
          push Not at c
          obtain ⟨i, i1, i2, i3, i4⟩ := c
          exact Or.inr ⟨i, ⟨⟨i1, i2⟩, by rw [R.lab i ⟨i1, i2⟩ i3, i4, hv]⟩, i4⟩
      · rintro (k | ⟨i, ⟨⟨i1, i2⟩, i3⟩, i4⟩)
        · rw [dgF v ((fr v).mp k.2)]; exact k.1
        · rw [← i4, ← R.lab i ⟨i1, i2⟩ (by omega), i3]
    have dj : Disjoint (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 t V) v) (((Icc 1 V.n).filter (V.lab · = j)).image φ) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, e⟩ := mem_image.mp hv'
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hi
      exact ((fr v).mp (mem_filter.mp hv).2.2) i hi.1 hi.2 (by omega) e
    rw [sp, card_union_of_disjoint dj, ← im] at q
    omega
theorem al_iff {S k j : ℕ} : al S k j = true ↔ 0 < qu S j ∧ k ≤ j + 4 := by
  unfold al; rw [an_iff, blt_iff, ble_iff]
theorem vok_ok {t S c WL LN s x d f k : ℕ} (h1 : dh t S x = d) (h2 : bt c x = f) (h3 : kn S x = k) (h : vok t G S c WL LN s x = true) :
    (d ≠ 0 ∧ f = d) ∨ (slotK G LN s (fd WL (Nat.mul 66 x) 73786976294838206463) = true ∧ (d ≠ 0 → f ≤ d) ∧ (d = 0 → ∀ j < 5, qu S j ≠ 0 → k ≤ j + 4 → f ≤ j + 4)) := by
  unfold vok at h
  simp only [force_eq] at h
  rw [h1, h2, h3, oor_iff, an_iff, an_iff, blt_iff, beq_iff, ite_eq] at h
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨by omega, b⟩
  · refine .inr ⟨a, fun d0 => ?_, fun d0 j hj q0 kj => ?_⟩
    · rw [if_pos (blt_iff.mpr (by omega))] at b; exact ble_iff.mp b
    · rw [if_neg (fun k => by have := blt_iff.mp k; omega)] at b
      have b := five_iff.mp b j hj
      rw [oor_iff, ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at b
      rcases b with b | b
      · exact absurd b (by decide)
      · exact ble_iff.mp b
theorem vb_ok {t S c WL ET x d f k : ℕ} (h1 : dh t S x = d) (h2 : bt c x = f) (h3 : kn S x = k) :
    (d ≠ 0 → vb t S c WL ET x = tl (d - f) (lm WL x) 64) ∧ (d = 0 → ∀ j < 5, qu S j ≠ 0 → k ≤ j + 4 → tl (j + 4 - f) (lm WL x) 96 ≤ vb t S c WL ET x + et ET j) := by
  unfold vb
  simp only [force_eq]
  rw [h1, h2, h3, ite_eq]
  refine ⟨fun d0 => by rw [if_pos (blt_iff.mpr (by omega))]; rfl, fun d0 j hj q0 kj => ?_⟩
  rw [if_neg (fun k => by have := blt_iff.mp k; omega)]
  have := mx5_le (f := fun j => ite (al S k j) (Nat.sub (tl (Nat.sub (Nat.add j 4) f) (lm WL x) 96) (fd ET (Nat.mul 48 j) 281474976710655)) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (al_iff.mpr ⟨by omega, kj⟩)] at this
  have this : tl (j + 4 - f) (lm WL x) 96 - et ET j ≤ _ := this
  omega
theorem ub_ok {S UL ET j : ℕ} (hj : j < 5) (q0 : qu S j ≠ 0) : tl (j + 4) (lm UL j) 96 + tp (wt UL j) ≤ ub S UL ET + et ET j := by
  have := mx5_le (f := fun j => ite (Nat.blt 0 (qu S j)) (Nat.sub (Nat.add (tl (Nat.add j 4) (lm UL j) 96) (tp (wt UL j))) (fd ET (Nat.mul 48 j) 281474976710655)) 0) hj
  try dsimp only at this
  rw [ite_eq, if_pos (blt_iff.mpr (by omega))] at this
  have this : tl (j + 4) (lm UL j) 96 + tp (wt UL j) - et ET j ≤ ub S UL ET := this
  omega

/-! ## The assembly -/
variable {nv : ℕ} {T : Atlas nv} {S nf FL WL UL ET LN CC H : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b t : ℕ} {P0 : ℕ → Prop}
  {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

/-- the degree of a known vertex as the test reads it -/
theorem dh_ok (E : Rd S V) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ 32) : dh t S x = h8 t V x := by
  unfold dh h8
  rw [ite_eq, E.dg x x1 x2]
  by_cases c : x = 1 ∧ 8 < t
  · rw [if_pos c, if_pos (an_iff.mpr ⟨beq_iff.mpr c.1, blt_iff.mpr c.2⟩)]
  · rw [if_neg c, if_neg fun h => c ⟨beq_iff.mp (an_iff.mp h).1, blt_iff.mp (an_iff.mp h).2⟩]
theorem kn_le (R : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) {x : ℕ} (h : V.id x) : V.kn x ≤ (T.nbr (φ x)).card := by
  rw [R.kn x h]; exact (Bigg.Oct.nb_le R.map ht).trans (min_le_left _ _)

theorem angle_asm (O : GrOk G c0 m l J) (E : Rd S V) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) (tt : t = 8 ∨ t = 9) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {EM : ℕ} (s : ℕ) (ho : ordK S FL 58 nf = true) (hub : 8 < t → 1 ≤ V.n ∧ V.lab 1 ≠ 0 ∧ bt (cnt S FL 58 nf) 1 = 9)
    (hf : ∀ i < nf, face G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)
      (drt S FL 58 nf) EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = true)
    (hout : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true)
    (hu : V.n < nv → ∀ j < 5, qu S j ≠ 0 → slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463) = true)
    (hv : ∀ i < V.n, vok t G S (cnt S FL 58 nf) WL LN s (i + 1) = true) (hn : nf + 4 ≤ 2 * nv)
    (hfin : ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + (H * (2 * nv - (nf + 4)) + (sm5 (fun j => Nat.mul (qu S j) (et ET j))
        + (∑ i ∈ range V.n, vb t S (cnt S FL 58 nf) WL ET (i + 1) + ((nv - V.n) * ub S UL ET + tp (∑ i ∈ range V.n, wt WL (i + 1))))))
      < 70368744177664 * nf + (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm5 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  have P1 := pre_ok E Re ho
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P1 rg (fun v => (r9 v).2) x1 x2
  have c9 : 8 < t → (T.nbr (φ 1)).card = 9 := fun t8 => by
    obtain ⟨a, -, c⟩ := hub t8
    have := fc_le8 P1 rg le_rfl a
    rw [← fcv 1 le_rfl a, c] at this
    exact le_antisymm (r9 _).2 this
  have P := part_ok8 E Re (fun t8 => (hub t8).1) (fun t8 => (hub t8).2.1) (fun t8 => by rw [c9 t8]; omega)
    (fun v hv => ⟨(r9 v).1, reg v (φ 1) fun t8 => ⟨by rw [c9 t8]; norm_num, hv t8⟩⟩) ho
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => face_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, 1 ≤ x ∧ x ≤ 32 → 1 ≤ y ∧ y ≤ 32 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P1 hx.1 hx.2 hy.1 hy.2
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ (1 ≤ x ∧ x ≤ 32) ∧ (1 ≤ y ∧ y ≤ 32) := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact ht.toRegular.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact ht.toRegular.ne t.c.edge (by rw [← k.1, ← k.2, e])
  -- from the smaller to the larger label the sign of the multiplier is tested
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dh_ok (t := t) E x1 (by omega)) (fcv x x1 x2) (E.kn x x1 x2)
    (by have := hv (x - 1) (by omega); rwa [Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vb_ok (WL := WL) (ET := ET) (dh_ok (t := t) E x1 (by omega)) (fcv x x1 x2) (E.kn x x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 8 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [E.qu _ (by omega), Nat.sub_add_cancel j4]
  refine Cut.O8.angle P ht.toRegular M sp h0 h1 O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => kn_le Re ht ⟨i1, i2⟩) cn (e := ef (drt S FL 58 nf) EM CC)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' k hk i0 i1 i2 hi => ?_) (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => slot_ok O hL (hu nN (j - 4) (by omega) (by rw [quv j j4 j7]; exact q0)))
    (H := H - 13194139533312) hO (b := fun i => (vb t S (cnt S FL 58 nf) WL ET i : ℕ) - 281474976710656) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (ub S UL ET : ℕ) - 281474976710656) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · have i := ids hx
    have e2 : ef (drt S FL 58 nf) EM CC y x = op (ef (drt S FL 58 nf) EM CC x y) := by unfold ef; rw [er_symm i.1, dr_flip i.1]
    refine ⟨?_, e2⟩
    rcases Nat.lt_or_gt_of_ne i.1 with c | c
    · exact pos hx c
    · have := NN_op (pos hy c)
      rwa [e2, op_op] at this
  · have i := ids hx
    have e : er (drt S FL 58 nf) EM CC x y = CC := by
      unfold er
      rw [ite_eq, if_neg]
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]
      exact fun k => hy k.2
    unfold ef; rw [e, dec_com cc, dr_com]
  · obtain ⟨i, hi', rfl⟩ := mem_Fs.mp hf'
    rw [mfe i hi']
    exact (F1 i hi').2.2 _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk) i0 i1 i2 hi
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · have fl : fc (Fs S FL 58 nf) i ≤ h8 t V i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 : h8 t V i ≤ 9 := by have := E.lab i i1 (by omega); unfold h8; split_ifs <;> omega
    have v := tl_val (L := lm WL i) (b := 64) (by omega : h8 t V i - fc (Fs S FL 58 nf) i ≤ 64)
    rw [(VB i i1 i2).1 li, v]; push_cast [Nat.cast_sub fl]; linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
      · exact absurd li k.1
      · have := k.2.2 li (j - 4) (by omega) q0' (by omega); omega
    have u := (VB i i1 i2).2 li (j - 4) (by omega) q0' (by omega)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm WL i) (b := 96) (by omega : j - fc (Fs S FL 58 nf) i ≤ 96)
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := ub_ok (S := S) (UL := UL) (ET := ET) (by omega : j - 4 < 5) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    zify at u
    rw [v] at u
    push_cast at u
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664) mf mfe, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((vb t S (cnt S FL 58 nf) WL ET i : ℕ) : ℤ) - 281474976710656) = ((∑ i ∈ range V.n, vb t S (cnt S FL 58 nf) WL ET (i + 1) : ℕ) : ℤ) - 281474976710656 * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 8, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm5 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm5 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 8 : Finset ℕ) = {4, 5, 6, 7, 8} from rfl, sm5_eq, sm5_eq, E.qu 0 (by norm_num), E.qu 1 (by norm_num), E.qu 2 (by norm_num), E.qu 3 (by norm_num), E.qu 4 (by norm_num)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    rw [e1, e2, e3, e4]
    obtain ⟨u, rfl⟩ : ∃ u, u = nv - V.n := ⟨_, rfl⟩
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    zify at hfin
    push_cast at hfin ⊢
    nlinarith [hfin]

/-- **The check ANGLE is sound**: a state of the search with an accepted certificate has no completion. -/
theorem angle_ok (O : GrOk G c0 m l J) (E : Rd S V) (Re : Bigg.Oct.Real T w V b P0 Hs φ) (ht : T.Sphere) (tt : t = 8 ∨ t = 9) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {R EN s : ℕ}
    (h : angle t G nv S nf FL R EN WL UL ET s LN CC H = true) : False := by
  unfold angle at h
  rw [force_eq] at h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2, E.n] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hub, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at h
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  refine angle_asm O E Re ht tt r9 reg deg M sp h0 h1 s ho (fun t8 => ?_) hf hout (fun nN j hj q0 => ?_) (all_iff.mp hv) (ble_iff.mp hn) h
  · rcases oor_iff.mp hub with k | k
    · have := beq_iff.mp k; omega
    · obtain ⟨a, k⟩ := an_iff.mp k
      obtain ⟨b, c⟩ := an_iff.mp k
      have a := blt_iff.mp a
      have b := blt_iff.mp b
      rw [E.dg 1 le_rfl (by norm_num)] at b
      exact ⟨a, by omega, beq_iff.mp c⟩
  · rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (five_iff.mp k j hj) with k | k
      · exact absurd (beq_iff.mp k) q0
      · exact k

theorem cutO_ok {t N : ℕ} {G G' : Gr} {d : List ℕ} {w : ℕ} (h : cutO t N G G' d w = true) :
    ∃ Gg, (Gg = G ∨ Gg = G') ∧ ∃ nf FL R EN WL UL ET s LN CC H, angle t Gg N (Nat.shiftRight w 3) nf FL R EN WL UL ET s LN CC H = true := by
  unfold cutO at h
  rw [force_eq] at h
  obtain ⟨k, d, h⟩ := pop_ok h
  obtain ⟨nf, d, h⟩ := pop_ok h
  obtain ⟨FL, d, h⟩ := pop_ok h
  obtain ⟨R, d, h⟩ := pop_ok h
  obtain ⟨EN, d, h⟩ := pop_ok h
  obtain ⟨WL, d, h⟩ := pop_ok h
  obtain ⟨UL, d, h⟩ := pop_ok h
  obtain ⟨ET, d, h⟩ := pop_ok h
  obtain ⟨s, d, h⟩ := pop_ok h
  obtain ⟨LN, d, h⟩ := pop_ok h
  obtain ⟨CC, d, h⟩ := pop_ok h
  obtain ⟨H, d, h⟩ := pop_ok h
  rcases k with _ | _ | k
  · exact absurd h (by simp)
  · exact ⟨G, .inl rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩
  · exact ⟨G', .inr rfl, _, _, _, _, _, _, _, _, _, _, _, h⟩

section
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {G G' : Gr} {m m' t : ℕ} {l l' : List ℕ} {J J' : List Nd} {Y : Fin nv → Tammes.V} {R g : Fin nv → Fin nv → ℝ}

/-- **The test of a cut never applies to a part of the triangulation of a hull.** `t = 8`: all degrees 4 to 8; `t = 9`: at most one vertex has degree 9. -/
theorem nocutO (h0 : 0 ≤ c0) (h1 : c0 < 1) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (tt : t = 8 ∨ t = 9) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (ht : T.Sphere) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (σ : Fin nv → ℕ) : Bigg.Oct.NoCut (cutO t nv G G') T σ := by
  intro d w V φ Hs hK E Re
  obtain ⟨Gg, eg, nf, FL, r, EN, WL, UL, ET, s', LN, CC, H, h⟩ := cutO_ok hK
  rcases eg with rfl | rfl
  · exact angle_ok O (rd_ok E) Re ht tt r9 reg deg M s h0 h1 h
  · exact angle_ok O' (rd_ok E) Re ht tt r9 reg deg M s h0 h1 h

/-- **… and not to a part of its mirror image.** -/
theorem nocutsO (h0 : 0 ≤ c0) (h1 : c0 < 1) (O : GrOk G c0 m l J) (O' : GrOk G' c0 m' l' J') (tt : t = 8 ∨ t = 9) (I : Tammes.Star.Geo c0 T) (r9 : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9)
    (reg : ∀ v u, (8 < t → 8 < (T.nbr u).card ∧ v ≠ u) → (T.nbr v).card ≤ 8) (σ : Fin nv → ℕ) :
    Bigg.Oct.NoCut (cutO t nv G G') T σ ∧ Bigg.Oct.NoCut (cutO t nv G G') (Wide.flip T) σ := by
  obtain ⟨Y, R, g, s, H⟩ := I.met
  have r := H.sphere.toRegular
  have e := Wide.flip_eq r
  exact ⟨nocutO h0 h1 O O' tt r9 reg H.sphere H.degsum H.toMetric s σ,
    nocutO (T := Wide.flip T) h0 h1 O O' tt (fun v => r9 v) (fun v u => reg v u) (Wide.flip_sphere H.sphere r.pure) H.degsum (e ▸ H.toMetric.flip r) s σ⟩
end
end Tammes.Big.C.L32.O

namespace Tammes.Bigg.Oct
open Finset
open Hull27 Hull27.Atlas CertK
open Tammes.Bigg (JC colF codJ facesF fld fl_eq)
open Tammes.Bigg.W (faceF_eq GoodC pt perm_ok fin_val faces_ok facesM_ok darts_ok len_dec nodup_darts)
open Tammes.Big (K8)
open Tammes.Wide (lb symQ qf and_iff fc cn)
open scoped Classical
variable {nv : ℕ} [NeZero nv] {T : Atlas nv} {h : Fin nv} {HC : ℕ → ℕ} {nH Q VN n4 n5 n6 n7 n8 : ℕ} {V : ℕ → ℤ}

/-- the result for marks `s` -/
theorem foundSK {s : Fin nv → ℕ} {K : List ℕ → ℕ → Bool} {N : List ℕ} {R : List (List ℕ)} (nc : NoCut K T s ∧ NoCut K (Wide.flip T) s) (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4' : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts nv (JC nv Q VN HC nH) K N R) (X : Ctx T s) (lone : Lone T s h) (hN : ∀ k, 4 ≤ k → k ≤ 8 → num T k = cn N k)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ Wide.imgs r) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  by_contra k
  have no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k)) := fun j hj σ =>
    have m : triples nv (codeB nv HC j) ∈ codesB nv HC 0 nH := mem_codesB.mpr ⟨j, hj, by rw [Nat.zero_add]⟩
    ⟨fun h => k ⟨_, m, σ, Or.inl h⟩, fun h => k ⟨_, m, σ, Or.inr h⟩⟩
  have N := never_JC2 n32 n4' X.ht.toRegular dt sy hV pr good no
  exact root X lone hN cl8 N.1 N.2 nc.1 nc.2 g

/-- **Triangulations with a hub `h` of degree 8 or 9, all other degrees 4 to 8**: if the prices hold, and one of the words of the list `R` occurs at `h`, whose first states are closed,
then the triangulation or its mirror image is a map of the list. The states may also be closed by cuts `K`. -/
theorem foundK {K : List ℕ → ℕ → Bool} {R : List (List ℕ)} (nc : ∀ s, NoCut K T s ∧ NoCut K (Wide.flip T) s) (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4' : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts nv (JC nv Q VN HC nH) K [n4, n5, n6, n7, n8 + 1] R)
    (sph : T.Sphere) (conn : Linked (relation T) (support (relation T))) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (hk : (T.nbr h).card = 8 ∨ (T.nbr h).card = 9) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8)
    (n : Counts T h [n4, n5, n6, n7, n8]) (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ Wide.imgs r) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  let s : Fin nv → ℕ := fun v => if v = h then 2 else 0
  have s1 : ∀ v, v ≠ h → s v = 0 := fun v hv => if_neg hv
  have X : Ctx T s := ⟨sph, sph.toRegular.pure, fun x u y _ _ _ => cl x u y, conn, fun v hv => by
    have vh : v ≠ h := fun e => by simp [s, e] at hv
    have := reg v vh; show 4 ≤ min _ 8; omega, n32⟩
  have lone : Lone T s h := ⟨fun z hz => by
    by_cases hv : z = h
    · subst hv; exact ⟨rfl, by omega⟩
    · have := reg z hv; omega, fun z hz => by by_contra k; rw [s1 z k] at hz; omega, fun z hz => by
    by_cases hv : z = h
    · simp [s, hv] at hz
    · rw [s1 z hv] at hz; omega, by omega⟩
  exact foundSK (nc s) good n32 n4' sy hV pr cl8 X lone (counts_num (by omega) (fun v hv => (reg v hv).2) n) dt g

end Tammes.Bigg.Oct
