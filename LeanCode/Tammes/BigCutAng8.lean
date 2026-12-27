import Tammes.BigCut8K
import Tammes.BigCutAng
import Tammes.CutAngle8

/-! # The kernel check ANGLE with one vertex of degree 8 is sound (worker E)

As the second half of Tammes/BigCutAng.lean. The test asks for eight known faces at the label 1; so the vertex with this label has degree 8, and all other vertices have degrees 4 to 7.
(Text made by work/e/a8/m2.py from Tammes/BigCutLem.lean and Tammes/BigCutAng.lean.) -/

noncomputable section
namespace Tammes.Cut.H8
open Hull27 Hull27.Atlas Finset
open scoped Classical
variable {N : ℕ} {T : Atlas N}
/-- the known faces without anything about degrees -/
structure Pre (T : Atlas N) (n : ℕ) (φ : ℕ → Fin N) (F : List (ℕ × ℕ × ℕ)) : Prop where
  inj : ∀ x y, 1 ≤ x → x ≤ n → 1 ≤ y → y ≤ n → φ x = φ y → x = y
  nd : F.Nodup
  lt : ∀ f ∈ F, f.1 < f.2.1 ∧ f.1 < f.2.2
  lab : ∀ f ∈ F, 1 ≤ f.1 ∧ f.2.1 ≤ n ∧ f.2.2 ≤ n
  tri : ∀ f ∈ F, T.Tri (φ f.1) (φ f.2.1) (φ f.2.2)
namespace Pre
variable {n : ℕ} {φ : ℕ → Fin N} {F : List (ℕ × ℕ × ℕ)}
/-- the labels of a dart -/
theorem ids (P : Pre T n φ F) {p : ℕ × ℕ} (hp : p ∈ F.flatMap dl) : (1 ≤ p.1 ∧ p.1 ≤ n) ∧ 1 ≤ p.2 ∧ p.2 ≤ n := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.mp hp
  have a := P.lt f hf
  have b := P.lab f hf
  simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> dsimp only <;> omega
theorem inj2 (P : Pre T n φ F) {p p' : ℕ × ℕ} (hp : p ∈ F.flatMap dl) (hp' : p' ∈ F.flatMap dl) (e : Prod.map φ φ p = Prod.map φ φ p') : p = p' := by
  have a := P.ids hp
  have b := P.ids hp'
  have e := Prod.mk.inj e
  exact Prod.ext (P.inj _ _ a.1.1 a.1.2 b.1.1 b.1.2 e.1) (P.inj _ _ a.2.1 a.2.2 b.2.1 b.2.2 e.2)
theorem nodup1 (P : Pre T n φ F) (r : T.Regular) : (F.flatMap dl).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun f hf => ?_, P.nd.imp_of_mem fun {f f'} hf hf' ne => ?_⟩
  · have a := P.lt f hf
    have b : f.2.1 ≠ f.2.2 := fun e => r.ne (P.tri f hf).uy (by rw [e])
    simp only [dl, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq, not_or, not_and, List.nodup_nil, not_false_eq_true, and_true]
    omega
  · intro p hp hp'
    refine ne ?_
    have a := P.lt f hf; have a' := P.lt f' hf'
    have b := P.lab f hf; have b' := P.lab f' hf'
    have t := P.tri f hf; have t' := P.tri f' hf'
    have th : ∀ {x u y x' u' y' : ℕ}, T.Tri (φ x) (φ u) (φ y) → T.Tri (φ x') (φ u') (φ y') → x = x' → u = u' → 1 ≤ y → y ≤ n → 1 ≤ y' → y' ≤ n → y = y' := by
      rintro x u y _ _ y' t t' rfl rfl h1 h2 h3 h4
      exact P.inj _ _ h1 h2 h3 h4 (t.a.next.symm.trans t'.a.next)
    obtain ⟨x, y, z⟩ := f
    obtain ⟨x', y', z'⟩ := f'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false] at hp hp' a a' b b' t t' ⊢
    rcases hp with rfl | rfl | rfl <;> rcases hp' with e | e | e <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e
    · have := th t t' e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
    · have := th t t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot t' e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
    · have := th t.rot t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t' e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t'.rot e1 e2 (by omega) (by omega) (by omega) (by omega); omega
    · have := th t.rot.rot t'.rot.rot e1 e2 (by omega) (by omega) (by omega) (by omega); rw [e1, e2, this]
theorem tri' (P : Pre T n φ F) : ∀ f ∈ F.map (Part.mp φ), T.Tri f.1 f.2.1 f.2.2 := by
  intro f hf
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  exact P.tri f' hf'
end Pre
end Tammes.Cut.H8

namespace Tammes.Big.C
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part fc dl ve NN op com sd av av_neg Slot)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

section common
variable {nv : ℕ} {T : Atlas nv} {S FL st nf : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {s : Fin nv → ℕ} {b : ℕ}
/-- the number of the known faces at a vertex is at most its degree -/
theorem fc_le8 {n : ℕ} {F : List (ℕ × ℕ × ℕ)} (P : Cut.H8.Pre T n φ F) (r : T.Regular) {i : ℕ} (i1 : 1 ≤ i) (i2 : i ≤ n) : fc F i ≤ (T.nbr (φ i)).card := by
  have e : fc F i = ((F.flatMap dl).filter fun p => decide (p.1 = i)).length := by
    have g : (F.flatMap dl).map Prod.fst = F.flatMap ve := by
      rw [List.map_flatMap]; rfl
    unfold fc
    rw [← g, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
    congr 1
  have nd : (((F.flatMap dl).filter fun p => decide (p.1 = i)).map fun p => φ p.2).Nodup := by
    refine List.Nodup.map_on (fun p hp p' hp' k => ?_) ((P.nodup1 r).filter _)
    obtain ⟨a, b⟩ := List.mem_filter.mp hp
    obtain ⟨a', b'⟩ := List.mem_filter.mp hp'
    have b := of_decide_eq_true b
    have b' := of_decide_eq_true b'
    have c := P.ids a
    have c' := P.ids a'
    exact Prod.ext (b.trans b'.symm) (P.inj _ _ c.2.1 c.2.2 c'.2.1 c'.2.2 k)
  rw [e, ← List.length_map (f := fun p : ℕ × ℕ => φ p.2), ← List.toFinset_card_of_nodup nd]
  refine card_le_card fun v hv => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨a, b⟩ := List.mem_filter.mp hp
  have b := of_decide_eq_true b
  have := List.mem_map_of_mem (f := Prod.map φ φ) a
  rw [← Cut.H8.Part.dl_mp] at this
  obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp this
  have t := P.tri' f hf
  rw [mem_nbr, ← b]
  simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.map] at k
  rcases k with k | k | k
  · have k1 : φ p.1 = _ := congrArg Prod.fst k
    have k2 : φ p.2 = _ := congrArg Prod.snd k
    rw [k1, k2]; exact t.a.edge
  · have k1 : φ p.1 = _ := congrArg Prod.fst k
    have k2 : φ p.2 = _ := congrArg Prod.snd k
    rw [k1, k2]; exact t.b.edge
  · have k1 : φ p.1 = _ := congrArg Prod.fst k
    have k2 : φ p.2 = _ := congrArg Prod.snd k
    rw [k1, k2]; exact t.c.edge
theorem cnt_ok8 (E : Enc S V) (P : Cut.H8.Pre T V.n φ (Fs S FL st nf)) (r : T.Regular) (reg : ∀ v, (T.nbr v).card ≤ 8) {x : ℕ} (x1 : 1 ≤ x) (x2 : x ≤ V.n) : bt (cnt S FL st nf) x = fc (Fs S FL st nf) x := by
  have n31 := E.n28
  have mem : ∀ a ∈ (Fs S FL st nf).flatMap ve, 1 ≤ a ∧ a ≤ V.n := fun a ha => by
    obtain ⟨f, hf, k⟩ := List.mem_flatMap.mp ha
    have l := P.lab f hf
    have t := P.lt f hf
    simp only [ve, List.mem_cons, List.not_mem_nil, or_false] at k
    rcases k with rfl | rfl | rfl <;> omega
  have small : ∀ k < 32, ((Fs S FL st nf).flatMap ve).count k < 2 ^ 8 := fun k _ => by
    by_cases c : 1 ≤ k ∧ k ≤ V.n
    · have a := fc_le8 P r c.1 c.2
      have b := reg (φ k)
      unfold fc at a; omega
    · rw [List.count_eq_zero.mpr fun h => c (mem k h)]; norm_num
  have e := slot_packSum 8 32 (fun k => ((Fs S FL st nf).flatMap ve).count k) small x (by omega)
  rw [bt_eq, cnt_eq, pow_list _ fun a ha => by have := mem a ha; omega]
  rw [slot_eq, pow_mul] at e
  exact e
theorem drt_ok8 (E : Enc S V) (P : Cut.H8.Pre T V.n φ (Fs S FL st nf)) {x y : ℕ} (hx : x ≤ 31) (hy : y ≤ 31) :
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
theorem pre_ok {P0 : ℕ → Prop} (E : Enc S V) (R : Wide.Real T s V b P0 Hs φ) (h : ordK S FL st nf = true) : Cut.H8.Pre T V.n φ (Fs S FL st nf) := by
  refine ⟨fun x y a b c d => R.map.inj x y ⟨a, b⟩ ⟨c, d⟩, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have e1 : cd FL st i % 32 = cd FL st j % 32 := congrArg Prod.fst e
    have e2 : cd FL st i / 32 = cd FL st j / 32 := congrArg (fun p => p.2.1) e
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
/-- the labels with the true degree of the vertex of degree 8 -/
def h8 (V : View) (i : ℕ) : ℕ := if i = 1 then 8 else V.lab i
theorem h8_iff {V : View} (l1 : V.lab 1 ≠ 0) (i : ℕ) : h8 V i = 0 ↔ V.lab i = 0 := by
  unfold h8; split_ifs with c
  · subst c; simp [l1]
  · rfl
theorem part_ok8 {P0 : ℕ → Prop} (E : Enc S V) (R : Wide.Real T s V b P0 Hs φ) (n1 : 1 ≤ V.n) (l1 : V.lab 1 ≠ 0) (c8 : (T.nbr (φ 1)).card = 8)
    (reg : ∀ v, v ≠ φ 1 → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (h : ordK S FL st nf = true) :
    Cut.H8.Part T V.n φ (Fs S FL st nf) (h8 V) V.q := by
  have P := pre_ok E R h
  have fr : ∀ v, Cut.Free V.n φ (h8 V) v ↔ Cut.Free V.n φ V.lab v := fun v =>
    ⟨fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mp e), fun k i i1 i2 i3 => k i i1 i2 fun e => i3 ((h8_iff l1 i).mpr e)⟩
  have rf : ∀ v, Cut.Free V.n φ (h8 V) v → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7 := fun v hv => reg v fun e => hv 1 le_rfl n1 (fun k => l1 ((h8_iff l1 1).mp k)) e.symm
  have dgF : ∀ v, Cut.Free V.n φ V.lab v → Wide.deg T v = (T.nbr v).card := fun v hv => min_eq_left (rf v ((fr v).mpr hv)).2
  refine ⟨P.inj, P.nd, P.lt, P.lab, P.tri, fun i i1 i2 h0 => ?_, rf, fun j j4 j7 => ?_⟩
  · unfold h8 at h0 ⊢
    split_ifs at h0 ⊢ with c
    · subst c; exact c8
    · have := reg (φ i) fun e => c (R.map.inj i 1 ⟨i1, i2⟩ ⟨le_rfl, n1⟩ e)
      rw [R.lab i ⟨i1, i2⟩ h0]; exact (min_eq_left this.2).symm
  · have q := R.q j j4 j7
    have n : Wide.num T j = (univ.filter fun v => Wide.deg T v = j).card := by unfold Wide.num; rfl
    rw [n] at q
    have im : ((Icc 1 V.n).filter (V.lab · = j)).card = (((Icc 1 V.n).filter (V.lab · = j)).image φ).card := (card_image_of_injOn fun x hx y hy e => by
      have hx := mem_Icc.mp (mem_filter.mp hx).1
      have hy := mem_Icc.mp (mem_filter.mp hy).1
      exact R.map.inj x y hx hy e).symm
    have sp : (univ.filter fun v => Wide.deg T v = j) = (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 V) v) ∪ ((Icc 1 V.n).filter (V.lab · = j)).image φ := by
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
    have dj : Disjoint (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ (h8 V) v) (((Icc 1 V.n).filter (V.lab · = j)).image φ) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, e⟩ := mem_image.mp hv'
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hi
      exact ((fr v).mp (mem_filter.mp hv).2.2) i hi.1 hi.2 (by omega) e
    rw [sp, card_union_of_disjoint dj, ← im] at q
    omega
end common

variable {G : Gr} {c0 : ℝ} {m : ℕ} {l : List ℕ} {J : List Nd}
variable {nv : ℕ} {T : Atlas nv} {S nf FL WL UL ET LN CC H : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}
  {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}
theorem angle_asm8 (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8) (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {EM : ℕ} (s : ℕ) (ho : ordK S FL 58 nf = true)
    (hf : ∀ i < nf, face G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1)
      (drt S FL 58 nf) EM CC WL (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655) (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = true)
    (hout : out G (pk J fun _ => 2 ^ 47) (kk J (fun x => x.2.1) fun x => x.2.2) (kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2) (kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1) LN s CC H = true)
    (hu : V.n < nv → ∀ j < 4, qu S j ≠ 0 → slotK G LN s (fd UL (Nat.mul 66 j) 73786976294838206463) = true)
    (n1 : 1 ≤ V.n) (d1 : dg S 1 ≠ 0) (c1 : bt (cnt S FL 58 nf) 1 = 8) (hv : ∀ i < V.n, i ≠ 0 → vok G S (cnt S FL 58 nf) WL LN s (i + 1) = true) (hn : nf + 4 ≤ 2 * nv)
    (hfin : ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j))
        + (∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) + ((nv - V.n) * ub S UL ET + tp (∑ i ∈ range V.n, wt WL (i + 1))))))
      < 70368744177664 * nf + (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))) : False := by
  have n31 := E.n28
  have P0' := pre_ok E Re ho
  have l1 : V.lab 1 ≠ 0 := by rw [← dg_ok E le_rfl (by omega)]; exact d1
  have c8 : (T.nbr (φ 1)).card = 8 := by
    have a := fc_le8 P0' ht.toRegular le_rfl n1
    rw [← cnt_ok8 E P0' ht.toRegular r8 le_rfl n1, c1] at a
    exact le_antisymm (r8 _) a
  have P := part_ok8 E Re n1 l1 c8 (fun v hv => reg v _ c8 hv) ho
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => face_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok8 E P0' hx hy
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ x ≤ 31 ∧ y ≤ 31 := fun {x y} hp => by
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
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok8 E P0' ht.toRegular r8 x1 x2
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) (x3 : x ≠ 1) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (by have := hv (x - 1) (by omega) (by omega); rwa [Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vb_ok (WL := WL) (ET := ET) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  have f1 : fc (Fs S FL 58 nf) 1 = 8 := by rw [← fcv 1 le_rfl n1, c1]
  have e1 : h8 V 1 = 8 := if_pos rfl
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  refine Cut.H8.angle P ht.toRegular M sp h0 h1 O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => (Re.kn_le ht ⟨i1, i2⟩).trans (min_le_left _ _)) cn (e := ef (drt S FL 58 nf) EM CC)
    (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' k hk i0 i1 i2 hi => ?_) (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => slot_ok O hL (hu nN (j - 4) (by omega) (by rw [quv j j4 j7]; exact q0)))
    (H := H - 13194139533312) hO (b := fun i => (vb S (cnt S FL 58 nf) WL ET i : ℕ) - 281474976710656) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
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
  · have x3 : i ≠ 1 := fun e => no (by subst e; exact ⟨by rw [e1]; decide, by rw [f1, e1]⟩)
    rcases VO i i1 i2 x3 with k | k
    · exact absurd k (ne x3 ▸ no)
    · exact slot_ok O hL k.1
  · by_cases x3 : i = 1
    · subst x3
      have l7 := lab_le E le_rfl (by omega : 1 ≤ 31)
      have v := (VB 1 le_rfl n1).1 l1
      rw [f1, Nat.sub_eq_zero_of_le (by omega : V.lab 1 ≤ 8)] at v
      have v2 := tl_val (L := lm WL 1) (b := 64) (Nat.zero_le _)
      rw [f1, e1, v, v2]; push_cast; linarith
    rw [ne x3] at li ⊢
    have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 x3 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    rw [(VB i i1 i2).1 li, v]; push_cast [Nat.cast_sub fl]; linarith
  · have x3 : i ≠ 1 := fun e => by subst e; rw [e1] at li; omega
    rw [ne x3] at li
    have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 x3 with k | k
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
  · have u := ub_ok (S := S) (UL := UL) (ET := ET) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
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
    have e3 : ∑ i ∈ Icc 1 V.n, (((vb S (cnt S FL 58 nf) WL ET i : ℕ) : ℤ) - 281474976710656) = ((∑ i ∈ range V.n, vb S (cnt S FL 58 nf) WL ET (i + 1) : ℕ) : ℤ) - 281474976710656 * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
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
theorem angle_ok8 (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8) (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (M : Metric T c0 Y Rr g) (sp : Sep c0 Y) (h0 : 0 ≤ c0) (h1 : c0 < 1) {R EN s : ℕ}
    (h : angle8 G nv S nf FL R EN WL UL ET s LN CC H = true) : False := by
  unfold angle8 at h
  rw [force_eq] at h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2, nn_ok E] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨h1', h⟩ := an_iff.mp h
  obtain ⟨n1, h1'⟩ := an_iff.mp h1'
  obtain ⟨d1, c1⟩ := an_iff.mp h1'
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at h
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  refine angle_asm8 O E Re ht r8 reg deg M sp h0 h1 s ho hf hout (fun nN j hj q0 => ?_) (blt_iff.mp n1) (by have := blt_iff.mp d1; omega) (beq_iff.mp c1) (fun i hi i0 => (oor_iff.mp (all_iff.mp hv i hi)).resolve_left fun k => i0 (beq_iff.mp k)) (ble_iff.mp hn) h
  · rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k j hj) with k | k
      · exact absurd (beq_iff.mp k) q0
      · exact k
end Tammes.Big.C
