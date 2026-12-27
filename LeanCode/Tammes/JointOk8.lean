import Tammes.JointOk
import Tammes.BigCutAng8
import Tammes.BigJoint8K
import Tammes.CutJoint8

/-! # The kernel check JOINT in the search from a vertex of degree 8 is sound (worker C)

As Tammes/JointOk.lean (worker E), with the changes of Tammes/BigCutAng8.lean: the label 1 has eight known faces, no amount, and lies in no ring. Written by work/C/n31/j8/mk5.py. -/

noncomputable section
namespace Tammes.Big.C.Jn
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Wide (View byt)
open Tammes.Packed
open Tammes.Cut (Part Row fc dl ve NN op com sd jd ldF ldE ldG chg Slot)
open Tammes.Star (ds pc pcI POk Hyp)
open StarK (Vl Pm f64 f40 cod)
open Grid (ndv4)
open FaceK (nd)
open CertK (up lw Small up_eq lw_eq)

variable {nv : ℕ} {T : Atlas nv} {S RR r : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}

theorem no1_iff {L : List ℕ} : no1 L = true ↔ ∀ y ∈ L, 1 < y := by
  induction L with
  | nil => simp [no1]
  | cons y L ih => show an (Nat.blt 1 y) (no1 L) = true ↔ _; rw [an_iff, ih, blt_iff]; simp
theorem good_h8 {A : Row} {n : ℕ} (n1 : ∀ i ∈ A.marks, i ≠ 1) (g : A.Good T n φ V.lab) : A.Good T n φ (h8 V) := by
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  cases A with
  | one a x => exact g
  | two a x y =>
    have x1 := n1 x (by simp [Row.marks])
    have y1 := n1 y (by simp [Row.marks])
    simp only [Row.Good] at g ⊢
    rw [ne x1, ne y1]; exact g
  | ring a x L =>
    have x1 := n1 x (by simp [Row.marks])
    simp only [Row.Good] at g ⊢
    rw [ne x1]
    exact ⟨g.1, fun y hy => by rw [ne (n1 y (by simp [Row.marks, hy]))]; exact g.2.1 y hy, g.2.2⟩
theorem pr_h8 {A : Row} {U : Vl} {z : ℕ} (n1 : ∀ i ∈ A.marks, i ≠ 1) : A.pr U (h8 V) z = A.pr U V.lab z := by
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  cases A with
  | one a x => simp only [Row.pr, ne (n1 x (by simp [Row.marks]))]
  | two a x y => simp only [Row.pr, ne (n1 x (by simp [Row.marks])), ne (n1 y (by simp [Row.marks]))]
  | ring a x L =>
    simp only [Row.pr, ne (n1 x (by simp [Row.marks]))]
    rw [List.map_congr_left fun i hi => by rw [ne (n1 i (by simp [Row.marks, hi]))]]
theorem good_pos {A : Row} {n : ℕ} {h : ℕ → ℕ} (g : A.Good T n φ h) : ∀ i ∈ A.marks, 1 ≤ i := by
  intro i hi
  cases A with
  | one a x => rw [List.mem_singleton.mp hi]; exact g.1
  | two a x y => rcases List.mem_cons.mp hi with rfl | hi; exacts [g.1.1, (List.mem_singleton.mp hi) ▸ g.2.1.1]
  | ring a x L => rcases List.mem_cons.mp hi with rfl | hi; exacts [g.1.1, (g.2.1 i hi).1]

variable {nf FL WL UL ET LN CC H EN YS m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

/-- **The check JOINT in the search from a vertex of degree 8 is sound**: a state of the search with an accepted certificate has no completion.
`Q`: the parameters of the prices, `o` times those of the check; `U`: the prices, with statement (1) (`POk`); `Jj.B`: the budget. -/
theorem joint_ok8 (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (r8 : ∀ v, (T.nbr v).card ≤ 8)
    (reg : ∀ v u, (T.nbr u).card = 8 → v ≠ u → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (Pk : Star.POk8 U T c0 Rr g Q)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : joint8 U Jj G nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  unfold joint8 at h
  rw [force_eq, nn_ok E] at h
  obtain ⟨r9, h⟩ := an_iff.mp h
  obtain ⟨hr, h⟩ := an_iff.mp h
  obtain ⟨ho, h⟩ := pas_ok h
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2] at h
  obtain ⟨hf, h⟩ := an_iff.mp h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨h1', h⟩ := an_iff.mp h
  obtain ⟨n1, h1'⟩ := an_iff.mp h1'
  obtain ⟨d1, h1'⟩ := an_iff.mp h1'
  obtain ⟨c1, y1⟩ := an_iff.mp h1'
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  have hfin := blt_iff.mp h
  rw [sm_eq, sm_eq, sm_eq] at hfin
  have hf := all_iff.mp hf
  simp only [fa_eq] at hf
  generalize sm R _ = EM at hf
  have r9 : r ≤ 8 := ble_iff.mp r9
  have n1 : 1 ≤ V.n := blt_iff.mp n1
  have c1 : bt (cnt S FL 58 nf) 1 = 8 := beq_iff.mp c1
  have y1 : ya YS 1 = 0 := beq_iff.mp y1
  have l1 : V.lab 1 ≠ 0 := by rw [← dg_ok E le_rfl (by omega)]; have := blt_iff.mp d1; omega
  have P0' := pre_ok E Re ho
  have c8 : (T.nbr (φ 1)).card = 8 := by
    have a := fc_le8 P0' rg le_rfl n1
    rw [← cnt_ok8 E P0' rg r8 le_rfl n1, c1] at a
    exact le_antisymm (r8 _) a
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  have P := part_ok8 E Re n1 l1 c8 (fun v hv => reg v _ c8 hv) ho
  have r4 : ∀ v, 4 ≤ (T.nbr v).card := fun v => by
    by_cases e : v = φ 1
    · rw [e, c8]; norm_num
    · exact (reg v _ c8 e).1
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  -- the rings
  have good : ∀ i < r, (rr S RR i).Good T V.n φ V.lab := fun i hi => rng_good E Re (an_iff.mp (all_iff.mp hr i hi)).1
  have no1 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y ≠ 1 := fun i hi y hy e => by
    have k := (an_iff.mp (all_iff.mp hr i hi)).2
    rw [rng_eq] at k
    have := no1_iff.mp k y hy
    omega
  have g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32 := fun i hi => good_lt n31 (good i hi)
  have rle := fun {x : ℕ} (hx : x < 32) => rl_eq r9 g32 hx
  rw [rpr_eq E good] at hfin
  set RL := rlm S RR r with hRL
  let K := 3 * k
  have hK : Nat.mul 3 k = K := rfl
  rw [hK] at hf hfin
  -- the loads
  have F0 : ∀ i < nf, fl YS RL (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = ldF (ya YS) (rgs S RR r) (fac S FL 58 i) := fun i hi => by
    have a := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have b := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    unfold fl ldF
    rw [rle (by omega), rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, lor_ok, su_ok r9]
    simp only [Nat.add_eq]; ring
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj ho h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have F1 := fun i (hi : i < nf) => jface_ok O (ord_facts ho hi).2.1 (ord_facts ho hi).2.2 (hf i hi)
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok8 E P0' hx hy
  have ids : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x ≠ y ∧ x ≤ 31 ∧ y ≤ 31 := fun {x y} hp => by
    have i := P.ids hp
    refine ⟨fun e => ?_, by omega, by omega⟩
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    have t := P.tri f hf'
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with k | k | k
    · exact rg.ne t.a.edge (by rw [← k.1, ← k.2, e])
    · exact rg.ne t.b.edge (by rw [← k.1, ← k.2, e])
    · exact rg.ne t.c.edge (by rw [← k.1, ← k.2, e])
  have E0 : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → el (drt S FL 58 nf) YS RL K x y = ldG (ya YS) (rgs S RR r) (Fs S FL 58 nf) K x y := fun {x y} hx => by
    have i := ids hx
    unfold el ld ldG
    have c' : an (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y)) (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 y) x)) = true ↔ (y, x) ∈ (Fs S FL 58 nf).flatMap dl := by
      rw [an_iff, bits i.2.1 i.2.2, bits i.2.2 i.2.1]; exact and_iff_right hx
    rw [ite_eq]
    by_cases c : (y, x) ∈ (Fs S FL 58 nf).flatMap dl
    · rw [if_pos (c'.mpr c), if_pos c]
      unfold ldE
      rw [rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, su_ok r9]; rfl
    · rw [if_neg fun h => c (c'.mp h), if_neg c]
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o := ord_facts ho hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok8 E P0' rg r8 x1 x2
  have hv' : ∀ x, 1 ≤ x → x ≤ V.n → x ≠ 1 → vok G S (cnt S FL 58 nf) WL LN s x = true ∧ jok S (cnt S FL 58 nf) YS RL k x = true := fun x x1 x2 x3 => by
    have := (oor_iff.mp (all_iff.mp hv (x - 1) (by omega))).resolve_left fun k => by have := beq_iff.mp k; omega
    rw [show Nat.add (x - 1) 1 = x from Nat.sub_add_cancel x1] at this
    exact an_iff.mp this
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) (x3 : x ≠ 1) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (hv' x x1 x2 x3).1
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => jvb_ok (U := U) (S0 := Q.S) (WL := WL) (ET := ET) (YS := YS) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  rw [show Nat.mul Jj.o Jj.S = Q.S from oS.symm] at hfin
  have f1 : fc (Fs S FL 58 nf) 1 = 8 := by rw [← fcv 1 le_rfl n1, c1]
  have e1 : h8 V 1 = 8 := if_pos rfl
  have ne : ∀ {i}, i ≠ 1 → h8 V i = V.lab i := fun k => if_neg k
  refine Cut.H8.joint P r4 Hy h0 e0 hp clq Pk hB O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => (Re.kn_le ht ⟨i1, i2⟩).trans (min_le_left _ _)) oS oq ob (rg := rgs S RR r) (fun A hA => ?_) (fun A hA => ?_) (k := k) (ys := ya YS)
    (fun i i1 i2 no => ?_) cn (e := ef (drt S FL 58 nf) EM CC) (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' j hj i0 i1 i2 hi => ?_)
    (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => ?_)
    (Hh := H - 13194139533312) hO (b := fun i => (jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) - 281474976710656 * (Q.S : ℕ)) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (jub U Q.S S UL ET k : ℕ) - 281474976710656 * (Q.S : ℕ)) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact ⟨good_h8 (no1 i (List.mem_range.mp hi)) (good i (List.mem_range.mp hi)), trivial⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    intro y hy
    have y3 := no1 i (List.mem_range.mp hi) y hy
    rw [ne y3]
    have y32 := g32 i (List.mem_range.mp hi) y hy
    exact lab_le E (good_pos (good i (List.mem_range.mp hi)) y hy) (by omega)
  · have x3 : i ≠ 1 := fun e => no (by subst e; exact ⟨by rw [e1]; decide, by rw [f1, e1]⟩)
    rw [ne x3] at no
    have k := (hv' i i1 i2 x3).2
    rcases oor_iff.mp k with k | k
    · refine absurd ?_ no
      unfold cl at k
      rw [force_eq, dg_ok E i1 (by omega), an_iff, blt_iff, beq_iff, fcv i i1 i2] at k
      exact ⟨by omega, k.2⟩
    · have k := ble_iff.mp k
      rwa [rle (by omega), su_ok r9] at k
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
    have d {p : ℕ × ℕ} (hp : p ∈ dl (fac S FL 58 i)) : p ∈ (Fs S FL 58 nf).flatMap dl := List.mem_flatMap.mpr ⟨_, hf', hp⟩
    have a := (F1 i hi').2.2 (l.getD j 0) (by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj) i0 i1 i2 hi
    rw [F0 i hi', E0 (d (by simp [dl])), E0 (d (by simp [dl])), E0 (d (by simp [dl]))] at a
    rw [mfe i hi']
    refine a.trans (le_of_eq ?_)
    show _ = _ + _ * (_ - (K : ℤ))
    ring
  · have x3 : i ≠ 1 := fun e => no (by subst e; exact ⟨by rw [e1]; decide, by rw [f1, e1]⟩)
    rcases VO i i1 i2 x3 with k | k
    · exact absurd k (ne x3 ▸ no)
    · exact slot_ok O hL k.1
  · refine slot_ok O hL ?_
    rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k (j - 4) (by omega)) with k | k
      · exact absurd ((quv j j4 j7).symm.trans (beq_iff.mp k)) q0
      · exact k
  · by_cases x3 : i = 1
    · subst x3
      have l7 := lab_le E le_rfl (by omega : 1 ≤ 31)
      have v := (VB 1 le_rfl n1).1 l1
      rw [f1, Nat.sub_eq_zero_of_le (by omega : V.lab 1 ≤ 8), y1] at v
      have v2 := tl_val (L := lm WL 1) (b := 64) (Nat.zero_le _)
      zify at v
      rw [v2] at v
      rw [f1, e1, y1]
      push_cast at v ⊢
      linarith
    rw [ne x3] at li ⊢
    have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 x3 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    have u := (VB i i1 i2).1 li
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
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
    have t := sub_cast (tl (j - fc (Fs S FL 58 nf) i) (lm WL i) 96) (et ET (j - 4))
    have t := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg Q.S)
    zify at u
    rw [v] at t
    push_cast [Nat.cast_sub fl] at u t
    linarith
  · have := tp_ok (wt UL (j - 4))
    push_cast; linarith
  · have u := jub_ok (S := S) (U := U) (S0 := Q.S) (UL := UL) (ET := ET) (m := k) (by omega : j - 4 < 4) (by rw [quv j j4 j7]; exact q0)
    rw [Nat.sub_add_cancel j4] at u
    have v := tl_val (L := lm UL (j - 4)) (b := 96) (by omega : j ≤ 96)
    have t := sub_cast (tl j (lm UL (j - 4)) 96 + tp (wt UL (j - 4))) (et ET (j - 4))
    have t := mul_le_mul_of_nonneg_left t (Int.natCast_nonneg Q.S)
    zify at u
    rw [Nat.cast_add, v] at t
    push_cast at u t
    linarith
  · have a := tp_ok (∑ i ∈ range V.n, wt WL (i + 1))
    have e : ∑ i ∈ Icc 1 V.n, ((-(wt WL i : ℤ) : ℤ) : ℝ) = -((∑ i ∈ range V.n, wt WL (i + 1) : ℕ) : ℝ) := by
      have := sum_shift V.n fun i => -(wt WL i : ℤ)
      have := congrArg (Int.cast : ℤ → ℝ) this
      push_cast at this ⊢
      rw [this, sum_neg_distrib]
    rw [e]; push_cast at a ⊢; linarith
  · clear e1 f1
    have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf + nf * (Jj.b * K) := by
      rw [sum_Fs S FL 58 nf (fun i _ => (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K) mf mfe, sum_add_distrib, sum_sub_distrib]
      push_cast; simp; ring
    have e2 : ((Fs S FL 58 nf).length : ℤ) = nf := by unfold Fs; simp
    have e3 : ∑ i ∈ Icc 1 V.n, (((jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ))
        = ((∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) : ℕ) : ℤ) - 281474976710656 * (Q.S : ℕ) * V.n := by
      rw [sum_shift, sum_sub_distrib]; push_cast; simp; ring
    have e4 : ∑ j ∈ Icc 4 7, (V.q j : ℤ) * ((et ET (j - 4) : ℕ) - 140737488355328) = ((sm4 fun j => Nat.mul (qu S j) (et ET j) : ℕ) : ℤ) - 140737488355328 * ((sm4 fun j => qu S j : ℕ) : ℤ) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl, sm4_eq, sm4_eq, qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4)]
      simp only [Nat.mul_eq]
      rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      push_cast; ring
    have e5 : ((rgs S RR r).map fun A => A.amt * A.pr U (h8 V) 0).sum = ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum :=
      congrArg List.sum (List.map_congr_left fun A hA => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
        rw [pr_h8 (no1 i (List.mem_range.mp hi))])
    rw [e1, e2, e3, e4, e5]
    have hfin : Jj.o * (∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 + nf * (Jj.b * K)) + (K * Jj.B
        + (Q.S * (H * (2 * nv - (nf + 4)) + (sm4 (fun j => Nat.mul (qu S j) (et ET j)) + tp (∑ i ∈ range V.n, wt WL (i + 1))))
          + (∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) + (nv - V.n) * jub U Q.S S UL ET k)))
        < Jj.o * (70368744177664 * nf) + (Q.S * (13194139533312 * (2 * nv - (nf + 4)) + (140737488355328 * sm4 (fun j => qu S j) + 281474976710656 * (V.n + (nv - V.n))))
          + ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum) := hfin
    rw [show ((3 * k : ℕ) : ℤ) = (K : ℤ) from rfl]
    obtain ⟨t, ht'⟩ : ∃ t, t = 2 * nv - (nf + 4) := ⟨_, rfl⟩
    have t1 : (t : ℤ) = 2 * nv - 4 - nf := by omega
    have u1 : ((nv - V.n : ℕ) : ℤ) = nv - V.n := by omega
    rw [← ht'] at hfin
    rw [← t1, ← u1]
    generalize nv - V.n = u at *
    generalize ((rgs S RR r).map fun A => A.amt * A.pr U V.lab 0).sum = W at *
    generalize ∑ i ∈ range V.n, jvb U Q.S S (cnt S FL 58 nf) WL ET YS (i + 1) = W1 at *
    generalize ∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 = W2 at *
    generalize tp (∑ i ∈ range V.n, wt WL (i + 1)) = W3 at *
    generalize (sm4 fun j => Nat.mul (qu S j) (et ET j)) = W4 at *
    generalize (sm4 fun j => qu S j) = W5 at *
    generalize jub U Q.S S UL ET k = W6 at *
    zify at hfin
    push_cast at hfin ⊢
    linarith
end Tammes.Big.C.Jn
