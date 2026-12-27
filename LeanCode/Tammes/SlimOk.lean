import Tammes.SlimF5

/-! # The kernel check JOINT with all known faces at once is sound (worker A)

`jointS_ok`: the statement of `Tammes.Big.C.Jn.joint_ok` (Tammes/JointOk.lean, worker E) for `jointS` of Tammes/SlimK.lean. The proof is that of worker E; only the part for the known faces is new
(`Sl.faces_ok`), and the order of the faces is not used, only that no face occurs twice (`part_ok'`). -/

set_option maxRecDepth 100000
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

section part
variable {S FL st nf : ℕ} {b' : List (ℕ × ℕ)}
theorem fac_inj' (h : ∀ i < nf, ∀ j < nf, cd FL st i = cd FL st j → i = j) {i j : ℕ} (hi : i < nf) (hj : j < nf) (e : fac S FL st i = fac S FL st j) : i = j := by
  have e1 : cd FL st i % 32 = cd FL st j % 32 := congrArg Prod.fst e
  have e2 : cd FL st i / 32 = cd FL st j / 32 := congrArg (fun p => p.2.1) e
  exact h i hi j hj (by omega)
theorem fac_ok' (E : Enc S V) (R : Wide.Map T V b' φ) (h : ∀ i < nf, (fac S FL st i).1 < (fac S FL st i).2.1 ∧ (fac S FL st i).1 < (fac S FL st i).2.2) {f : ℕ × ℕ × ℕ} (hf : f ∈ Fs S FL st nf) :
    f.1 < f.2.1 ∧ f.1 < f.2.2 ∧ f.2.2 = V.τ f.1 f.2.1 ∧ f.2.2 ≠ 0 ∧ V.id f.1 ∧ V.id f.2.1 ∧ V.id f.2.2 := by
  obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf
  obtain ⟨a, c⟩ := h i hi
  have l := cd_lt FL st i
  have e : (fac S FL st i).2.2 = V.τ (fac S FL st i).1 (fac S FL st i).2.1 := by
    have : 0 < (fac S FL st i).2.1 := by omega
    exact th_ok E (show cd FL st i % 32 ≤ 31 by omega) this (show cd FL st i / 32 ≤ 31 by omega)
  have nz : (fac S FL st i).2.2 ≠ 0 := by omega
  have d := R.dom _ _ (e ▸ nz)
  exact ⟨a, c, e, nz, d.1, d.2.1, e ▸ d.2.2⟩

/-- **A state of the search is a known part of the triangulation.** -/
theorem part_ok' {P0 : ℕ → Prop} (E : Enc S V) (R : Wide.Real T s V b P0 Hs φ) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) 
    (h : ∀ i < nf, (fac S FL st i).1 < (fac S FL st i).2.1 ∧ (fac S FL st i).1 < (fac S FL st i).2.2) (h' : ∀ i < nf, ∀ j < nf, cd FL st i = cd FL st j → i = j) :
    Part T V.n φ (Fs S FL st nf) V.lab V.q := by
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  refine ⟨fun x y a b c d => R.map.inj x y ⟨a, b⟩ ⟨c, d⟩, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun i i1 i2 h0 => ?_, reg, fun j j4 j7 => ?_⟩
  · refine List.Nodup.map_on (fun i hi j hj e => ?_) List.nodup_range
    have hi := List.mem_range.mp hi
    have hj := List.mem_range.mp hj
    have e1 : cd FL st i % 32 = cd FL st j % 32 := congrArg Prod.fst e
    have e2 : cd FL st i / 32 = cd FL st j / 32 := congrArg (fun p => p.2.1) e
    exact h' i hi j hj (by omega)
  · have := fac_ok' E R.map h hf; exact ⟨this.1, this.2.1⟩
  · obtain ⟨-, -, -, -, a, b, c⟩ := fac_ok' E R.map h hf; exact ⟨a.1, b.2, c.2⟩
  · obtain ⟨-, -, e, nz, a, b, c⟩ := fac_ok' E R.map h hf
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
  · rw [← dgT, ← R.lab i ⟨i1, i2⟩ h0]
  · have q := R.q j j4 j7
    have n : Wide.num T j = (univ.filter fun v => (T.nbr v).card = j).card := by unfold Wide.num; simp only [dgT]
    rw [n] at q
    have im : ((Icc 1 V.n).filter (V.lab · = j)).card = (((Icc 1 V.n).filter (V.lab · = j)).image φ).card := (card_image_of_injOn fun x hx y hy e => by
      have hx := mem_Icc.mp (mem_filter.mp hx).1
      have hy := mem_Icc.mp (mem_filter.mp hy).1
      exact R.map.inj x y hx hy e).symm
    have sp : (univ.filter fun v => (T.nbr v).card = j) = (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ V.lab v) ∪ ((Icc 1 V.n).filter (V.lab · = j)).image φ := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, mem_Icc]
      constructor
      · intro hv
        by_cases c : Cut.Free V.n φ V.lab v
        · exact Or.inl ⟨hv, c⟩
        · unfold Cut.Free at c
          push Not at c
          obtain ⟨i, i1, i2, i3, i4⟩ := c
          exact Or.inr ⟨i, ⟨⟨i1, i2⟩, by rw [R.lab i ⟨i1, i2⟩ i3, dgT, i4, hv]⟩, i4⟩
      · rintro (h | ⟨i, ⟨⟨i1, i2⟩, i3⟩, i4⟩)
        · exact h.1
        · rw [← i4, ← dgT, ← R.lab i ⟨i1, i2⟩ (by omega), i3]
    have dj : Disjoint (univ.filter fun v => (T.nbr v).card = j ∧ Cut.Free V.n φ V.lab v) (((Icc 1 V.n).filter (V.lab · = j)).image φ) := by
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨i, hi, e⟩ := mem_image.mp hv'
      obtain ⟨hi, k⟩ := mem_filter.mp hi
      have hi := mem_Icc.mp hi
      exact (mem_filter.mp hv).2.2 i hi.1 hi.2 (by omega) e
    rw [sp, card_union_of_disjoint dj, ← im] at q
    omega
end part

variable {nf FL WL UL ET LN CC H EN YS m k : ℕ} {G : Gr} {Jj : Jc} {c0 : ℝ} {l : List ℕ} {J : List Nd} {Q : Pm} {U : Vl} {Y : Fin nv → Tammes.V} {Rr g : Fin nv → Fin nv → ℝ}

theorem jointS_ok {gl : ℕ} (g3 : 3 ≤ gl) {B : List (List ℕ)} {T0 : List Sl.T8} (hBl : B.flatten = l) (hL0 : ∀ L ∈ B, L.length ≤ gl) (hR : T0.length = B.length)
    (JS : Jj.S ≤ 1048576) (Jq : Jj.q ≤ 1048576) (Jb : Jj.b ≤ 2 ^ 60) (O : GrOk G c0 m l J) (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (ht : T.Sphere) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (Hy : Hyp T c0 Y Rr g Q.q Q.e (Star.mark T)) (h0 : 0 ≤ c0) (e0 : Q.e = 0)
    (hp : ∀ x u, T.edge x u → 0 ≤ pcI T c0 Rr g Q (fun _ => False) x u) (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (Pk : POk U T c0 Rr g Q)
    (oS : Q.S = Jj.o * Jj.S) (oq : Q.q = Jj.o * Jj.q) (ob : Q.b = Jj.o * Jj.b) (hB : ds T (pc T c0 Rr g Q) ≤ 3 * Jj.B) {R s : ℕ}
    (h : Sl.jointS gl (Sl.core (Sl.tabs m B) T0) Sl.Q U Jj G nv S nf FL R EN WL UL ET s LN CC H k YS r RR = true) : False := by
  have n31 := E.n28
  have rg := ht.toRegular
  unfold Sl.jointS at h
  rw [force_eq, nn_ok E] at h
  obtain ⟨r8, h⟩ := an_iff.mp h
  obtain ⟨hr, h⟩ := an_iff.mp h
  obtain ⟨hn, h⟩ := an_iff.mp h
  obtain ⟨km, h⟩ := an_iff.mp h
  have r8 : r ≤ 8 := ble_iff.mp r8
  have hn : nf + 4 ≤ 2 * nv := ble_iff.mp hn
  have km : k ≤ 65535 := ble_iff.mp km
  have good : ∀ i < r, (rr S RR i).Good T V.n φ V.lab := fun i hi => rng_good E Re (all_iff.mp hr i hi)
  have g32 : ∀ i < r, ∀ y ∈ (rr S RR i).marks, y < 32 := fun i hi => good_lt n31 (good i hi)
  simp only [force_eq] at h
  have hi : Nat.shiftLeft G.one 47 = pk J fun _ => 2 ^ 47 := by
    rw [O.one]; show (pk J fun _ => 1) <<< 47 = _; rw [Nat.shiftLeft_eq, mul_comm, pk_one]
  have k0 : Nat.add G.a.AL G.b.AL = kk J (fun x => x.2.1) fun x => x.2.2 := by rw [O.a.AL, O.b.AL]; exact pk_add
  have k1 : Nat.add G.b.AL G.c.AL = kk J (fun x => x.2.2) fun x => m - x.2.1 - x.2.2 := by rw [O.b.AL, O.c.AL]; exact pk_add
  have k2 : Nat.add G.c.AL G.a.AL = kk J (fun x => m - x.2.1 - x.2.2) fun x => x.2.1 := by rw [O.c.AL, O.a.AL]; exact pk_add
  rw [hi, k0, k1, k2] at h
  obtain ⟨o1, o2, h, EM, F1⟩ := Sl.faces_ok (K := Nat.mul 3 k) g3 O.sl hBl hL0 hR JS Jq Jb r8 (show 3 * k ≤ 262144 by omega) g32 h
  obtain ⟨hout, h⟩ := an_iff.mp h
  obtain ⟨hu, h⟩ := an_iff.mp h
  obtain ⟨hv, h⟩ := an_iff.mp h
  obtain ⟨hl, h⟩ := an_iff.mp h
  have hfin := blt_iff.mp h
  rw [sm_eq, sm_eq] at hfin
  have P := part_ok' E Re reg o1 o2
  have hnN : V.n ≤ nv := P.le
  obtain ⟨cc, hL, cn, hO⟩ := out_ok O hout
  have dgT : ∀ v, Wide.deg T v = (T.nbr v).card := fun v => min_eq_left (reg v).2
  -- the rings
  have rle := fun {x : ℕ} (hx : x < 32) => rl_eq r8 g32 hx
  rw [rpr_eq E good] at hfin
  set RL := rlm S RR r with hRL
  let K := 3 * k
  have hK : Nat.mul 3 k = K := rfl
  rw [hK] at F1 hfin
  -- the loads
  have F0 : ∀ i < nf, fl YS RL (fac S FL 58 i).1 (fac S FL 58 i).2.1 (fac S FL 58 i).2.2 = ldF (ya YS) (rgs S RR r) (fac S FL 58 i) := fun i hi => by
    have a := P.lab _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    have b := P.lt _ (mem_Fs.mpr ⟨i, hi, rfl⟩)
    unfold fl ldF
    rw [rle (by omega), rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, lor_ok, su_ok r8]
    simp only [Nat.add_eq]; ring
  let mf : ℕ × ℕ × ℕ → ℤ := fun f => if h : ∃ i, i < nf ∧ fac S FL 58 i = f then (fd FL (Nat.add (Nat.mul 58 h.choose) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K else 0
  have mfe : ∀ i < nf, mf (fac S FL 58 i) = (fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) - 70368744177664 + Jj.b * K := fun i hi => by
    have h : ∃ j, j < nf ∧ fac S FL 58 j = fac S FL 58 i := ⟨i, hi, rfl⟩
    have e : h.choose = i := fac_inj' o2 h.choose_spec.1 hi h.choose_spec.2
    simp only [mf, dif_pos h, e]
  have bits : ∀ {x y : ℕ}, x ≤ 31 → y ≤ 31 → (bit (drt S FL 58 nf) (Nat.add (Nat.mul 32 x) y) = true ↔ (x, y) ∈ (Fs S FL 58 nf).flatMap dl) := fun hx hy => drt_ok E P hx hy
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
      rw [rle (by omega), rle (by omega), show ∀ a b : ℕ, Nat.lor a b = a ||| b from fun _ _ => rfl, lor_ok, su_ok r8]; rfl
    · rw [if_neg fun h => c (c'.mp h), if_neg c]
  have pos : ∀ {x y : ℕ}, (x, y) ∈ (Fs S FL 58 nf).flatMap dl → x < y → NN (ef (drt S FL 58 nf) EM CC x y) := fun {x y} hp xy => by
    obtain ⟨f, hf', k⟩ := List.mem_flatMap.mp hp
    obtain ⟨i, hi, rfl⟩ := mem_Fs.mp hf'
    have o : (fac S FL 58 i).1 < (fac S FL 58 i).2.1 ∧ (fac S FL 58 i).1 < (fac S FL 58 i).2.2 := o1 i hi
    simp only [dl, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at k
    rcases k with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (F1 i hi).1
    · exact (F1 i hi).2.1 xy
    · omega
  have fcv : ∀ x, 1 ≤ x → x ≤ V.n → bt (cnt S FL 58 nf) x = fc (Fs S FL 58 nf) x := fun x x1 x2 => cnt_ok E P rg x1 x2
  have VO := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => vok_ok (G := G) (LN := LN) (s := s) (WL := WL) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
    (by have := all_iff.mp hv (x - 1) (by omega); rwa [show Nat.add (x - 1) 1 = x from Nat.sub_add_cancel x1] at this)
  have VB := fun x (x1 : 1 ≤ x) (x2 : x ≤ V.n) => jvb_ok (U := U) (S0 := Q.S) (WL := WL) (ET := ET) (YS := YS) (dg_ok E x1 (by omega)) (fcv x x1 x2) (kn_ok E x1 x2)
  have quv : ∀ j, 4 ≤ j → j ≤ 7 → qu S (j - 4) = V.q j := fun j j4 j7 => by rw [qu_ok E (by omega), Nat.sub_add_cancel j4]
  rw [show Nat.mul Jj.o Jj.S = Q.S from oS.symm] at hfin
  refine Cut.joint P Hy h0 e0 hp clq Pk hB O.cov O.m0 deg (lo := V.kn) (fun i i1 i2 _ => dgT (φ i) ▸ Re.kn_le ht ⟨i1, i2⟩) oS oq ob (rg := rgs S RR r) (fun A hA => ?_) (k := k) (ys := ya YS)
    (fun i i1 i2 no => ?_) cn (e := ef (drt S FL 58 nf) EM CC) (fun x y hx hy => ?_) (fun x y hx hy => ?_) (w := fun v => -(wt WL v : ℤ)) (mx := mf) (fun f hf' j hj i0 i1 i2 hi => ?_)
    (co := cor0 LN s l) (lam := fun v => (lm WL v : ℕ) - 4398046511104)
    (fun i i1 i2 no => ?_) (wu := fun j => -(wt UL (j - 4) : ℤ)) (lu := fun j => (lm UL (j - 4) : ℕ) - 4398046511104) (fun nN j j4 j7 q0 => ?_)
    (Hh := H - 13194139533312) hO (b := fun i => (jvb U Q.S S (cnt S FL 58 nf) WL ET YS i : ℕ) - 281474976710656 * (Q.S : ℕ)) (eta := fun j => (et ET (j - 4) : ℕ) - 140737488355328)
    (fun i i1 i2 li => ?_) (fun i i1 i2 li j j4 j7 q0 kj => ?_) (U := (jub U Q.S S UL ET k : ℕ) - 281474976710656 * (Q.S : ℕ)) (pu := fun j => -(tp (wt UL (j - 4)) : ℤ)) (fun nN j j4 j7 q0 => ⟨?_, ?_⟩)
    (pn := -(tp (∑ i ∈ range V.n, wt WL (i + 1)) : ℤ)) ?_ ?_
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hA
    exact ⟨good i (List.mem_range.mp hi), trivial⟩
  · have k := all_iff.mp hl (i - 1) (by omega)
    rw [show Nat.add (i - 1) 1 = i from Nat.sub_add_cancel i1] at k
    rcases oor_iff.mp k with k | k
    · exact absurd ((cl_ok E P rg i1 i2).mp k) no
    · have k := ble_iff.mp k
      rwa [rle (by omega), su_ok r8] at k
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
  · rcases VO i i1 i2 with k | k
    · exact absurd k no
    · exact slot_ok O hL k.1
  · refine slot_ok O hL ?_
    rcases oor_iff.mp hu with k | k
    · have := ble_iff.mp k; omega
    · rcases oor_iff.mp (four_iff.mp k (j - 4) (by omega)) with k | k
      · exact absurd ((quv j j4 j7).symm.trans (beq_iff.mp k)) q0
      · exact k
  · have fl : fc (Fs S FL 58 nf) i ≤ V.lab i := by
      rcases VO i i1 i2 with k | k
      · exact k.2.le
      · exact k.2.1 li
    have l7 := lab_le E i1 (by omega : i ≤ 31)
    have v := tl_val (L := lm WL i) (b := 64) (by omega : V.lab i - fc (Fs S FL 58 nf) i ≤ 64)
    have u := (VB i i1 i2).1 li
    zify at u
    rw [v] at u
    push_cast [Nat.cast_sub fl] at u
    linarith
  · have q0' : qu S (j - 4) ≠ 0 := by rw [quv j j4 j7]; exact q0
    have fl : fc (Fs S FL 58 nf) i ≤ j := by
      rcases VO i i1 i2 with k | k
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
  · have e1 : ((Fs S FL 58 nf).map mf).sum = ((∑ i ∈ range nf, fd FL (Nat.add (Nat.mul 58 i) 10) 281474976710655 : ℕ) : ℤ) - 70368744177664 * nf + nf * (Jj.b * K) := by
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
    rw [e1, e2, e3, e4]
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
