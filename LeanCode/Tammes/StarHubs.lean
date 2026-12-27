import Tammes.StarRound

/-! # The words around a vertex of degree 8 or 9 (worker D)

`hub_round`: one vertex `h` of high degree, all others of degree 4 to 7. `hub_adj`: two vertices of degree 8 that touch; the word begins with the letter 4, the other vertex.
All hypotheses except those about the triangulation are kernel checks (Tammes/StarRoundK.lean). -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {h : Fin nv}

theorem eqL_iff : ∀ {w x : List ℕ}, eqL w x = true → w = x
  | [], [], _ => rfl
  | [], _ :: _, k => absurd k (by simp [eqL])
  | _ :: _, [], k => absurd k (by simp [eqL])
  | a :: w, b :: x, k => by
    have k : and2 (Nat.beq a b) (eqL w x) = true := k
    obtain ⟨k1, k2⟩ := and2_iff.mp k
    rw [Nat.eq_of_beq_eq_true k1, eqL_iff k2]

/-- **One word of the set**: the class has the word in its list. -/
theorem en_ok {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) {r : Rd} (rk : rdOK L r = true) {cls : List HCls} {e : En} (ok : enOK L r.psi cls e = true)
    (H : Hyp T c0 Y R g P.q P.e (mark T)) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (h8 : 7 < (T.nbr h).card)
    {D : ℕ} (hD : (T.nbr h).card = D) (nb : ∀ v ∈ T.nbr h, (T.nbr v).card ≤ 8) (out7 : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7) {c : HCls} (hc : c ∈ cls) (th : thOK r D c = true)
    (n : Wide.Counts T [c.n0, c.n1, c.n2, c.n3]) {u : Fin nv} (eh : T.edge h u) (tn : Turn (wd T h u) e.w) : ∃ x ∈ c.W, Turn (wd T h u) x := by
  -- the same for the triangulation or its mirror image
  have key : ∀ (T : Atlas nv) (R g : Fin nv → Fin nv → ℝ), T.Regular → Metric T c0 Y R g → (∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) → (∀ v, 4 ≤ (T.nbr v).card) →
      7 < (T.nbr h).card → (T.nbr h).card = D → (∀ v ∈ T.nbr h, (T.nbr v).card ≤ 8) → (∀ v ∈ Ou T h, (T.nbr v).card ≤ 7) → Wide.Counts T [c.n0, c.n1, c.n2, c.n3] →
      ∀ u, T.edge h u → Word T h u e.w → ∃ x ∈ c.W, e.w = x := by
    intro T R g rg M cl d4 h8 hD nb out7 n u eh wd'
    have w5 : ∀ a ∈ e.w, a < 5 := fun a ha => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
      have := wd'.2 i hi
      rw [List.getD_eq_getElem _ _ hi] at this
      have := nb _ (mem_nbr.mpr (lk_edge rg eh i)); omega
    have ge := rd_ge G H.c1 rk rg M H.s cl eh d4 h8 wd' w5 out7 hD n th
    obtain ⟨⟨f0, f1, f2, f3⟩, cn⟩ := out_cnt rg eh d4 h8 wd' n out7
    unfold enOK at ok
    simp only [fast_force] at ok
    obtain ⟨k1, k2⟩ := and2_iff.mp ok
    have k := allL_iff.mp k2 c hc
    rcases or2_iff.mp k with k | k
    · have k : c.B < cyS r.psi (hd e.w) (tl e.w) (hd e.w) := Nat.le_of_ble_eq_true k
      omega
    rcases or2_iff.mp k with k | k
    · exfalso
      rcases or2_iff.mp k with k | k <;> rcases or2_iff.mp k with k | k
      · have k : c.n0 < _ := Nat.le_of_ble_eq_true k
        omega
      · have k : c.n1 < _ := Nat.le_of_ble_eq_true k
        omega
      · have k : c.n2 < _ := Nat.le_of_ble_eq_true k
        omega
      · have k : c.n3 < _ := Nat.le_of_ble_eq_true k
        omega
    rcases or2_iff.mp k with k | k
    · exfalso
      obtain ⟨w, hw, k⟩ := exL_iff k
      obtain ⟨a, b⟩ := and2_iff.mp (allL_iff.mp k1 w hw)
      have a := eqL_iff a
      rw [a] at wd'
      refine out_false' G H.c1 b rg M H.s cl eh wd' (c := [c.n0 - cnt (one4 0) e.w, c.n1 - cnt (one4 1) e.w, c.n2 - cnt (one4 2) e.w, c.n3 - cnt (one4 3) e.w, 0]) (by rw [← a]; exact k)
        (fun v hv => ⟨d4 v, (out7 v hv).trans (by norm_num)⟩) cn
    · obtain ⟨x, hx, k⟩ := exL_iff k
      exact ⟨x, hx, eqL_iff k⟩
  have fin : ∃ x ∈ c.W, e.w = x := by
    rcases turn_word H.r d4 eh tn with ⟨u', e', z⟩ | ⟨u', e', z⟩
    · exact key T R g H.r H.M cl d4 h8 hD nb out7 n u' e' z
    · exact key (Wide.flip T) _ _ H.flip.r H.flip.M (Clq.flip H.r cl) d4 h8 hD nb out7 n u' e' z
  obtain ⟨x, hx, q⟩ := fin
  exact ⟨x, hx, q ▸ tn⟩

/-- the classes are complete -/
theorem cls_ex {S : HSet} {cls : List HCls} (kA : clsAll S cls = true) {a b c d : ℕ} (n1 : a + b + c + d + 1 = S.N) (n2 : 4 * a + 5 * b + 6 * c + 7 * d + S.D + 12 = 6 * S.N) :
    ∃ k ∈ cls, k.n0 = a ∧ k.n1 = b ∧ k.n2 = c ∧ k.n3 = d := by
  have k := all_iff.mp (all_iff.mp kA a (by omega)) d (by omega)
  simp only [fast_force] at k
  have x1 : Nat.sub (Nat.add (Nat.add S.D 6) d) (Nat.mul 2 a) = b := by show S.D + 6 + d - 2 * a = _; omega
  rw [x1] at k
  rcases or2_iff.mp k with k | k
  · have k : S.D + 6 + d < 2 * a := Nat.le_of_ble_eq_true k
    omega
  rcases or2_iff.mp k with k | k
  · have k : S.N ≤ a + b + d := Nat.le_of_ble_eq_true k
    omega
  obtain ⟨e, he, k⟩ := exL_iff k
  simp only [and2_iff] at k
  obtain ⟨⟨k0, k1⟩, k2, k3⟩ := k
  have k2 : e.n2 = S.N - 1 - (a + b + d) := Nat.eq_of_beq_eq_true k2
  exact ⟨e, he, Nat.eq_of_beq_eq_true k0, Nat.eq_of_beq_eq_true k1, by omega, Nat.eq_of_beq_eq_true k3⟩

/-- the numbers of the vertices of degree 4 to 7, when the vertices outside `A` have larger degrees -/
theorem num_ex {A : Finset (Fin nv)} (hi : ∀ v ∉ A, 7 < (T.nbr v).card) (rA : ∀ v ∈ A, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    ∃ a b c d : ℕ, Wide.Counts T [a, b, c, d] ∧ a + b + c + d = A.card ∧ 4 * a + 5 * b + 6 * c + 7 * d = ∑ v ∈ A, (T.nbr v).card := by
  let num : ℕ → ℕ := fun j => (univ.filter fun v => (T.nbr v).card = j + 4).card
  have n : Wide.Counts T [num 0, num 1, num 2, num 3] := by
    intro k h1 h2
    obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals rfl
  have so (f : ℕ → ℕ) : ∑ v ∈ A, f (cd T v) = tot f (num 0) (num 1) (num 2) (num 3) := sum_set hi rA n f
  refine ⟨_, _, _, _, n, ?_, ?_⟩
  · have a := so fun _ => 1
    rw [sum_const, smul_eq_mul, mul_one] at a
    have b : tot (fun _ => 1) (num 0) (num 1) (num 2) (num 3) = num 0 * 1 + num 1 * 1 + (num 2 * 1 + num 3 * 1) := rfl
    omega
  · have a : ∑ v ∈ A, (cd T v + 4) = _ := so fun c => c + 4
    have b : tot (fun c => c + 4) (num 0) (num 1) (num 2) (num 3) = num 0 * 4 + num 1 * 5 + (num 2 * 6 + num 3 * 7) := rfl
    have e : ∑ v ∈ A, (T.nbr v).card = ∑ v ∈ A, (cd T v + 4) := sum_congr rfl fun v hv => by have := rA v hv; unfold cd; omega
    omega

/-- **One vertex of high degree**, all others of degree 4 to 7: the word around it is one of the words of its class. -/
theorem hub_round {m : ℕ} {l : List ℕ} {S : HSet} {r : Rd} {cls : List HCls} {E : List (List En)} {R0 R1 R2 R3 : List (List ℕ)} (G : Good c0 m l P.L)
    (H : Hyp T c0 Y R g P.q P.e (mark T)) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (hN : S.N = nv) (hD : (T.nbr h).card = S.D) (D8 : 7 < S.D) (reg : ∀ v, v ≠ h → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (rk : rdOK P.L r = true) (kA : clsAll S cls = true) (kT : allL (thOK r S.D) cls = true) (kE : ∀ l ∈ E, allL (enOK P.L r.psi cls) l = true)
    (b0 : bnd r.psi 0 R0 = true ∧ R0.length + 1 = S.D) (b1 : bnd r.psi 1 R1 = true ∧ R1.length + 1 = S.D) (b2 : bnd r.psi 2 R2 = true ∧ R2.length + 1 = S.D)
    (b3 : bnd r.psi 3 R3 = true ∧ R3.length + 1 = S.D) (kG : setC S.D E (fun m => allL (goC r.psi m R0 R1 R2 R3) cls) = true) :
    ∃ c ∈ cls, Wide.Counts T [c.n0, c.n1, c.n2, c.n3] ∧ ∃ u, T.edge h u ∧ ∃ x ∈ c.W, Turn (wd T h u) x := by
  have rg := H.r
  have h8 : 7 < (T.nbr h).card := by rw [hD]; exact D8
  have d4 (v) : 4 ≤ (T.nbr v).card := by
    by_cases q : v = h
    · rw [q]; omega
    · exact (reg v q).1
  have mA {v : Fin nv} : v ∈ univ.erase h ↔ v ≠ h := by simp
  obtain ⟨n0, n1, n2', n3, n, s1, s2⟩ := num_ex (T := T) (A := univ.erase h) (fun v hv => by rw [not_not.mp (mA.not.mp hv)]; exact h8) fun v hv => reg v (mA.mp hv)
  rw [card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin] at s1
  rw [← add_sum_erase _ _ (mem_univ h), ← s2, hD] at dg
  have n0' : 0 < nv := Fin.pos h
  obtain ⟨c, hc, rfl, rfl, rfl, rfl⟩ := cls_ex kA (a := n0) (b := n1) (c := n2') (d := n3) (by omega) (by omega)
  refine ⟨c, hc, n, ?_⟩
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr h).card by omega)
  have e := mem_nbr.mp hu
  have out7 : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7 := fun v hv => (reg v (mem_filter.mp hv).2.1).2
  have z4 : ∀ a ∈ wd T h u, a < 4 := by
    intro a ha
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := reg _ (rg.ne (lk_edge rg e i)).symm
    unfold cd; omega
  have w := wd_word d4 (rfl : wd T h u = wd T h u)
  have th := allL_iff.mp kT c hc
  have ge := rd_ge G H.c1 rk rg H.M H.s cl e d4 h8 w (fun a ha => (z4 a ha).trans (by norm_num)) out7 hD n th
  obtain ⟨⟨f0, f1, f2, f3⟩, -⟩ := out_cnt rg e d4 h8 w n out7
  obtain ⟨M, k, hM⟩ := setC_ok (by omega) kG
  have bit := goC_ok b0 b1 b2 b3 (allL_iff.mp k c hc) (by rw [wd_len, hD]) z4 f0 f1 f2 f3 ge
  obtain ⟨l', hl, en, he, tn⟩ := hM _ (by rw [wd_len, hD]) z4 bit
  exact ⟨u, e, en_ok (P := P) G rk (allL_iff.mp (kE l' hl) en he) H cl d4 h8 hD (fun v hv => (reg v (rg.ne (mem_nbr.mp hv)).symm).2.trans (by norm_num)) out7 hc th n e tn⟩

/-- **Two vertices of degree 8 that touch**, all others of degree 4 to 7: the word around the first one is one of the words of its class. -/
theorem hub_adj {m : ℕ} {l : List ℕ} {N : ℕ} {r : Rd} {cls : List HCls} {E : List (List En)} {Rs' : List (List ℕ)} (G : Good c0 m l P.L)
    (H : Hyp T c0 Y R g P.q P.e (mark T)) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * nv)
    (hN : N + 1 = nv) (hD : (T.nbr h).card = 8) {z : Fin nv} (hz : T.edge h z) (z8 : (T.nbr z).card = 8) (reg : ∀ v, v ≠ h → v ≠ z → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7)
    (rk : rdOK P.L r = true) (kA : clsAll ⟨N, 10, 0, 0, 0, 0⟩ cls = true) (kT : allL (thOK r 8) cls = true) (kE : ∀ l ∈ E, allL (enOK P.L r.psi cls) l = true)
    (b : bnd r.psi 4 Rs' = true ∧ Rs'.length = 7) (kG : setA 7 E 0 (fun m => allL (goA r.psi m Rs') cls) = true) :
    ∃ c ∈ cls, Wide.Counts T [c.n0, c.n1, c.n2, c.n3] ∧ ∃ u, T.edge h u ∧ ∃ x ∈ c.W, Turn (wd T h u) x := by
  have rg := H.r
  have h8 : 7 < (T.nbr h).card := by rw [hD]; norm_num
  have zh : z ≠ h := (rg.ne hz).symm
  have d4 (v) : 4 ≤ (T.nbr v).card := by
    by_cases q : v = h
    · rw [q]; omega
    by_cases q' : v = z
    · rw [q', z8]; norm_num
    · exact (reg v q q').1
  have mA {v : Fin nv} : v ∈ (univ.erase h).erase z ↔ v ≠ h ∧ v ≠ z := by simp only [mem_erase, mem_univ, and_true]; tauto
  have zm : z ∈ (univ : Finset (Fin nv)).erase h := mem_erase.mpr ⟨zh, mem_univ _⟩
  obtain ⟨n0, n1, n2', n3, n, s1, s2⟩ := num_ex (T := T) (A := (univ.erase h).erase z) (fun v hv => by
    by_cases q : v = h
    · rw [q]; exact h8
    by_cases q' : v = z
    · rw [q', z8]; norm_num
    · exact absurd (mA.mpr ⟨q, q'⟩) hv) fun v hv => reg v (mA.mp hv).1 (mA.mp hv).2
  rw [card_erase_of_mem zm, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin] at s1
  rw [← add_sum_erase _ _ (mem_univ h), ← add_sum_erase _ _ zm, ← s2, hD, z8] at dg
  have n0' : 0 < nv := Fin.pos h
  obtain ⟨c, hc, rfl, rfl, rfl, rfl⟩ := cls_ex kA (a := n0) (b := n1) (c := n2') (d := n3) (show _ + 1 = N by omega) (show _ + 10 + 12 = 6 * N by omega)
  refine ⟨c, hc, n, z, hz, ?_⟩
  have out7 : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7 := fun v hv => (reg v (mem_filter.mp hv).2.1 fun q => (mem_filter.mp hv).2.2 (q ▸ hz)).2
  have nb8 : ∀ v ∈ T.nbr h, (T.nbr v).card ≤ 8 := fun v hv => by
    by_cases q' : v = z
    · rw [q', z8]
    · exact (reg v (rg.ne (mem_nbr.mp hv)).symm q').2.trans (by norm_num)
  have w := wd_word d4 (rfl : wd T h z = wd T h z)
  -- the word begins with the other vertex of degree 8
  obtain ⟨t, wt, t4⟩ : ∃ t, wd T h z = 4 :: t ∧ ∀ a ∈ t, a < 4 := by
    refine ⟨(List.range 7).map fun i => cd T (lk T h z (i + 1)), ?_, fun a ha => ?_⟩
    · unfold wd
      rw [hD, show (8 : ℕ) = 7 + 1 from rfl, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ List.cons ?_ rfl
      show (T.nbr z).card - 4 = 4
      rw [z8]
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      have hi := List.mem_range.mp hi
      have e := lk_edge rg hz (i + 1)
      have ne : lk T h z (i + 1) ≠ z := fun q => by
        have := lk_inj rg hz (i := i + 1) (j := 0) (by omega) (by omega) q
        omega
      have := reg _ (rg.ne e).symm ne
      unfold cd; omega
  have tl' : t.length = 7 := by have := wd_len (T := T) h z; rw [wt, hD, List.length_cons] at this; omega
  have th := allL_iff.mp kT c hc
  have ge := rd_ge G H.c1 rk rg H.M H.s cl hz d4 h8 w (fun a ha => by
    rw [wt] at ha
    rcases List.mem_cons.mp ha with q | q
    · omega
    · exact (t4 a q).trans (by norm_num)) out7 hD n th
  obtain ⟨⟨f0, f1, f2, f3⟩, -⟩ := out_cnt rg hz d4 h8 w n out7
  rw [wt] at ge f0 f1 f2 f3
  obtain ⟨M, k, hM⟩ := setA_ok kG
  have bit := goA_ok b.1 (allL_iff.mp k c hc) (by rw [tl', b.2]) t4 f0 f1 f2 f3 ge
  rcases hM _ bit with q | ⟨l', hl, en, he, t', ew, ln, t4', q⟩
  · exact absurd q (by simp)
  have tn : Turn (wd T h z) en.w := by
    rw [wt, ew]
    rcases q with q | q
    · rw [cod_inj (by rw [tl', ln]) t4 t4' q]
      exact ⟨0, Or.inl (by simp)⟩
    · rw [cod_inj (by rw [tl', List.length_reverse, ln]) t4 (fun a ha => t4' a (List.mem_reverse.mp ha)) q]
      refine ⟨t'.reverse.length, Or.inr ?_⟩
      rw [List.reverse_cons, List.rotate_append_length_eq]; rfl
  exact en_ok (P := P) G rk (allL_iff.mp (kE l' hl) en he) H cl d4 h8 hD nb8 out7 hc th n hz tn
end Tammes.Star
#print axioms Tammes.Star.hub_round
#print axioms Tammes.Star.hub_adj
