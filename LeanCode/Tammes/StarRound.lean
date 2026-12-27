import Tammes.StarRoundK
import Tammes.StarGate

/-! # The words around a vertex of high degree (worker D)

`hub_round`: one vertex `h` of high degree, all others of degree 4 to 7. `hub_adj`: two vertices of degree 8 that touch. The kernel check is described in Tammes/StarRoundK.lean. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {h : Fin nv}

/-! ### One row for all words -/
/-- the numbers of the first step for the word `w`, as functions of the place -/
def rdP (r : Rd) (w : ℕ → ℕ) (D : ℕ) : OutP := ⟨r.m0, fun i => nth r.mu (w i), nth r.me, fun i => nth r.W (w i), fun i => n2 r.Z (w i) (w ((i + 1) % D)), fun i _ => nth r.U (w i), r.x,
  fun i => (n2 r.MC (w i) (w ((i + 1) % D)) : ℤ) - 1099511627776, fun i => (n2 r.MO (w i) (w ((i + 1) % D)) : ℤ) - 1099511627776, fun i _ => (nth r.MF (w i) : ℤ) - 1099511627776, fun c => nth r.q c⟩

theorem rd_ok {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) {r : Rd} (h : rdOK L r = true) {w : ℕ → ℕ} {D : ℕ} (hw : ∀ i < D, w i < 5) : OutOK c0 (rdP r w D) D 2 w := by
  unfold rdOK at h
  simp only [and2_iff] at h
  obtain ⟨⟨sy, ex⟩, F, fn⟩ := h
  have sy : ∀ a < 3, ∀ b < 3, r.x a b = r.x b a ∧ r.x a b < 4294967296 := fun a ha b hb => by
    have := all_iff.mp (all_iff.mp sy a ha) b hb
    obtain ⟨s1, s2⟩ := and2_iff.mp this
    exact ⟨Nat.eq_of_beq_eq_true s1, Nat.le_of_ble_eq_true s2⟩
  have F (i) (hi : i < D) : rdFace L r (w i) (w ((i + 1) % D)) = true := (and2_iff.mp (all_iff.mp (all_iff.mp F _ (hw i hi)) _ (hw _ (Nat.mod_lt _ (by omega))))).1
  simp only [rdFace, fast_force, and2_iff] at F
  constructor
  · intro i hi
    have := fq_ok G (F i hi).1
    rwa [Nat.cast_zero, sub_zero] at this
  · intro i hi c hc
    have := all_iff.mp (F i hi).2 c hc
    exact fq_ok G this
  · intro i hi t _ a ha b hb _
    have := all_iff.mp fn _ (hw i hi)
    simp only [rdFan, fast_force] at this
    have := fq_ok G (all_iff.mp (all_iff.mp this a ha) b hb)
    rwa [show ((Nat.add (nth r.q a) (nth r.q b) : ℕ) : ℤ) = (nth r.q a : ℤ) + nth r.q b from Nat.cast_add _ _] at this
  · have S : ∀ a b c, (a < 2 ∧ b < 2 ∧ c < 2) → TB3 c0 (nth r.me a + nth r.me b) (r.x a b) (nth r.me b + nth r.me c) (r.x b c) (nth r.me c + nth r.me a) (r.x c a)
        (-((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c))) := by
      refine sorted3 (P := fun a b c => (a < 2 ∧ b < 2 ∧ c < 2) → TB3 c0 (nth r.me a + nth r.me b) (r.x a b) (nth r.me b + nth r.me c) (r.x b c) (nth r.me c + nth r.me a)
        (r.x c a) (-((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)))) ?_ ?_ ?_
      · intro a b c h ⟨h1, h2, h3⟩
        have := (h ⟨h3, h1, h2⟩).rot
        rwa [show -((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)) = -((nth r.q b : ℤ) + ((nth r.q c : ℤ) + nth r.q a)) by ring] at this
      · intro a b c h ⟨h1, h2, h3⟩
        have := (h ⟨h3, h2, h1⟩).swap.rot
        rw [(sy c (by omega) b (by omega)).1, (sy b (by omega) a (by omega)).1, (sy a (by omega) c (by omega)).1, add_comm (nth r.me c) (nth r.me b), add_comm (nth r.me b) (nth r.me a), add_comm (nth r.me a) (nth r.me c)]
        rwa [show -((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)) = -((nth r.q c : ℤ) + ((nth r.q b : ℤ) + nth r.q a)) by ring] at this
      · intro a b c ab bc ⟨h1, h2, h3⟩
        unfold rdExt at ex
        have := all_iff.mp (all_iff.mp (all_iff.mp ex a h1) b h2) c h3
        try simp only [fast_force] at this
        rcases or2_iff.mp this with q | q
        · rcases or2_iff.mp q with q | q
          · have : b < a := Nat.le_of_ble_eq_true q
            omega
          · have : c < b := Nat.le_of_ble_eq_true q
            omega
        have := fq_ok G q
        rwa [show ((1099511627776 : ℕ) : ℤ) - 1099511627776 - ((Nat.add (nth r.q a) (Nat.add (nth r.q b) (nth r.q c)) : ℕ) : ℤ) = -((nth r.q a : ℤ) + ((nth r.q b : ℤ) + nth r.q c)) by
          rw [show Nat.add (nth r.q a) (Nat.add (nth r.q b) (nth r.q c)) = nth r.q a + (nth r.q b + nth r.q c) from rfl]; push_cast; ring] at this
    intro a ha b hb c hc _ _ _
    exact S a b c ⟨ha, hb, hc⟩
  · intro a ha b hb
    obtain ⟨s1, s2⟩ := sy a ha b hb
    refine ⟨s1, ?_⟩
    show ((fE (r.x a b) 32 : ℤ) - (fE (r.x a b) 48 : ℤ)) = 0
    rw [fE_eq, fE_eq, Nat.div_eq_of_lt (lt_of_lt_of_le s2 (by norm_num)), Nat.div_eq_of_lt (lt_of_lt_of_le s2 (by norm_num))]; simp

/-- the value of a letter below 4 -/
def low (f : ℕ → ℕ) (a : ℕ) : ℕ := if a < 4 then f a else 0
theorem lt4_eq (a : ℕ) (f : ℕ → ℕ) : lt4 a (f a) = low f a := by
  unfold lt4 low
  cases q : Nat.blt a 4 with
  | true => rw [if_pos (show a < 4 from Nat.le_of_ble_eq_true q)]
  | false => rw [if_neg (fun k : a < 4 => by rw [show Nat.blt a 4 = true from Nat.ble_eq_true_of_le k] at q; exact Bool.noConfusion q)]
/-- the sum over the places is the sum over the letters -/
theorem sum_low (f : ℕ → ℕ) : ∀ w : List ℕ, ∑ i ∈ range w.length, low f (nth w i) = cnt (one4 0) w * f 0 + cnt (one4 1) w * f 1 + (cnt (one4 2) w * f 2 + cnt (one4 3) w * f 3)
  | [] => by show 0 = 0 * _ + 0 * _ + (0 * _ + 0 * _); ring
  | a :: w => by
    have e (j : ℕ) : cnt (one4 j) (a :: w) = one4 j a + cnt (one4 j) w := rfl
    rw [List.length_cons, sum_range_succ', e, e, e, e]
    have ih := sum_low f w
    have : ∑ i ∈ range w.length, low f (nth (a :: w) (i + 1)) = ∑ i ∈ range w.length, low f (nth w i) := rfl
    rw [this, ih, show nth (a :: w) 0 = a from rfl]
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
    rcases this with rfl | rfl | rfl | rfl | q
    · show _ + f 0 = (1 + _) * _ + (0 + _) * _ + ((0 + _) * _ + (0 + _) * _); ring
    · show _ + f 1 = (0 + _) * _ + (1 + _) * _ + ((0 + _) * _ + (0 + _) * _); ring
    · show _ + f 2 = (0 + _) * _ + (0 + _) * _ + ((1 + _) * _ + (0 + _) * _); ring
    · show _ + f 3 = (0 + _) * _ + (0 + _) * _ + ((0 + _) * _ + (1 + _) * _); ring
    · have z (j : ℕ) (hj : j < 4) : one4 j a = 0 := by
        unfold one4
        rw [show Nat.beq a j = false by cases q' : Nat.beq a j with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true q') (by omega)]
      rw [z 0 (by norm_num), z 1 (by norm_num), z 2 (by norm_num), z 3 (by norm_num)]
      unfold low; rw [if_neg (by omega)]; ring

/-- the sum of the search is a sum over the places -/
theorem cyS_sum (psi : List (List ℕ)) (s : ℕ) : ∀ (l : List ℕ) (a : ℕ), cyS psi s l a = ∑ i ∈ range (l.length + 1), n2 psi (nth (a :: l) i) (if i < l.length then nth (a :: l) (i + 1) else s)
  | [], a => by rw [List.length_nil, sum_range_one, if_neg (lt_irrefl 0)]; rfl
  | b :: l, a => by
    have h : cyS psi s (b :: l) a = n2 psi a b + cyS psi s l b := rfl
    rw [h, cyS_sum psi s l b, List.length_cons, sum_range_succ' _ (l.length + 1), add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [Nat.succ_lt_succ_iff]
    rfl
theorem cyS_cyc (psi : List (List ℕ)) {w : List ℕ} (h0 : 0 < w.length) : cyS psi (hd w) (tl w) (hd w) = ∑ i ∈ range w.length, n2 psi (nth w i) (nth w ((i + 1) % w.length)) := by
  cases w with
  | nil => simp at h0
  | cons a l =>
    show cyS psi a l a = _
    rw [cyS_sum]
    refine sum_congr rfl fun i hi => ?_
    have hi : i < l.length + 1 := mem_range.mp hi
    congr 1
    by_cases q : i < l.length
    · rw [if_pos q, List.length_cons, Nat.mod_eq_of_lt (by omega)]
    · rw [if_neg q, show i = l.length by omega, List.length_cons, Nat.mod_self]; rfl

theorem wd_of {u : Fin nv} {w : List ℕ} (wd' : Word T h u w) : w = wd T h u := by
  refine List.ext_getElem (by rw [wd_len, wd'.1]) fun i h1 h2 => ?_
  have := wd'.2 i h1
  rw [List.getD_eq_getElem _ _ h1] at this
  simp only [wd, cd, List.getElem_map, List.getElem_range]
  omega

/-- the numbers of the vertices outside from the numbers of the class -/
theorem out_cnt {u : Fin nv} (r : T.Regular) (e : T.edge h u) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (h8 : 7 < (T.nbr h).card) {w : List ℕ} (wd' : Word T h u w) {n0 n1 n2 n3 : ℕ} (n : Wide.Counts T [n0, n1, n2, n3])
    (out7 : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7) :
    (cnt (one4 0) w ≤ n0 ∧ cnt (one4 1) w ≤ n1 ∧ cnt (one4 2) w ≤ n2 ∧ cnt (one4 3) w ≤ n3) ∧
    ∀ j < 5, ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card = nth [n0 - cnt (one4 0) w, n1 - cnt (one4 1) w, n2 - cnt (one4 2) w, n3 - cnt (one4 3) w, 0] j := by
  have cw (j : ℕ) : cnt (one4 j) w = ((T.nbr h).filter fun x => (T.nbr x).card = j + 4).card := by
    rw [wd_of wd', card_filter]
    have := cnt_wd r e (one4 j)
    have : cnt (one4 j) (wd T h u) = ∑ x ∈ T.nbr h, one4 j (cd T x) := by exact_mod_cast this
    rw [this]
    refine sum_congr rfl fun x _ => ?_
    have ca : (T.nbr x).card = cd T x + 4 := by have := d4 x; unfold cd; omega
    unfold one4
    cases q : Nat.beq (cd T x) j with
    | true => rw [if_pos (by rw [ca, Nat.eq_of_beq_eq_true q])]
    | false => rw [if_neg (fun k => by rw [show cd T x = j by omega, Nat.beq_refl] at q; exact absurd q (by decide))]
  have sp (j : ℕ) (hj : j < 4) : ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card + ((T.nbr h).filter fun x => (T.nbr x).card = j + 4).card = (univ.filter fun v => (T.nbr v).card = j + 4).card := by
    have := split3 r (h := h) fun v => if (T.nbr v).card = j + 4 then 1 else 0
    rw [if_neg (by omega), zero_add] at this
    simp only [card_filter]
    refine (Nat.add_comm _ _).trans ?_
    exact_mod_cast this.symm
  have a0 := sp 0 (by norm_num); have a1 := sp 1 (by norm_num); have a2 := sp 2 (by norm_num); have a3 := sp 3 (by norm_num)
  have b0 : (univ.filter fun v => (T.nbr v).card = 0 + 4).card = n0 := n 4 (by omega) (by omega)
  have b1 : (univ.filter fun v => (T.nbr v).card = 1 + 4).card = n1 := n 5 (by omega) (by omega)
  have b2 : (univ.filter fun v => (T.nbr v).card = 2 + 4).card = n2 := n 6 (by omega) (by omega)
  have b3 : (univ.filter fun v => (T.nbr v).card = 3 + 4).card = n3 := n 7 (by omega) (by omega)
  have c0' := cw 0; have c1' := cw 1; have c2' := cw 2; have c3' := cw 3
  refine ⟨⟨by omega, by omega, by omega, by omega⟩, fun j hj => ?_⟩
  have h5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
  rcases h5 with rfl | rfl | rfl | rfl | rfl
  · show _ = n0 - _; omega
  · show _ = n1 - _; omega
  · show _ = n2 - _; omega
  · show _ = n3 - _; omega
  · show _ = 0
    refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v hv q => ?_)
    have := out7 v hv; omega

/-- **The first step**: the sum over the word is at most the threshold of the class. -/
theorem rd_ge {m : ℕ} {l : List ℕ} {L : List Bk} (G : Good c0 m l L) (h1 : c0 < 1) {r : Rd} (ok : rdOK L r = true) {u : Fin nv} (rg : T.Regular) (M : Metric T c0 Y R g) (s : Sep c0 Y)
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (e : T.edge h u) (d4 : ∀ v, 4 ≤ (T.nbr v).card) (h8 : 7 < (T.nbr h).card) {w : List ℕ} (wd' : Word T h u w)
    (w5 : ∀ a ∈ w, a < 5) (out7 : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 7) {D : ℕ} (hD : (T.nbr h).card = D) {c : HCls} (n : Wide.Counts T [c.n0, c.n1, c.n2, c.n3]) (th : thOK r D c = true) :
    cyS r.psi (hd w) (tl w) (hd w) ≤ c.B := by
  have wl : w.length = D := by rw [← wd'.1, hD]
  have n5 (i : ℕ) (hi : i < D) : nth w i < 5 := by rw [nth_eq, List.getD_eq_getElem _ _ (by omega)]; exact w5 _ (List.getElem_mem _)
  have K := rd_ok G ok n5
  obtain ⟨⟨f0, f1, f2, f3⟩, cn⟩ := out_cnt rg e d4 h8 wd' n out7
  have key := out_ge K h1 rg M s cl e hD (by omega) (fun i hi => by rw [nth_eq]; exact wd'.2 i (by omega)) (by norm_num) (show nth _ 4 ≤ 1 from Nat.zero_le _) (Or.inl rfl)
    (fun v hv => ⟨d4 v, (out7 v hv).trans (by norm_num)⟩) cn
  have ps (i : ℕ) (hi : i < D) : n2 r.psi (nth w i) (nth w ((i + 1) % D)) + (411774832291321479168 * nth r.mu (nth w i) + 1000000000000000 * (n2 r.MC (nth w i) (nth w ((i + 1) % D)) + n2 r.MO (nth w i) (nth w ((i + 1) % D)) +
      nth w i * nth r.MF (nth w i)) + low (fun a => 1000000000000000 * ((a + 4) * nth r.q (lcl a))) (nth w i)) = r.big + (low (fun a => 411774832291321479168 * nth r.me (lcl a)) (nth w i) + 1099511627776000000000000000 * (2 + nth w i)) := by
    unfold rdOK at ok
    have k := (and2_iff.mp (all_iff.mp (all_iff.mp (and2_iff.mp (and2_iff.mp ok).2).1 _ (n5 i hi)) _ (n5 _ (Nat.mod_lt (i + 1) (by omega))))).2
    unfold rdPsi at k
    have k := Nat.eq_of_beq_eq_true k
    rw [lt4_eq _ fun a => Nat.mul 1000000000000000 (Nat.mul (Nat.add a 4) (nth r.q (lcl a))), lt4_eq _ fun a => Nat.mul 411774832291321479168 (nth r.me (lcl a))] at k
    exact k
  have ps := sum_congr rfl fun i hi => ps i (mem_range.mp hi)
  rw [cyS_cyc _ (by omega), wl]
  simp only [sum_add_distrib, ← mul_sum] at ps
  have l1 := sum_low (fun a => 1000000000000000 * ((a + 4) * nth r.q (lcl a))) w
  have l2 := sum_low (fun a => 411774832291321479168 * nth r.me (lcl a)) w
  rw [wl] at l1 l2
  rw [l1, l2, sum_const, card_range, smul_eq_mul, sum_const, card_range, smul_eq_mul] at ps
  have l3 : lcl 0 = 0 ∧ lcl 1 = 0 ∧ lcl 2 = 1 ∧ lcl 3 = 1 := by decide
  rw [l3.1, l3.2.1, l3.2.2.1, l3.2.2.2] at ps
  have th : 411774832291321479168 * (r.m0 + ((c.n0 + c.n1) * nth r.me 0 + (c.n2 + c.n3) * nth r.me 1)) + D * r.big ≤ c.B + 1000000000000000 * ((4 * c.n0 + 5 * c.n1) * nth r.q 0 + (6 * c.n2 + 7 * c.n3) * nth r.q 1) :=
    Nat.le_of_ble_eq_true th
  have e1 : ∑ i ∈ range D, ((rdP r (nth w) D).MC i + (rdP r (nth w) D).MO i + ∑ t ∈ range (nth w i), (rdP r (nth w) D).MF i t) =
      ((∑ i ∈ range D, n2 r.MC (nth w i) (nth w ((i + 1) % D)) + ∑ i ∈ range D, n2 r.MO (nth w i) (nth w ((i + 1) % D)) + ∑ i ∈ range D, nth w i * nth r.MF (nth w i) : ℕ) : ℤ) -
        1099511627776 * (2 * D + ∑ i ∈ range D, (nth w i : ℤ)) := by
    have a : ∀ i ∈ range D, (rdP r (nth w) D).MC i + (rdP r (nth w) D).MO i + ∑ t ∈ range (nth w i), (rdP r (nth w) D).MF i t =
        ((n2 r.MC (nth w i) (nth w ((i + 1) % D)) : ℤ) + n2 r.MO (nth w i) (nth w ((i + 1) % D)) + nth w i * nth r.MF (nth w i)) - (1099511627776 * 2 + 1099511627776 * (nth w i : ℤ)) := fun i _ => by
      have b : ∑ t ∈ range (nth w i), (rdP r (nth w) D).MF i t = nth w i * ((nth r.MF (nth w i) : ℤ) - 1099511627776) := by
        show ∑ t ∈ range (nth w i), ((nth r.MF (nth w i) : ℤ) - 1099511627776) = _
        rw [sum_const, card_range, nsmul_eq_mul]
      rw [b]
      show (n2 r.MC (nth w i) (nth w ((i + 1) % D)) : ℤ) - 1099511627776 + ((n2 r.MO (nth w i) (nth w ((i + 1) % D)) : ℤ) - 1099511627776) + _ = _
      ring
    rw [sum_congr rfl a, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const, card_range, ← mul_sum, nsmul_eq_mul]
    push_cast; ring
  rw [e1] at key
  have key : (0 : ℤ) ≤ 411774832291321479168 * ((r.m0 + (∑ i ∈ range D, nth r.mu (nth w i) + ((c.n0 - cnt (one4 0) w + (c.n1 - cnt (one4 1) w)) * nth r.me 0 + ((c.n2 - cnt (one4 2) w + (c.n3 - cnt (one4 3) w)) * nth r.me 1 +
      0 * nth r.me 2))) : ℕ) : ℤ) + 1000000000000000 * (_ - ((4 * (c.n0 - cnt (one4 0) w) + 5 * (c.n1 - cnt (one4 1) w) : ℕ) * (nth r.q 0 : ℤ) + ((6 * (c.n2 - cnt (one4 2) w) + 7 * (c.n3 - cnt (one4 3) w) : ℕ) * (nth r.q 1 : ℤ) +
      (8 * 0 : ℕ) * (nth r.q 2 : ℤ)))) := key
  obtain ⟨a0, q0⟩ := Nat.exists_eq_add_of_le f0
  obtain ⟨a1, q1⟩ := Nat.exists_eq_add_of_le f1
  obtain ⟨a2, q2⟩ := Nat.exists_eq_add_of_le f2
  obtain ⟨a3, q3⟩ := Nat.exists_eq_add_of_le f3
  rw [q0, q1, q2, q3] at th
  rw [q0, q1, q2, q3, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at key
  have ps := congrArg (Nat.cast (R := ℤ)) ps
  have th := (Nat.cast_le (α := ℤ)).mpr th
  have goal : ((∑ i ∈ range D, n2 r.psi (nth w i) (nth w ((i + 1) % D)) : ℕ) : ℤ) ≤ c.B := by
    push_cast at ps th key ⊢
    linarith
  exact_mod_cast goal

/-! ### The search through the words -/
theorem n2_def (psi : List (List ℕ)) (a b : ℕ) : n2 psi a b = nth (nthL psi a) b := rfl
theorem bnd_ok {psi : List (List ℕ)} {s : ℕ} : ∀ (R : List (List ℕ)) (row : List ℕ), bnd psi s (row :: R) = true → ∀ a < 5, ∀ t : List ℕ, t.length = R.length + 1 → (∀ b ∈ t, b < 4) → nth row a ≤ cyS psi s t a
  | R, row, _, a, _, [], hl, _ => by simp at hl
  | [], row, k, a, ha, [b], _, t4 => by
    have k : and2 (FaceK.all 5 fun a => FaceK.all 4 fun b => Nat.ble (nth row a) (Nat.add (n2 psi a b) (n2 psi b s))) true = true := k
    exact Nat.le_of_ble_eq_true (all_iff.mp (all_iff.mp (and2_iff.mp k).1 a ha) b (t4 b (by simp)))
  | [], row, _, a, _, b :: c :: t, hl, _ => by simp at hl
  | q :: R, row, k, a, ha, b :: t, hl, t4 => by
    have k : and2 (FaceK.all 5 fun a => FaceK.all 4 fun b => Nat.ble (nth row a) (Nat.add (n2 psi a b) (nth q b))) (bnd psi s (q :: R)) = true := k
    obtain ⟨k1, k2⟩ := and2_iff.mp k
    have hb := t4 b (by simp)
    have i1 : nth row a ≤ n2 psi a b + nth q b := Nat.le_of_ble_eq_true (all_iff.mp (all_iff.mp k1 a ha) b hb)
    have i2 := bnd_ok R q k2 b (by omega) t (by simpa using hl) fun x hx => t4 x (by simp [hx])
    have e : cyS psi s (b :: t) a = n2 psi a b + cyS psi s t b := rfl
    omega

theorem go_ok {psi : List (List ℕ)} {t m s : ℕ} : ∀ (R : List (List ℕ)), bnd psi s R = true → ∀ a < 5, ∀ (z : List ℕ), z.length = R.length → (∀ b ∈ z, b < 4) → ∀ x c p n0 n1 n2' n3 : ℕ,
    cnt (one4 0) z ≤ n0 → cnt (one4 1) z ≤ n1 → cnt (one4 2) z ≤ n2' → cnt (one4 3) z ≤ n3 → go psi t m s R a x c p n0 n1 n2' n3 = true → t < x + cyS psi s z a ∨ m.testBit (c + p * cod z) = true
  | [], _, a, _, [], _, _, x, c, p, n0, n1, n2', n3, _, _, _, _, k => by
    have k : or2 (Nat.blt t (Nat.add x (n2 psi a s))) (Nat.testBit m c) = true := k
    rcases or2_iff.mp k with k | k
    · exact Or.inl (Nat.le_of_ble_eq_true k)
    · exact Or.inr (by rwa [show cod [] = 0 from rfl, mul_zero, add_zero])
  | [], _, _, _, _ :: _, hl, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hl
  | _ :: _, _, _, _, [], hl, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp at hl
  | row :: R, bn, a, ha, b :: z, hl, z4, x, c, p, n0, n1, n2', n3, h0, h1, h2, h3, k => by
    have k : or2 (Nat.blt t (Nat.add x (nth row a))) (force (Nat.mul 4 p) fun p' =>
      and2 (and2 (or2 (Nat.beq n0 0) (force (Nat.add x (n2 psi a 0)) fun y => force (Nat.sub n0 1) fun n => go psi t m s R 0 y c p' n n1 n2' n3))
        (or2 (Nat.beq n1 0) (force (Nat.add x (n2 psi a 1)) fun y => force (Nat.sub n1 1) fun n => force (Nat.add c p) fun c => go psi t m s R 1 y c p' n0 n n2' n3)))
      (and2 (or2 (Nat.beq n2' 0) (force (Nat.add x (n2 psi a 2)) fun y => force (Nat.sub n2' 1) fun n => force (Nat.add c (Nat.mul 2 p)) fun c => go psi t m s R 2 y c p' n0 n1 n n3))
        (or2 (Nat.beq n3 0) (force (Nat.add x (n2 psi a 3)) fun y => force (Nat.sub n3 1) fun n => force (Nat.add c (Nat.mul 3 p)) fun c => go psi t m s R 3 y c p' n0 n1 n2' n)))) = true := k
    simp only [fast_force] at k
    rcases or2_iff.mp k with k | k
    · have k : t < x + nth row a := Nat.le_of_ble_eq_true k
      have := bnd_ok R row bn a ha (b :: z) (by simpa using hl) z4
      exact Or.inl (by omega)
    · have bn' : bnd psi s R = true := by
        have : and2 _ (bnd psi s R) = true := bn
        exact (and2_iff.mp this).2
      have hl' : z.length = R.length := by simpa using hl
      have z4' : ∀ b ∈ z, b < 4 := fun y hy => z4 y (by simp [hy])
      have e (j : ℕ) : cnt (one4 j) (b :: z) = one4 j b + cnt (one4 j) z := rfl
      rw [e] at h0 h1 h2 h3
      have ec : cyS psi s (b :: z) a = n2 psi a b + cyS psi s z b := rfl
      have ed' : cod (b :: z) = b + 4 * cod z := rfl
      rw [ec, ed']
      obtain ⟨⟨k0, k1⟩, k2, k3⟩ := (and2_iff.mp k).imp and2_iff.mp and2_iff.mp
      have hb := z4 b (by simp)
      have nz {n : ℕ} (q : Nat.beq n 0 = true) (q' : 0 < n) : False := by have := Nat.eq_of_beq_eq_true q; omega
      have o : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by omega
      rcases o with rfl | rfl | rfl | rfl
      · have h0 : 1 + cnt (one4 0) z ≤ n0 := h0
        have h1 : 0 + cnt (one4 1) z ≤ n1 := h1
        have h2 : 0 + cnt (one4 2) z ≤ n2' := h2
        have h3 : 0 + cnt (one4 3) z ≤ n3 := h3
        rcases or2_iff.mp k0 with q | q
        · exact (nz q (by omega)).elim
        have := go_ok R bn' 0 (by norm_num) z hl' z4' _ _ _ _ _ _ _ (show _ ≤ n0 - 1 by omega) (by omega) (by omega) (by omega) q
        refine this.imp (fun q => ?_) fun q => ?_
        · have q : t < x + n2 psi a 0 + cyS psi s z 0 := q
          omega
        · have q : m.testBit (c + 4 * p * cod z) = true := q
          rwa [show c + p * (0 + 4 * cod z) = c + 4 * p * cod z by ring]
      · have h0 : 0 + cnt (one4 0) z ≤ n0 := h0
        have h1 : 1 + cnt (one4 1) z ≤ n1 := h1
        have h2 : 0 + cnt (one4 2) z ≤ n2' := h2
        have h3 : 0 + cnt (one4 3) z ≤ n3 := h3
        rcases or2_iff.mp k1 with q | q
        · exact (nz q (by omega)).elim
        have := go_ok R bn' 1 (by norm_num) z hl' z4' _ _ _ _ _ _ _ (by omega) (show _ ≤ n1 - 1 by omega) (by omega) (by omega) q
        refine this.imp (fun q => ?_) fun q => ?_
        · have q : t < x + n2 psi a 1 + cyS psi s z 1 := q
          omega
        · have q : m.testBit (c + p + 4 * p * cod z) = true := q
          rwa [show c + p * (1 + 4 * cod z) = c + p + 4 * p * cod z by ring]
      · have h0 : 0 + cnt (one4 0) z ≤ n0 := h0
        have h1 : 0 + cnt (one4 1) z ≤ n1 := h1
        have h2 : 1 + cnt (one4 2) z ≤ n2' := h2
        have h3 : 0 + cnt (one4 3) z ≤ n3 := h3
        rcases or2_iff.mp k2 with q | q
        · exact (nz q (by omega)).elim
        have := go_ok R bn' 2 (by norm_num) z hl' z4' _ _ _ _ _ _ _ (by omega) (by omega) (show _ ≤ n2' - 1 by omega) (by omega) q
        refine this.imp (fun q => ?_) fun q => ?_
        · have q : t < x + n2 psi a 2 + cyS psi s z 2 := q
          omega
        · have q : m.testBit (c + 2 * p + 4 * p * cod z) = true := q
          rwa [show c + p * (2 + 4 * cod z) = c + 2 * p + 4 * p * cod z by ring]
      · have h0 : 0 + cnt (one4 0) z ≤ n0 := h0
        have h1 : 0 + cnt (one4 1) z ≤ n1 := h1
        have h2 : 0 + cnt (one4 2) z ≤ n2' := h2
        have h3 : 1 + cnt (one4 3) z ≤ n3 := h3
        rcases or2_iff.mp k3 with q | q
        · exact (nz q (by omega)).elim
        have := go_ok R bn' 3 (by norm_num) z hl' z4' _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (show _ ≤ n3 - 1 by omega) q
        refine this.imp (fun q => ?_) fun q => ?_
        · have q : t < x + n2 psi a 3 + cyS psi s z 3 := q
          omega
        · have q : m.testBit (c + 3 * p + 4 * p * cod z) = true := q
          rwa [show c + p * (3 + 4 * cod z) = c + 3 * p + 4 * p * cod z by ring]

/-- all words of a class whose first letter is below 4 -/
theorem goC_ok {psi : List (List ℕ)} {m : ℕ} {R0 R1 R2 R3 : List (List ℕ)} {c : HCls} {D : ℕ} (b0 : bnd psi 0 R0 = true ∧ R0.length + 1 = D) (b1 : bnd psi 1 R1 = true ∧ R1.length + 1 = D)
    (b2 : bnd psi 2 R2 = true ∧ R2.length + 1 = D) (b3 : bnd psi 3 R3 = true ∧ R3.length + 1 = D) (k : goC psi m R0 R1 R2 R3 c = true) {w : List ℕ} (wl : w.length = D) (w4 : ∀ a ∈ w, a < 4)
    (h0 : cnt (one4 0) w ≤ c.n0) (h1 : cnt (one4 1) w ≤ c.n1) (h2 : cnt (one4 2) w ≤ c.n2) (h3 : cnt (one4 3) w ≤ c.n3) (le : cyS psi (hd w) (tl w) (hd w) ≤ c.B) : m.testBit (cod w) = true := by
  cases w with
  | nil => simp at wl; omega
  | cons a z =>
    have wl : z.length + 1 = D := by simpa using wl
    have z4 : ∀ b ∈ z, b < 4 := fun y hy => w4 y (by simp [hy])
    have e (j : ℕ) : cnt (one4 j) (a :: z) = one4 j a + cnt (one4 j) z := rfl
    rw [e] at h0 h1 h2 h3
    have le : cyS psi a z a ≤ c.B := le
    unfold goC at k
    simp only [fast_force] at k
    obtain ⟨⟨k0, k1⟩, k2, k3⟩ := (and2_iff.mp k).imp and2_iff.mp and2_iff.mp
    have ha := w4 a (by simp)
    have nz {n : ℕ} (q : Nat.beq n 0 = true) (q' : 0 < n) : False := by have := Nat.eq_of_beq_eq_true q; omega
    have o : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    have fin {s : ℕ} (q : c.B < 0 + cyS psi s z s ∨ m.testBit (s + 4 * cod z) = true) (le : cyS psi s z s ≤ c.B) : m.testBit (cod (s :: z)) = true := by
      rcases q with q | q
      · omega
      · exact q
    rcases o with rfl | rfl | rfl | rfl
    · have h0 : 1 + cnt (one4 0) z ≤ c.n0 := h0
      have h1 : 0 + cnt (one4 1) z ≤ c.n1 := h1
      have h2 : 0 + cnt (one4 2) z ≤ c.n2 := h2
      have h3 : 0 + cnt (one4 3) z ≤ c.n3 := h3
      rcases or2_iff.mp k0 with q | q
      · exact (nz q (by omega)).elim
      · exact fin (go_ok R0 b0.1 0 (by norm_num) z (by omega) z4 _ _ _ _ _ _ _ (show _ ≤ c.n0 - 1 by omega) (by omega) (by omega) (by omega) q) le
    · have h0 : 0 + cnt (one4 0) z ≤ c.n0 := h0
      have h1 : 1 + cnt (one4 1) z ≤ c.n1 := h1
      have h2 : 0 + cnt (one4 2) z ≤ c.n2 := h2
      have h3 : 0 + cnt (one4 3) z ≤ c.n3 := h3
      rcases or2_iff.mp k1 with q | q
      · exact (nz q (by omega)).elim
      · exact fin (go_ok R1 b1.1 1 (by norm_num) z (by omega) z4 _ _ _ _ _ _ _ (by omega) (show _ ≤ c.n1 - 1 by omega) (by omega) (by omega) q) le
    · have h0 : 0 + cnt (one4 0) z ≤ c.n0 := h0
      have h1 : 0 + cnt (one4 1) z ≤ c.n1 := h1
      have h2 : 1 + cnt (one4 2) z ≤ c.n2 := h2
      have h3 : 0 + cnt (one4 3) z ≤ c.n3 := h3
      rcases or2_iff.mp k2 with q | q
      · exact (nz q (by omega)).elim
      · exact fin (go_ok R2 b2.1 2 (by norm_num) z (by omega) z4 _ _ _ _ _ _ _ (by omega) (by omega) (show _ ≤ c.n2 - 1 by omega) (by omega) q) le
    · have h0 : 0 + cnt (one4 0) z ≤ c.n0 := h0
      have h1 : 0 + cnt (one4 1) z ≤ c.n1 := h1
      have h2 : 0 + cnt (one4 2) z ≤ c.n2 := h2
      have h3 : 1 + cnt (one4 3) z ≤ c.n3 := h3
      rcases or2_iff.mp k3 with q | q
      · exact (nz q (by omega)).elim
      · exact fin (go_ok R3 b3.1 3 (by norm_num) z (by omega) z4 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (show _ ≤ c.n3 - 1 by omega) q) le
/-- all words of a class that begin with the letter 4 -/
theorem goA_ok {psi : List (List ℕ)} {m : ℕ} {R : List (List ℕ)} {c : HCls} (b : bnd psi 4 R = true) (k : goA psi m R c = true) {z : List ℕ} (zl : z.length = R.length) (z4 : ∀ a ∈ z, a < 4)
    (h0 : cnt (one4 0) (4 :: z) ≤ c.n0) (h1 : cnt (one4 1) (4 :: z) ≤ c.n1) (h2 : cnt (one4 2) (4 :: z) ≤ c.n2) (h3 : cnt (one4 3) (4 :: z) ≤ c.n3) (le : cyS psi 4 z 4 ≤ c.B) : m.testBit (cod z) = true := by
  have e (j : ℕ) : cnt (one4 j) (4 :: z) = one4 j 4 + cnt (one4 j) z := rfl
  rw [e] at h0 h1 h2 h3
  rcases go_ok R b 4 (by norm_num) z zl z4 _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega) k with q | q
  · omega
  · rwa [zero_add, one_mul] at q

/-! ### The set of the words -/
theorem setL_eq (E : List (List En)) : (List.rec (motive := fun _ => List (List Rw)) [] (fun l _ ih => List.cons (List.rec (motive := fun _ => List Rw) [] (fun e _ ih => List.cons (wrow e.w) ih) l) ih) E : List (List Rw)) =
    E.map fun l => l.map fun e => wrow e.w := by
  induction E with
  | nil => rfl
  | cons l E ih =>
    rw [List.map_cons, ← ih]
    refine congrArg₂ List.cons ?_ rfl
    induction l with
    | nil => rfl
    | cons e l ih' => rw [List.map_cons, ← ih']
theorem setC_ok {D : ℕ} (D0 : 0 < D) {E : List (List En)} {k : ℕ → Bool} (h : setC D E k = true) :
    ∃ m, k m = true ∧ ∀ z : List ℕ, z.length = D → (∀ a ∈ z, a < 4) → m.testBit (cod z) = true → ∃ l ∈ E, ∃ e ∈ l, Turn z e.w := by
  unfold setC at h
  rw [setL_eq] at h
  obtain ⟨mm, M, h⟩ := covLL_ok (Q := fun z _ => ∃ l ∈ E, ∃ e ∈ l, Turn z e.w) D0 (fun l hl r hr z t => by
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact ⟨l', hl', e, he, t⟩) (fun z _ _ h => by simp at h) h
  refine ⟨mm, h, fun z zl z4 b => ?_⟩
  obtain ⟨s, -, q⟩ := M z zl z4 b
  exact q
theorem bit_or {m a i : ℕ} (h : (Nat.lor m (Nat.shiftLeft 1 a)).testBit i = true) : m.testBit i = true ∨ i = a := by
  have hz : (m ||| (1 <<< a)).testBit i = true := h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft] at hz
  refine hz.imp id fun hz => ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
  have a := hz.2
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at a
  have := hz.1; omega
/-- a word of the set that begins with 4 -/
def InA (q : ℕ) (E : List (List En)) (i : ℕ) : Prop := ∃ l ∈ E, ∃ e ∈ l, ∃ t : List ℕ, e.w = 4 :: t ∧ t.length = q ∧ (∀ a ∈ t, a < 4) ∧ (i = cod t ∨ i = cod t.reverse)
theorem setA_ok {q : ℕ} : ∀ {E : List (List En)} {m : ℕ} {k : ℕ → Bool}, setA q E m k = true → ∃ m', k m' = true ∧ ∀ i, m'.testBit i = true → m.testBit i = true ∨ InA q E i
  | [], m, k, h => ⟨m, h, fun _ => Or.inl⟩
  | l :: E, m, k, h => by
    have one : ∀ (l : List En) (m : ℕ) (k : ℕ → Bool), (List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun m k => k m) (fun e _ ih m k =>
        and2 (and2 (Nat.beq (hd e.w) 4) (and2 (Nat.beq (lng (tl e.w)) q) (small4 (tl e.w)))) (force (Nat.lor (Nat.lor m (Nat.shiftLeft 1 (cod (tl e.w)))) (Nat.shiftLeft 1 (codr (tl e.w) 0))) fun m => ih m k)) l :
        ℕ → (ℕ → Bool) → Bool) m k = true → ∃ m', k m' = true ∧ ∀ i, m'.testBit i = true → m.testBit i = true ∨ InA q [l] i := by
      intro l
      induction l with
      | nil => exact fun m k h => ⟨m, h, fun _ => Or.inl⟩
      | cons e l ih =>
        intro m k h
        have h : and2 (and2 (Nat.beq (hd e.w) 4) (and2 (Nat.beq (lng (tl e.w)) q) (small4 (tl e.w)))) (force (Nat.lor (Nat.lor m (Nat.shiftLeft 1 (cod (tl e.w)))) (Nat.shiftLeft 1 (codr (tl e.w) 0))) fun m =>
          (List.rec (motive := fun _ => ℕ → (ℕ → Bool) → Bool) (fun m k => k m) (fun e _ ih m k =>
            and2 (and2 (Nat.beq (hd e.w) 4) (and2 (Nat.beq (lng (tl e.w)) q) (small4 (tl e.w)))) (force (Nat.lor (Nat.lor m (Nat.shiftLeft 1 (cod (tl e.w)))) (Nat.shiftLeft 1 (codr (tl e.w) 0))) fun m => ih m k)) l :
            ℕ → (ℕ → Bool) → Bool) m k) = true := h
        rw [fast_force] at h
        obtain ⟨h1, h2⟩ := and2_iff.mp h
        obtain ⟨a, b, c⟩ := (and2_iff.mp h1).imp id and2_iff.mp
        obtain ⟨m', hk, M⟩ := ih _ _ h2
        refine ⟨m', hk, fun i hi => ?_⟩
        have ew : e.w = 4 :: tl e.w := by
          have a : hd e.w = 4 := Nat.eq_of_beq_eq_true a
          cases q : e.w with
          | nil => rw [q] at a; exact absurd a (by decide)
          | cons x t => rw [q] at a; rw [show x = 4 from a]; rfl
        have ln : (tl e.w).length = q := by rw [← len_eq]; exact Nat.eq_of_beq_eq_true b
        have cr : codr (tl e.w) 0 = cod (tl e.w).reverse := by have := codr_eq (tl e.w) []; rwa [List.append_nil] at this
        rcases M i hi with b | ⟨l', hl, e', he, r⟩
        · rcases bit_or b with b | b
          · rcases bit_or b with b | b
            · exact Or.inl b
            · exact Or.inr ⟨e :: l, by simp, e, by simp, _, ew, ln, small4_iff c, Or.inl b⟩
          · exact Or.inr ⟨e :: l, by simp, e, by simp, _, ew, ln, small4_iff c, Or.inr (b.trans cr)⟩
        · obtain rfl : l' = l := by simpa using hl
          exact Or.inr ⟨e :: l', by simp, e', by simp [he], r⟩
    obtain ⟨m1, h1, M1⟩ := one l m _ h
    obtain ⟨m2, h2, M2⟩ := setA_ok (E := E) h1
    refine ⟨m2, h2, fun i hi => ?_⟩
    rcases M2 i hi with b | ⟨l', hl, r⟩
    · rcases M1 i b with b | ⟨l', hl, r⟩
      · exact Or.inl b
      · obtain rfl : l' = l := by simpa using hl
        exact Or.inr ⟨l', by simp, r⟩
    · exact Or.inr ⟨l', by simp [hl], r⟩
end Tammes.Star
#print axioms Tammes.Star.rd_ge
#print axioms Tammes.Star.goC_ok
#print axioms Tammes.Star.setA_ok
