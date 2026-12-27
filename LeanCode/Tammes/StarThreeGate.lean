import Tammes.StarThree

/-! # The words around the greatest neighbour of a vertex of degree 3: the list (worker D)

`hub_three`, see Tammes/StarThree.lean. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas Hull27.Del StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

variable {n : ℕ} {T : Atlas (n + 1)} {Z : Fin (n + 1)} {R g : Fin (n + 1) → Fin (n + 1) → ℝ} {Y : Fin (n + 1) → V} {c0 : ℝ} {h u l : Fin n}

/-- the word around the hub with `Z` (degrees): 3, then the letters of `x` plus 4, first and last plus 5 -/
def up3 (x : List ℕ) : List ℕ := 3 :: (List.range x.length).map fun i => x.getD i 0 + 4 + if i = 0 ∨ i = x.length - 1 then 1 else 0
/-- the numbers of all vertices of degree 4 to 8 -/
def num3 (N : List ℕ) (x : List ℕ) : List ℕ := (List.range 5).map fun j =>
  (N.getD j 0 + (if x.length + 1 = j + 4 then 1 else 0) + (if x.getD 0 0 + 1 = j then 1 else 0) + if x.getD (x.length - 1) 0 + 1 = j then 1 else 0) -
    ((if x.getD 0 0 = j then 1 else 0) + if x.getD (x.length - 1) 0 = j then 1 else 0)

/-- the neighbours of the hub, beginning with `Z` -/
theorem lk_del (D : Del.Hyp T Z) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u)) : ∀ i < ((del T Z).nbr h).card, lk T (Z.succAbove h) Z (i + 1) = Z.succAbove (lk (del T Z) h u i)
  | 0, _ => by rw [lk_succ, lk_zero, lk_zero]; exact Rm.c.rot.a.next
  | i + 1, hi => by
    obtain ⟨e, hl⟩ := rim_end D Rm
    have a := lk_edge D.regular e i
    rw [lk_succ, lk_del D Rm i (by omega), lk_succ, e_turn D.r a, third, if_neg fun q => ?_]
    have t := D.r.corner (show T.edge (Z.succAbove h) (Z.succAbove (lk (del T Z) h u i)) from a)
    rw [q] at t
    have b : lk (del T Z) h u i = l := Fin.succAbove_right_injective (t.c.next.symm.trans Rm.a.c.next)
    rw [← hl] at b
    have := lk_inj D.regular e (by omega) (by omega) b
    omega

theorem deg_del (D : Del.Hyp T Z) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u)) (i : Fin n) :
    (T.nbr (Z.succAbove i)).card = ((del T Z).nbr i).card + if i = h ∨ i = l ∨ i = u then 1 else 0 := by
  rw [← card_nbr D.r i]; congr 1; simp only [D.edge_iff Rm]

/-- the word around the hub -/
theorem word_del (D : Del.Hyp T Z) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u)) (d4 : ∀ v, 4 ≤ ((del T Z).nbr v).card) :
    (Wide.flip T).word (Z.succAbove h) Z = up3 (wd (del T Z) h u) := by
  obtain ⟨e, hl⟩ := rim_end D Rm
  obtain ⟨hl', lu, uh⟩ := D.ne_rim Rm
  have r := D.regular
  have dh : (T.nbr (Z.succAbove h)).card = ((del T Z).nbr h).card + 1 := by rw [deg_del D Rm, if_pos (Or.inl rfl)]
  have w0 : (Wide.flip T).word (Z.succAbove h) Z = (List.range (T.nbr (Z.succAbove h)).card).map fun i => (T.nbr (lk T (Z.succAbove h) Z i)).card := rfl
  rw [w0, dh, List.range_succ_eq_map, List.map_cons, List.map_map, up3, wd_len]
  refine congrArg₂ _ D.d3 (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.mp hi
  show (T.nbr (lk T (Z.succAbove h) Z (i + 1))).card = _
  rw [lk_del D Rm i hi, deg_del D Rm]
  have a : (wd (del T Z) h u).getD i 0 = ((del T Z).nbr (lk (del T Z) h u i)).card - 4 := by
    rw [List.getD_eq_getElem _ _ (by rw [wd_len]; exact hi)]; simp [wd, cd]
  have nh := (r.ne (lk_edge r e i)).symm
  have iu : lk (del T Z) h u i = u ↔ i = 0 := ⟨fun q => lk_inj r e hi (by omega) q, fun q => by rw [q]; rfl⟩
  have il : lk (del T Z) h u i = l ↔ i = ((del T Z).nbr h).card - 1 := ⟨fun q => lk_inj r e hi (by omega) (q.trans hl.symm), fun q => by rw [q]; exact hl⟩
  rw [a, Nat.sub_add_cancel (d4 _)]
  congr 1
  simp only [nh, false_or, iu, il, or_comm]

/-- the numbers of all vertices -/
theorem num_del (D : Del.Hyp T Z) (Rm : Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u)) (d4 : ∀ v, 4 ≤ ((del T Z).nbr v).card) {N : List ℕ} (nn : CntO (del T Z) h N) (k : ℕ) (k4 : 4 ≤ k) (k8 : k ≤ 8) :
    (univ.filter fun v => (T.nbr v).card = k).card = (num3 N (wd (del T Z) h u)).getD (k - 4) 0 := by
  obtain ⟨e, hl⟩ := rim_end D Rm
  obtain ⟨hl', lu, uh⟩ := D.ne_rim Rm
  have r := D.regular
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  have hd : 0 < ((del T Z).nbr h).card := by have := r.degree h; omega
  let f : ℕ → ℤ := fun d => if d = j + 4 then 1 else 0
  have dn := nn (j + 4) k4 k8
  rw [Nat.add_sub_cancel] at dn ⊢
  have s1 : ((univ.filter fun v => (T.nbr v).card = j + 4).card : ℤ) = f 3 + ∑ i, f (T.nbr (Z.succAbove i)).card := by
    rw [card_filter, Nat.cast_sum, Fin.sum_univ_succAbove _ Z, D.d3]
    simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have s2 : ((univ.filter fun v => v ≠ h ∧ ((del T Z).nbr v).card = j + 4).card : ℤ) = ∑ i, f ((del T Z).nbr i).card - f ((del T Z).nbr h).card := by
    have a : ∑ i, f ((del T Z).nbr i).card = f ((del T Z).nbr h).card + ∑ i ∈ univ.erase h, f ((del T Z).nbr i).card := (add_sum_erase _ _ (mem_univ h)).symm
    rw [a, add_sub_cancel_left, show (univ.filter fun v => v ≠ h ∧ ((del T Z).nbr v).card = j + 4) = (univ.erase h).filter fun v => ((del T Z).nbr v).card = j + 4 by ext v; simp, card_filter, Nat.cast_sum]
    simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have s3 : ∑ i, (f (T.nbr (Z.succAbove i)).card - f ((del T Z).nbr i).card) = (f (((del T Z).nbr h).card + 1) - f ((del T Z).nbr h).card) + (f (((del T Z).nbr l).card + 1) - f ((del T Z).nbr l).card) +
      (f (((del T Z).nbr u).card + 1) - f ((del T Z).nbr u).card) := by
    rw [sum_three (a := h) (b := l) (c := u) _ hl' lu uh fun i a b c => by rw [deg_del D Rm, if_neg (by tauto)]; simp, deg_del D Rm, deg_del D Rm, deg_del D Rm, if_pos (Or.inl rfl), if_pos (Or.inr (Or.inl rfl)),
      if_pos (Or.inr (Or.inr rfl))]
  rw [sum_sub_distrib] at s3
  have x0 : (wd (del T Z) h u).getD 0 0 + 4 = ((del T Z).nbr u).card := by
    rw [List.getD_eq_getElem _ _ (by rw [wd_len]; exact hd)]
    have := d4 u
    simp only [wd, cd, List.getElem_map, List.getElem_range, lk_zero]; omega
  have x1 : (wd (del T Z) h u).getD ((wd (del T Z) h u).length - 1) 0 + 4 = ((del T Z).nbr l).card := by
    rw [wd_len, List.getD_eq_getElem _ _ (by rw [wd_len]; omega)]
    have := d4 l
    simp only [wd, cd, List.getElem_map, List.getElem_range, hl]; omega
  have g : (num3 N (wd (del T Z) h u)).getD j 0 = (N.getD j 0 + (if (wd (del T Z) h u).length + 1 = j + 4 then 1 else 0) + (if (wd (del T Z) h u).getD 0 0 + 1 = j then 1 else 0) +
      if (wd (del T Z) h u).getD ((wd (del T Z) h u).length - 1) 0 + 1 = j then 1 else 0) - ((if (wd (del T Z) h u).getD 0 0 = j then 1 else 0) + if (wd (del T Z) h u).getD ((wd (del T Z) h u).length - 1) 0 = j then 1 else 0) := by
    unfold num3
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, List.getElem_range]
  rw [g, wd_len, ← wd_len (T := del T Z) h u, ← dn]
  generalize (wd (del T Z) h u).getD 0 0 = a at x0 ⊢
  generalize (wd (del T Z) h u).getD ((wd (del T Z) h u).length - 1) 0 = b at x1 ⊢
  rw [wd_len]
  rw [← x0, ← x1] at s3
  have f3 : f 3 = 0 := if_neg (by omega)
  have fh : f (((del T Z).nbr h).card + 1) = ((if ((del T Z).nbr h).card + 1 = j + 4 then 1 else 0 : ℕ) : ℤ) := by simp [f]
  have fa : f (a + 4 + 1) = ((if a + 1 = j then 1 else 0 : ℕ) : ℤ) := by simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; congr 1; exact propext (by omega)
  have fb : f (b + 4 + 1) = ((if b + 1 = j then 1 else 0 : ℕ) : ℤ) := by simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; congr 1; exact propext (by omega)
  have ga : f (a + 4) = ((if a = j then 1 else 0 : ℕ) : ℤ) := by simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; congr 1; exact propext (by omega)
  have gb : f (b + 4) = ((if b = j then 1 else 0 : ℕ) : ℤ) := by simp only [f, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]; congr 1; exact propext (by omega)
  rw [fh, fa, fb, ga, gb] at s3
  rw [f3, zero_add] at s1
  generalize (if ((del T Z).nbr h).card + 1 = j + 4 then 1 else 0 : ℕ) = X1 at *
  generalize (if a + 1 = j then 1 else 0 : ℕ) = X2 at *
  generalize (if b + 1 = j then 1 else 0 : ℕ) = X3 at *
  generalize (if a = j then 1 else 0 : ℕ) = X4 at *
  generalize (if b = j then 1 else 0 : ℕ) = X5 at *
  omega

/-- the mirror image has the same words -/
theorem imgs_rev (L : List ℕ) (h0 : 0 < L.length) : L.reverse ∈ Wide.imgs L ∧ L ∈ Wide.imgs L := by
  unfold Wide.imgs
  simp only [List.mem_flatMap, List.mem_range]
  exact ⟨⟨0, h0, by simp [Wide.turned]⟩, ⟨0, h0, by simp [Wide.turned]⟩⟩

theorem cov3_ok {D : ℕ} {p : List (ℕ × ℕ)} {m : ℕ} (k : cov3 D p m = true) {w : List ℕ} (wl : w.length = D) (D2 : 2 ≤ D) (w4 : ∀ a ∈ w, a < 4) (hp : (w.getD 0 0, w.getD (D - 1) 0) ∈ p) :
    m.testBit (cod w) = true := by
  unfold cov3 at k
  simp only [fast_force] at k
  have lt : cod w < 4 ^ D := wl ▸ cod_lt w4
  rcases or2_iff.mp (all_iff.mp k (cod w) lt) with k | k
  · exact k
  exfalso
  obtain ⟨a, t, rfl⟩ : ∃ a t, w = a :: t := by
    cases w with
    | nil => simp at wl; omega
    | cons a t => exact ⟨a, t, rfl⟩
  have tn : t ≠ [] := fun q => by rw [q] at wl; simp at wl; omega
  obtain ⟨z, b, rfl⟩ : ∃ z b, t = z ++ [b] := ⟨_, _, (List.dropLast_append_getLast tn).symm⟩
  have zl : z.length + 2 = D := by simpa using wl
  have e1 : (a :: (z ++ [b])).getD 0 0 = a := rfl
  have e2 : (a :: (z ++ [b])).getD (D - 1) 0 = b := by
    rw [show D - 1 = z.length + 1 by omega, List.getD_cons_succ]; simp
  rw [e1, e2] at hp
  have a4 : a < 4 := w4 a (by simp)
  have cz : cod (a :: z) < 4 ^ (z.length + 1) := by
    have := cod_lt (w := a :: z) fun x hx => w4 x (by simp only [List.mem_cons, List.mem_append] at hx ⊢; tauto)
    simpa using this
  have m1 : cod (a :: (z ++ [b])) % 4 = a := by rw [cod_cons]; omega
  have m2 : cod (a :: (z ++ [b])) / 4 ^ (D - 1) = b := by
    rw [← List.cons_append, cod_app, List.length_cons, show D - 1 = z.length + 1 by omega, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt cz, zero_add]
  have k := allL_iff.mp k _ hp
  have q1 : Nat.mod (cod (a :: (z ++ [b]))) 4 = a := m1
  have q2 : Nat.div (cod (a :: (z ++ [b]))) (Nat.pow 4 (Nat.sub D 1)) = b := m2
  rw [q1, q2] at k
  rcases or2_iff.mp k with k | k <;> · simp at k

/-- **The greatest neighbour `H` of the vertex `Z` of degree 3.** -/
theorem hub_three {m : ℕ} {l0 : List ℕ} {L : List Bk} (G : Good c0 m l0 L) (h1 : c0 < 1) (M : Metric T c0 Y R g) (s : Sep c0 Y) (r : T.Regular) (dg : (∑ v, (T.nbr v).card) + 12 = 6 * (n + 1))
    (z3 : (T.nbr Z).card = 3) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (T.edge Z x ∧ T.edge Z u ∧ T.edge Z y))
    {D : ℕ} {p : List (ℕ × ℕ)} {cls : List HCls} {E : List (List E3)} (D4 : 4 ≤ D) (kA : clsAll ⟨n, D, 0, 0, 0, 0⟩ cls = true) (kE : ∀ l ∈ E, allL (e3OK L cls) l = true)
    (kG : setA D (toEn E) 0 (cov3 D p) = true) {H A B : Fin (n + 1)} (nZ : T.nbr Z = {A, B, H}) (HA : H ≠ A) (HB : H ≠ B) (AB : A ≠ B) (hH : (T.nbr H).card = D + 1) {a b : ℕ}
    (hA : (T.nbr A).card = a + 5) (hB : (T.nbr B).card = b + 5) (ab : (a, b) ∈ p) (ba : (b, a) ∈ p) (reg : ∀ v, v ≠ Z → v ≠ H → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    ∃ c ∈ cls, ∃ x ∈ c.W, (∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => (T.nbr v).card = k).card = (num3 [c.n0, c.n1, c.n2, c.n3] x).getD (k - 4) 0) ∧ ∃ u, T.edge H u ∧ T.word H u ∈ Wide.imgs (up3 x) := by
  have eZ (v : Fin (n + 1)) : T.edge Z v ↔ v = A ∨ v = B ∨ v = H := by rw [← mem_nbr, nZ]; simp
  have D3 : Del.Hyp T Z := ⟨r, z3, fun v e => by
    rcases (eZ v).mp e with rfl | rfl | rfl
    · omega
    · omega
    · omega⟩
  have ZA := (eZ A).mpr (Or.inl rfl)
  have ZB := (eZ B).mpr (Or.inr (Or.inl rfl))
  have ZH := (eZ H).mpr (Or.inr (Or.inr rfl))
  obtain ⟨h, rfl⟩ := Fin.exists_succAbove_eq (r.ne ZH).symm
  obtain ⟨a', rfl⟩ := Fin.exists_succAbove_eq (r.ne ZA).symm
  obtain ⟨b', rfl⟩ := Fin.exists_succAbove_eq (r.ne ZB).symm
  have inj := Fin.succAbove_right_injective (p := Z)
  have ha : h ≠ a' := fun q => HA (congrArg _ q)
  have hb : h ≠ b' := fun q => HB (congrArg _ q)
  have a'b : a' ≠ b' := fun q => AB (congrArg _ q)
  -- the orientation
  obtain ⟨u, l, Rm, uv⟩ : ∃ u l, Rim T Z (Z.succAbove h) (Z.succAbove l) (Z.succAbove u) ∧ ((u = a' ∧ l = b') ∨ (u = b' ∧ l = a')) := by
    have third {x y w : Fin n} (R : Rim T Z (Z.succAbove x) (Z.succAbove y) (T.turn Z (Z.succAbove y))) (S : T.edge Z (Z.succAbove w)) (wx : w ≠ x) (wy : w ≠ y) :
        Rim T Z (Z.succAbove x) (Z.succAbove y) (Z.succAbove w) := by
      rcases D3.nbrs R S with q | q | q
      · exact absurd (inj q) wx
      · exact absurd (inj q) wy
      · rw [q]; exact R
    rcases D3.adj ZH ZB HB with t | t
    · exact ⟨a', b', third (D3.ring t) ZA ha.symm a'b, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b', a', (third (D3.ring t) ZA a'b ha.symm).rot, Or.inr ⟨rfl, rfl⟩⟩
  have r' := D3.regular
  have cl' := D3.clique cl
  obtain ⟨e, hl⟩ := rim_end D3 Rm
  have dd := deg_del D3 Rm
  have hD : ((del T Z).nbr h).card = D := by have := dd h; rw [if_pos (Or.inl rfl), hH] at this; omega
  have ra : ((del T Z).nbr a').card = a + 4 := by
    have := dd a'; rw [if_pos (by rcases uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp), hA] at this; omega
  have rb : ((del T Z).nbr b').card = b + 4 := by
    have := dd b'; rw [if_pos (by rcases uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp), hB] at this; omega
  have rA := (reg _ (Z.succAbove_ne a') HA.symm).2
  have rB := (reg _ (Z.succAbove_ne b') HB.symm).2
  have reg' (v : Fin n) (vh : v ≠ h) : 4 ≤ ((del T Z).nbr v).card ∧ ((del T Z).nbr v).card ≤ 7 := by
    by_cases q : v = a'
    · rw [q, ra]; omega
    by_cases q' : v = b'
    · rw [q', rb]; omega
    have x := dd v
    rw [if_neg (by rcases uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> tauto)] at x
    have := reg _ (Z.succAbove_ne v) fun q => vh (inj q)
    omega
  have d4 (v : Fin n) : 4 ≤ ((del T Z).nbr v).card := by
    by_cases q : v = h
    · rw [q, hD]; exact D4
    · exact (reg' v q).1
  -- the class
  obtain ⟨n0, n1, n2, n3, nn, t1, t2⟩ : ∃ n0 n1 n2 n3 : ℕ, CntO (del T Z) h [n0, n1, n2, n3] ∧ n0 + n1 + n2 + n3 + 1 = n ∧ 4 * n0 + 5 * n1 + 6 * n2 + 7 * n3 + D + 12 = 6 * n := by
    let N : ℕ → ℕ := fun j => (univ.filter fun v => v ≠ h ∧ ((del T Z).nbr v).card = j + 4).card
    have z8 : N 4 = 0 := card_eq_zero.mpr (filter_eq_empty_iff.mpr fun v _ q => by have := reg' v q.1; omega)
    have ct : ∀ j < 5, ((univ.erase h).filter fun v => ((del T Z).nbr v).card = j + 4).card = nth [N 0, N 1, N 2, N 3, 0] j := fun j hj => by
      rw [show ((univ.erase h).filter fun v => ((del T Z).nbr v).card = j + 4) = univ.filter fun v => v ≠ h ∧ ((del T Z).nbr v).card = j + 4 by ext v; simp]
      interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · exact z8
    have fb := fib5 (T := del T Z) (S := univ.erase h) (fun v hv => ⟨(reg' v (by simpa using hv)).1, (reg' v (by simpa using hv)).2.trans (by norm_num)⟩) ct
    refine ⟨N 0, N 1, N 2, N 3, fun k k4 k8 => ?_, ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
      rw [Nat.add_sub_cancel]
      have : j < 5 := by omega
      interval_cases j
      · rfl
      · rfl
      · rfl
      · rfl
      · exact z8
    · have x := fb fun _ => 1
      rw [sum_const, card_erase_of_mem (mem_univ h), card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at x
      have x : ((n - 1 : ℕ) : ℤ) = (N 0 : ℤ) * 1 + N 1 * 1 + N 2 * 1 + N 3 * 1 + ((0 : ℕ) : ℤ) * 1 := x
      have := Fin.pos h
      omega
    · have x := fb fun d => (d : ℤ)
      have y := D3.degsum dg
      rw [← add_sum_erase _ _ (mem_univ h), hD] at y
      have x : ∑ v ∈ univ.erase h, (((del T Z).nbr v).card : ℤ) = (N 0 : ℤ) * ((4 : ℕ) : ℤ) + N 1 * ((5 : ℕ) : ℤ) + N 2 * ((6 : ℕ) : ℤ) + N 3 * ((7 : ℕ) : ℤ) + ((0 : ℕ) : ℤ) * ((8 : ℕ) : ℤ) := x
      rw [← Nat.cast_sum] at x
      omega
  obtain ⟨c, hc, rfl, rfl, rfl, rfl⟩ := cls_ex kA (a := n0) (b := n1) (c := n2) (d := n3) t1 t2
  -- the word
  have wl : (wd (del T Z) h u).length = D := by rw [wd_len, hD]
  have w4 : ∀ a ∈ wd (del T Z) h u, a < 4 := fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
    have := (reg' _ (r'.ne (lk_edge r' e i)).symm).2
    unfold cd; omega
  have g0 : (wd (del T Z) h u).getD 0 0 = ((del T Z).nbr u).card - 4 := by
    rw [List.getD_eq_getElem _ _ (by rw [wl]; omega)]; simp [wd, cd, lk_zero]
  have g1 : (wd (del T Z) h u).getD (D - 1) 0 = ((del T Z).nbr l).card - 4 := by
    rw [List.getD_eq_getElem _ _ (by rw [wl]; omega)]; rw [hD] at hl; simp [wd, cd, hl]
  obtain ⟨m', k, hm⟩ := setA_ok kG
  have bit := cov3_ok k wl (by omega) w4 (by
    rw [g0, g1]
    rcases uv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [ra, rb]; exact ab
    · rw [ra, rb]; exact ba)
  rcases hm _ bit with q | ⟨l', hl', en', he', t, ew, ln, t4, q⟩
  · exact absurd q (by simp)
  obtain ⟨l2, hl2, rfl⟩ := List.mem_map.mp hl'
  obtain ⟨en, he, rfl⟩ := List.mem_map.mp he'
  obtain rfl : en.w = t := List.cons.inj ew |>.2
  have ok := allL_iff.mp (kE _ hl2) _ he
  refine ⟨c, hc, en.w, ?_⟩
  rcases q with q | q
  · have q := cod_inj (by rw [wl, ln]) w4 t4 q
    have x := one3 G h1 ok D3 M s cl' Rm d4 (fun v vh => (reg' v vh).2) hc nn (wd_word d4 q)
    refine ⟨x, fun k k4 k8 => by rw [← q]; exact num_del D3 Rm d4 nn k k4 k8, T.turn Z (Z.succAbove h), ?_, ?_⟩
    · exact (r.corner ZH).b.edge
    · have f := Wide.word_flip (T := Wide.flip T) (v := Z.succAbove h) (u := T.turn Z (Z.succAbove h)) (Wide.flip_regular r r.pure).pure (Wide.flip_regular r r.pure) (r.corner ZH).b.edge
      have f : T.word (Z.succAbove h) (T.turn Z (Z.succAbove h)) = ((Wide.flip T).word (Z.succAbove h) (T.turn (Z.succAbove h) (T.turn Z (Z.succAbove h)))).reverse := f
      rw [(r.corner ZH).b.next, word_del D3 Rm d4, q] at f
      rw [f]
      exact (imgs_rev _ (by simp [up3])).1
  · have q := cod_inj (by rw [wl, List.length_reverse, ln]) w4 (fun a ha => t4 a (List.mem_reverse.mp ha)) q
    have F := dflip D3
    have Rf := rflip D3 Rm
    have q' : wd (del (Wide.flip T) Z) h l = en.w := by rw [wd_flip3 D3 e hl, q, List.reverse_reverse]
    have Mf : Metric (Wide.flip T) c0 Y (fun x u => R u x) (fun x u => g u x) := by have := M.flip r; rwa [← Wide.flip_eq r] at this
    have x := one3 G h1 ok F Mf s (clflip D3 cl') Rf d4 (fun v vh => (reg' v vh).2) hc nn (wd_word (T := del (Wide.flip T) Z) d4 q')
    refine ⟨x, fun k k4 k8 => by rw [← q']; exact num_del F Rf d4 nn k k4 k8, Z, r.rev ZH, ?_⟩
    have f := word_del F Rf d4
    have f : T.word (Z.succAbove h) Z = up3 (wd (del (Wide.flip T) Z) h l) := f
    rw [f, q']
    exact (imgs_rev _ (by simp [up3])).2
end Tammes.Star
#print axioms Tammes.Star.hub_three
