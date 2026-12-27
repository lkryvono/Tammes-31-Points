import Tammes.RepSum
import Tammes.RepUnit

/-! # The rule of the representative: soundness

`P v`: price of the star `v` in the plain table. `F v = ∑ x, sW T d P b v x`: the weighted sum for the centre `v`. Among the oriented stars of the centres of degree `d` with
`F v ≤ B` one has the least key (`MinFan`); at this star the test `rep` never applies (`rep_ok`). -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {w : ℕ} {V : View} {φ : ℕ → Fin nv} {i j g n e a d D b B : ℕ} {K : ℕ → Bool} {Tb : Tr} {P : Fin nv → ℕ} {v0 : Fin nv × Fin nv}

/-! ## The order of the oriented stars -/

/-- number of the word of the star `v`, read from `u` -/
def wn (T : Atlas nv) (v u : Fin nv) : ℕ := num4 1 (letters T v (deg T v) u)
/-- first more neighbours of degree `d`, then the smaller word, then the smaller opposite degrees -/
def key (T : Atlas nv) (d : ℕ) (v u : Fin nv) : ℕᵒᵈ ×ₗ ℕ ×ₗ List ℕ := toLex (OrderDual.toDual (WideW.kd T d v), toLex (wn T v u, oppl T v (deg T v) u))

theorem key_lt {T T' : Atlas nv} {v u v' u' : Fin nv} (h : WideW.kd T' d v' < WideW.kd T d v ∨ WideW.kd T' d v' = WideW.kd T d v ∧
    (wn T v u < wn T' v' u' ∨ wn T v u = wn T' v' u' ∧ oppl T v (deg T v) u < oppl T' v' (deg T' v') u')) : key T d v u < key T' d v' u' := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, k⟩
  · exact Or.inl (OrderDual.toDual_lt_toDual.mpr h)
  · refine Or.inr ⟨congrArg OrderDual.toDual h.symm, ?_⟩
    show toLex _ < toLex _
    rw [Prod.Lex.toLex_lt_toLex]; exact k

theorem kd_ori (g : ℕ) (T : Atlas nv) (d : ℕ) (v : Fin nv) : WideW.kd (Ori g T) d v = WideW.kd T d v := by unfold Ori; split_ifs <;> rfl
theorem sW_ori (g : ℕ) (T : Atlas nv) (v x : Fin nv) : WideW.sW (Ori g T) d P b v x = WideW.sW T d P b v x := by unfold Ori; split_ifs <;> rfl

/-- a centre that may be chosen -/
def Elig (T : Atlas nv) (d b B : ℕ) (P : Fin nv → ℕ) (v : Fin nv) : Prop := deg T v = d ∧ ∑ x, WideW.sW T d P b v x ≤ B
theorem elig_ori (g : ℕ) (T : Atlas nv) (v : Fin nv) : Elig (Ori g T) d b B P v ↔ Elig T d b B P v := by unfold Ori; split_ifs <;> rfl

/-- `v0`: centre and first neighbour of the least oriented star -/
structure MinFan (T : Atlas nv) (d b B : ℕ) (P : Fin nv → ℕ) (v0 : Fin nv × Fin nv) : Prop where
  el : Elig T d b B P v0.1
  ed : T.edge v0.1 v0.2
  le : ∀ g v u, Elig T d b B P v → T.edge v u → key T d v0.1 v0.2 ≤ key (Ori g T) d v u

theorem ori_ori (g h : ℕ) (T : Atlas nv) : ∃ k, Ori g (Ori h T) = Ori k T := by
  by_cases h0 : h = 0
  · exact ⟨g, by rw [h0]; rfl⟩
  · by_cases g0 : g = 0
    · exact ⟨h, by rw [g0]; rfl⟩
    · refine ⟨0, ?_⟩
      unfold Ori; rw [if_neg g0, if_neg h0, if_pos rfl]; rfl

/-- There is a least oriented star, in `T` or in the mirror image. -/
theorem exists_minFan (r : T.Regular) (h : ∃ v, Elig T d b B P v) : ∃ g v0, MinFan (Ori g T) d b B P v0 := by
  let S : Finset (Fin 2 × Fin nv × Fin nv) := univ.filter fun x => Elig T d b B P x.2.1 ∧ T.edge x.2.1 x.2.2
  have ne : S.Nonempty := by
    obtain ⟨v, hv⟩ := h
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := (r.degree v); omega)
    exact ⟨(0, v, u), mem_filter.mpr ⟨mem_univ _, hv, mem_nbr.mp hu⟩⟩
  obtain ⟨⟨g, v, u⟩, hm, mi⟩ := exists_min_image S (fun x => key (Ori x.1.val T) d x.2.1 x.2.2) ne
  obtain ⟨-, h1, h2⟩ := mem_filter.mp hm
  refine ⟨g.val, (v, u), (elig_ori _ _ _).mpr h1, Ori.edge.mpr h2, fun g' v' u' e' k' => ?_⟩
  obtain ⟨k, hk⟩ := ori_ori g' g.val T
  rw [hk]
  have := mi (if k = 0 then 0 else 1, v', u') (mem_filter.mpr ⟨mem_univ _, (elig_ori _ _ _).mp e', Ori.edge.mp k'⟩)
  have eq : Ori (if k = 0 then (0 : Fin 2) else 1).val T = Ori k T := by
    unfold Ori; split_ifs <;> simp_all
  dsimp only at this
  rw [eq] at this; exact this

/-! ## The table -/

/-- the entry of a star with the price `x` and `k` neighbours of the degree `d` -/
structure Val (T : Atlas nv) (Tb : Tr) (d b : ℕ) (P : Fin nv → ℕ) : Prop where
  one : rget Tb 1 = 0
  small : ∀ v, b * P v ≤ 0xffffff
  eq : ∀ g v u, T.edge v u → ent Tb (Ori g T) v u = enc3 (b * P v) (WideW.kd T d v)

theorem land24 (x : ℕ) : Nat.land x 0xffffff = x % 2 ^ 24 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 24 - 1 = 0xffffff by norm_num]; rfl
theorem shr' (a k : ℕ) : Nat.shiftRight a k = a / 2 ^ k := Nat.shiftRight_eq_div_pow a k
theorem enc3_eq (x k : ℕ) : enc3 x k = x / k + 2 ^ 24 * (x + 2 ^ 24 * (256 + k)) := by
  show x / k + (x * 16777216 + (256 + k) * 281474976710656) = _
  rw [show (16777216 : ℕ) = 2 ^ 24 by norm_num, show (281474976710656 : ℕ) = 2 ^ 24 * 2 ^ 24 by norm_num]; ring
theorem enc3_lt {x k : ℕ} (hx : x ≤ 0xffffff) : x / k < 2 ^ 24 ∧ x < 2 ^ 24 := by
  have h : x < 2 ^ 24 := lt_of_le_of_lt hx (by norm_num)
  exact ⟨(Nat.div_le_self x k).trans_lt h, h⟩
theorem enc3_0 {x k : ℕ} (hx : x ≤ 0xffffff) : Nat.land (enc3 x k) 0xffffff = x / k := by
  rw [land24, enc3_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc3_lt hx).1]
theorem enc3_1 {x k : ℕ} (hx : x ≤ 0xffffff) : Nat.land (Nat.shiftRight (enc3 x k) 24) 0xffffff = x := by
  rw [land24, shr', enc3_eq, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (enc3_lt hx).1, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (enc3_lt (k := k) hx).2]
theorem enc3_2 {x k : ℕ} (hx : x ≤ 0xffffff) : Nat.shiftRight (enc3 x k) 48 = 256 + k := by
  rw [shr', enc3_eq, show (2 : ℕ) ^ 48 = 2 ^ 24 * 2 ^ 24 by norm_num, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (enc3_lt hx).1, zero_add,
    Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (enc3_lt (k := k) hx).2, zero_add]

/-- weight of a star whose centre is a neighbour of the root -/
def lw (T : Atlas nv) (d b : ℕ) (P : Fin nv → ℕ) (x : Fin nv) : ℕ := b * P x / WideW.kd T d x
theorem Val.wt (H : Val T Tb d b P) {v u : Fin nv} (e : T.edge v u) : wt Tb T v u = lw T d b P v := by
  have := H.eq 0 v u e
  rw [show Ori 0 T = T from rfl] at this
  rw [Rep.wt, this, enc3_0 (H.small v)]; rfl

/-! ## Two weighted sums -/

/-- the neighbours of `v` of another degree -/
def nb' (T : Atlas nv) (d : ℕ) (v : Fin nv) : Finset (Fin nv) := (T.nbr v).filter fun x => deg T x ≠ d
/-- the part of the weighted sum that does not depend on the centre -/
def rest (T : Atlas nv) (d : ℕ) (P : Fin nv → ℕ) : ℕ := ∑ x ∈ univ.filter (fun x => deg T x ≠ d ∧ WideW.kd T d x = 0), P x

theorem sum_sW (r : T.Regular) {v : Fin nv} (hv : deg T v = d) : ∑ x, WideW.sW T d P b v x = b * P v + ∑ x ∈ nb' T d v, lw T d b P x + rest T d P := by
  have pt : ∀ x, WideW.sW T d P b v x = (if x = v then b * P x else 0) + (if x ∈ nb' T d v then lw T d b P x else 0) + if deg T x ≠ d ∧ WideW.kd T d x = 0 then P x else 0 := by
    intro x
    unfold WideW.sW
    by_cases h1 : x = v
    · subst h1; simp [nb', hv]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : deg T x = d
    · simp [nb', h2]
    rw [if_neg h2]
    by_cases h3 : T.edge x v
    · have k : WideW.kd T d x ≠ 0 := (card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_nbr.mpr h3, hv⟩⟩ : 0 < WideW.kd T d x).ne'
      have m : x ∈ nb' T d v := mem_filter.mpr ⟨mem_nbr.mpr (r.rev h3), h2⟩
      rw [if_pos h3, if_pos m, if_neg (by simp [k])]; simp [lw]
    · have m : x ∉ nb' T d v := fun h => h3 (r.rev (mem_nbr.mp (mem_filter.mp h).1))
      rw [if_neg h3, if_neg m]; simp [h2]
  simp only [pt, sum_add_distrib]
  rw [sum_ite_eq' univ v, if_pos (mem_univ v), rest, sum_filter, ← sum_filter (s := univ) (p := fun x => x ∈ nb' T d v)]
  congr 3
  ext x; simp

theorem elig_of (r : T.Regular) {y v : Fin nv} (hv : Elig T d b B P v) (hy : deg T y = d) {A : Finset (Fin nv)} (hA : ∀ x ∈ A, x ∈ nb' T d v ∧ x ∉ nb' T d y)
    (h : b * P y + ∑ x ∈ (nb' T d y).filter (fun x => x ∉ nb' T d v), lw T d b P x ≤ b * P v + ∑ x ∈ A, lw T d b P x) : Elig T d b B P y := by
  refine ⟨hy, le_trans ?_ hv.2⟩
  rw [sum_sW r hy, sum_sW r hv.1]
  have s1 := sum_filter_add_sum_filter_not (nb' T d y) (fun x => x ∈ nb' T d v) (lw T d b P)
  have s2 := sum_filter_add_sum_filter_not (nb' T d v) (fun x => x ∈ nb' T d y) (lw T d b P)
  have c : (nb' T d y).filter (fun x => x ∈ nb' T d v) = (nb' T d v).filter (fun x => x ∈ nb' T d y) := by ext x; simp only [mem_filter]; exact and_comm
  have le : ∑ x ∈ A, lw T d b P x ≤ ∑ x ∈ (nb' T d v).filter (fun x => x ∉ nb' T d y), lw T d b P x :=
    sum_le_sum_of_subset fun x hx => mem_filter.mpr (hA x hx)
  rw [c] at s1
  omega

/-! ## Soundness -/

theorem other_ok {L y u Q r f py pr ky kr : ℕ} (e1 : Nat.land (Nat.shiftRight e 24) 0xffffff = py) (f1 : Nat.land (Nat.shiftRight f 24) 0xffffff = pr)
    (e2 : Nat.shiftRight e 48 = 256 + ky) (f2 : Nat.shiftRight f 48 = 256 + kr) (h : other Tb w L D n y g u Q a r e f = true) :
    left Tb w L D y (Nat.land (Nat.shiftRight w (Nat.mul 32 y)) low) (fun s => right Tb w L D y (Nat.ble s) 7 Q 0 pr) n u py = true ∧
      (kr < ky ∨ kr = ky ∧ words w L y g u n a r = true) := by
  unfold other at h
  rw [e1, f1, e2, f2] at h
  simp only [brec, nbeq, decide_eq_true_eq] at h
  split_ifs at h with n0 n1 q1 q2
  · exact ⟨h, Or.inl (by have := Nat.ble_eq.mp q1; omega)⟩
  · rename_i k0; exact ⟨h, Or.inr ⟨by omega, k0⟩⟩
  · contradiction

/-- **At the least oriented star the test of a witness never applies.** -/
theorem rep_ok (r : T.Regular) (p : T.Pure) (cap : Cap T) (H : Val T Tb d b P) (hD : D = 192 + 8 * d) (hd : 4 ≤ d) (M0 : MinFan T d b B P v0) :
    NoRep (rep Tb D d) T v0 := by
  intro ds w V φ Hs h E f1 n2 f2 Re
  have R : Rd T w V φ := ⟨E, ⟨_, Re.map⟩, Re.lab⟩
  have id1 : V.id 1 := ⟨le_rfl, E.n1⟩
  have id2 : V.id 2 := ⟨by norm_num, n2⟩
  have d1 : deg T (φ 1) = d := by rw [f1]; exact M0.el.1
  have e1 : T.edge (φ 1) (φ 2) := by rw [f1, f2]; exact M0.ed
  cases ds with
  | nil => exact absurd h (by simp [rep])
  | cons z ds =>
  change rep1 Tb D d w (Nat.land w low0) (Nat.land z 248) (Nat.land (Nat.shiftRight z 5) 248) (Nat.land (Nat.shiftRight z 13) 1) (Nat.shiftRight z 16) = true at h
  obtain ⟨y, y31, hy⟩ := land248 z
  obtain ⟨u, u31, hu⟩ := land248 (Nat.shiftRight z 5)
  rw [hy, hu] at h
  generalize Nat.land (Nat.shiftRight z 13) 1 = g at h
  generalize Nat.shiftRight z 16 = Q at h
  unfold rep1 at h
  rw [brec] at h
  split_ifs at h with c
  have c := Nat.eq_of_beq_eq_true c
  -- the centre
  obtain ⟨idy, dy⟩ : V.id y ∧ deg T (φ y) = d := by
    rcases R.dg y31 with z | ⟨id, -, -, z⟩
    · rw [z, hD] at c; omega
    · rw [z, hD] at c; exact ⟨id, by omega⟩
  -- its first neighbour
  have idu : V.id u := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ d by omega)
    rcases R.dg u31 with z | ⟨id, -⟩
    · exfalso
      change @Bool.rec (fun _ => Bool) _ false (Nat.beq (Nat.land (Nat.shiftRight (Nat.land w low0) (8 * u)) 255) 0) = true at h
      rw [z] at h; exact absurd h (by simp)
    · exact id
  obtain ⟨-, h, Ky⟩ := num_ok R r idy idu d u 1 u31 h
  obtain ⟨-, h, Kr⟩ := num_ok (g := 0) R r id1 id2 d 2 1 (by norm_num) h
  have ey : T.edge (φ y) (φ u) := by
    obtain ⟨x, -, -, h3, h4⟩ := Ky 0 (by omega)
    obtain ⟨-, -, -, e, -⟩ := R.go r h4
    rw [h3] at e; exact e
  have Fy : Full T V φ y := full_of R r p ey (by rw [← cap.deg, dy]) Ky
  have wy : num4 1 (letters (Ori g T) (φ y) d (φ u)) = wn (Ori g T) (φ y) (φ u) := by rw [wn, Ori.deg, dy]
  have wr : num4 1 (letters (Ori 0 T) (φ 1) d (φ 2)) = wn T (φ 1) (φ 2) := by rw [wn, d1]; rfl
  -- the key of the witness is smaller
  have fin : ∀ g, Elig T d b B P (φ y) → key (Ori g T) d (φ y) (φ u) < key T d (φ 1) (φ 2) → False := fun g el lt => by
    have := M0.le g (φ y) (φ u) el ey
    rw [← f1, ← f2] at this
    exact absurd lt (not_lt.mpr this)
  rw [brec, nbeq, wy, wr] at h
  split_ifs at h with y1
  · -- the same centre
    have y1 : y = 1 := by have := of_decide_eq_true y1; omega
    subst y1
    refine fin g (by rw [f1]; exact M0.el) (key_lt (Or.inr ⟨(kd_ori g T d _).symm, ?_⟩))
    rw [Ori.deg, d1]
    exact words_ok R r id1 id2 id1 idu h
  · -- another centre
    have ve := H.eq g (φ y) (φ u) ey
    have vf := H.eq 0 (φ 1) (φ 2) e1
    rw [ent] at ve vf
    change rget Tb (wn (Ori g T) (φ y) (φ u)) = _ at ve
    change rget Tb (wn T (φ 1) (φ 2)) = _ at vf
    rw [ve, vf] at h
    -- the sums
    have sums : left Tb w (Nat.land w low0) D (8 * y) (Nat.land (Nat.shiftRight w (Nat.mul 32 (8 * y))) low)
        (fun s => right Tb w (Nat.land w low0) D (8 * y) (Nat.ble s) 7 Q 0 (b * P (φ 1))) d (8 * u) (b * P (φ y)) = true → Elig T d b B P (φ y) := by
      intro h
      obtain ⟨s', h, le⟩ := left_ok (d := d) R r H.one hD id1 idy Fy d (φ u) u _ idu rfl ey h
      obtain ⟨A, hA, h⟩ := right_ok R r H.one hD id1 idy Fy 7 Q 0 _ h
      have h := Nat.le_of_ble_eq_true h
      obtain ⟨Bd, M⟩ := R.map
      have cn : (T.nbr (φ y)).card = d := by rw [← cap.deg, dy]
      have lr : ∑ k ∈ (range d).filter (fun k => deg T (T.ringAt (φ y) (φ u) k) ≠ d ∧ ¬T.edge (φ 1) (T.ringAt (φ y) (φ u) k)), wt Tb T (T.ringAt (φ y) (φ u) k) (φ y) =
          ∑ x ∈ (nb' T d (φ y)).filter (fun x => x ∉ nb' T d (φ 1)), lw T d b P x := by
        have im : (nb' T d (φ y)).filter (fun x => x ∉ nb' T d (φ 1)) = ((range d).filter (fun k => deg T (T.ringAt (φ y) (φ u) k) ≠ d ∧
            ¬T.edge (φ 1) (T.ringAt (φ y) (φ u) k))).image (T.ringAt (φ y) (φ u)) := by
          have := ringAt_image r ey
          rw [cn] at this
          have e : nb' T d (φ y) = ((range d).image (T.ringAt (φ y) (φ u))).filter fun x => deg T x ≠ d := by rw [this]; rfl
          rw [e, filter_image, filter_image, filter_filter]
          congr 1
          ext k
          have ek := ringAt_edge r ey k
          simp only [mem_filter, nb', mem_nbr, not_and, not_not]
          tauto
        rw [im, sum_image]
        · exact sum_congr rfl fun k _ => H.wt (r.rev (ringAt_edge r ey k))
        · have := ringAt_injOn r ey
          rw [cn] at this
          exact this.mono (by intro x hx; exact mem_coe.mpr (mem_filter.mp hx).1)
      have rr : ∑ i ∈ A, wt Tb T (φ i) (φ 1) = ∑ x ∈ A.image φ, lw T d b P x := by
        rw [sum_image fun i hi k hk e => M.inj _ _ (hA i hi).2.1 (hA k hk).2.1 e]
        exact sum_congr rfl fun i hi => H.wt (r.rev (hA i hi).2.2.2.1)
      rw [lr] at le
      rw [rr] at h
      refine elig_of r (v := φ 1) (by rw [f1]; exact M0.el) dy (A := A.image φ) (fun x hx => ?_) (le.trans h)
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
      obtain ⟨-, -, a1, a2, a3⟩ := hA i hi
      exact ⟨mem_filter.mpr ⟨mem_nbr.mpr a2, a1⟩, fun h => a3 (mem_nbr.mp (mem_filter.mp h).1)⟩
    obtain ⟨h, k⟩ := other_ok (enc3_1 (H.small _)) (enc3_1 (H.small _)) (enc3_2 (H.small _)) (enc3_2 (H.small _)) h
    refine fin g (sums h) (key_lt ?_)
    rw [kd_ori]
    rcases k with k | ⟨k, h⟩
    · exact Or.inl k
    · refine Or.inr ⟨k, ?_⟩
      rw [Ori.deg, d1, dy]
      exact words_ok R r id1 id2 idy idu h

end Tammes.Big.Rep
