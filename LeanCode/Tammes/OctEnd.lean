import Tammes.OctUnit
import Tammes.BiggFound
import Tammes.BiggEight

/-! # The tests of the finished states and the result, for degrees 4 to 8 and a closed hub of degree at most 9

The test `JC` (colours of the vertices, or a map of the list) does not depend on the degrees; the proofs are those of `Tammes/BiggEnd.lean` (written by work/e/oct/mk2.py).
`found`: the triangulation is a map of the list, or its mirror image is. -/

noncomputable section
open Finset
namespace Tammes.Bigg.Oct
open Hull27 Hull27.Atlas CertK
open Tammes.Bigg (JC colF codJ facesF fld fl_eq)
open Tammes.Bigg.W (faceF_eq GoodC pt perm_ok fin_val faces_ok facesM_ok darts_ok len_dec nodup_darts)
open Tammes.Big (K8)
open Tammes.Wide (lb symQ qf and_iff fc cn)
open scoped Classical
variable {nv : ℕ} {T : Atlas nv} {w : ℕ} {ψ : ℕ → Fin nv}

theorem Shape.map3 (F : Shape T w ψ) : FinCol.Map3 T (fun p => Nat.land (Nat.shiftRight w p) 2040) ψ where
  inj := F.inj
  onto := F.onto
  edge x y hx hy := by
    show _ ↔ Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 2040 ≠ 0
    rw [show 32 * (8 * y) + 8 * x = 8 * (32 * y + x) by ring, fl_eq]; exact F.edge x y hx hy
  tri x y hx hy h := by
    have h : Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 2040 ≠ 0 := h
    show ∃ z, lb nv z ∧ Nat.land (Nat.shiftRight w (32 * (8 * y) + 8 * x)) 2040 = 8 * z ∧ _
    rw [show 32 * (8 * y) + 8 * x = 8 * (32 * y + x) by ring, fl_eq] at h ⊢; exact F.tri x y hx hy h

/-- the colour test never accepts `T` -/
theorem colF_no {Q VN c F : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 32) (r : T.Regular) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (h : colF nv Q VN c F w = true) (S : Shape T w ψ) : False := by
  unfold colF facesF at h
  rw [faceF_eq] at h
  exact FinCol.no_col (c := c) n28 S.map3 pr r sy hV (fun F => ⟨_, Nat.le_add_left 1 _, rfl⟩) (fun F => ⟨_, by rw [Wide.fld248]; exact (Nat.mul_succ 8 _).symm⟩)
    (Wide.vertF_ok FinCol.ltV_false) h

variable [NeZero nv]

/-- the map of the labels -/
theorem map_ok (S : Shape T w ψ) {P Q : ℕ} (h : permC (8 * nv) P Q nv 0 = true) : ∃ φ : Fin nv → Fin nv, Function.Injective φ ∧
    ∀ a b c, a < nv → b < nv → c < nv → Nat.land (Nat.shiftRight w (32 * pt P b + pt P a)) 2040 = pt P c → T.Tri (φ (CertK.fin nv a)) (φ (CertK.fin nv b)) (φ (CertK.fin nv c)) := by
  have pm := perm_ok h
  refine ⟨fun a => ψ (pt P a.val / 8), fun a b e => ?_, fun a b c ha hb hc f => ?_⟩
  · obtain ⟨p, p1, p2, e1, e2⟩ := pm a.val (Nat.zero_le _) (by have := a.2; omega)
    obtain ⟨q, q1, q2, e3, e4⟩ := pm b.val (Nat.zero_le _) (by have := b.2; omega)
    have e : ψ (pt P a.val / 8) = ψ (pt P b.val / 8) := e
    rw [e1, e3, Nat.mul_div_cancel_left _ (by norm_num), Nat.mul_div_cancel_left _ (by norm_num)] at e
    have := S.inj p q ⟨p1, p2⟩ ⟨q1, q2⟩ e
    exact Fin.ext (by rw [← e2, ← e4, e1, e3, this])
  · obtain ⟨p, p1, p2, e1, -⟩ := pm a (Nat.zero_le _) (by omega)
    obtain ⟨q, q1, q2, e2, -⟩ := pm b (Nat.zero_le _) (by omega)
    obtain ⟨r, r1, r2, e3, -⟩ := pm c (Nat.zero_le _) (by omega)
    rw [e1, e2, e3, show 32 * (8 * q) + 8 * p = 8 * (32 * q + p) by ring, fl_eq] at f
    obtain ⟨z, -, e, t⟩ := S.tri p q ⟨p1, p2⟩ ⟨q1, q2⟩ (by omega)
    obtain rfl : z = r := by omega
    simp only [fin_val ha, fin_val hb, fin_val hc, e1, e2, e3, Nat.mul_div_cancel_left _ (show 0 < 8 by norm_num)]
    exact t

variable {HC : ℕ → ℕ} {nH : ℕ}
/-- **The test of the ends for the class.** -/
theorem never_JC {Q VN : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 32) (n4 : 4 ≤ nv) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodC nv HC nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k))) : Never (JC nv Q VN HC nH) T := by
  intro d w φ h S
  match d, h with
  | [], h => exact absurd h (by simp [JC])
  | [_], h => exact absurd h (by simp [JC])
  | [c, F], h => exact colF_no n28 r sy hV pr h S
  | [_, _, _], h => exact absurd h (by simp [JC, codJ])
  | [m, P, Q', k], h =>
    obtain ⟨h1, h2⟩ := and_iff.mp h
    obtain ⟨h2, h3⟩ := and_iff.mp h2
    have hk : k < nH := Nat.ble_eq.mp h1
    have dt := good k hk
    have len : (triples nv (codeB nv HC k)).length = fc nv := by unfold triples; rw [List.length_map]; exact len_dec _ _
    have lt := (darts_ok dt).1
    obtain ⟨φ, inj, tri⟩ := map_ok S h2
    cases c : Nat.beq m 0 <;> rw [c] at h3
    · obtain ⟨σ, h⟩ := FinCol.shows_list (Wide.flip_regular r r.pure) deg n4 len (nodup_darts dt) inj fun f hf => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        obtain ⟨l1, l2, l3⟩ := lt t ht
        exact Wide.tri_flip r (tri _ _ _ l2 l1 l3 (facesM_ok h3 t ht))
      exact (no k hk σ).2 (Wide.flip_eq r ▸ h)
    · obtain ⟨σ, h⟩ := FinCol.shows_list r deg n4 len (nodup_darts dt) inj fun f hf => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hf
        obtain ⟨l1, l2, l3⟩ := lt t ht
        exact tri _ _ _ l1 l2 l3 (faces_ok h3 t ht)
      exact (no k hk σ).1 h
  | _ :: _ :: _ :: _ :: _ :: _, h => exact absurd h (by simp [JC, codJ])

/-- **The test of the ends for the class, for `T` and for its mirror image.** -/
theorem never_JC2 {Q VN : ℕ} {V : ℕ → ℤ} (n28 : nv ≤ 32) (n4 : 4 ≤ nv) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (sy : symQ Q = true)
    (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q)) (good : GoodC nv HC nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k))) :
    Never (JC nv Q VN HC nH) T ∧ Never (JC nv Q VN HC nH) (Wide.flip T) :=
  ⟨never_JC n28 n4 r deg sy hV pr good no, never_JC n28 n4 (Wide.flip_regular r r.pure) deg sy hV (Wide.prices_flip r sy pr) good fun k hk σ => by
    rw [Wide.flip_eq r]; exact ⟨(no k hk σ).2, (no k hk σ).1⟩⟩

/-! ## The result -/

/-- `N` are the numbers of the vertices of the degrees 4, 5, 6, 7, 8 besides `h`. -/
def Counts (T : Atlas nv) (h : Fin nv) (N : List ℕ) : Prop := ∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = k).card = N.getD (k - 4) 0

variable {h : Fin nv} {HC : ℕ → ℕ} {nH Q VN n4 n5 n6 n7 n8 : ℕ} {V : ℕ → ℤ}

omit [NeZero nv] in
theorem counts_num (hk : 8 ≤ (T.nbr h).card) (reg : ∀ v, v ≠ h → (T.nbr v).card ≤ 8) (n : Counts T h [n4, n5, n6, n7, n8]) :
    ∀ k, 4 ≤ k → k ≤ 8 → num T k = cn [n4, n5, n6, n7, n8 + 1] k := by
  have dg : ∀ v, v ≠ h → deg T v = (T.nbr v).card := fun v hv => min_eq_left (reg v hv)
  have dh : deg T h = 8 := by show min _ 8 = 8; omega
  intro k h4 h8
  have c := n k h4 h8
  unfold num
  by_cases k8 : k = 8
  · subst k8
    have : (univ.filter fun v => deg T v = 8) = insert h (univ.filter fun v => v ≠ h ∧ (T.nbr v).card = 8) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hv : v = h
      · subst hv; simp [dh]
      · rw [dg v hv]; simp [hv]
    rw [this, card_insert_of_notMem (by simp), c]; rfl
  · have : (univ.filter fun v => deg T v = k) = univ.filter fun v => v ≠ h ∧ (T.nbr v).card = k := by
      ext v; simp only [mem_filter, mem_univ, true_and]
      by_cases hv : v = h
      · subst hv; rw [dh]; simp; omega
      · rw [dg v hv]; simp [hv]
    rw [this, c]
    obtain rfl | rfl | rfl | rfl : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    all_goals rfl

/-- **The search from the hub.** `R`: words, one of which occurs at `h` up to rotation and reflection. -/
theorem root {s : Fin nv → ℕ} {J K : List ℕ → ℕ → Bool} {N : List ℕ} {R : List (List ℕ)} (X : Ctx T s) (lone : Lone T s h) (hN : ∀ k, 4 ≤ k → k ≤ 8 → num T k = cn N k)
    (cl : Shuts nv J K N R) (no : Never J T) (no2 : Never J (Wide.flip T)) (nc : NoCut K T s) (nc2 : NoCut K (Wide.flip T) s)
    (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ Wide.imgs r) : False := by
  obtain ⟨u, e, r, hr, hu⟩ := g
  rcases has_imgs X hu ⟨u, e, rfl⟩ with k | k
  · exact cl r hr T s h X lone hN no nc k
  · exact cl r hr (Wide.flip T) s h X.flip ⟨lone.big, lone.two, lone.one, lone.four⟩ hN no2 nc2 k

omit [NeZero nv] in
theorem noCut8 (T : Atlas nv) (s : Fin nv → ℕ) : NoCut K8 T s := fun _ _ _ _ _ h => absurd h (by simp [K8])

/-- the result for marks `s` -/
theorem foundS {s : Fin nv → ℕ} {N : List ℕ} {R : List (List ℕ)} (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4' : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts nv (JC nv Q VN HC nH) K8 N R) (X : Ctx T s) (lone : Lone T s h) (hN : ∀ k, 4 ≤ k → k ≤ 8 → num T k = cn N k)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ Wide.imgs r) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  by_contra k
  have no : ∀ k < nH, ∀ σ, ¬Shows T σ (triples nv (codeB nv HC k)) ∧ ¬Shows T.flip σ (triples nv (codeB nv HC k)) := fun j hj σ =>
    have m : triples nv (codeB nv HC j) ∈ codesB nv HC 0 nH := mem_codesB.mpr ⟨j, hj, by rw [Nat.zero_add]⟩
    ⟨fun h => k ⟨_, m, σ, Or.inl h⟩, fun h => k ⟨_, m, σ, Or.inr h⟩⟩
  have N := never_JC2 n32 n4' X.ht.toRegular dt sy hV pr good no
  exact root X lone hN cl8 N.1 N.2 (noCut8 T s) (noCut8 _ s) g

/-- **Triangulations with a hub `h` of degree 8 or 9, all other degrees 4 to 8**: if the prices hold, and one of the words of the list `R` occurs at `h`, whose first states are closed,
then the triangulation or its mirror image is a map of the list. -/
theorem found {R : List (List ℕ)} (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4' : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ)) (pr : Prices4 T V (gM4 Q))
    (cl8 : Shuts nv (JC nv Q VN HC nH) K8 [n4, n5, n6, n7, n8 + 1] R)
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
  exact foundS good n32 n4' sy hV pr cl8 X lone (counts_num (by omega) (fun v hv => (reg v hv).2) n) dt g

/-- **Triangulations with one vertex `z` of degree 3 and a neighbour `h` of it as the hub**: all other degrees are 4 to 8, all 3-cycles without `h` are tiles, `N` are the numbers of
the vertices of degree 4, 5, 6, 7, 8 (with `h`). -/
theorem found3 {z : Fin nv} {N : List ℕ} {R : List (List ℕ)} (good : GoodC nv HC nH) (n32 : nv ≤ 32) (n4' : 4 ≤ nv) (sy : symQ Q = true) (hV : ∀ i < 4, V (4 + i) = -(qf VN i : ℤ))
    (pr : Prices4 T V (gM4 Q)) (cl3 : Shuts nv (JC nv Q VN HC nH) K8 N R)
    (sph : T.Sphere) (conn : Linked (relation T) (support (relation T)))
    (cl : ∀ x u y, x ≠ h → u ≠ h → y ≠ h → T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x)
    (dt : (∑ v, (T.nbr v).card) + 12 = 6 * nv) (hz : T.edge h z) (reg : ∀ v, v ≠ z → 4 ≤ (T.nbr v).card) (reg' : ∀ v, (T.nbr v).card ≤ 8)
    (n : ∀ k, 4 ≤ k → k ≤ 8 → (univ.filter fun v => (T.nbr v).card = k).card = N.getD (k - 4) 0)
    (g : ∃ u, T.edge h u ∧ ∃ r ∈ R, T.word h u ∈ Wide.imgs r) : ∃ l ∈ codesB nv HC 0 nH, ∃ σ, Shows T σ l ∨ Shows T.flip σ l := by
  have ne : h ≠ z := sph.toRegular.ne hz
  let s : Fin nv → ℕ := fun v => if v = h then 2 else if v = z then 1 else 0
  have sh : s h = 2 := if_pos rfl
  have sz : s z = 1 := by show (if z = h then 2 else if z = z then 1 else 0) = 1; rw [if_neg ne.symm, if_pos rfl]
  have s0 : ∀ v, v ≠ h → v ≠ z → s v = 0 := fun v a b => by show (if v = h then 2 else if v = z then 1 else 0) = 0; rw [if_neg a, if_neg b]
  have nh : ∀ v, s v < 2 → v ≠ h := fun v k e => by rw [e, sh] at k; omega
  have X : Ctx T s := ⟨sph, sph.toRegular.pure, fun x u y a b c => cl x u y (nh x a) (nh u b) (nh y c), conn, fun v hv => by
    have := reg v fun e => by rw [e, sz] at hv; omega
    show 4 ≤ min _ 8; omega, n32⟩
  have lone : Lone T s h := ⟨fun v hv => by have := reg' v; omega, fun v hv => by
      by_contra k
      by_cases e : v = z
      · rw [e, sz] at hv; omega
      · rw [s0 v k e] at hv; omega, fun v hv => by
      by_cases k : v = h
      · rw [k, sh] at hv; omega
      by_cases e : v = z
      · rw [e]; exact hz
      · rw [s0 v k e] at hv; omega, reg h ne⟩
  refine foundS good n32 n4' sy hV pr cl3 X lone (fun k h4 h8 => ?_) dt g
  have e : num T k = N.getD (k - 4) 0 := by
    rw [← n k h4 h8]; unfold num
    exact congrArg card (filter_congr fun v _ => by rw [deg_low (reg' v)])
  rw [e]; rfl

end Tammes.Bigg.Oct
