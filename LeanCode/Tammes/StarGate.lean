import Tammes.StarOut
import Tammes.StarTwo
import Tammes.StarGateK

/-! # Words that the rows with the vertices outside exclude (worker D)

`gate`: the word around `h` is one of a class; the kernel check `gtOK` (Tammes/StarGateK.lean) leaves only the words of the short list. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)
variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {h : Fin nv}

theorem atL_iff {α : Type} {f : α → Bool} : ∀ {l : List α} {i : ℕ}, atL f l i = true → ∃ a ∈ l, f a = true
  | [], _, k => absurd k (by simp [atL])
  | a :: _, 0, k => ⟨a, by simp, k⟩
  | a :: l, i + 1, k => by
    obtain ⟨b, hb, k⟩ := atL_iff (l := l) (i := i) k
    exact ⟨b, by simp [hb], k⟩
theorem gtL_iff {f : List ℕ → ℕ → Bool} : ∀ {W : List (List ℕ)} {p : List ℕ}, gtL f W p = true → ∀ x ∈ W, ∃ a, f x a = true
  | [], _, _, x, hx => absurd hx (List.not_mem_nil)
  | y :: W, [], k, _, _ => absurd k (by simp [gtL])
  | y :: W, a :: p, k, x, hx => by
    have k : and2 (f y a) (gtL f W p) = true := k
    obtain ⟨k1, k2⟩ := and2_iff.mp k
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨a, k1⟩
    · exact gtL_iff k2 x hx

theorem Clq.flip (r : T.Regular) (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) :
    ∀ x u y, (Wide.flip T).edge x u → (Wide.flip T).edge u y → (Wide.flip T).edge y x → (Wide.flip T).Tri x u y ∨ (Wide.flip T).Tri y u x := fun x u y a b c => by
  rcases cl x u y a b c with t | t
  · exact Or.inr (Wide.tri_flip r t).rot.rot
  · exact Or.inl (Wide.tri_flip r t).rot.rot

/-- a word up to turns and the mirror image, written as a word of the triangulation or of its mirror image -/
theorem turn_word (r : T.Regular) (h4 : ∀ v, 4 ≤ (T.nbr v).card) {v u : Fin nv} (e : T.edge v u) {w : List ℕ} (t : Turn (wd T v u) w) :
    (∃ u', T.edge v u' ∧ Word T v u' w) ∨ ∃ u', (Wide.flip T).edge v u' ∧ Word (Wide.flip T) v u' w := by
  obtain ⟨k, z⟩ := t
  have key : ∀ w' : List ℕ, wd T v u = w'.rotate k → ∃ u', T.edge v u' ∧ wd T v u' = w' := by
    intro w' z
    have l : w'.length = (T.nbr v).card := by rw [← wd_len v u, z, List.length_rotate]
    have p0 : 0 < (T.nbr v).card := by have := h4 v; omega
    refine ⟨lk T v u ((T.nbr v).card - k % (T.nbr v).card), lk_edge r e _, ?_⟩
    rw [wd_rotate r e, z, List.rotate_rotate, ← List.rotate_mod, ← l]
    have := Nat.mod_lt k (show 0 < w'.length by omega)
    have h0 : (k + (w'.length - k % w'.length)) % w'.length = 0 := by
      have a := Nat.mod_add_div k w'.length
      have b : k + (w'.length - k % w'.length) = w'.length * (k / w'.length + 1) := by rw [Nat.mul_add]; omega
      rw [b]; exact Nat.mul_mod_right _ _
    rw [h0, List.rotate_zero]
  rcases z with z | z
  · obtain ⟨u', e', z⟩ := key _ z
    exact Or.inl ⟨u', e', wd_word h4 z⟩
  · obtain ⟨u', e', z⟩ := key _ z
    have e2 := r.rev e'
    have t := r.corner e2
    have a : T.edge v (T.turn u' v) := t.uy
    have n : T.turn v (T.turn u' v) = u' := t.b.next
    have f := wd_flip r a
    rw [n, z, List.reverse_reverse] at f
    exact Or.inr ⟨_, a, wd_word (T := Wide.flip T) h4 f⟩
/-- the word in the form of the search -/
theorem turn_low (r : T.Regular) (d4 : ∀ v, 4 ≤ (T.nbr v).card) {v u : Fin nv} (e : T.edge v u) {x : List ℕ} (t : Turn (wd T v u) x) (h0 : 0 < x.length) :
    ∃ u', T.edge v u' ∧ T.word v u' ∈ Wide.imgs (x.map (· + 4)) := by
  have e2 := r.rev e
  have c := r.corner e2
  have e3 : T.edge v (T.turn u v) := c.uy
  have e4 : T.turn v (T.turn u v) = u := c.b.next
  refine ⟨_, e3, ?_⟩
  rw [word_low r d4 e3, e4]
  exact turn_imgs t h0

/-- **The gate**: `g` vertices of degree 8 do not touch `h`, all other vertices outside have degrees from 4 to 7. -/
theorem gate {m : ℕ} {l : List ℕ} {Os : List (List Ow)} {t : Gt} (G : Good c0 m l P.L) (H : Hyp T c0 Y R g P.q P.e (mark T))
    (cl : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) (hO : ∀ l ∈ Os, allL (outOK P.L) l = true) {D k : ℕ} (hD : (T.nbr h).card = D) (D8 : 7 < D)
    (d4 : ∀ v, 4 ≤ (T.nbr v).card) (nb : ∀ v ∈ T.nbr h, v ≠ h → (T.nbr v).card ≤ 7) (reg : ∀ v ∈ Ou T h, (T.nbr v).card ≤ 8) (k8 : ((Ou T h).filter fun v => (T.nbr v).card = 8).card = k)
    (n : Wide.Counts T [t.c.n0, t.c.n1, t.c.n2, t.c.n3]) (ok : gtOK Os D k t = true) {u : Fin nv} (e : T.edge h u) {x : List ℕ} (hx : x ∈ t.c.W) (tn : Turn (wd T h u) x) :
    ∃ y ∈ t.L, Turn (wd T h u) y := by
  have r := H.r
  have x4 : ∀ a ∈ x, a < 4 := fun a ha => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp (tn.perm.mem_iff.mpr ha)
    have := nb _ (mem_nbr.mpr (lk_edge r e i)) (r.ne (lk_edge r e i)).symm
    unfold cd; omega
  have xl : x.length = D := by rw [← tn.perm.length_eq, wd_len, hD]
  obtain ⟨p, hp⟩ := gtL_iff ok x hx
  have same {y : List ℕ} (q : eqW D x y = true) : y = x := by
    unfold eqW at q
    simp only [and2_iff] at q
    obtain ⟨a1, a2, a3⟩ := q
    exact cod_inj (by rw [← len_eq, Nat.eq_of_beq_eq_true a1, xl]) (small4_iff a2) x4 (Nat.eq_of_beq_eq_true a3)
  cases p with
  | zero =>
    obtain ⟨y, hy, q⟩ := exL_iff (show exL (eqW D x) t.L = true from hp)
    exact ⟨y, hy, by rw [same q]; exact tn⟩
  | succ q =>
    exfalso
    obtain ⟨l', hl, hp⟩ := atL_iff (show atL (fun l => atL (rowOK D k t.c x) l (Nat.mod q 64)) Os (Nat.div q 64) = true from hp)
    obtain ⟨w, hw, hp⟩ := atL_iff hp
    unfold rowOK at hp
    obtain ⟨a, b⟩ := and2_iff.mp hp
    obtain ⟨C, hC, b⟩ := exL_iff b
    have wx := same a
    unfold cntOK at b
    simp only [and2_iff] at b
    obtain ⟨⟨b0, b1⟩, ⟨b2, b3⟩, b4⟩ := b
    have b0 : nth C 0 + cnt (one4 0) w.w = t.c.n0 := Nat.eq_of_beq_eq_true b0
    have b1 : nth C 1 + cnt (one4 1) w.w = t.c.n1 := Nat.eq_of_beq_eq_true b1
    have b2 : nth C 2 + cnt (one4 2) w.w = t.c.n2 := Nat.eq_of_beq_eq_true b2
    have b3 : nth C 3 + cnt (one4 3) w.w = t.c.n3 := Nat.eq_of_beq_eq_true b3
    have b4 : nth C 4 = k := Nat.eq_of_beq_eq_true b4
    have cw (j : ℕ) : cnt (one4 j) w.w = ((T.nbr h).filter fun x => (T.nbr x).card = j + 4).card := by
      rw [wx, ← tn.cnt, card_filter]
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
    have nn (j : ℕ) (hj : j < 4) := n (j + 4) (by omega) (by omega)
    have cnt' : ∀ j < 5, ((Ou T h).filter fun v => (T.nbr v).card = j + 4).card = nth C j := by
      intro j hj
      have h5 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      rcases h5 with rfl | rfl | rfl | rfl | rfl
      · have a := sp 0 (by norm_num); have b := nn 0 (by norm_num); have c := cw 0
        have b : (univ.filter fun v => (T.nbr v).card = 0 + 4).card = t.c.n0 := b
        omega
      · have a := sp 1 (by norm_num); have b := nn 1 (by norm_num); have c := cw 1
        have b : (univ.filter fun v => (T.nbr v).card = 1 + 4).card = t.c.n1 := b
        omega
      · have a := sp 2 (by norm_num); have b := nn 2 (by norm_num); have c := cw 2
        have b : (univ.filter fun v => (T.nbr v).card = 2 + 4).card = t.c.n2 := b
        omega
      · have a := sp 3 (by norm_num); have b := nn 3 (by norm_num); have c := cw 3
        have b : (univ.filter fun v => (T.nbr v).card = 3 + 4).card = t.c.n3 := b
        omega
      · rw [b4]; exact k8
    have ok := allL_iff.mp (hO l' hl) w hw
    have rg : ∀ v ∈ Ou T h, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8 := fun v hv => ⟨d4 v, reg v hv⟩
    rw [← wx] at tn
    rcases turn_word r d4 e tn with ⟨u', e', z⟩ | ⟨u', e', z⟩
    · exact out_false G H.c1 ok r H.M H.s cl e' z hC rg cnt'
    · exact out_false (T := Wide.flip T) G H.c1 ok H.flip.r H.flip.M H.s (Clq.flip r cl) e' z hC rg cnt'

/-- the degrees outside with one more vertex of degree 8 -/
theorem out_eight {z : Fin nv} (h8 : (T.nbr h).card = 8) (z8 : (T.nbr z).card = 8) (zh : z ≠ h) (hz : ¬ T.edge h z) (reg : ∀ v, v ≠ h → v ≠ z → 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) :
    (∀ v, 4 ≤ (T.nbr v).card) ∧ (∀ v ∈ T.nbr h, v ≠ h → (T.nbr v).card ≤ 7) ∧ (∀ v ∈ Ou T h, (T.nbr v).card ≤ 8) ∧ ((Ou T h).filter fun v => (T.nbr v).card = 8).card = 1 := by
  refine ⟨fun v => ?_, fun v hv ne => (reg v ne fun q => hz (q ▸ mem_nbr.mp hv)).2, fun v hv => ?_, card_eq_one.mpr ⟨z, ?_⟩⟩
  · by_cases a : v = h
    · rw [a, h8]; norm_num
    by_cases b : v = z
    · rw [b, z8]; norm_num
    exact (reg v a b).1
  · by_cases b : v = z
    · rw [b, z8]
    exact (reg v (mem_filter.mp hv).2.1 b).2.trans (by norm_num)
  · ext v
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨a, b⟩
      by_contra q
      have := (reg v (mem_filter.mp a).2.1 q).2
      omega
    · rintro rfl
      exact ⟨mem_filter.mpr ⟨mem_univ _, zh, hz⟩, z8⟩
end Tammes.Star
#print axioms Tammes.Star.gate
