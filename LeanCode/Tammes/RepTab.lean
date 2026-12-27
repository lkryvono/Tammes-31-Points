import Tammes.RepSound
import Tammes.BigRoot

/-! # The table of the rule of the representative

`tabR Tb X d b` compares the table `Tb` with the plain table `X`, for all words. The entry of a star does not depend on the first neighbour and on the orientation, so it gives
one price `P v` for every vertex (`table_ok`). -/

noncomputable section
namespace Tammes.Big.Rep
open Tammes.Wide Tammes.Packed
open Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {g n d b : ℕ} {Tb : Tr} {X : Wide.Cls} {s : Fin nv → ℕ}

/-- all letters from 4 to 7 -/
def Let (l : List ℕ) : Prop := ∀ p ∈ l, 4 ≤ p ∧ p ≤ 7
def en (Tb : Tr) (l : List ℕ) : ℕ := rget Tb (num4 1 l)

theorem num4_eq (l : List ℕ) : num4 1 l = 4 ^ l.length + nm4 l := by
  have := nm4_foldl l 1
  rw [one_mul] at this; exact this

theorem cntd_eq (d : ℕ) : ∀ l : List ℕ, cntd d l = l.count d
  | [] => rfl
  | p :: l => by
    have := cntd_eq d l
    change @Bool.rec (fun _ => ℕ) (cntd d l) (cntd d l + 1) (Nat.beq p d) = _
    rw [this, brec, nbeq, List.count_cons]
    by_cases h : p = d <;> simp [h]

theorem tabRn_ok (n4 : 4 ≤ n) (n7 : n ≤ 7) (h : tabRn Tb X d b n = true) {l : List ℕ} (len : l.length = n) (hl : Let l) :
    en Tb l = en Tb (l.rotate 1) ∧ en Tb l = en Tb l.reverse ∧ (X.B < tabVal X.t 3 n (wnum l) ∨ en Tb l = enc3 (b * tabVal X.t 3 n (wnum l)) (l.count d)) := by
  unfold tabRn at h
  simp only [Wide.force_eq] at h
  have k := allw_sound l [] 0 0 (by rw [len]; exact h) hl
  rw [List.append_nil] at k
  obtain ⟨h1, k⟩ := and_iff.mp k
  obtain ⟨h2, h3⟩ := and_iff.mp k
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have a : ∀ m : List ℕ, m.length = n → rget Tb (Nat.add (Nat.pow 4 n) (nm4 m)) = en Tb m := fun m hm => by rw [en, num4_eq, hm]; rfl
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  have ro : rot4 (Nat.pow 4 (Nat.sub (m + 1) 1)) (nm4 l) = nm4 (l.rotate 1) := (nm4_rotate len hl).symm
  change rget Tb (Nat.add (Nat.pow 4 (m + 1)) (nm4 l)) = rget Tb (Nat.add (Nat.pow 4 (m + 1)) (rot4 (Nat.pow 4 (Nat.sub (m + 1) 1)) (nm4 l))) at h1
  change rget Tb (Nat.add (Nat.pow 4 (m + 1)) (nm4 l)) = _ at h2
  rw [ro, a l len, a _ (by rw [List.length_rotate, len])] at h1
  rw [a l len, a _ (by rw [List.length_reverse, len])] at h2
  refine ⟨h1, h2, ?_⟩
  rcases W.over_ok h3 with h3 | h3
  · left
    change X.B < WideW.ent3 X.t (192 + 8 * (m + 1)) (8 * wnum l) at h3
    rwa [WideW.ent3_eq _ n4 n7] at h3
  · right
    have h3 := Nat.eq_of_beq_eq_true h3
    change rget Tb (Nat.add (Nat.pow 4 (m + 1)) (nm4 l)) = enc3 (b * WideW.ent3 X.t (192 + 8 * (m + 1)) (8 * wnum l)) (cntd d l.reverse) at h3
    rwa [a l len, WideW.ent3_eq _ n4 n7, cntd_eq, List.count_reverse] at h3

theorem tabR_ok (h : tabR Tb X d b = true) : rget Tb 1 = 0 ∧ b * X.B ≤ 0xffffff ∧ ∀ l : List ℕ, 4 ≤ l.length → l.length ≤ 7 → Let l →
    en Tb l = en Tb (l.rotate 1) ∧ en Tb l = en Tb l.reverse ∧ (X.B < tabVal X.t 3 l.length (wnum l) ∨ en Tb l = enc3 (b * tabVal X.t 3 l.length (wnum l)) (l.count d)) := by
  unfold tabR at h
  obtain ⟨h1, h⟩ := and_iff.mp h
  obtain ⟨h2, h⟩ := and_iff.mp h
  obtain ⟨k4, h⟩ := and_iff.mp h
  obtain ⟨k5, h⟩ := and_iff.mp h
  obtain ⟨k6, k7⟩ := and_iff.mp h
  refine ⟨Nat.eq_of_beq_eq_true h1, Nat.le_of_ble_eq_true h2, fun l a4 a7 hl => ?_⟩
  obtain e | e | e | e : l.length = 4 ∨ l.length = 5 ∨ l.length = 6 ∨ l.length = 7 := by omega
  all_goals rw [e]
  exacts [tabRn_ok (by norm_num) (by norm_num) k4 e hl, tabRn_ok (by norm_num) (by norm_num) k5 e hl, tabRn_ok (by norm_num) (by norm_num) k6 e hl,
    tabRn_ok (by norm_num) (by norm_num) k7 e hl]

/-- **One price for every vertex.** -/
theorem table_ok (r : T.Regular) (p : T.Pure) (cap : Wide.Cap T) (reg : ∀ v, 4 ≤ deg T v) (b0 : 0 < b) (tr : tabR Tb X d b = true) (B : Wide.Both T s X.sl) (sum : ∑ v, s v ≤ X.B) :
    ∃ P : Fin nv → ℕ, Val T Tb d b P ∧ Wide.Both T P X.sl ∧ ∀ v, P v ≤ s v := by
  obtain ⟨t1, t2, t3⟩ := tabR_ok tr
  have deg4 : ∀ v, 4 ≤ deg T v ∧ deg T v ≤ 7 := fun v => ⟨reg v, min_le_right _ _⟩
  have let' : ∀ v u, Let (T.word v u) := fun v u q hq => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
    exact ⟨by rw [← cap.deg]; exact reg _, cap _⟩
  have len : ∀ v u, (T.word v u).length = deg T v := fun v u => word_length cap v u
  -- the entry of a turned word
  have rot : ∀ v u k, en Tb ((T.word v u).rotate k) = en Tb (T.word v u) := fun v u k => by
    induction k with
    | zero => rw [List.rotate_zero]
    | succ k ih =>
      rw [← ih, ← List.rotate_rotate]
      have l1 : ((T.word v u).rotate k).length = deg T v := by rw [List.length_rotate, len]
      exact (t3 _ (by rw [l1]; exact (deg4 v).1) (by rw [l1]; exact (deg4 v).2) fun q hq => let' v u q (List.mem_rotate.mp hq)).1.symm
  have same : ∀ v u u', T.edge v u → T.edge v u' → en Tb (T.word v u') = en Tb (T.word v u) := fun v u u' h h' => by
    obtain ⟨k, rfl⟩ := ringAt_all r h h'
    rw [word_rotate r h, rot]
  have rv : ∀ v u, en Tb (T.word v u).reverse = en Tb (T.word v u) := fun v u =>
    (t3 _ (by rw [len]; exact (deg4 v).1) (by rw [len]; exact (deg4 v).2) (let' v u)).2.1.symm
  -- the values in both directions
  have sm : ∀ v, s v ≤ X.B := fun v => (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ v)).trans sum
  have val : ∀ l : List ℕ, ∀ v u, T.edge v u → l.length = deg T v → Let l → l.count d = WideW.kd T d v → en Tb l = en Tb (T.word v u) → tabVal X.t 3 (deg T v) (wnum l) ≤ s v →
      en Tb (T.word v u) = enc3 (b * tabVal X.t 3 (deg T v) (wnum l)) (WideW.kd T d v) ∧ b * tabVal X.t 3 (deg T v) (wnum l) ≤ 0xffffff := fun l v u e h1 h2 h3 h4 h5 => by
    have le := h5.trans (sm v)
    refine ⟨?_, (Nat.mul_le_mul_left b le).trans t2⟩
    rcases (t3 l (by rw [h1]; exact (deg4 v).1) (by rw [h1]; exact (deg4 v).2) h2).2.2 with k | k
    · rw [h1] at k; omega
    · rw [← h4, k, h1, h3]
  have fw := fun v u (e : T.edge v u) => val (T.word v u) v u e (len v u) (let' v u) (WideW.word_count cap r e) rfl
    (by have := B.fw v u e; rw [← cap.deg] at this; exact this)
  have bw := fun v u (e : T.edge v u) => val (T.word v u).reverse v u e (by rw [List.length_reverse, len]) (fun q hq => let' v u q (List.mem_reverse.mp hq))
    (by rw [List.count_reverse]; exact WideW.word_count cap r e) (rv v u) (by have := B.bw v u e; rw [← cap.deg] at this; exact this)
  have nbx : ∀ v, ∃ u, T.edge v u := fun v => by
    obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v).card by have := r.degree v; omega)
    exact ⟨u, mem_nbr.mp hu⟩
  choose u0 hu0 using nbx
  have cancel : ∀ v u x, T.edge v u → en Tb (T.word v u) = enc3 (b * x) (WideW.kd T d v) → b * x ≤ 0xffffff → x = tabVal X.t 3 (deg T v) (wnum (T.word v (u0 v))) := fun v u x e h1 h2 => by
    obtain ⟨h3, h4⟩ := fw v (u0 v) (hu0 v)
    rw [← same v u (u0 v) e (hu0 v)] at h1
    have := congrArg (fun e => Nat.land (Nat.shiftRight e 24) 0xffffff) (h1.symm.trans h3)
    simp only [enc3_1 h2, enc3_1 h4] at this
    exact Nat.eq_of_mul_eq_mul_left b0 this
  refine ⟨fun v => tabVal X.t 3 (deg T v) (wnum (T.word v (u0 v))), ⟨t1, fun v => (fw v (u0 v) (hu0 v)).2, fun g v u e => ?_⟩, ⟨fun v u e => ?_, fun v u e => ?_⟩, fun v => ?_⟩
  · have base := (fw v (u0 v) (hu0 v)).1
    have go : ∀ l, l = T.word v u ∨ (∃ u', T.edge v u' ∧ l = (T.word v u').reverse) → en Tb l = en Tb (T.word v (u0 v)) := by
      rintro l (rfl | ⟨u', e', rfl⟩)
      · exact same v (u0 v) u (hu0 v) e
      · rw [rv]; exact same v (u0 v) u' (hu0 v) e'
    rw [← base]
    unfold Ori
    split_ifs
    · rw [ent, letters_word cap]; exact go _ (Or.inl rfl)
    · rw [ent, letters_word (T := Wide.flip T) cap, word_flip p r e]; exact go _ (Or.inr ⟨_, r.post (r.rev e), rfl⟩)
  · obtain ⟨h1, h2⟩ := fw v u e
    have := cancel v u _ e h1 h2
    show tabVal X.t 3 (T.nbr v).card _ ≤ _
    rw [← cap.deg, this]
  · obtain ⟨h1, h2⟩ := bw v u e
    have := cancel v u _ e h1 h2
    show tabVal X.t 3 (T.nbr v).card _ ≤ _
    rw [← cap.deg, this]
  · have := B.fw v (u0 v) (hu0 v)
    rw [← cap.deg] at this; exact this

end Tammes.Big.Rep
