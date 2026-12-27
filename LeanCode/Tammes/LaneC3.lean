import Tammes.LaneC2

/-! # One lane: the sets of labels with the holes

`hset s P`: the labels that are in every set which contains `P`. Every hole lies in it or has at most one label in it. `spl_ok`: such a set may be divided if at
most one label of the part `P` has an open edge to the rest. -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {x y d X P w : ℕ} {H : List ℕ}

theorem no_bit' (X : ℕ) (hy : y < 32) : (Nat.xor (Nat.mul F 1) X).testBit y = !X.testBit y := by
  rw [xor_eq, Nat.testBit_xor, show Nat.mul F 1 = F from rfl, F_bit]; simp [hy]

/-- all labels of `P` are in the set `h j` -/
def In (s : St) (P j : ℕ) : Prop := ∀ y, 1 ≤ y → P.testBit y = true → (s.h j).testBit y = true
theorem con_eq {j : ℕ} (hP : Lt P) (hj : Lt (s.h j)) : con 1 s P j = flag (In s P j) := by
  unfold con
  rw [nz_eq (land_lt hP _), no_flag]
  refine flag_congr ?_
  unfold In
  constructor
  · intro h y h1 h2
    by_contra k
    exact h ⟨y, h1, by rw [land_eq, Nat.testBit_and, h2, no_bit hj]; simp [hP.bit h2, k]⟩
  · rintro h ⟨y, h1, h2⟩
    rw [land_eq, Nat.testBit_and, no_bit hj] at h2
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
    rw [h y h1 h2.1] at h2; exact absurd h2.2.2 (by simp)
theorem hset_bit (hP : Lt P) (hs : ∀ j < 5, Lt (s.h j)) (hu : Lt s.u) (x : ℕ) :
    (hset 1 s P).testBit x = true ↔ s.u.testBit x = true ∧ ∀ j < 5, In s P j → (s.h j).testBit x = true := by
  have key : ∀ n ≤ 5, (Nat.rec (motive := fun _ => ℕ) s.u (fun j r => Nat.land r (Nat.lor (s.h j) (Nat.xor (Nat.mul F 1) (con 1 s P j)))) n).testBit x = true ↔
      s.u.testBit x = true ∧ ∀ j < n, In s P j → (s.h j).testBit x = true := by
    intro n; induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      show (Nat.land _ _).testBit x = true ↔ _
      rw [land_eq, Nat.testBit_and, Bool.and_eq_true, ih (by omega), lor_eq, Nat.testBit_or, Bool.or_eq_true, con_eq hP (hs n (by omega)), no_flag, flag_bit]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun j hj i => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h2 j hj i
        · rcases h3 with h3 | h3
          · exact h3
          · simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; exact absurd i h3.1
      · rintro ⟨h1, h2⟩
        refine ⟨⟨h1, fun j hj => h2 j (by omega)⟩, ?_⟩
        by_cases i : In s P n
        · exact Or.inl (h2 n (by omega) i)
        · right; simp [i, hu.bit h1]
  exact key 5 le_rfl

/-- a hole lies in the set `X` or has at most one label in it -/
def Fits (H : List ℕ) (X : ℕ) : Prop := (∀ x ∈ H, X.testBit x = true) ∨ ∀ x ∈ H, ∀ y ∈ H, X.testBit x = true → X.testBit y = true → x = y
theorem hset_fits (R : Rep s V Hs) (hid : ∀ x ∈ H, V.id x) (hH : H ∈ Hs) (hP : Lt P) : Fits H (hset 1 s P) := by
  have hb := hset_bit hP R.h31 (u_lt R)
  by_cases h : ∀ j < 5, In s P j → ∀ x ∈ H, (s.h j).testBit x = true
  · exact Or.inl fun x hx => (hb x).mpr ⟨(R.u x).mpr (hid x hx), fun j hj i => h j hj i x hx⟩
  · push Not at h
    obtain ⟨j, hj, i, z, hz, k⟩ := h
    refine Or.inr fun x hx y hy h1 h2 => ?_
    rcases R.h j hj H hH with l | l
    · exact absurd (l z hz) k
    · exact l x hx y hy (((hb x).mp h1).2 j hj i) (((hb y).mp h2).2 j hj i)

/-! ## Dividing -/
theorem steps_same {Q : ℕ → Prop} {w z : ℕ} : ∀ (m : List ℕ) (b : ℕ), (∀ p ∈ steps b m z, p.1 ≠ w → p.2 ≠ w → (Q p.1 ↔ Q p.2)) → w ∉ b :: m → ∀ x ∈ b :: m, (Q x ↔ Q b)
  | [], b, _, _, x, hx => by rw [List.mem_singleton.mp hx]
  | c :: m, b, h, hw, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · have hw' : w ∉ c :: m := fun k => hw (List.mem_cons_of_mem _ k)
      have := steps_same (z := z) m c (fun p hp => h p (by simp [steps, hp])) hw' x hx
      rw [this]
      exact (h (b, c) (by simp [steps]) (fun e => hw (by simp [← e])) (fun e => hw (by simp [← e]))).symm
theorem ring_same {Q : ℕ → Prop} {w : ℕ} (h : ∀ p ∈ ring H, p.1 ≠ w → p.2 ≠ w → (Q p.1 ↔ Q p.2)) (nd : H.Nodup) :
    (∀ x ∈ H, x ≠ w → Q x) ∨ ∀ x ∈ H, x ≠ w → ¬Q x := by
  have fin : ∀ (b : ℕ) (m : List ℕ), w ∉ b :: m → (∀ x ∈ H, x ≠ w → x ∈ b :: m) → (∀ x ∈ b :: m, (Q x ↔ Q b)) → (∀ x ∈ H, x ≠ w → Q x) ∨ ∀ x ∈ H, x ≠ w → ¬Q x := fun b m _ i k => by
    by_cases q : Q b
    · exact Or.inl fun x hx n => (k x (i x hx n)).mpr q
    · exact Or.inr fun x hx n c => q ((k x (i x hx n)).mp c)
  by_cases hw : w ∈ H
  · obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hw
    have p := ring_rot l1 (w :: l2)
    have pm : (l1 ++ w :: l2).Perm (w :: (l2 ++ l1)) := List.perm_append_comm
    have nd' := pm.nodup_iff.mp nd
    cases e : l2 ++ l1 with
    | nil =>
      refine Or.inl fun x hx n => ?_
      have := pm.mem_iff.mp hx; rw [e] at this; exact absurd (List.mem_singleton.mp this) n
    | cons b m =>
      rw [e] at nd' pm
      refine fin b m (List.nodup_cons.mp nd').1 (fun x hx n => ?_) (steps_same (z := w) m b (fun q hq => h q (p.mem_iff.mpr ?_)) (List.nodup_cons.mp nd').1)
      · exact (List.mem_cons.mp (pm.mem_iff.mp hx)).resolve_left n
      · show q ∈ ring (w :: l2 ++ l1)
        rw [List.cons_append, e]; simp [ring, steps, hq]
  · cases H with
    | nil => exact Or.inl (by simp)
    | cons a l => exact fin a l hw (fun x hx _ => hx) (steps_same (z := a) l a h hw)

theorem ring_open (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (hH : H ∈ Hs) {p : ℕ × ℕ} (hp : p ∈ ring H) : V.τ p.1 p.2 = 0 ∧ V.τ p.2 p.1 ≠ 0 :=
  (R.map.bd p.1 p.2).mp (List.mem_flatMap.mpr ⟨H, hH, hp⟩)
theorem hole_id (R : Wide.Real T z0 V 0 (fun _ => False) Hs φ) (hH : H ∈ Hs) (hx : x ∈ H) : V.id x := R.flat_id (List.mem_flatten.mpr ⟨H, hH, hx⟩)

theorem spl_ok (h : Good T v0 s) (h2 : two 1 (wayS 1 32 s P F) = 0) (hP : Lt P) : Weak T v0 (splS 1 32 s P F) := by
  obtain ⟨V, φ, Hs, W, R⟩ := Weak.iff.mp h.1
  have M := W.real
  set A := hset 1 s P with hA
  have Ab := hset_bit hP R.h31 (u_lt R)
  have rb : ∀ x, (rstS 1 s P F).testBit x = true ↔ A.testBit x = true ∧ ¬P.testBit x = true := fun x => by
    have la : A.testBit x = true → x < 32 := fun h => (u_lt R).bit ((Ab x).mp h).1
    unfold rstS
    simp only [land_eq, Nat.testBit_and, Bool.and_eq_true, F_bit, no_bit hP, Bool.not_eq_true', decide_eq_true_eq, Bool.not_eq_true]
    exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, la h.1⟩, la h.1, h.2⟩⟩
  have wb : ∀ y, (wayS 1 32 s P F).testBit y = true ↔ P.testBit y = true ∧ ∃ i < 32, (rstS 1 s P F).testBit i = true ∧ ((V.τ i y ≠ 0) ≠ (V.τ y i ≠ 0)) := fun y => by
    unfold wayS
    rw [land_eq, Nat.testBit_and, Bool.and_eq_true, orN_bit, and_comm]
    refine and_congr_right fun hy => exists_congr fun i => and_congr_right fun hi => ?_
    rw [sp_eq, land_eq, Nat.testBit_and, Bool.and_eq_true, flag_bit, xor_eq, Nat.testBit_xor]
    have a := R.q i y; have b := R.t i y
    simp only [Bool.and_eq_true, decide_eq_true_eq, hP.bit hy, and_true]
    rw [and_comm]
    refine and_congr_right fun _ => ?_
    rw [bne_iff_ne, ne_eq, Bool.eq_iff_iff, a, b]
    simp only [ne_eq, eq_iff_iff]
  have wl : Lt (wayS 1 32 s P F) := lt_of_bit fun y hy => hP.bit ((wb y).mp hy).1
  have rl : Lt (rstS 1 s P F) := lt_of_bit fun y hy => (u_lt R).bit ((Ab y).mp ((rb y).mp hy).1).1
  have one : ∀ y z, 1 ≤ y → 1 ≤ z → (wayS 1 32 s P F).testBit y = true → (wayS 1 32 s P F).testBit z = true → y = z := by
    rw [two_eq wl] at h2
    have h2 : ¬∃ y z, 1 ≤ y ∧ y < z ∧ (wayS 1 32 s P F).testBit y = true ∧ (wayS 1 32 s P F).testBit z = true := fun k => by
      unfold flag at h2; rw [if_pos k] at h2; exact absurd h2 (by norm_num [F])
    intro y z h1 h3 h4 h5
    rcases lt_trichotomy y z with l | l | l
    · exact absurd ⟨y, z, h1, l, h4, h5⟩ h2
    · exact l
    · exact absurd ⟨z, y, h3, l, h5, h4⟩ h2
  -- the holes
  have main : ∀ H ∈ Hs, Fits H P ∧ Fits H (Nat.lor (rstS 1 s P F) (wayS 1 32 s P F)) := by
    intro H hH
    have hid : ∀ x ∈ H, V.id x := fun x hx => hole_id M hH hx
    have PA : ∀ x ∈ H, P.testBit x = true → A.testBit x = true := fun x hx k => (Ab x).mpr ⟨(R.u x).mpr (hid x hx), fun j _ i => i x (hid x hx).1 k⟩
    have nb : ∀ x, (Nat.lor (rstS 1 s P F) (wayS 1 32 s P F)).testBit x = true ↔ (rstS 1 s P F).testBit x = true ∨ (wayS 1 32 s P F).testBit x = true := fun x => by
      rw [lor_eq, Nat.testBit_or, Bool.or_eq_true]
    rcases hset_fits R hid hH hP with a | a
    · obtain ⟨w, w1, w2⟩ : ∃ w, (∀ y, 1 ≤ y → (wayS 1 32 s P F).testBit y = true → y = w) ∧ (w = 0 ∨ (wayS 1 32 s P F).testBit w = true) := by
        by_cases k : ∃ w, 1 ≤ w ∧ (wayS 1 32 s P F).testBit w = true
        · obtain ⟨w, k1, k2⟩ := k; exact ⟨w, fun y h1 h3 => one y w h1 k1 h3 k2, Or.inr k2⟩
        · exact ⟨0, fun y h1 h3 => absurd ⟨y, h1, h3⟩ k, Or.inl rfl⟩
      have wh : w ∈ H → (wayS 1 32 s P F).testBit w = true := fun hw => w2.resolve_left fun e => by have := (hid w hw).1; omega
      have cross : ∀ x ∈ H, ∀ y ∈ H, ((V.τ x y ≠ 0) ≠ (V.τ y x ≠ 0)) → P.testBit y = true → ¬P.testBit x = true → y = w := fun x hx y hy o h1 h3 =>
        w1 y (hid y hy).1 ((wb y).mpr ⟨h1, x, id_lt R (hid x hx), (rb x).mpr ⟨a x hx, h3⟩, o⟩)
      have rs := ring_same (H := H) (Q := fun x => P.testBit x = true) (w := w) (fun p hp n1 n2 => by
        have m1 := ring_fst_mem hp; have m2 := ring_snd hp
        obtain ⟨o1, o2⟩ := ring_open M hH hp
        have o : (V.τ p.1 p.2 ≠ 0) ≠ (V.τ p.2 p.1 ≠ 0) := fun e => by rw [o1] at e; exact (e ▸ o2) rfl
        constructor
        · intro k; by_contra c; exact n1 (cross _ m2 _ m1 o.symm k c)
        · intro k; by_contra c; exact n2 (cross _ m1 _ m2 o k c)) (M.nd H hH)
      rcases rs with r | r
      · have all : ∀ x ∈ H, P.testBit x = true := fun x hx => by
          by_cases e : x = w
          · subst e; exact ((wb x).mp (wh hx)).1
          · exact r x hx e
        refine ⟨Or.inl all, Or.inr fun x hx y hy k1 k2 => ?_⟩
        have f : ∀ x ∈ H, (Nat.lor (rstS 1 s P F) (wayS 1 32 s P F)).testBit x = true → x = w := fun x hx k => by
          rcases (nb x).mp k with k | k
          · exact absurd (all x hx) ((rb x).mp k).2
          · exact w1 x (hid x hx).1 k
        rw [f x hx k1, f y hy k2]
      · refine ⟨Or.inr fun x hx y hy k1 k2 => ?_, Or.inl fun x hx => (nb x).mpr ?_⟩
        · have f : ∀ x ∈ H, P.testBit x = true → x = w := fun x hx k => by by_contra e; exact r x hx e k
          rw [f x hx k1, f y hy k2]
        · by_cases e : x = w
          · subst e; exact Or.inr (wh hx)
          · exact Or.inl ((rb x).mpr ⟨a x hx, r x hx e⟩)
    · refine ⟨Or.inr fun x hx y hy k1 k2 => a x hx y hy (PA x hx k1) (PA y hy k2), Or.inr fun x hx y hy k1 k2 => ?_⟩
      have f : ∀ x ∈ H, (Nat.lor (rstS 1 s P F) (wayS 1 32 s P F)).testBit x = true → A.testBit x = true := fun x hx k => by
        rcases (nb x).mp k with k | k
        · exact ((rb x).mp k).1
        · exact PA x hx ((wb x).mp k).1
      exact a x hx y hy (f x hx k1) (f y hy k2)
  -- the new sets
  have nF : Nat.xor (Nat.mul F 1) F = 0 := by rw [xor_eq, show Nat.mul F 1 = F from rfl, Nat.xor_self]
  have e0 : (splS 1 32 s P F).h 0 = Nat.lor (rstS 1 s P F) (wayS 1 32 s P F) := by
    show Nat.lor _ (Nat.land (s.h 0) (Nat.xor (Nat.mul F 1) F)) = _
    rw [nF]; simp [lor_eq, land_eq]
  have e1 : ∀ j < 5, (splS 1 32 s P F).h (j + 1) = Nat.land P s.u ∨ (splS 1 32 s P F).h (j + 1) = s.h j := fun j hj => by
    have tF : ∀ {X : ℕ}, Lt X → Nat.land F X = X := fun {X} hX => by rw [land_eq, F_eq, Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hX]
    have hs := R.h31 j hj
    have : (splS 1 32 s P F).h (j + 1) = Nat.lor (Nat.land F (Nat.lor (Nat.land (Nat.land P s.u) (con 1 s P j)) (Nat.land (s.h j) (Nat.xor (Nat.mul F 1) (con 1 s P j))))) (Nat.land (s.h (j + 1)) (Nat.xor (Nat.mul F 1) F)) := rfl
    have pu : Lt (Nat.land P s.u) := land_lt hP _
    rw [this, nF, con_eq hP hs, no_flag]
    by_cases i : In s P j
    · left; rw [show flag (In s P j) = F from if_pos i, show flag (¬In s P j) = 0 from if_neg (by simpa using i)]
      rw [show Nat.land (Nat.land P s.u) F = Nat.land F (Nat.land P s.u) from Nat.land_comm _ _, tF pu]
      rw [show Nat.lor (Nat.land P s.u) (Nat.land (s.h j) 0) = Nat.land P s.u by simp [lor_eq, land_eq], tF pu]; simp [lor_eq, land_eq]
    · right; rw [show flag (In s P j) = 0 from if_neg i, show flag (¬In s P j) = F from if_pos i]
      rw [show Nat.land (s.h j) F = Nat.land F (s.h j) from Nat.land_comm _ _, tF hs]
      rw [show Nat.lor (Nat.land (Nat.land P s.u) 0) (s.h j) = s.h j by simp [lor_eq, land_eq], tF hs]; simp [lor_eq, land_eq]
  have mu : ∀ x, (Nat.land P s.u).testBit x = true ↔ P.testBit x = true ∧ V.id x := fun x => by rw [land_eq, Nat.testBit_and, Bool.and_eq_true, R.u]
  refine Weak.iff.mpr ⟨V, φ, Hs, W, { R with hu := fun j hj x hx => ?_, h := fun j hj H hH => ?_ }⟩
  · rcases j with _ | j
    · rw [e0, lor_eq, Nat.testBit_or, Bool.or_eq_true] at hx
      rcases hx with hx | hx
      · exact (R.u x).mp ((Ab x).mp ((rb x).mp hx).1).1
      · obtain ⟨-, i, -, -, o⟩ := (wb x).mp hx
        by_cases k : V.τ i x = 0
        · by_cases k' : V.τ x i = 0
          · exact absurd (by rw [k, k']) o
          · exact (M.map.dom _ _ k').1
        · exact (M.map.dom _ _ k).2.1
    · rcases e1 j (by omega) with e | e <;> rw [e] at hx
      · exact ((mu x).mp hx).2
      · exact R.hu j (by omega) x hx
  · rcases j with _ | j
    · rw [e0]; exact (main H hH).2
    · rcases e1 j (by omega) with e | e <;> rw [e]
      · rcases (main H hH).1 with a | a
        · exact Or.inl fun x hx => (mu x).mpr ⟨a x hx, hole_id M hH hx⟩
        · exact Or.inr fun x hx y hy k1 k2 => a x hx y hy ((mu x).mp k1).1 ((mu y).mp k2).1
      · exact R.h j (by omega) H hH
end Tammes.Lane
