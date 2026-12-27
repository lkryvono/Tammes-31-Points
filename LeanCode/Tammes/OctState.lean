import Tammes.WideFlip
import Tammes.BigStep

/-! # States of a search in which every vertex may have degree 4 to 8, and one more vertex, which is closed from the start, a degree above 8

The statements and proofs of `Tammes/WideState.lean`, `Tammes/WideMove.lean`, `Tammes/WideThird.lean` with 8 instead of 7 (worker E; written by work/e/oct/mk.py). The degree is stored as
`min card 8`. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Bigg.Oct
open Tammes.Wide
variable {nv : ℕ}
open Hull27 Hull27.Atlas

/-- the degree, 8 for all larger degrees -/
def deg (T : Atlas nv) (v : Fin nv) : ℕ := min (T.nbr v).card 8
theorem deg_low {T : Atlas nv} {v : Fin nv} (h : (T.nbr v).card ≤ 8) : deg T v = (T.nbr v).card := min_eq_left h
def num (T : Atlas nv) (h : ℕ) : ℕ := (univ.filter (deg T · = h)).card

variable {T : Atlas nv} {s : Fin nv → ℕ} {V V' : View} {B B' : List (ℕ × ℕ)} {φ : ℕ → Fin nv} {P : ℕ → Prop}
  {a b c x y β e1 e2 r : ℕ} {H rest l1 l2 m m1 m2 : List ℕ} {hs os : List (List ℕ)} {v : Fin nv}

theorem nb_le (R : Map T V B φ) (ht : T.Sphere) : min (nb V x).card 8 ≤ deg T (φ x) := min_le_min_right 8 (R.nb_le' ht)
theorem closed (R : Map T V B φ) (ht : T.Sphere) (cov : ∃ y, V.τ x y ≠ 0) (off : ∀ y, (y, x) ∉ B) :
    deg T (φ x) = min (nb V x).card 8 := by rw [deg, R.closed' ht cov off]

structure Pre (T : Atlas nv) (s : Fin nv → ℕ) (V : View) (β : ℕ) (P : ℕ → Prop) (hs : List (List ℕ)) (φ : ℕ → Fin nv) :
    Prop where
  map : Map T V (hs.flatMap ring) φ
  nd : ∀ H ∈ hs, H.Nodup
  lab : ∀ x, V.id x → V.lab x ≠ 0 → V.lab x = deg T (φ x)
  rm : ∀ x, V.id x → deg T (φ x) ≤ V.kn x + V.rm x
  labrm : ∀ x, V.id x → (P x ∨ x ∈ hs.flatten) → V.lab x ≠ 0 → V.kn x + V.rm x = V.lab x
  kn : ∀ x, V.id x → V.kn x = min (nb V x).card 8
  q : ∀ h, 4 ≤ h → h ≤ 8 → V.q h + ((Icc 1 V.n).filter (V.lab · = h)).card = num T h
  occ : ∀ x, P x ∨ x ∈ hs.flatten → V.occ x = hs.flatten.count x + if P x then 1 else 0
  bank : β ≤ ∑ x ∈ (Icc 1 V.n).filter (V.mark · ≠ 0), s (φ x)
  big : ∀ v, 8 < (T.nbr v).card ∨ s v ≠ 0 → ∃ x, V.id x ∧ φ x = v ∧ V.lab x ≠ 0 ∧ (8 < (T.nbr v).card ∨ 2 ≤ s v → ¬P x ∧ x ∉ hs.flatten)

structure Real (T : Atlas nv) (s : Fin nv → ℕ) (V : View) (β : ℕ) (P : ℕ → Prop) (hs : List (List ℕ)) (φ : ℕ → Fin nv) :
    Prop extends Pre T s V β P hs φ where
  cover : ∀ x, V.id x → ∃ y, V.τ x y ≠ 0

theorem flat_fst (hs : List (List ℕ)) : (hs.flatMap ring).map Prod.fst = hs.flatten := by
  induction hs with
  | nil => rfl
  | cons H hs ih => simp [List.flatMap_cons, ih, ring_fst]

theorem Pre.mem_flat (h : x ∈ hs.flatten) : ∃ y, (x, y) ∈ hs.flatMap ring := by
  rw [← flat_fst] at h
  obtain ⟨⟨u, v⟩, k, rfl⟩ := List.mem_map.mp h
  exact ⟨v, k⟩
theorem flat_right (h : (x, y) ∈ hs.flatMap ring) : y ∈ hs.flatten := by
  obtain ⟨H, hH, h⟩ := List.mem_flatMap.mp h
  exact List.mem_flatten.mpr ⟨H, hH, ring_snd h⟩
theorem flat_left (h : (x, y) ∈ hs.flatMap ring) : x ∈ hs.flatten := by
  rw [← flat_fst]; exact List.mem_map_of_mem (f := Prod.fst) h
theorem Pre.flat_id (R : Pre T s V β P hs φ) (h : x ∈ hs.flatten) : V.id x := by
  obtain ⟨y, h⟩ := Pre.mem_flat h
  exact (R.map.bd_id h).1

/-- Holes may be turned and listed in another order. -/
theorem Real.holes (R : Real T s V β P hs φ) (nd : ∀ H ∈ os, H.Nodup) (p : (hs.flatMap ring).Perm (os.flatMap ring)) :
    Real T s V β P os φ := by
  have f : hs.flatten.Perm os.flatten := by rw [← flat_fst, ← flat_fst]; exact p.map _
  exact { R with
    map := R.map.perm p
    nd := nd
    labrm := fun x i h => R.labrm x i (h.imp_right f.mem_iff.mpr)
    occ := fun x h => by rw [R.occ x (h.imp_right f.mem_iff.mpr), f.count_eq x]
    big := fun v h => by
      obtain ⟨x, i, e, m, off⟩ := R.big v h
      exact ⟨x, i, e, m, fun k => ⟨(off k).1, fun j => (off k).2 (f.mem_iff.mpr j)⟩⟩ }

/-! ## One more face -/

structure Face (V V' : View) (a b c e1 e2 : ℕ) : Prop where
  n : V'.n = V.n
  τ : ∀ x y, V'.τ x y = tri V.τ a b c x y
  lab : ∀ x, V.id x → V'.lab x = V.lab x
  mark : ∀ x, V.id x → V'.mark x = V.mark x
  q : ∀ h, 4 ≤ h → h ≤ 8 → V'.q h = V.q h
  kn : ∀ x, V.id x → V'.kn x = V.kn x + inc a b c e1 e2 x
  rm : ∀ x, V.id x → V'.rm x = V.rm x - inc a b c e1 e2 x

set_option maxHeartbeats 600000 in
theorem Pre.face (R : Pre T s V β (fun _ => False) hs φ) (ht : T.Sphere) (pure : T.Pure) (F : Face V V' a b c e1 e2) (hc : V.id c)
    (hab : (a, b) ∈ hs.flatMap ring) (e : T.turn (φ a) (φ b) = φ c) (ac : a ≠ c) (bc : b ≠ c)
    (h1 : e1 = if (b, c) ∈ hs.flatMap ring then 0 else 1) (h2 : e2 = if (c, a) ∈ hs.flatMap ring then 0 else 1)
    (nd : ∀ H ∈ os, H.Nodup) (bnd : (os.flatMap ring).Nodup)
    (h : ∀ p, p ∈ os.flatMap ring ↔ (p ∈ hs.flatMap ring ∧ p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a)) ∨
      (p = (c, b) ∧ (b, c) ∉ hs.flatMap ring) ∨ (p = (a, c) ∧ (c, a) ∉ hs.flatMap ring))
    (hP : ∀ x, P x → x = a ∨ x = b ∨ x = c)
    (occ : ∀ x, P x ∨ x ∈ os.flatten → V'.occ x = os.flatten.count x + if P x then 1 else 0)
    (cov : ∀ x, V.id x → x ≠ c → ∃ y, V.τ x y ≠ 0)
    (pc : V.lab c ≠ 0 → c ∈ hs.flatten) :
    Real T s V' β P os φ ∧ ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x := by
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ha, hb⟩ := R.map.bd_id hab
  have eab := ht.rev (R.map.edge _ _ h0').1
  have ab : a ≠ b := fun h => ht.ne eab (congrArg φ h)
  obtain ⟨f1, f2⟩ := R.map.free pure ha hb hc h0 eab e
  have M := R.map.add pure hc hab eab e ab ac bc bnd h
  have hV : V'.τ = tri V.τ a b c := funext fun x => funext fun y => F.τ x y
  have ids : ∀ x, V'.id x ↔ V.id x := fun x => by rw [View.id, View.id, F.n]
  have M' : Map T V' (os.flatMap ring) φ := by
    refine ⟨fun x y i j => M.inj x y ((ids x).mp i) ((ids y).mp j), fun x y => ?_, fun x y => ?_, fun x y => ?_, ?_, bnd, fun x y => ?_⟩
    · rw [hV, ids, ids, ids]; exact M.dom x y
    · rw [hV]; exact M.edge x y
    · rw [hV]; exact M.rot x y
    · rw [hV]; exact M.join
    · rw [hV]; exact M.bd x y
  have m1 : (b, c) ∈ hs.flatMap ring ↔ V.τ c b ≠ 0 := by rw [R.map.bd]; exact and_iff_right f1
  have m2 : (c, a) ∈ hs.flatMap ring ↔ V.τ a c ≠ 0 := by rw [R.map.bd]; exact and_iff_right f2
  -- the new neighbours
  have a0 := Nat.one_le_iff_ne_zero.mp ha.1
  have b0 := Nat.one_le_iff_ne_zero.mp hb.1
  have c0 := Nat.one_le_iff_ne_zero.mp hc.1
  have hτ : ∀ x y, V'.τ x y ≠ 0 ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = c) ∨ (x = c ∧ y = a) ∨ V.τ x y ≠ 0 := by
    intro x y
    rw [hV]; unfold tri
    split_ifs with k1 k2 k3
    · exact iff_of_true c0 (Or.inl k1)
    · exact iff_of_true a0 (Or.inr (Or.inl k2))
    · exact iff_of_true b0 (Or.inr (Or.inr (Or.inl k3)))
    · tauto
  obtain ⟨nba, nbb, nbc, nbo⟩ := nb_face ids hτ ha hb hc ab ac bc h0'
  have ca : c ∈ nb V a ↔ (c, a) ∈ hs.flatMap ring := by
    rw [m2, mem_nb]; exact ⟨fun h => h.2.resolve_right fun k => k f2, fun h => ⟨hc, Or.inl h⟩⟩
  have cb : c ∈ nb V b ↔ (b, c) ∈ hs.flatMap ring := by
    rw [m1, mem_nb]; exact ⟨fun h => h.2.resolve_left fun k => k f1, fun h => ⟨hc, Or.inr h⟩⟩
  have ac' : a ∈ nb V c ↔ (c, a) ∈ hs.flatMap ring := by
    rw [m2, mem_nb]; exact ⟨fun h => h.2.resolve_left fun k => k f2, fun h => ⟨ha, Or.inr h⟩⟩
  have bc' : b ∈ nb V c ↔ (b, c) ∈ hs.flatMap ring := by
    rw [m1, mem_nb]; exact ⟨fun h => h.2.resolve_right fun k => k f1, fun h => ⟨hb, Or.inl h⟩⟩
  have low2 : ∀ x, x = a ∨ x = b ∨ x = c → ¬(8 < (T.nbr (φ x)).card ∨ 2 ≤ s (φ x)) := by
    intro x hx k
    obtain ⟨y, iy, ey, ly, off⟩ := R.big (φ x) (by omega)
    obtain ⟨-, off⟩ := off k
    have ix : V.id x := by rcases hx with rfl | rfl | rfl; exacts [ha, hb, hc]
    have yx := R.map.inj _ _ iy ix ey
    rw [yx] at off ly
    rcases hx with h | h | h
    · rw [h] at off; exact off (flat_left hab)
    · rw [h] at off; exact off (flat_right hab)
    · rw [h] at off ly; exact off (pc ly)
  have low : ∀ x, x = a ∨ x = b ∨ x = c → (T.nbr (φ x)).card ≤ 8 := fun x hx => by have := low2 x hx; omega
  have kn' : ∀ x, V.id x → V'.kn x = min (nb V' x).card 8 := by
    intro x i
    by_cases hx : x = a ∨ x = b ∨ x = c
    swap
    · rw [not_or, not_or] at hx
      rw [F.kn x i, R.kn x i, nbo x hx.1 hx.2.1 hx.2.2]
      unfold inc
      rw [if_neg hx.1, if_neg hx.2.1, if_neg hx.2.2]; rfl
    rw [F.kn x i, R.kn x i, min_eq_left ((R.map.nb_le' ht).trans (low x hx)), min_eq_left ((M'.nb_le' ht).trans (low x hx))]
    unfold inc
    by_cases xa : x = a
    · subst xa
      rw [nba, card_insert_eq_ite, if_pos rfl, if_neg ab, if_neg ac, h2]
      simp only [ca]; split_ifs <;> rfl
    by_cases xb : x = b
    · subst xb
      rw [nbb, card_insert_eq_ite, if_neg xa, if_pos rfl, if_neg bc, h1]
      simp only [cb]; split_ifs <;> rfl
    by_cases xc : x = c
    · subst xc
      rw [nbc, card_insert_eq_ite, card_insert_eq_ite, if_neg xa, if_neg xb, if_pos rfl, h1, h2]
      simp only [mem_insert, ac', bc', ab, false_or]; split_ifs <;> omega
    · rw [nbo x xa xb xc, if_neg xa, if_neg xb, if_neg xc]; rfl
  have room : ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x := by
    intro x i
    have k := nb_le M' ht (x := x)
    rw [← kn' x i, F.kn x i] at k
    have := R.rm x i
    omega
  have flat : ∀ x, x ∈ os.flatten → x = a ∨ x = b ∨ x = c ∨ x ∈ hs.flatten := by
    intro x hx
    obtain ⟨y, hy⟩ := Pre.mem_flat hx
    rcases (h _).mp hy with ⟨k, -⟩ | ⟨k, -⟩ | ⟨k, -⟩
    · exact Or.inr (Or.inr (Or.inr (flat_left k)))
    · exact Or.inr (Or.inr (Or.inl (congrArg Prod.fst k)))
    · exact Or.inl (congrArg Prod.fst k)
  refine ⟨⟨⟨M', nd, ?_, ?_, ?_, fun x i => kn' x ((ids x).mp i), ?_, occ, ?_, ?_⟩, ?_⟩, room⟩
  · intro x i
    rw [ids] at i
    rw [F.lab x i]; exact R.lab x i
  · intro x i
    rw [ids] at i
    have := room x i
    rw [F.kn x i, F.rm x i]
    have := R.rm x i
    omega
  · intro x i hx
    rw [ids] at i
    rw [F.lab x i, F.kn x i, F.rm x i]
    intro l
    have k1 := room x i
    have k2 := R.labrm x i (Or.inr (by
      have fa := flat_left hab
      have fb := flat_right hab
      rcases hx with hx | hx
      · rcases hP x hx with rfl | rfl | rfl
        · exact fa
        · exact fb
        · exact pc l
      · rcases flat x hx with rfl | rfl | rfl | hx
        · exact fa
        · exact fb
        · exact pc l
        · exact hx)) l
    omega
  · intro k h4 h7
    have e : (Icc 1 V.n).filter (V'.lab · = k) = (Icc 1 V.n).filter (V.lab · = k) :=
      filter_congr fun x hx => by rw [F.lab x (mem_Icc.mp hx)]
    rw [F.q k h4 h7, F.n, e]
    exact R.q k h4 h7
  · have e : (Icc 1 V.n).filter (V'.mark · ≠ 0) = (Icc 1 V.n).filter (V.mark · ≠ 0) :=
      filter_congr fun x hx => by rw [F.mark x (mem_Icc.mp hx)]
    rw [F.n, e]
    exact R.bank
  · intro z hz
    obtain ⟨y, iy, ey, ly, off⟩ := R.big z hz
    refine ⟨y, (ids y).mpr iy, ey, by rw [F.lab y iy]; exact ly, fun hz => ?_⟩
    have off := (off hz).2
    have na : ¬(y = a ∨ y = b ∨ y = c) := fun h => low2 y h (by rw [ey]; exact hz)
    refine ⟨fun h => na (hP y h), fun h => ?_⟩
    rcases flat y h with h | h | h | h
    exacts [na (.inl h), na (.inr (.inl h)), na (.inr (.inr h)), off h]
  · intro x i
    rw [ids] at i
    by_cases xc : x = c
    · exact ⟨a, (hτ _ _).mpr (Or.inr (Or.inr (Or.inl ⟨xc, rfl⟩)))⟩
    · obtain ⟨y, hy⟩ := cov x i xc
      exact ⟨y, (hτ _ _).mpr (Or.inr (Or.inr (Or.inr hy)))⟩

/-! ## Final degrees -/

theorem Pre.left (R : Pre T s V β P hs φ) (h4 : 4 ≤ deg T v) (h7 : deg T v ≤ 8)
    (new : ∀ x, V.id x → φ x = v → V.lab x = 0) : 1 ≤ V.q (deg T v) := by
  have := R.q _ h4 h7
  have lt : ((Icc 1 V.n).filter (V.lab · = deg T v)).card < num T (deg T v) := by
    rw [← card_image_of_injOn (f := φ) fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) e]
    refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
      obtain ⟨hx, e⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      rw [← R.lab x (mem_Icc.mp hx) (by omega)]; exact e
    · obtain ⟨x, hx, e⟩ := mem_image.mp (h (mem_filter.mpr ⟨mem_univ v, rfl⟩))
      obtain ⟨hx, k⟩ := mem_filter.mp hx
      have := new x (mem_Icc.mp hx) e
      omega
  omega

theorem Real.kn_le (R : Real T s V β P hs φ) (ht : T.Sphere) (hx : V.id x) : V.kn x ≤ deg T (φ x) := by
  rw [R.kn x hx]; exact nb_le R.map ht

theorem Real.set (R : Real T s V β P hs φ) (ht : T.Sphere) (d4 : 4 ≤ deg T (φ x)) (hx : V.id x)
    (h0 : V.lab x = 0) : 1 ≤ V.q (deg T (φ x)) ∧ Real T s (V.set x (deg T (φ x))) β P hs φ := by
  have q1 := R.left d4 (min_le_right _ _) fun y hy e => by rw [R.map.inj _ _ hy hx e]; exact h0
  have kle := R.kn_le ht hx
  refine ⟨q1, { map := { R.map with }, nd := R.nd, lab := ?_, rm := ?_, labrm := ?_, kn := R.kn, q := ?_, occ := R.occ, bank := R.bank, big := ?_, cover := R.cover }⟩
  · intro y hy h
    by_cases e : y = x
    · subst e; simp [View.set]
    · simp only [View.set, Function.update_of_ne e] at h ⊢; exact R.lab y hy h
  · intro y hy
    by_cases e : y = x
    · subst e; simp only [View.set, Function.update_self]; omega
    · simp only [View.set, Function.update_of_ne e]; exact R.rm y hy
  · intro y hy k h
    by_cases e : y = x
    · subst e; simp only [View.set, Function.update_self]; omega
    · simp only [View.set, Function.update_of_ne e] at h ⊢; exact R.labrm y hy k h
  · intro h h4 h7
    have := R.q h h4 h7
    by_cases e : h = deg T (φ x)
    · have k : (Icc 1 V.n).filter ((V.set x (deg T (φ x))).lab · = h) = insert x ((Icc 1 V.n).filter (V.lab · = h)) := by
        ext y; simp only [mem_filter, mem_insert]; simp only [View.set]
        by_cases yx : y = x
        · subst yx; simp only [Function.update_self, true_or, iff_true]; exact ⟨mem_Icc.mpr hx, e.symm⟩
        · simp only [Function.update_of_ne yx, yx, false_or]
      show (V.set x _).q h + _ = _
      rw [show (V.set x (deg T (φ x))).n = V.n from rfl, k, card_insert_of_notMem (by simp [h0]; omega), e]
      simp only [View.set, Function.update_self]
      rw [e] at this
      omega
    · have k : (Icc 1 V.n).filter ((V.set x (deg T (φ x))).lab · = h) = (Icc 1 V.n).filter (V.lab · = h) := by
        ext y; simp only [mem_filter]; simp only [View.set]
        by_cases yx : y = x
        · subst yx; simp only [Function.update_self, h0]; constructor <;> rintro ⟨_, k⟩ <;> omega
        · simp only [Function.update_of_ne yx]
      show (V.set x _).q h + _ = _
      rw [show (V.set x (deg T (φ x))).n = V.n from rfl, k]
      simp only [View.set, Function.update_of_ne e]
      exact this
  · intro z hz
    obtain ⟨y, iy, ey, ly, off⟩ := R.big z hz
    refine ⟨y, iy, ey, ?_, off⟩
    have yx : y ≠ x := by rintro rfl; exact ly h0
    simp only [View.set, Function.update_of_ne yx]; exact ly

/-- A vertex without a label is not marked. -/
theorem Real.free (R : Real T s V β P hs φ) (hx : V.id x) (h0 : V.lab x = 0) : s (φ x) = 0 := by
  by_contra k
  obtain ⟨y, iy, ey, ly, -⟩ := R.big (φ x) (Or.inr k)
  rw [R.map.inj _ _ iy hx ey] at ly; exact ly h0
/-- A new vertex is not marked. -/
theorem Real.free' (R : Real T s V β P hs φ) (h : ∀ x, V.id x → φ x ≠ v) : s v = 0 := by
  by_contra k
  obtain ⟨y, iy, ey, -⟩ := R.big v (Or.inr k)
  exact h y iy ey
/-- A vertex on a hole does not have the mark 2. -/
theorem Real.rim (R : Real T s V β P hs φ) (hx : x ∈ hs.flatten) : s (φ x) < 2 := by
  by_contra k
  obtain ⟨y, iy, ey, -, off⟩ := R.big (φ x) (Or.inr (by omega))
  rw [R.map.inj _ _ iy (R.flat_id hx) ey] at off; exact (off (Or.inr (by omega))).2 hx

/-- A vertex that has left its last hole has its final degree. -/
theorem Real.off (R : Real T s V β P hs φ) (ht : T.Sphere) (hx : V.id x) (px : P x) (h1 : V.occ x = 1) :
    x ∉ hs.flatten ∧ V.kn x = deg T (φ x) ∧ (V.lab x ≠ 0 → V.rm x = 0) := by
  have o := R.occ x (Or.inl px)
  rw [if_pos px, h1] at o
  have off : x ∉ hs.flatten := List.count_eq_zero.mp (by omega)
  have e : V.kn x = deg T (φ x) := by
    rw [R.kn x hx]; exact (closed R.map ht (R.cover x hx) fun y h => off (flat_right h)).symm
  refine ⟨off, e, fun l => ?_⟩
  have := R.labrm x hx (Or.inl px) l
  have := R.lab x hx l
  omega

/-- `x` is no longer pending. -/
theorem Real.drop (R : Real T s V β P hs φ) (off : x ∉ hs.flatten) :
    Real T s V β (fun y => P y ∧ y ≠ x) hs φ :=
  { R with
    labrm := fun y hy k => R.labrm y hy (k.imp_left And.left)
    big := fun z hz => by
      obtain ⟨y, iy, ey, ly, off⟩ := R.big z hz
      exact ⟨y, iy, ey, ly, fun k => ⟨fun h => (off k).1 h.1, (off k).2⟩⟩
    occ := fun y k => by
      have e : y ≠ x := by rcases k with k | k; exacts [k.2, fun e => off (e ▸ k)]
      rw [R.occ y (k.imp_left And.left)]; simp [e] }
theorem Real.less (R : Real T s V β P hs φ) (px : P x) (h1 : V.occ x ≠ 1) :
    Real T s { V with occ := Function.update V.occ x (V.occ x - 1) } β (fun y => P y ∧ y ≠ x) hs φ :=
  { R with
    map := { R.map with }
    labrm := fun y hy k => R.labrm y hy (k.imp_left And.left)
    big := fun z hz => by
      obtain ⟨y, iy, ey, ly, off⟩ := R.big z hz
      exact ⟨y, iy, ey, ly, fun k => ⟨fun h => (off k).1 h.1, (off k).2⟩⟩
    occ := fun y k => by
      by_cases e : y = x
      · subst e
        have := R.occ y (Or.inl px)
        rw [if_pos px] at this
        simp only [Function.update_self, this]; simp
      · simp only [Function.update_of_ne e]
        rw [R.occ y (k.imp_left And.left)]; simp [e] }

/-! ## The third vertex -/

theorem face_ok (V : View) (a b c e1 e2 : ℕ) (o : ℕ → ℕ) : Face V (V.face a b c e1 e2 o) a b c e1 e2 :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- `Pre.face` for boundaries given as lists -/
theorem Pre.face' (R : Pre T s V β (fun _ => False) hs φ) (ht : T.Sphere) (pure : T.Pure) (hc : V.id c)
    (e : T.turn (φ a) (φ b) = φ c) (ac : a ≠ c) (bc : b ≠ c) (Y : List (ℕ × ℕ)) (e1 e2 : ℕ) (he1 : e1 = 0 ∨ e1 = 1)
    (he2 : e2 = 0 ∨ e2 = 1) (k1 : e1 = 1 → V.τ c b = 0) (k2 : e2 = 1 → V.τ a c = 0)
    (hB : (hs.flatMap ring).Perm ((a, b) :: ((if e1 = 0 then [(b, c)] else []) ++ ((if e2 = 0 then [(c, a)] else []) ++ Y))))
    (hB' : (os.flatMap ring).Perm ((if e1 = 0 then [] else [(c, b)]) ++ ((if e2 = 0 then [] else [(a, c)]) ++ Y)))
    (nd : ∀ H ∈ os, H.Nodup) (o : ℕ → ℕ) (hP : ∀ x, P x → x = a ∨ x = b ∨ x = c)
    (occ : ∀ x, P x ∨ x ∈ os.flatten → o x = os.flatten.count x + if P x then 1 else 0)
    (cov : ∀ x, V.id x → x ≠ c → ∃ y, V.τ x y ≠ 0) (pc : V.lab c ≠ 0 → c ∈ hs.flatten) :
    Real T s (V.face a b c e1 e2 o) β P os φ ∧ ∀ x, V.id x → inc a b c e1 e2 x ≤ V.rm x := by
  have hab : (a, b) ∈ hs.flatMap ring := hB.mem_iff.mpr (by simp)
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ha, hb⟩ := R.map.bd_id hab
  have eab := ht.rev (R.map.edge _ _ h0').1
  have ab : a ≠ b := fun h => ht.ne eab (congrArg φ h)
  obtain ⟨f1, f2⟩ := R.map.free pure ha hb hc h0 eab e
  have n1 : (c, b) ∉ hs.flatMap ring := fun h => ((R.map.bd _ _).mp h).2 f1
  have n2 : (a, c) ∉ hs.flatMap ring := fun h => ((R.map.bd _ _).mp h).2 f2
  have m1 : (b, c) ∈ hs.flatMap ring ↔ e1 = 0 := by
    refine ⟨fun h => ?_, fun h => hB.mem_iff.mpr (by simp [h])⟩
    rcases he1 with h1 | h1
    · exact h1
    · exact absurd (k1 h1) ((R.map.bd _ _).mp h).2
  have m2 : (c, a) ∈ hs.flatMap ring ↔ e2 = 0 := by
    refine ⟨fun h => ?_, fun h => hB.mem_iff.mpr (by simp [h])⟩
    rcases he2 with h1 | h1
    · exact h1
    · exact absurd (k2 h1) ((R.map.bd _ _).mp h).2
  have N := hB.nodup_iff.mp R.map.nodup
  have memY : ∀ p, p ∈ Y ↔ (p ∈ hs.flatMap ring ∧ p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a)) := by
    intro p
    rw [hB.mem_iff]
    have hY : p ∈ Y → p ≠ (a, b) ∧ p ≠ (b, c) ∧ p ≠ (c, a) := by
      intro h
      refine ⟨?_, ?_, ?_⟩
      · rintro rfl
        exact (List.nodup_cons.mp N).1 (by simp [h])
      · rintro rfl
        have : e1 = 0 := m1.mp (hB.mem_iff.mpr (by simp [h]))
        simp only [this, if_true] at N
        have := (List.nodup_append.mp (List.nodup_cons.mp N).2).2.2 (b, c) (by simp) (b, c) (by simp [h])
        exact this rfl
      · rintro rfl
        have : e2 = 0 := m2.mp (hB.mem_iff.mpr (by simp [h]))
        simp only [this, if_true] at N
        have := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp N).2).2.1).2.2 (c, a) (by simp) (c, a) (by simp [h])
        exact this rfl
    constructor
    · intro h; exact ⟨by simp [h], hY h⟩
    · rintro ⟨h, n1, n2, n3⟩
      simp only [List.mem_cons, List.mem_append] at h
      rcases h with h | h | h | h
      · exact absurd h n1
      · split_ifs at h <;> simp at h; exact absurd h n2
      · split_ifs at h <;> simp at h; exact absurd h n3
      · exact h
  refine R.face ht pure (face_ok V a b c e1 e2 o) hc hab e ac bc ?_ ?_ nd ?_ ?_ hP occ cov pc
  · rcases he1 with h | h <;> simp [m1, h]
  · rcases he2 with h | h <;> simp [m2, h]
  · rw [hB'.nodup_iff]
    have NY : Y.Nodup := (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp N).2).2.1).2.1
    have u1 : (c, b) ∉ Y := fun h => n1 ((memY _).mp h).1
    have u2 : (a, c) ∉ Y := fun h => n2 ((memY _).mp h).1
    rcases he1 with h | h <;> rcases he2 with h' | h' <;> simp [h, h', NY, u1, u2, ac.symm, ac]
  · intro p
    rw [hB'.mem_iff, List.mem_append, List.mem_append, memY, m1, m2]
    rcases he1 with h | h <;> rcases he2 with h' | h' <;> simp only [h, h', if_true, one_ne_zero, if_false, List.not_mem_nil, List.mem_singleton, not_true, not_false_iff, and_true, and_false, or_false, false_or]
    · exact or_comm
    · exact or_comm
    · constructor
      · rintro (h | h | h); exacts [Or.inr (Or.inl h), Or.inr (Or.inr h), Or.inl h]
      · rintro (h | h | h); exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]

/-! ## A new vertex, the third vertex -/

theorem Real.zero (R : Real T s V β P hs φ) (h : V.n < x) : V.τ x y = 0 ∧ V.τ y x = 0 := by
  constructor <;> by_contra k
  · have := (R.map.dom _ _ k).1.2; omega
  · have := (R.map.dom _ _ k).2.1.2; omega

theorem Real.new (R : Real T s V β (fun _ => False) hs φ) (bl : V.Blank) (hv : ∀ x, V.id x → φ x ≠ v)
    (hr : deg T v ≤ r) : V.n < nv ∧
    Pre T s (V.new r) β (fun _ => False) hs (Function.update φ (V.n + 1) v) ∧
    (∀ x, V.id x → Function.update φ (V.n + 1) v x = φ x) := by
  set φ' := Function.update φ (V.n + 1) v with hφ
  have old : ∀ x, V.id x → φ' x = φ x := fun x i => Function.update_of_ne (by have := i.2; omega) _ _
  have own : φ' (V.n + 1) = v := Function.update_self ..
  have ids : ∀ x, (V.new r).id x ↔ V.id x ∨ x = V.n + 1 := fun x => by simp only [View.id, View.new]; omega
  have inj : ∀ x y, (V.new r).id x → (V.new r).id y → φ' x = φ' y → x = y := by
    intro x y hx hy e
    rcases (ids x).mp hx with hx | rfl <;> rcases (ids y).mp hy with hy | rfl
    · rw [old x hx, old y hy] at e; exact R.map.inj x y hx hy e
    · rw [old x hx, own] at e; exact absurd e (hv x hx)
    · rw [old y hy, own] at e; exact absurd e.symm (hv y hy)
    · rfl
  have ico : Icc 1 (V.new r).n = insert (V.n + 1) (Icc 1 V.n) := by
    ext x; simp only [View.new, mem_Icc, mem_insert]; omega
  have fil (p : ℕ → Prop) [DecidablePred p] (h : ¬p (V.n + 1)) : (Icc 1 (V.new r).n).filter p = (Icc 1 V.n).filter p := by
    rw [ico, filter_insert, if_neg h]
  obtain ⟨b1, b2, b3⟩ := bl (V.n + 1) (by omega)
  have z := fun y => R.zero (x := V.n + 1) (y := y) (by omega)
  refine ⟨?_, ⟨?_, R.nd, ?_, ?_, ?_, ?_, ?_, R.occ, ?_, ?_⟩, old⟩
  · have := card_le_card_of_injOn (s := Icc 1 (V.new r).n) (t := (univ : Finset (Fin nv))) φ' (fun _ _ => mem_univ _)
      fun x hx y hy e => inj x y (mem_Icc.mp hx) (mem_Icc.mp hy) e
    simp [View.new] at this
    omega
  · refine ⟨inj, fun x y h => ?_, fun x y h => ?_, R.map.rot, R.map.join, R.map.nodup, R.map.bd⟩
    · obtain ⟨i, j, k⟩ := R.map.dom x y h
      exact ⟨(ids _).mpr (Or.inl i), (ids _).mpr (Or.inl j), (ids _).mpr (Or.inl k)⟩
    · obtain ⟨i, j, k⟩ := R.map.dom x y h
      show T.edge (φ' x) (φ' y) ∧ T.turn (φ' x) (φ' y) = φ' (V.τ x y)
      rw [old x i, old y j, old _ k]; exact R.map.edge x y h
  · intro x hx h
    rcases (ids x).mp hx with hx | rfl
    · rw [old x hx]; exact R.lab x hx h
    · exact absurd b1 h
  · intro x hx
    rcases (ids x).mp hx with hx | rfl
    · rw [old x hx]
      have : (V.new r).rm x = V.rm x := Function.update_of_ne (by have := hx.2; omega) _ _
      rw [this]; exact R.rm x hx
    · rw [own]; simp only [View.new, Function.update_self]; omega
  · intro x hx k h
    rcases (ids x).mp hx with hx | rfl
    · have : (V.new r).rm x = V.rm x := Function.update_of_ne (by have := hx.2; omega) _ _
      rw [this]; exact R.labrm x hx k h
    · exact absurd b1 h
  · intro x hx
    rcases (ids x).mp hx with hx | rfl
    · rw [show (V.new r).kn x = V.kn x from rfl, R.kn x hx]
      refine congrArg (fun t => min (card t) 8) ?_
      ext y; rw [mem_nb, mem_nb, ids]
      constructor
      · rintro ⟨i, h⟩; exact ⟨Or.inl i, h⟩
      · rintro ⟨i | rfl, h⟩
        · exact ⟨i, h⟩
        · rcases h with h | h
          · exact absurd (z x).2 h
          · exact absurd (z x).1 h
    · rw [show (V.new r).kn (V.n + 1) = V.kn (V.n + 1) from rfl, b2]
      suffices h : (nb (V.new r) (V.n + 1)).card = 0 by rw [h]; rfl
      rw [card_eq_zero]
      refine filter_eq_empty_iff.mpr fun y _ h => ?_
      rcases h with h | h
      · exact h (z y).1
      · exact h (z y).2
  · intro h h4 h7
    rw [fil (fun x => (V.new r).lab x = h) (by rw [show (V.new r).lab (V.n + 1) = V.lab (V.n + 1) from rfl, b1]; omega)]
    exact R.q h h4 h7
  · rw [fil (fun x => (V.new r).mark x ≠ 0) (by simpa [View.new] using b3)]
    refine R.bank.trans (le_of_eq (sum_congr rfl fun x hx => ?_))
    rw [old x (mem_Icc.mp (mem_filter.mp hx).1)]
  · intro z hz
    obtain ⟨y, iy, ey, ly, off⟩ := R.big z hz
    exact ⟨y, (ids y).mpr (Or.inl iy), (old y iy).trans ey, ly, off⟩

set_option maxHeartbeats 3000000 in
/-- The possibilities for the third vertex at the dart `a b` of the hole `a :: b :: m`. -/
theorem Real.third (R : Real T s V β (fun _ => False) ((a :: b :: m) :: os) φ) (ht : T.Sphere) (pure : T.Pure)
    (hm : m ≠ []) (bl : V.Blank) :
    (∃ v, (∀ x, V.id x → φ x ≠ v) ∧ T.turn (φ a) (φ b) = v ∧ V.n < nv ∧ V.id a ∧ V.id b ∧ ∀ r, deg T v ≤ r → ∃ φ', Real T s
      ((V.new r).face a b (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1)) β (fun _ => False)
      ((a :: (V.n + 1) :: b :: m) :: os) φ' ∧ 1 ≤ V.rm a ∧ 1 ≤ V.rm b) ∨
    (∃ c m2, m = c :: m2 ∧ m2 ≠ [] ∧ Apart V a b c ∧ V.τ a c = 0 ∧
      Real T s (V.face a b c 0 1 V.occ) β (· = b) ((a :: c :: m2) :: os) φ ∧ 1 ≤ V.rm a ∧ 1 ≤ V.rm c) ∨
    (∃ c m1, m = m1 ++ [c] ∧ m1 ≠ [] ∧ Apart V a b c ∧ V.τ c b = 0 ∧
      Real T s (V.face a b c 1 0 V.occ) β (· = a) ((b :: (m1 ++ [c])) :: os) φ ∧ 1 ≤ V.rm b ∧ 1 ≤ V.rm c) ∨
    (∃ c m1 m2, m = m1 ++ c :: m2 ∧ m1 ≠ [] ∧ m2 ≠ [] ∧ Apart V a b c ∧ V.τ c b = 0 ∧ V.τ a c = 0 ∧
      Real T s (V.face a b c 1 1 (Function.update V.occ c (V.occ c + 1))) β (fun _ => False)
        ((b :: (m1 ++ [c])) :: (a :: c :: m2) :: os) φ ∧ 1 ≤ V.rm a ∧ 1 ≤ V.rm b ∧ 2 ≤ V.rm c) ∨
    (∃ c, m = [c] ∧ Apart V a b c ∧ (V.τ b a ≠ c →
      Real T s (V.face a b c 0 0 V.occ) β (fun x => x = a ∨ x = b ∨ x = c) os φ)) := by
  have R' := R.toPre
  have hab : (a, b) ∈ ((a :: b :: m) :: os).flatMap ring := by simp [ring_two]
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ia, ib⟩ := R.map.bd_id hab
  have eab := ht.rev (R.map.edge _ _ h0').1
  obtain ⟨t, q⟩ := pure _ _ eab
  have e : T.turn (φ a) (φ b) = t := q.a.next
  have ndH : (a :: b :: m).Nodup := R.nd _ (by simp)
  have ndo : ∀ H ∈ os, H.Nodup := fun H h => R.nd H (by simp [h])
  have fl : ((a :: b :: m) :: os).flatten = a :: b :: (m ++ os.flatten) := by simp
  have occ : ∀ x, x ∈ a :: b :: (m ++ os.flatten) → V.occ x = (a :: b :: (m ++ os.flatten)).count x := by
    intro x h; have := R.occ x (Or.inr (by rw [fl]; exact h)); simpa [fl] using this
  by_cases old : ∃ c, V.id c ∧ φ c = t
  · right
    obtain ⟨c, ic, rfl⟩ := old
    have ac : a ≠ c := fun h => ht.ne q.c.edge (congrArg φ h.symm)
    have bc : b ≠ c := fun h => ht.ne q.b.edge (congrArg φ h)
    have hH : ∀ p ∈ ring (a :: b :: m), p ∈ ((a :: b :: m) :: os).flatMap ring := fun p h => by
      simp only [List.flatMap_cons, List.mem_append]; exact Or.inl h
    obtain ⟨cH, k1, k2⟩ := R.map.third ht pure hH (by simp [ring_two]) ic (R.cover c ic) e
    obtain ⟨f1, f2⟩ := R.map.free pure ia ib ic h0 eab e
    have ap : Apart V a b c := ⟨ia, ib, ic, fun h => ht.ne eab (congrArg φ h), ac, bc, h0, f1, f2⟩
    have cm : c ∈ m := by simpa [ac.symm, bc.symm] using cH
    obtain ⟨m1, m2, rfl⟩ := List.append_of_mem cm
    have cfl : c ∈ ((a :: b :: (m1 ++ c :: m2)) :: os).flatten := by simp
    have nd2 : (b :: (m1 ++ c :: m2)).Nodup := (List.nodup_cons.mp ndH).2
    -- a second edge at `c` only at the ends
    have z1 : m1 ≠ [] → V.τ c b = 0 := fun h => by
      by_contra k
      have k := k1 k
      obtain ⟨d, m1, rfl⟩ := List.exists_cons_of_ne_nil h
      have k' : (b, d) ∈ ring (a :: b :: (d :: m1 ++ c :: m2)) := by simp [ring_two, steps]
      have := steps_unique ndH k k'
      subst this
      simp at nd2
    have z2 : m2 ≠ [] → V.τ a c = 0 := fun h => by
      by_contra k
      have k := k2 k
      obtain ⟨d, m2, rfl⟩ := List.exists_cons_of_ne_nil h
      have k' : (c, d) ∈ ring (a :: b :: (m1 ++ c :: d :: m2)) := by simp [ring_two, steps_append, steps]
      have := steps_unique ndH k k'
      subst this
      simp at ndH
    have go := fun (P : ℕ → Prop) (os' : List (List ℕ)) => @Pre.face' nv T s V φ P a b c β _ os' R' ht pure ic e ac bc
    have cov : ∀ x, V.id x → x ≠ c → ∃ y, V.τ x y ≠ 0 := fun x i _ => R.cover x i
    rcases eq_or_ne m1 [] with rfl | h1 <;> rcases eq_or_ne m2 [] with rfl | h2
    · right; right; right
      refine ⟨c, rfl, ap, fun _ => ?_⟩
      refine (go (fun x => x = a ∨ x = b ∨ x = c) os (os.flatMap ring) 0 0 (Or.inl rfl) (Or.inl rfl) (by simp) (by simp)
        (by simp [ring_two, steps]) (by simp) ndo V.occ (fun x h => h) ?_ cov (fun _ => cfl)).1
      intro x hx
      rw [occ x (by simp only [List.nil_append, List.mem_cons, List.singleton_append]; tauto)]
      simp only [List.nil_append, List.cons_append, List.count_cons, beq_iff_eq]
      simp only [List.nil_append, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at ndH
      split_ifs <;> first | omega | (exfalso; subst_vars; tauto)
    · left
      obtain ⟨F, i⟩ := go (· = b) ((a :: c :: m2) :: os) (steps c m2 a ++ os.flatMap ring) 0 1 (Or.inl rfl) (Or.inr rfl) (by simp)
        (fun _ => z2 h2) (by simp [ring_two, steps]) (by simp [ring_two]) (by
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH
          · simp only [List.nil_append, List.nodup_cons, List.mem_cons, not_or] at ndH ⊢; tauto
          · exact ndo H hH) V.occ (fun x h => Or.inr (Or.inl h)) (by
          intro x hx
          rw [occ x (by simp at hx ⊢; tauto)]
          simp only [List.nil_append, List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq]
          split_ifs <;> omega) cov (fun _ => cfl)
      have i1 := i a ia
      have i2 := i c ic
      simp only [inc, ac, ac.symm, bc.symm, if_true, if_false] at i1 i2
      exact ⟨c, m2, rfl, h2, ap, z2 h2, F, by split_ifs at i1 <;> omega, by omega⟩
    · right; left
      obtain ⟨F, i⟩ := go (· = a) ((b :: (m1 ++ [c])) :: os) (steps b m1 c ++ os.flatMap ring) 1 0 (Or.inr rfl) (Or.inl rfl)
        (fun _ => z1 h1) (by simp) (by
          simp only [List.flatMap_cons, ring_two, steps_append, steps, one_ne_zero, if_false, if_true, List.nil_append, List.cons_append]
          refine List.Perm.cons _ ?_
          simp only [List.append_assoc, List.singleton_append]
          exact List.perm_middle) (by
          simp only [List.flatMap_cons, ring, steps_append, steps, one_ne_zero, if_false, if_true, List.nil_append, List.append_assoc, List.singleton_append]
          exact List.perm_middle) (by
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH
          · exact nd2
          · exact ndo H hH) V.occ (fun x h => Or.inl h) (by
          intro x hx
          rw [occ x (by simp at hx ⊢; tauto)]
          simp only [List.cons_append, List.append_assoc, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq]
          split_ifs <;> omega) cov (fun _ => cfl)
      have i1 := i b ib
      have i2 := i c ic
      simp only [inc, ac.symm, bc, bc.symm, if_true, if_false] at i1 i2
      exact ⟨c, m1, rfl, h1, ap, z1 h1, F, by split_ifs at i1 <;> omega, by omega⟩
    · right; right; left
      obtain ⟨F, i⟩ := go (fun _ => False) ((b :: (m1 ++ [c])) :: (a :: c :: m2) :: os) (steps b m1 c ++ (steps c m2 a ++ os.flatMap ring)) 1 1
        (Or.inr rfl) (Or.inr rfl) (fun _ => z1 h1) (fun _ => z2 h2) (by
          simp [ring_two, steps_append]) (by
          simp only [List.flatMap_cons, ring, steps_append, steps, one_ne_zero, if_false, List.append_assoc, List.cons_append]
          refine (List.perm_middle (l₁ := steps b m1 c)).trans (List.Perm.cons _ ?_)
          exact List.perm_middle) (by
          intro H hH
          rcases List.mem_cons.mp hH with rfl | hH
          · rw [← List.cons_append] at nd2 ⊢
            exact nd2.sublist (List.Sublist.append_left (by simp) _)
          rcases List.mem_cons.mp hH with rfl | hH
          · refine ndH.sublist (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.sublist_append_right _ _)))
          · exact ndo H hH) (Function.update V.occ c (V.occ c + 1)) (fun x h => h.elim) (by
          intro x hx
          by_cases xc : x = c
          · subst xc
            rw [Function.update_self, occ x (by simp)]
            simp only [List.cons_append, List.append_assoc, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, List.count_nil]
            split_ifs <;> first | omega | (exfalso; subst_vars; tauto)
          · rw [Function.update_of_ne xc, occ x (by simp at hx ⊢; tauto)]
            simp only [List.cons_append, List.append_assoc, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, List.count_nil]
            split_ifs <;> first | omega | (exfalso; subst_vars; tauto)) cov (fun _ => cfl)
      have i1 := i a ia
      have i2 := i b ib
      have i3 := i c ic
      simp only [inc, ac, ac.symm, bc, bc.symm, if_true, if_false] at i1 i2 i3
      exact ⟨c, m1, m2, rfl, h1, h2, ap, z1 h1, z2 h2, F, by split_ifs at i1 <;> omega, by split_ifs at i2 <;> omega, by omega⟩
  · left
    have hv : ∀ x, V.id x → φ x ≠ t := fun x i h => old ⟨x, i, h⟩
    obtain ⟨n28, -, -⟩ := R.new bl hv le_rfl
    refine ⟨t, hv, e, n28, ia, ib, fun r hr => ?_⟩
    obtain ⟨-, N, f⟩ := R.new bl hv hr
    have na : a ≠ V.n + 1 := by have := ia.2; omega
    have nb : b ≠ V.n + 1 := by have := ib.2; omega
    have z := fun y => R.zero (x := V.n + 1) (y := y) (by omega)
    have nf : ∀ x ∈ a :: b :: (m ++ os.flatten), x ≠ V.n + 1 := fun x hx h => by
      have := (N.flat_id (x := x) (by rw [fl]; exact hx))
      have := (R'.flat_id (x := x) (by rw [fl]; exact hx)).2
      omega
    have own : Function.update φ (V.n + 1) t (V.n + 1) = t := Function.update_self ..
    obtain ⟨F, i⟩ := @Pre.face' nv T s (V.new r) _ (fun _ => False) a b (V.n + 1) β _ ((a :: (V.n + 1) :: b :: m) :: os) N ht pure
      ⟨by omega, le_rfl⟩ (by rw [f a ia, f b ib, own]; exact e) na nb (steps b m a ++ os.flatMap ring) 1 1 (Or.inr rfl) (Or.inr rfl)
      (fun _ => (z b).1) (fun _ => (z a).2) (by simp [ring_two]) (by simp [ring_two, steps]; exact List.Perm.swap _ _ _) (by
        intro H hH
        rcases List.mem_cons.mp hH with rfl | hH
        · have k1 := nf a (by simp)
          have k2 := nf b (by simp)
          have k3 : V.n + 1 ∉ m := fun h => nf _ (by simp [h]) rfl
          simp only [List.nodup_cons, List.mem_cons, not_or] at ndH ⊢
          exact ⟨⟨k1, ndH.1⟩, ⟨k2.symm, k3⟩, ndH.2⟩
        · exact ndo H hH) (Function.update V.occ (V.n + 1) 1) (fun x h => h.elim) (by
        intro x hx
        by_cases xc : x = V.n + 1
        · subst xc
          have k1 := nf a (by simp)
          have k2 := nf b (by simp)
          have k3 : (m ++ os.flatten).count (V.n + 1) = 0 := List.count_eq_zero.mpr fun h => nf _ (by simp only [List.mem_cons]; exact Or.inr (Or.inr h)) rfl
          rw [List.count_append] at k3
          rw [Function.update_self]
          simp only [List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, k1, k2, if_true, if_false]
          omega
        · rw [Function.update_of_ne xc, occ x (by simp at hx ⊢; tauto)]
          simp only [List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, if_neg (Ne.symm xc), if_false]
          rfl) (by
        intro x i xc
        exact R.cover x ⟨i.1, by have := i.2; simp only [View.new] at this; omega⟩) (by
        intro h; exact absurd (bl (V.n + 1) (by omega)).1 h)
    have i1 := i a ⟨ia.1, Nat.le_succ_of_le ia.2⟩
    have i2 := i b ⟨ib.1, Nat.le_succ_of_le ib.2⟩
    have ab : a ≠ b := fun h => ht.ne eab (congrArg φ h)
    simp only [inc, na, nb, ab, ab.symm, if_true, if_false, View.new, Function.update_of_ne na, Function.update_of_ne nb] at i1 i2
    exact ⟨_, F, by omega, by omega⟩

/-! ## The end -/

theorem Real.done (R : Real T s V β P [] φ) (ht : T.Sphere) (conn : Linked (relation T) (support (relation T))) (n1 : 1 ≤ V.n) :
    V.n = nv ∧ (∀ v, ∃ x, V.id x ∧ φ x = v) ∧ (∀ x y, V.id x → V.id y → (T.edge (φ x) (φ y) ↔ V.τ x y ≠ 0)) ∧
      ∀ x y, V.τ x y ≠ 0 → T.turn (φ x) (φ y) = φ (V.τ x y) := by
  have rv : ∀ x y, Kd V φ x y → Kd V φ y x := by
    rintro _ _ ⟨x, y, h, rfl, rfl⟩
    refine ⟨y, x, fun h0 => ?_, rfl, rfl⟩
    simpa using (R.map.bd y x).mpr ⟨h0, h⟩
  obtain ⟨y, h⟩ := R.cover 1 ⟨le_rfl, n1⟩
  have all : ∀ u v, T.edge u v → Kd V φ u v := fun u v e => all_covered ht conn R.map.cov rv ⟨_, _, h, rfl, rfl⟩ e
  have on : ∀ v, ∃ x, V.id x ∧ φ x = v := fun v => by
    obtain ⟨u, hu⟩ := card_pos.mp (lt_of_lt_of_le (by norm_num) (ht.degree v))
    obtain ⟨x, y, h, rfl, -⟩ := all _ _ (mem_nbr.mp hu)
    exact ⟨x, (R.map.dom _ _ h).1, rfl⟩
  refine ⟨?_, on, fun x y hx hy => ⟨fun e => (R.map.kd hx hy).mp (all _ _ e), fun h => (R.map.edge _ _ h).1⟩, fun x y h => (R.map.edge _ _ h).2⟩
  have e : (Icc 1 V.n).image φ = univ := by
    ext v; simp only [mem_image, mem_univ, iff_true]
    obtain ⟨x, hx, h⟩ := on v
    exact ⟨x, mem_Icc.mpr hx, h⟩
  have := congrArg card e
  rw [card_image_of_injOn fun x hx y hy e => R.map.inj _ _ (mem_Icc.mp hx) (mem_Icc.mp hy) e] at this
  simpa using this

theorem Real.none (R : Real T s V β P hs φ) (h : ∀ x, ¬P x) : Real T s V β (fun _ => False) hs φ := by
  have : P = fun _ => False := funext fun x => propext (iff_false_intro (h x))
  rwa [this] at R

theorem third_new {T : Atlas nv} {s : Fin nv → ℕ} {V : View} {β a b r : ℕ} {m : List ℕ} {os : List (List ℕ)} {φ : ℕ → Fin nv} {t : Fin nv}
    (R : Real T s V β (fun _ => False) ((a :: b :: m) :: os) φ) (ht : T.Sphere) (pure : T.Pure) (bl : V.Blank)
    (hv : ∀ x, V.id x → φ x ≠ t) (e : T.turn (φ a) (φ b) = t) (hr : deg T t ≤ r) : ∃ φ', Real T s
      ((V.new r).face a b (V.n + 1) 1 1 (Function.update V.occ (V.n + 1) 1)) β (fun _ => False)
      ((a :: (V.n + 1) :: b :: m) :: os) φ' ∧ ∀ x, V.id x → φ' x = φ x := by
  have R' := R.toPre
  have hab : (a, b) ∈ ((a :: b :: m) :: os).flatMap ring := by simp [ring_two]
  obtain ⟨h0, h0'⟩ := (R.map.bd _ _).mp hab
  obtain ⟨ia, ib⟩ := R.map.bd_id hab
  have ndH : (a :: b :: m).Nodup := R.nd _ (by simp)
  have ndo : ∀ H ∈ os, H.Nodup := fun H h => R.nd H (by simp [h])
  have fl : ((a :: b :: m) :: os).flatten = a :: b :: (m ++ os.flatten) := by simp
  have occ : ∀ x, x ∈ a :: b :: (m ++ os.flatten) → V.occ x = (a :: b :: (m ++ os.flatten)).count x := by
    intro x h; have := R.occ x (Or.inr (by rw [fl]; exact h)); simpa [fl] using this
  obtain ⟨-, N, f⟩ := R.new bl hv hr
  have na : a ≠ V.n + 1 := by have := ia.2; omega
  have nb : b ≠ V.n + 1 := by have := ib.2; omega
  have z := fun y => R.zero (x := V.n + 1) (y := y) (by omega)
  have nf : ∀ x ∈ a :: b :: (m ++ os.flatten), x ≠ V.n + 1 := fun x hx h => by
    have := (N.flat_id (x := x) (by rw [fl]; exact hx))
    have := (R'.flat_id (x := x) (by rw [fl]; exact hx)).2
    omega
  have own : Function.update φ (V.n + 1) t (V.n + 1) = t := Function.update_self ..
  obtain ⟨F, -⟩ := @Pre.face' nv T s (V.new r) _ (fun _ => False) a b (V.n + 1) β _ ((a :: (V.n + 1) :: b :: m) :: os) N ht pure
    ⟨by omega, le_rfl⟩ (by rw [f a ia, f b ib, own]; exact e) na nb (steps b m a ++ os.flatMap ring) 1 1 (Or.inr rfl) (Or.inr rfl)
    (fun _ => (z b).1) (fun _ => (z a).2) (by simp [ring_two]) (by simp [ring_two, steps]; exact List.Perm.swap _ _ _) (by
      intro H hH
      rcases List.mem_cons.mp hH with rfl | hH
      · have k1 := nf a (by simp)
        have k2 := nf b (by simp)
        have k3 : V.n + 1 ∉ m := fun h => nf _ (by simp [h]) rfl
        simp only [List.nodup_cons, List.mem_cons, not_or] at ndH ⊢
        exact ⟨⟨k1, ndH.1⟩, ⟨k2.symm, k3⟩, ndH.2⟩
      · exact ndo H hH) (Function.update V.occ (V.n + 1) 1) (fun x h => h.elim) (by
      intro x hx
      by_cases xc : x = V.n + 1
      · subst xc
        have k1 := nf a (by simp)
        have k2 := nf b (by simp)
        have k3 : (m ++ os.flatten).count (V.n + 1) = 0 := List.count_eq_zero.mpr fun h => nf _ (by simp only [List.mem_cons]; exact Or.inr (Or.inr h)) rfl
        rw [List.count_append] at k3
        rw [Function.update_self]
        simp only [List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, k1, k2, if_true, if_false]
        omega
      · rw [Function.update_of_ne xc, occ x (by simp at hx ⊢; tauto)]
        simp only [List.cons_append, List.flatten_cons, List.count_cons, List.count_append, beq_iff_eq, if_neg (Ne.symm xc), if_false]
        rfl) (by
      intro x i xc
      exact R.cover x ⟨i.1, by have := i.2; simp only [View.new] at this; omega⟩) (by
      intro h; exact absurd (bl (V.n + 1) (by omega)).1 h)
  exact ⟨_, F, f⟩

end Tammes.Bigg.Oct
