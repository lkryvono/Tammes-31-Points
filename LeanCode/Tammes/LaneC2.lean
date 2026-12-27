import Tammes.LaneC1

/-! # One lane: known degrees

`Wk`: the view, the labelling and the holes belong to a part of the triangulation. `Wk.relab`: the known degrees may be replaced by any other true degrees.
`pass_ok`, `cnt_ok`, `deg_ok`: forced degrees, their numbers, the choice of a degree. -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {x y d : ℕ}

structure Wk (T : Atlas nv) (v0 : Fin nv × Fin nv) (V : View) (φ : ℕ → Fin nv) (Hs : List (List ℕ)) : Prop where
  real : Wide.Real T z0 V 0 (fun _ => False) Hs φ
  blank : V.Blank
  lab7 : ∀ x, V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7
  rev : ∀ x y, V.τ x y ≠ 0 → V.τ y x ≠ 0 ∨ V.τ (V.τ x y) y ≠ 0 ∨ V.τ x (V.τ x y) ≠ 0
  root : φ 1 = v0.1 ∧ 2 ≤ V.n ∧ φ 2 = v0.2
theorem Weak.iff : Weak T v0 s ↔ ∃ V φ Hs, Wk T v0 V φ Hs ∧ Rep s V Hs :=
  ⟨fun ⟨V, φ, Hs, a, b, c, d, e, f⟩ => ⟨V, φ, Hs, ⟨a, b, c, d, e⟩, f⟩, fun ⟨V, φ, Hs, ⟨a, b, c, d, e⟩, f⟩ => ⟨V, φ, Hs, a, b, c, d, e, f⟩⟩

/-- what is used of the triangulation -/
structure Env (T : Atlas nv) (K : Cas) : Prop where
  ht : T.Sphere
  pure : T.Pure
  clique : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x
  reg : ∀ v, 4 ≤ deg T v ∧ deg T v ≤ 7
  cap : Cap T
  n31 : nv ≤ 31
  all : K.all = 2 ^ (nv + 1) - 2
  nd : ∀ d < 4, K.nd d = num T (d + 4)
  nd31 : ∀ d < 4, K.nd d ≤ 31

/-! ## Other known degrees -/
def cd (V : View) (L : ℕ → ℕ) (h : ℕ) : ℕ := ((Icc 1 V.n).filter (L · = h)).card
def relabV (T : Atlas nv) (V : View) (L : ℕ → ℕ) : View :=
  { V with lab := L, q := fun h => num T h - cd V L h, rm := fun x => if L x = 0 then V.rm x else L x - V.kn x }

theorem cd_le (M : Wide.Map T V Hb φ) (hL : ∀ x, L x ≠ 0 → V.id x ∧ L x = deg T (φ x)) {h : ℕ} (h0 : h ≠ 0) : cd V L h ≤ num T h := by
  unfold cd num
  rw [← card_image_of_injOn (f := φ) fun x hx y hy e => M.inj _ _ (mem_Icc.mp (mem_filter.mp hx).1) (mem_Icc.mp (mem_filter.mp hy).1) e]
  refine card_le_card fun u hu => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨-, e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_univ _, by rw [← (hL x (by omega)).2]; exact e⟩

theorem Wk.relab (H : Wk T v0 V φ Hs) (E : Env T K) {L : ℕ → ℕ} (hL : ∀ x, L x ≠ 0 → V.id x ∧ L x = deg T (φ x)) : Wk T v0 (relabV T V L) φ Hs := by
  have R := H.real
  refine ⟨{ map := { R.map with }, nd := R.nd, lab := fun x _ h => (hL x h).2, rm := ?_, labrm := ?_, kn := R.kn, q := ?_, occ := R.occ, bank := ?_, big := ?_, cover := R.cover }, ?_, ?_, H.rev, H.root⟩
  · intro x i
    show _ ≤ V.kn x + if L x = 0 then V.rm x else L x - V.kn x
    split_ifs with h
    · exact R.rm x i
    · rw [(hL x h).2]; omega
  · intro x i _ h
    show V.kn x + (if L x = 0 then V.rm x else L x - V.kn x) = L x
    have h : L x ≠ 0 := h
    have := Real.kn_le R E.ht i
    rw [if_neg h, (hL x h).2]; omega
  · intro h h4 _
    have := cd_le R.map hL (h := h) (by omega)
    show num T h - cd V L h + cd V L h = _
    omega
  · exact Nat.zero_le _
  · intro v hv; exact absurd (E.cap v) (by omega)
  · intro x hx
    refine ⟨?_, (H.blank x hx).2.1, (H.blank x hx).2.2⟩
    have hx : V.n < x := hx
    by_contra h; have := (hL x h).1.2; omega
  · intro x
    by_cases h : L x = 0
    · exact Or.inl h
    · refine Or.inr ?_
      show 4 ≤ L x ∧ L x ≤ 7
      rw [(hL x h).2]; exact E.reg _

theorem Rep.relab (P : Rep s V Hs) {L l' n' : ℕ → ℕ} (hl : ∀ d < 4, ∀ x, (l' d).testBit x = true ↔ V.id x ∧ L x = d + 4) (hn : ∀ d < 4, n' d ≤ cd V L (d + 4)) :
    Rep { s with l := l', n := n' } (relabV T V L) Hs :=
  { n31 := P.n31, u := P.u, q := P.q, t := P.t, p := P.p, g0 := P.g0, g := P.g, l := hl, n := hn, hu := P.hu, h := P.h, c := P.c }

/-! ## Bits of a state -/
theorem id_lt (P : Rep s V Hs) (h : V.id x) : x < 32 := by have := h.2; have := P.n31; omega
theorem lab_bit (H : Wk T v0 V φ Hs) (P : Rep s V Hs) (x : ℕ) : (lab s.l).testBit x = true ↔ V.id x ∧ V.lab x ≠ 0 := by
  have h0 := P.l 0 (by norm_num) x; have h1 := P.l 1 (by norm_num) x; have h2 := P.l 2 (by norm_num) x; have h3 := P.l 3 (by norm_num) x
  unfold lab
  simp only [lor_eq, Nat.testBit_or, Bool.or_eq_true, h0, h1, h2, h3]
  have := H.lab7 x
  constructor
  · rintro ((⟨i, h⟩ | ⟨i, h⟩) | (⟨i, h⟩ | ⟨i, h⟩)) <;> exact ⟨i, by omega⟩
  · rintro ⟨i, h⟩
    have : V.lab x = 0 + 4 ∨ V.lab x = 1 + 4 ∨ V.lab x = 2 + 4 ∨ V.lab x = 3 + 4 := by omega
    rcases this with k | k | k | k
    · exact Or.inl (Or.inl ⟨i, k⟩)
    · exact Or.inl (Or.inr ⟨i, k⟩)
    · exact Or.inr (Or.inl ⟨i, k⟩)
    · exact Or.inr (Or.inr ⟨i, k⟩)
theorem u_lt (P : Rep s V Hs) : Lt s.u := lt_of_bit fun x hx => id_lt P ((P.u x).mp hx)
theorem l_lt (P : Rep s V Hs) (hd : d < 4) : Lt (s.l d) := lt_of_bit fun x hx => id_lt P ((P.l d hd x).mp hx).1
theorem lab_lt (H : Wk T v0 V φ Hs) (P : Rep s V Hs) : Lt (lab s.l) := lt_of_bit fun x hx => id_lt P ((lab_bit H P x).mp hx).1
theorem Rep.h31 (P : Rep s V Hs) (j : ℕ) (hj : j < 5) : Lt (s.h j) := lt_of_bit fun x hx => id_lt P (P.hu j hj x hx)
theorem g_lt (P : Rep s V Hs) {k : ℕ} (hk : k ≤ 8) : Lt (s.g k) := lt_of_bit fun x hx => by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · have := (P.g0 x).mp hx; omega
  · exact id_lt P ((P.g k h hk x).mp hx).1
theorem cd_31 (P : Rep s V Hs) (L : ℕ → ℕ) (h : ℕ) : cd V L h ≤ 31 := by
  refine (card_filter_le _ _).trans ?_; rw [Nat.card_Icc]; have := P.n31; omega
theorem n_31 (P : Rep s V Hs) (hd : d < 4) : s.n d ≤ 31 := (P.n d hd).trans (cd_31 P V.lab _)
theorem av_eq (n : ℕ → ℕ) (hn : n d ≤ 31) (hd : K.nd d ≤ 31) : av 1 K n d = flag (n d < K.nd d) := by
  unfold av
  have e : Nat.add (n d) (Nat.mul (Nat.sub 0x80000000 (K.nd d)) 1) = n d + (2 ^ 31 - K.nd d) := congrArg (n d + ·) (Nat.mul_one _)
  rw [sp_eq, no_flag, e, bit31 (by omega)]
  refine flag_congr ?_
  rw [decide_eq_true_iff]; omega
/-- **the possible degrees** -/
theorem op_bit (E : Env T K) (H : Wk T v0 V φ Hs) (P : Rep s V Hs) (n : ℕ → ℕ) (hn : n d ≤ 31) (hd : d < 4) (x : ℕ) :
    (op 1 K s n d).testBit x = true ↔ V.id x ∧ V.lab x = 0 ∧ n d < K.nd d ∧ V.kn x < d + 5 := by
  unfold op
  rw [av_eq n hn (E.nd31 d hd)]
  simp only [land_eq, Nat.testBit_and, Bool.and_eq_true, no_bit (lab_lt H P), no_bit (g_lt P (show Nat.add d 5 ≤ 8 by show d + 5 ≤ 8; omega)), flag_bit, P.u, decide_eq_true_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, lab_bit H P,
    P.g (Nat.add d 5) (by show 1 ≤ d + 5; omega) (by show d + 5 ≤ 8; omega) x]
  have : ∀ a, V.id x → a = d + 5 → (¬(V.id x ∧ a ≤ V.kn x) ↔ V.kn x < d + 5) := fun a i e => by subst e; simp [i]
  constructor
  · rintro ⟨⟨⟨i, -, h⟩, k, -⟩, -, l⟩
    exact ⟨i, by by_contra c; exact h ⟨i, c⟩, k, (this _ i rfl).mp l⟩
  · rintro ⟨i, h, k, l⟩
    exact ⟨⟨⟨i, id_lt P i, fun c => c.2 h⟩, k, id_lt P i⟩, id_lt P i, (this _ i rfl).mpr l⟩
/-- the true degree is possible -/
theorem op_true (E : Env T K) (H : Wk T v0 V φ Hs) (P : Rep s V Hs) (hx : V.id x) (h0 : V.lab x = 0) :
    ∃ d < 4, deg T (φ x) = d + 4 ∧ (op 1 K s s.n d).testBit x = true := by
  obtain ⟨h4, h7⟩ := E.reg (φ x)
  obtain ⟨d, e⟩ : ∃ d, deg T (φ x) = d + 4 := ⟨deg T (φ x) - 4, by omega⟩
  have hd : d < 4 := by omega
  refine ⟨d, hd, e, (op_bit E H P s.n (n_31 P hd) hd x).mpr ⟨hx, h0, ?_, ?_⟩⟩
  · have q := H.real.q (d + 4) (by omega) (by omega)
    have l := H.real.left (v := φ x) h4 h7 fun y hy k => by rw [H.real.map.inj _ _ hy hx k]; exact h0
    rw [e] at l
    have := P.n d hd
    rw [E.nd d hd]; omega
  · have := Real.kn_le H.real E.ht hx; omega
theorem oth_bit (f : ℕ → ℕ) (hd : d < 4) (x : ℕ) : (oth f d).testBit x = true ↔ ∃ e < 4, e ≠ d ∧ (f e).testBit x = true := by
  have four : ∀ p : ℕ → Prop, (∃ e < 4, p e) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 := fun p => by
    constructor
    · rintro ⟨e, h, k⟩; interval_cases e <;> tauto
    · rintro (h | h | h | h)
      exacts [⟨0, by norm_num, h⟩, ⟨1, by norm_num, h⟩, ⟨2, by norm_num, h⟩, ⟨3, by norm_num, h⟩]
  rw [four]
  have o : ∀ a b c, (Nat.lor (f a) (Nat.lor (f b) (f c))).testBit x = true ↔ (f a).testBit x = true ∨ (f b).testBit x = true ∨ (f c).testBit x = true := fun a b c => by
    simp only [lor_eq, Nat.testBit_or, Bool.or_eq_true]
  interval_cases d
  · exact (o 1 2 3).trans (by simp)
  · exact (o 0 2 3).trans (by simp)
  · exact (o 0 1 3).trans (by simp)
  · exact (o 0 1 2).trans (by simp)

/-! ## Forced degrees -/
theorem cd_mono {L M : ℕ → ℕ} {h : ℕ} (k : ∀ x, V.id x → L x = h → M x = h) : cd V L h ≤ cd V M h :=
  card_le_card fun x hx => by
    obtain ⟨i, e⟩ := mem_filter.mp hx; exact mem_filter.mpr ⟨i, k x (mem_Icc.mp i) e⟩
theorem pass_ok (E : Env T K) (h : Weak T v0 s) : Weak T v0 (pass 1 K s s.n) := by
  obtain ⟨V, φ, Hs, H, P⟩ := Weak.iff.mp h
  set o := op 1 K s s.n with ho
  have ob : ∀ d < 4, ∀ x, (o d).testBit x = true ↔ V.id x ∧ V.lab x = 0 ∧ s.n d < K.nd d ∧ V.kn x < d + 5 := fun d hd => op_bit E H P s.n (n_31 P hd) hd
  let f : ℕ → Prop := fun x => ∃ d < 4, (o d).testBit x = true ∧ ∀ e < 4, e ≠ d → ¬(o e).testBit x = true
  let L : ℕ → ℕ := fun x => if V.id x ∧ V.lab x ≠ 0 then V.lab x else if f x then deg T (φ x) else 0
  have hL : ∀ x, L x ≠ 0 → V.id x ∧ L x = deg T (φ x) := fun x hx => by
    by_cases c : V.id x ∧ V.lab x ≠ 0
    · have : L x = V.lab x := if_pos c
      exact ⟨c.1, this.trans (H.real.lab x c.1 c.2)⟩
    · have e : L x = if f x then deg T (φ x) else 0 := if_neg c
      by_cases g : f x
      · obtain ⟨d, hd, k, -⟩ := id g
        exact ⟨((ob d hd x).mp k).1, by rw [e, if_pos g]⟩
      · rw [e, if_neg g] at hx; exact absurd rfl hx
  have olt : ∀ d < 4, Lt (oth o d) := fun d hd => lt_of_bit fun x hx => by
    obtain ⟨e, he, -, k⟩ := (oth_bit o hd x).mp hx; exact id_lt P ((ob e he x).mp k).1
  have hl : ∀ d < 4, ∀ x, ((pass 1 K s s.n).l d).testBit x = true ↔ V.id x ∧ L x = d + 4 := fun d hd x => by
    show (Nat.lor (s.l d) (Nat.land (o d) (Nat.xor (Nat.mul F 1) (oth o d)))).testBit x = true ↔ _
    simp only [lor_eq, land_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, no_bit (olt d hd), Bool.not_eq_true', Bool.eq_false_iff, ne_eq, oth_bit o hd, P.l d hd, decide_eq_true_eq]
    by_cases c : V.id x ∧ V.lab x ≠ 0
    · have e : L x = V.lab x := if_pos c
      rw [e]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact h
        · exact absurd ((ob d hd x).mp h).2.1 c.2
      · exact Or.inl
    · have e : L x = if f x then deg T (φ x) else 0 := if_neg c
      constructor
      · rintro (h | ⟨h, -, k⟩)
        · exact absurd ⟨h.1, by omega⟩ c
        · obtain ⟨i, l0, -⟩ := (ob d hd x).mp h
          refine ⟨i, ?_⟩
          have g : f x := ⟨d, hd, h, fun e he ne m => k ⟨e, he, ne, m⟩⟩
          obtain ⟨d0, h1, h2, h3⟩ := op_true E H P i l0
          rw [e, if_pos g, h2]
          by_contra n; exact k ⟨d0, h1, fun q => n (by rw [q]), h3⟩
      · rintro ⟨i, k⟩
        rw [e] at k
        by_cases g : f x
        · rw [if_pos g] at k
          obtain ⟨d1, h1, h2, h3⟩ := id g
          obtain ⟨d0, h4, h5, h6⟩ := op_true E H P i ((ob d1 h1 x).mp h2).2.1
          obtain rfl : d0 = d := by omega
          obtain rfl : d0 = d1 := by by_contra n; exact h3 d0 h4 n h6
          exact Or.inr ⟨h2, id_lt P i, fun ⟨e, a, b, c⟩ => h3 e a b c⟩
        · rw [if_neg g] at k; omega
  refine Weak.iff.mpr ⟨relabV T V L, φ, Hs, H.relab E hL, P.relab hl fun d hd => (P.n d hd).trans (cd_mono fun x i k => ?_)⟩
  show (if V.id x ∧ V.lab x ≠ 0 then V.lab x else _) = _
  rw [if_pos ⟨i, by omega⟩]; exact k

/-! ## The numbers of the known degrees -/
theorem pop_cd (P : Rep s V Hs) {L : ℕ → ℕ} {X h : ℕ} (hX : ∀ x, X.testBit x = true ↔ V.id x ∧ L x = h) : pop 1 X = cd V L h := by
  rw [pop_card (lt_of_bit fun x hx => id_lt P ((hX x).mp hx).1)]
  refine congrArg card (ext fun x => ?_)
  rw [mem_filter, mem_filter, mem_range, mem_Icc, hX]
  exact ⟨fun h => h.2, fun h => ⟨id_lt P h.1, h⟩⟩
theorem cnt_ok (E : Env T K) (h : Weak T v0 s) : Good T v0 (cnt 1 s) := by
  obtain ⟨V, φ, Hs, H, P⟩ := Weak.iff.mp h
  refine ⟨Weak.iff.mpr ⟨V, φ, Hs, H, { P with n := fun d hd => ?_ }⟩, fun d _ => rfl⟩
  show pop 1 (s.l d) ≤ _
  exact (pop_cd P (P.l d hd)).le

/-! ## Choice of a degree -/
theorem bt_bit (x y : ℕ) : (bt x).testBit y = true ↔ x = y := by rw [bt, Nat.testBit_two_pow]; simp
theorem onl_bit (d d' : ℕ) (hd' : d' < 4) (y : ℕ) : (onl d d').testBit y = true ↔ d' = d ∧ y < 32 := by
  unfold onl; rw [min_eq_left (by omega)]
  split_ifs with h
  · rw [F_bit]; simp [h]
  · simp [h]
theorem deg_ok (E : Env T K) (h : Good T v0 s) (hx : ∃ d < 4, (op 1 K s s.n d).testBit x = true) :
    ∃ d < 4, (op 1 K s s.n d).testBit x = true ∧ Weak T v0 (degS 1 s (bt x) (onl d)) := by
  obtain ⟨V, φ, Hs, H, P⟩ := Weak.iff.mp h.1
  obtain ⟨e, he, k⟩ := hx
  obtain ⟨i, l0, -, -⟩ := (op_bit E H P s.n (n_31 P he) he x).mp k
  obtain ⟨d, hd, h2, h3⟩ := op_true E H P i l0
  refine ⟨d, hd, h3, Weak.iff.mpr ?_⟩
  let L : ℕ → ℕ := fun y => if y = x then d + 4 else if V.id y then V.lab y else 0
  have Lx : L x = d + 4 := if_pos rfl
  have Ly : ∀ y, y ≠ x → V.id y → L y = V.lab y := fun y n j => (if_neg n).trans (if_pos j)
  have hL : ∀ y, L y ≠ 0 → V.id y ∧ L y = deg T (φ y) := fun y hy => by
    by_cases c : y = x
    · subst c; exact ⟨i, Lx.trans h2.symm⟩
    · by_cases j : V.id y
      · rw [Ly y c j] at hy ⊢; exact ⟨j, H.real.lab y j hy⟩
      · exact absurd ((if_neg c).trans (if_neg j)) hy
  refine ⟨relabV T V L, φ, Hs, H.relab E hL, P.relab (fun d' hd' y => ?_) fun d' hd' => ?_⟩
  · simp only [lor_eq, land_eq, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true, bt_bit, onl_bit d d' hd', P.l d' hd']
    by_cases c : y = x
    · subst c; rw [Lx]
      constructor
      · rintro (⟨-, h⟩ | ⟨-, rfl, -⟩)
        · omega
        · exact ⟨i, rfl⟩
      · rintro ⟨-, h⟩; exact Or.inr ⟨rfl, by omega, id_lt P i⟩
    · constructor
      · rintro (⟨j, h⟩ | ⟨rfl, -⟩)
        · exact ⟨j, (Ly y c j).trans h⟩
        · exact absurd rfl c
      · rintro ⟨j, h⟩; exact Or.inl ⟨j, (Ly y c j).symm.trans h⟩
  · show s.n d' + Nat.land (onl d d') 1 ≤ _
    have le := P.n d' hd'
    by_cases c : d' = d
    · subst c
      have : Nat.land (onl d' d') 1 = 1 := by unfold onl; rw [min_eq_left (by omega), if_pos rfl]; rfl
      rw [this]
      have : insert x ((Icc 1 V.n).filter (V.lab · = d' + 4)) ⊆ (Icc 1 V.n).filter (L · = d' + 4) := fun y hy => by
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_filter.mpr ⟨mem_Icc.mpr i, Lx⟩
        · obtain ⟨j, k⟩ := mem_filter.mp hy
          have n : y ≠ x := by rintro rfl; omega
          exact mem_filter.mpr ⟨j, (Ly y n (mem_Icc.mp j)).trans k⟩
      have := card_le_card this
      rw [card_insert_of_notMem (by simp [l0])] at this
      exact (Nat.add_le_add_right le 1).trans this
    · have : Nat.land (onl d d') 1 = 0 := by unfold onl; rw [min_eq_left (by omega), if_neg c]; rfl
      rw [this]
      exact le.trans (cd_mono fun y j k => by rw [Ly y (by rintro rfl; omega) j]; exact k)
end Tammes.Lane
