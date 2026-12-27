import Tammes.LaneC6

/-! # One more triangle at an open dart: numbers of neighbours, closed labels; the complete step -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : St} {V V' : View} {φ φ' : ℕ → Fin nv} {Hs Hs' : List (List ℕ)} {K : Cas} {a b c x y z d p : ℕ} {H L : List ℕ}

/-- the labels of the triangle that are closed now -/
def c3 (s : St) (f : Fl) (X Y C : ℕ) : ℕ :=
  let a := Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight C 1) (Nat.mul LOW 1)) 31) 1)
  let no := fun X => Nat.xor (Nat.mul F 1) X
  let nz := fun X => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X 1) (Nat.mul LOW 1)) 31) 1)
  Nat.lor (Nat.lor (Nat.land (Nat.land X a) (no (nz (Nat.xor (Nat.lor f.qx Y) (Nat.lor f.tx C))))) (Nat.land (Nat.land Y a) (no (nz (Nat.xor (Nat.lor f.qy C) (Nat.lor f.ty X))))))
    (Nat.land C (no (nz (Nat.xor (Nat.lor (selU F 1 s.q C 32) X) (Nat.lor (selU F 1 s.t C 32) Y)))))

section
variable {f : Fl} (W : Wk T v0 V φ Hs) (R : Rep s V Hs) (S : Step T V φ Hs x y c L V' φ' Hs') (c32 : c < 32)
  (fq : f.qx = s.q x) (ft : f.tx = s.t x) (fq' : f.qy = s.q y) (ft' : f.ty = s.t y)
include W R S c32 fq ft fq' ft'

/-- numbers of known neighbours -/
theorem tri_g (k : ℕ) (k1 : 1 ≤ k) (k8 : k ≤ 8) (z : ℕ) : ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).g k).testBit z = true ↔ V'.id z ∧ k ≤ V'.kn z := by
  have ix := S.id_x W; have iy := S.id_y W; have ic := S.id_c
  have x32 := id_lt R ix; have y32 := id_lt R iy
  have xy := S.ab; have xc := S.ac; have yc := S.bc
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  let kx := Nat.land (bt c) (Nat.lor f.qx f.tx)
  let ky := Nat.land (bt c) (Nat.lor f.qy f.ty)
  have kxl : Lt kx := land_lt (bt_lt c32) _
  have kyl : Lt ky := land_lt (bt_lt c32) _
  have kxb : ∀ z, kx.testBit z = true ↔ z = c ∧ V.τ x c ≠ 0 := fun z => by
    show (Nat.land _ _).testBit z = true ↔ _
    rw [an_bit, or_bit, bt_bit, fq, ft, R.q, R.t]
    have := S.t3
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by tauto⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, Or.inl h⟩
  have kyb : ∀ z, ky.testBit z = true ↔ z = c ∧ V.τ c y ≠ 0 := fun z => by
    show (Nat.land _ _).testBit z = true ↔ _
    rw [an_bit, or_bit, bt_bit, fq', ft', R.q, R.t]
    have := S.t2
    constructor
    · rintro ⟨rfl, h⟩; exact ⟨rfl, by tauto⟩
    · rintro ⟨rfl, h⟩; exact ⟨rfl, Or.inr h⟩
  have zx := (nz_eq kxl).trans (flag_congr (q := V.τ x c ≠ 0) ⟨fun ⟨w, _, h⟩ => ((kxb w).mp h).2, fun h => ⟨c, ic.1, (kxb c).mpr ⟨rfl, h⟩⟩⟩)
  have zy := (nz_eq kyl).trans (flag_congr (q := V.τ c y ≠ 0) ⟨fun ⟨w, _, h⟩ => ((kyb w).mp h).2, fun h => ⟨c, ic.1, (kyb c).mpr ⟨rfl, h⟩⟩⟩)
  have e : (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) p).g (j + 1) = Nat.lor (s.g (j + 1)) (Nat.lor
      (Nat.land (Nat.land F (Nat.lor (Nat.lor (Nat.land (bt x) (Nat.xor (Nat.mul F 1) (flag (V.τ x c ≠ 0)))) (Nat.land (bt y) (Nat.xor (Nat.mul F 1) (flag (V.τ c y ≠ 0))))) (Nat.xor kx ky))) (s.g j))
      (Nat.land (Nat.land (bt c) (Nat.xor (Nat.mul F 1) (Nat.lor (flag (V.τ x c ≠ 0)) (flag (V.τ c y ≠ 0))))) (s.g (Nat.pred j)))) := by
    have G : ∀ a u v, a = F → u = flag (V.τ x c ≠ 0) → v = flag (V.τ c y ≠ 0) → Nat.lor (s.g (j + 1)) (Nat.lor
      (Nat.land (Nat.land a (Nat.lor (Nat.lor (Nat.land (bt x) (Nat.xor (Nat.mul F 1) u)) (Nat.land (bt y) (Nat.xor (Nat.mul F 1) v))) (Nat.xor kx ky))) (s.g j))
      (Nat.land (Nat.land (bt c) (Nat.xor (Nat.mul F 1) (Nat.lor u v))) (s.g (Nat.pred j)))) = Nat.lor (s.g (j + 1)) (Nat.lor
      (Nat.land (Nat.land F (Nat.lor (Nat.lor (Nat.land (bt x) (Nat.xor (Nat.mul F 1) (flag (V.τ x c ≠ 0)))) (Nat.land (bt y) (Nat.xor (Nat.mul F 1) (flag (V.τ c y ≠ 0))))) (Nat.xor kx ky))) (s.g j))
      (Nat.land (Nat.land (bt c) (Nat.xor (Nat.mul F 1) (Nat.lor (flag (V.τ x c ≠ 0)) (flag (V.τ c y ≠ 0))))) (s.g (Nat.pred j)))) := by
      rintro _ _ _ rfl rfl rfl; rfl
    exact G _ _ _ (nz_btc ic.1 c32) zx zy
  -- the sets of the old numbers, also for a new label
  have g : ∀ i ≤ 8, ∀ z, V'.id z → ((s.g i).testBit z = true ↔ i ≤ V.kn z) := fun i hi z hz => by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [R.g0]
      have : z ≤ 31 := by
        rcases (S.id z).mp hz with k | k
        · have := id_lt R k; omega
        · omega
      exact ⟨fun _ => Nat.zero_le _, fun _ => ⟨hz.1, this⟩⟩
    · rw [R.g i h hi]
      refine ⟨And.right, fun k => ⟨?_, k⟩⟩
      by_contra n
      have : V.n < z := by unfold View.id at n; have := hz.1; omega
      have := (W.blank z this).2.1; omega
  have lo : Lt (Nat.lor (flag (V.τ x c ≠ 0)) (flag (V.τ c y ≠ 0))) := lor_lt (flag_lt _) (flag_lt _)
  rw [e, S.kn]
  simp only [or_bit, an_bit, xo_bit, no_bi (flag_lt _), no_bi lo, fl_bit, bt_bit, kxb, kyb]
  rw [F_bit, decide_eq_true_iff]
  have inn : ∀ z, V'.id z → z < 32 := fun z hz => by
    rcases (S.id z).mp hz with k | k
    · exact id_lt R k
    · omega
  by_cases hz : V'.id z
  · have z32 := inn z hz
    rw [g _ (by omega) z hz, g _ (by omega) z hz, g (Nat.pred j) (by show j - 1 ≤ 8; omega) z hz]
    have pj : Nat.pred j = j - 1 := rfl
    rw [pj]
    unfold inc e01
    by_cases k1 : V.τ x c = 0 <;> by_cases k2 : V.τ c y = 0 <;> simp only [k1, k2, ne_eq, not_true_eq_false, not_false_eq_true, false_and, and_false, true_and, and_true, z32, hz, if_true, if_false, or_false, false_or, eq_comm (a := x), eq_comm (a := y), eq_comm (a := c) (b := z)] <;>
    by_cases e1 : z = x <;> by_cases e2 : z = y <;> by_cases e3 : z = c <;>
    first
      | exact absurd (e1.symm.trans e2) xy
      | exact absurd (e1.symm.trans e3) xc
      | exact absurd (e2.symm.trans e3) yc
      | (simp only [e1, e2, e3, xy, xc, yc, xy.symm, xc.symm, yc.symm, if_true, if_false, true_and, false_and, and_false, or_false, false_or, not_true_eq_false, not_false_eq_true, iff_true, iff_false, true_iff, false_iff, not_not, or_self, or_true, true_or]; omega)
  · constructor
    · rintro (h | ⟨⟨-, (⟨rfl, -⟩ | ⟨rfl, -⟩) | h⟩, -⟩ | ⟨⟨rfl, -⟩, -⟩)
      · exact absurd ((S.id z).mpr (Or.inl ((R.g _ k1 k8 z).mp h).1)) hz
      · exact absurd ((S.id _).mpr (Or.inl ix)) hz
      · exact absurd ((S.id _).mpr (Or.inl iy)) hz
      · have : z = c := by by_contra n; exact h ⟨fun k => absurd k.1 n, fun k => absurd k.1 n⟩
        exact absurd (this ▸ ic) hz
      · exact absurd ic hz
    · exact fun h => absurd h.1 hz

omit R c32 fq ft fq' ft' in
theorem one_c3 {q A B : ℕ} (hq : q < 32) (hA : Lt A) (hB : Lt B) (qA : ∀ w, A.testBit w = true ↔ V'.τ q w ≠ 0) (qB : ∀ w, B.testBit w = true ↔ V'.τ w q ≠ 0) (z : ℕ) :
    (Nat.land (bt q) (Nat.xor (Nat.mul F 1) (Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight (Nat.xor A B) 1) (Nat.mul LOW 1)) 31) 1)))).testBit z = true ↔ z = q ∧ q ∉ Hs'.flatten := by
  rw [nz_eq (xor_lt hA hB), no_flag, an_bit, bt_bit, fl_bit, off_iff S.real]
  constructor
  · rintro ⟨rfl, h, -⟩
    refine ⟨rfl, fun w => ?_⟩
    by_contra k
    have w1 : 1 ≤ w := by
      by_contra n
      have w0 : w = 0 := by omega
      subst w0
      refine k ⟨fun j => ?_, fun j => ?_⟩
      · have := (S.real.map.dom _ _ j).2.1.1; omega
      · have := (S.real.map.dom _ _ j).1.1; omega
    exact h ⟨w, w1, by rw [xo_bit, qA, qB]; exact k⟩
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_, hq⟩
    rintro ⟨w, -, k⟩
    rw [xo_bit, qA, qB] at k; exact k (h w)
theorem c3_bit (z : ℕ) : (c3 s f (bt x) (bt y) (bt c)).testBit z = true ↔ (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten := by
  have ix := S.id_x W; have iy := S.id_y W; have ic := S.id_c
  have x32 := id_lt R ix; have y32 := id_lt R iy
  have xy := S.ab; have xc := S.ac; have yc := S.bc
  unfold c3; simp only []
  rw [nz_btc ic.1 c32, land_F (bt_lt x32), land_F (bt_lt y32), (sel_x W R c32).1, (sel_x W R c32).2, fq, ft, fq', ft', or_bit, or_bit,
    one_c3 W S x32 (lor_lt (q_lt W R x) (bt_lt y32)) (lor_lt (t_lt W R x) (bt_lt c32)) (fun w => ?_) (fun w => ?_),
    one_c3 W S y32 (lor_lt (q_lt W R y) (bt_lt c32)) (lor_lt (t_lt W R y) (bt_lt x32)) (fun w => ?_) (fun w => ?_),
    one_c3 W S c32 (lor_lt (q_lt W R c) (bt_lt x32)) (lor_lt (t_lt W R c) (bt_lt y32)) (fun w => ?_) (fun w => ?_)]
  · constructor
    · rintro ((⟨rfl, h⟩ | ⟨rfl, h⟩) | ⟨rfl, h⟩)
      exacts [⟨Or.inl rfl, h⟩, ⟨Or.inr (Or.inl rfl), h⟩, ⟨Or.inr (Or.inr rfl), h⟩]
    · rintro ⟨rfl | rfl | rfl, h⟩
      exacts [Or.inl (Or.inl ⟨rfl, h⟩), Or.inl (Or.inr ⟨rfl, h⟩), Or.inr ⟨rfl, h⟩]
  all_goals rw [or_bit, bt_bit, S.nz W]
  all_goals first | rw [R.q] | rw [R.t]
  all_goals clear S W R fq ft fq' ft'; tauto
end

/-- **The triangle.** -/
theorem tri_ok (E : Env T K) (hK : K.n = 32) (h : Weak T v0 s) (h0 : (s.q x).testBit y = false) (h1 : (s.t x).testBit y = true) :
    ∃ c, 1 ≤ c ∧ c < 32 ∧ (filt F 1 K s (bt x) (bt y)).a.testBit c = true ∧
      Weak T v0 (Lane.tri F 1 32 s (filt F 1 K s (bt x) (bt y)) (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)) ∧
      (Full s → Full (Lane.tri F 1 32 s (filt F 1 K s (bt x) (bt y)) (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c))) := by
  obtain ⟨V, φ, Hs, W, R⟩ := Weak.iff.mp h
  have h0 : V.τ x y = 0 := by by_contra k; rw [(R.q x y).mpr k] at h0; exact absurd h0 (by simp)
  have h1 : V.τ y x ≠ 0 := (R.t x y).mp h1
  obtain ⟨c, L, V', φ', Hs', S⟩ := W.step E.ht E.pure E.cap h0 h1
  have ix := S.id_x W; have iy := S.id_y W; have ic := S.id_c
  have x32 := id_lt R ix; have y32 := id_lt R iy
  have n31 : V'.n ≤ 31 := by
    have := R.n31; have := E.n31
    rcases S.n with ⟨-, h⟩ | ⟨-, h, k⟩ <;> omega
  have c32 : c < 32 := by have := ic.2; omega
  refine ⟨c, ic.1, c32, filt_ok E hK W R S h0 h1, ?_⟩
  set f := filt F 1 K s (bt x) (bt y) with hf
  have fq : f.qx = s.q x := by rw [hf, filt_eq, hK]; exact (sel_x W R x32).1
  have ft : f.tx = s.t x := by rw [hf, filt_eq, hK]; exact (sel_x W R x32).2
  have fq' : f.qy = s.q y := by rw [hf, filt_eq, hK]; exact (sel_x W R y32).1
  have ft' : f.ty = s.t y := by rw [hf, filt_eq, hK]; exact (sel_x W R y32).2
  have N := W.next S h0 h1
  have cb := c3_bit W R S c32 fq ft fq' ft'
  have gb := fun k k1 k8 => tri_g (p := 2 * x + 64 * y + 2048 * c) W R S c32 fq ft fq' ft' k k1 k8
  let L' : ℕ → ℕ := fun z => if V.lab z ≠ 0 then V.lab z else if (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten then V'.kn z else 0
  have idt : ∀ z, z = x ∨ z = y ∨ z = c → V'.id z := by
    rintro z (rfl | rfl | rfl); exacts [(S.id _).mpr (Or.inl ix), (S.id _).mpr (Or.inl iy), ic]
  have hid : ∀ z, V.lab z ≠ 0 → 1 ≤ z → V.id z := fun z h k => ⟨k, by by_contra n; exact h (W.blank z (by omega)).1⟩
  let L0 : ℕ → ℕ := fun z => if z = 0 then 0 else L' z
  have L0e : ∀ z, V'.id z → L0 z = L' z := fun z h => if_neg (by have := h.1; omega)
  have hL : ∀ z, L0 z ≠ 0 → V'.id z ∧ L0 z = deg T (φ' z) := fun z hz => by
    have z0 : z ≠ 0 := fun e => hz (if_pos e)
    have e : L0 z = L' z := if_neg z0
    rw [e] at hz ⊢
    by_cases l : V.lab z ≠ 0
    · have i := hid z l (by omega)
      have e : L' z = V.lab z := if_pos l
      exact ⟨(S.id z).mpr (Or.inl i), by rw [e, S.same z i]; exact W.real.lab z i l⟩
    · have e : L' z = if (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten then V'.kn z else 0 := if_neg l
      by_cases k : (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten
      · have i := idt z k.1
        exact ⟨i, by rw [e, if_pos k]; exact (closed_deg S.real E.ht i k.2).symm⟩
      · rw [e, if_neg k] at hz; exact absurd rfl hz
  have lb := lab_bit W R
  have tp := fun b hb z i => tri_p (f := f) W R S c32 h0 b hb z i
  have th := fun j hj => tri_h (f := f) (p := 2 * x + 64 * y + 2048 * c) W R S c32 j hj
  have tu := fun z => tri_u (f := f) (p := 2 * x + 64 * y + 2048 * c) W R S c32 z
  have tt := fun i z => tri_t (f := f) (p := 2 * x + 64 * y + 2048 * c) W R S c32 i z
  have tq := fun i z => tri_q (f := f) (p := 2 * x + 64 * y + 2048 * c) W R S c32 i z
  have ll := lab_lt W R
  have RR : Rep (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)) (relabV T V' L0) Hs' := by
   refine { n31 := n31, u := tu, q := tq, t := tt, p := tp, g0 := fun z => ?_, g := gb, l := fun d hd z => ?_, n := fun d hd => ?_, hu := fun j hj => (th j hj).1, h := fun j hj => (th j hj).2, c := fun z => ?_ }
   · show (Nat.mul 0xfffffffe 1).testBit z = true ↔ _
     rw [show Nat.mul 0xfffffffe 1 = 2 ^ (31 + 1) - 2 from rfl, all_bit]
   · show (Nat.lor (s.l d) (Nat.land (Nat.land (c3 s f (bt x) (bt y) (bt c)) (Nat.xor (Nat.mul F 1) (lab s.l))) (Nat.land ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)).g (d + 4)) (Nat.xor (Nat.mul F 1) ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)).g (d + 5)))))).testBit z = true ↔ V'.id z ∧ L0 z = d + 4
     have g5 : Lt ((Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)).g (d + 5)) := lt_of_bit fun w hw => by
       have := ((gb (d + 5) (by omega) (by omega) w).mp hw).1.2; omega
     rw [or_bit, an_bit, an_bit, an_bit, no_bi ll, no_bi g5, R.l d hd, cb, lb, gb (d + 4) (by omega) (by omega), gb (d + 5) (by omega) (by omega)]
     by_cases i : V'.id z
     · have z32 : z < 32 := by have := i.2; omega
       rw [L0e z i]
       by_cases l : V.lab z ≠ 0
       · have j := hid z l i.1
         rw [show L' z = V.lab z from if_pos l]
         constructor
         · rintro (h | ⟨⟨-, -, h⟩, -⟩)
           · exact ⟨i, h.2⟩
           · exact absurd ⟨j, l⟩ h
         · exact fun h => Or.inl ⟨j, h.2⟩
       · have l' : V.lab z = 0 := not_ne_iff.mp l
         have e : L' z = if (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten then V'.kn z else 0 := if_neg l
         rw [e]
         constructor
         · rintro (h | ⟨⟨h, -, -⟩, ⟨-, h2⟩, -, h3⟩)
           · exact absurd h.2 (by omega)
           · rw [if_pos h]
             refine ⟨i, ?_⟩
             by_contra n; exact h3 ⟨i, by omega⟩
         · rintro ⟨-, h⟩
           by_cases k : (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten
           · rw [if_pos k] at h
             exact Or.inr ⟨⟨k, z32, fun m => m.2 l'⟩, ⟨i, by omega⟩, z32, fun m => by omega⟩
           · rw [if_neg k] at h; omega
     · constructor
       · rintro (h | ⟨-, ⟨h, -⟩, -⟩)
         · exact absurd ((S.id z).mpr (Or.inl h.1)) i
         · exact absurd h i
       · exact fun h => absurd h.1 i
   · show s.n d ≤ ((Icc 1 V'.n).filter (L0 · = d + 4)).card
     refine (R.n d hd).trans (card_le_card fun z hz => ?_)
     obtain ⟨m, e⟩ := mem_filter.mp hz
     have i : V'.id z := (S.id z).mpr (Or.inl (mem_Icc.mp m))
     refine mem_filter.mpr ⟨mem_Icc.mpr i, ?_⟩
     rw [L0e z i, show L' z = V.lab z from if_pos (by omega)]; exact e
   · show (Nat.lor s.c (c3 s f (bt x) (bt y) (bt c))).testBit z = true ↔ V'.id z ∧ z ∉ Hs'.flatten
     rw [or_bit, R.c, cb]
     by_cases t : z = x ∨ z = y ∨ z = c
     · constructor
       · rintro (⟨h, k⟩ | h)
         · exfalso
           have ml : z ∈ L → False := fun m => k (List.mem_flatten.mpr ⟨L, S.old, m⟩)
           rcases t with rfl | rfl | rfl
           exacts [ml S.aL, ml S.bL, ml (S.cL h)]
         · exact ⟨idt z t, h.2⟩
       · exact fun h => Or.inr ⟨t, h.2⟩
     · have e : z ∉ Hs.flatten ↔ z ∉ Hs'.flatten := by
         rw [off_iff W.real, off_iff S.real]
         refine forall_congr' fun w => ?_
         rw [S.nz W, S.nz W]
         have : z ≠ x := fun e => t (Or.inl e)
         have : z ≠ y := fun e => t (Or.inr (Or.inl e))
         have : z ≠ c := fun e => t (Or.inr (Or.inr e))
         simp only [*, false_and, and_false, false_or, ne_eq, not_false_eq_true]
       rw [S.id]
       constructor
       · rintro (⟨h, k⟩ | h)
         · exact ⟨Or.inl h, e.mp k⟩
         · exact absurd h.1 t
       · rintro ⟨h | h, k⟩
         · exact Or.inl ⟨h, e.mpr k⟩
         · exact absurd (Or.inr (Or.inr h)) t
  refine ⟨Weak.iff.mpr ⟨relabV T V' L0, φ', Hs', N.relab E hL, RR⟩, fun fu z hz => (lab_bit (N.relab E hL) RR z).mpr ?_⟩
  obtain ⟨i, o⟩ := (RR.c z).mp hz
  have i : V'.id z := i
  refine ⟨i, ?_⟩
  show L0 z ≠ 0
  rw [L0e z i]
  by_cases l : V.lab z = 0
  · rw [show L' z = if (z = x ∨ z = y ∨ z = c) ∧ z ∉ Hs'.flatten then V'.kn z else 0 from if_neg (not_not.mpr l)]
    by_cases t : z = x ∨ z = y ∨ z = c
    · rw [if_pos ⟨t, o⟩, ← closed_deg S.real E.ht i o]
      have := (E.reg (φ' z)).1; omega
    · exfalso
      have h : (Nat.lor s.c (c3 s f (bt x) (bt y) (bt c))).testBit z = true := hz
      rw [or_bit, cb] at h
      exact ((lb z).mp (fu z (h.resolve_right fun h => t h.1))).2 l
  · rw [show L' z = V.lab z from if_pos l]; exact l
end Tammes.Lane
