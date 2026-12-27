import Tammes.SlimPok

/-! # The check PACK without a list of faces is sound, second part (worker A): all rows, and the theorem `packS_ok` -/

set_option Elab.async false
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl.Pk
open Hull27 Hull27.Atlas Finset
open scoped Classical
open Tammes.Packed
open Tammes.Wide (View byt)
open Tammes.StarK (Vl f64 f40 cod)
open Tammes.Star (Cost VOk ds)
open Tammes.Cut (Part Row fc dl ve chg)

/-! ## All rows -/
def loopA (c : Pt) (V : Vl) (z n S S0 KM t RW : Nat) (k : Nat → Nat → Nat → Bool) (r : Nat) : Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Bool) (fun L W P => k L W P) (fun R ih L W P =>
    lz (fd RW (Nat.mul 24 R) 16777215) fun e => lz (fd e 2 31) fun x => lz (fd e 7 31) fun y => lz (Nat.shiftRight e 12) fun a =>
    (fun put : Nat → Nat → Nat → Nat → Bool =>
      Nat.rec (motive := fun _ => Bool)
        (an (idk n x) (put (m8 x) (m256 x) (zz c.o1 t x) (lz (dg S0 x) fun d => ite (Nat.blt 0 d) (f64 V.L (Nat.sub d 4)) z)))
        (fun k _ => Nat.rec (motive := fun _ => Bool)
          (an (Nat.blt 0 (Nat.add (th S x y) (th S y x))) (lz (Nat.lor (m8 x) (m8 y)) fun M => an (Nat.beq (Nat.land M KM) M)
            (put M (Nat.lor (m256 x) (m256 y)) (Nat.lor (zz c.o1 t x) (zz c.o1 t y)) (f64 V.D (Nat.add (Nat.mul 4 (Nat.sub (dg S0 x) 4)) (Nat.sub (dg S0 y) 4))))))
          (fun _ _ => lz (Nat.shiftRight S (Nat.add (Nat.mul 8 x) 3)) fun T =>
            lz (nx T y) fun y1 => lz (nx T y1) fun y2 => lz (nx T y2) fun y3 => lz (nx T y3) fun y4 => lz (nx T y4) fun y5 => lz (nx T y5) fun y6 =>
            lz (Nat.lor (lor8 m8 x y y1 y2 y3 y4 y5 y6) (m8 (nx T y6))) fun M => an (Nat.beq (Nat.land M KM) M)
              (put M (lor8 m256 x y y1 y2 y3 y4 y5 y6) (lor8 (zz c.o1 t) x y y1 y2 y3 y4 y5 y6)
                (lz (dg S0 x) fun d => f40 (V.R (Nat.sub d 4)) (Nat.land (Nat.shiftRight (Nat.add (Nat.add (Nat.add (cd8 S0 y 0) (cd8 S0 y1 1)) (Nat.add (cd8 S0 y2 2) (cd8 S0 y3 3)))
                  (Nat.add (Nat.add (cd8 S0 y4 4) (cd8 S0 y5 5)) (cd8 S0 y6 6))) 3) (Nat.sub (pw (Nat.mul 2 d)) 1)))))
          k) (Nat.land e 3)) fun M H G p =>
      ih (Nat.add L (Nat.mul a (dm c M H G))) (Nat.add W (Nat.mul a (Nat.add M 115792089237316195423570985008687907853269984665640564039457584007913129639936))) (Nat.add P (Nat.mul a p))) r
section loop
variable {nv : ℕ} {S RW r : ℕ} {V : View} {U : Vl}
theorem loopA_ok (E : Enc S V) {z : ℕ} {k : ℕ → ℕ → ℕ → Bool} : ∀ (r L W P : ℕ), loopA Pc U z V.n S (s0 S) (km S) (tv S) RW k r L W P = true →
    ∃ d m : ℕ → ℕ → ℕ, (∀ R < r, RowOk S V.n RW (tl' V) R (d R) (m R)) ∧ k (L + ∑ R ∈ range r, (rowL S RW R).amt * packSum 8 1024 (d R)) (W + ∑ R ∈ range r, (rowL S RW R).amt * (packSum 8 32 (m R) + 2 ^ 256))
      (P + ∑ R ∈ range r, prK U S z RW R) = true
  | 0, L, W, P, h => ⟨fun _ _ => 0, fun _ _ => 0, fun R hR => absurd hR (by omega), by simp only [range_zero, sum_empty, add_zero]; exact h⟩
  | r + 1, L, W, P, h => by
    obtain ⟨d', m', o, h'⟩ := step_ok (U := U) (ih := loopA Pc U z V.n S (s0 S) (km S) (tv S) RW k r) E h
    obtain ⟨d, m, o2, h2⟩ := loopA_ok E r _ _ _ h'
    refine ⟨Function.update d r d', Function.update m r m', fun R hR => ?_, ?_⟩
    · by_cases c : R = r
      · subst c; rw [Function.update_self, Function.update_self]; exact o
      · rw [Function.update_of_ne c, Function.update_of_ne c]; exact o2 R (by omega)
    · have ne : ∀ R ∈ range r, R ≠ r := fun R hR => by have := mem_range.mp hR; omega
      have u1 : ∑ R ∈ range r, (rowL S RW R).amt * packSum 8 1024 (Function.update d r d' R) = ∑ R ∈ range r, (rowL S RW R).amt * packSum 8 1024 (d R) :=
        sum_congr rfl fun R hR => by rw [Function.update_of_ne (ne R hR)]
      have u2 : ∑ R ∈ range r, (rowL S RW R).amt * (packSum 8 32 (Function.update m r m' R) + 2 ^ 256) = ∑ R ∈ range r, (rowL S RW R).amt * (packSum 8 32 (m R) + 2 ^ 256) :=
        sum_congr rfl fun R hR => by rw [Function.update_of_ne (ne R hR)]
      have cm : ∀ a b c : ℕ, a + (b + c) = a + c + b := fun a b c => by omega
      rw [sum_range_succ, sum_range_succ, sum_range_succ, Function.update_self, Function.update_self, u1, u2, cm L, cm W, cm P]
      exact h2
/-- the sums over all rows in lanes -/
theorem loopP_ok (E : Enc S V) {z : ℕ} {k : ℕ → ℕ → ℕ → Bool} (h : loopP Pc U z V.n S (s0 S) (km S) (tv S) RW r k = true) :
    ∃ d m : ℕ → ℕ → ℕ, (∀ R < r, RowOk S V.n RW (tl' V) R (d R) (m R)) ∧ k (packSum 8 1024 fun i => ∑ R ∈ range r, (rowL S RW R).amt * d R i)
      ((packSum 8 32 fun u => ∑ R ∈ range r, (rowL S RW R).amt * m R u) + 2 ^ 256 * ∑ R ∈ range r, (rowL S RW R).amt) (∑ R ∈ range r, prK U S z RW R) = true := by
  obtain ⟨d, m, o, h⟩ := loopA_ok E r 0 0 0 h
  refine ⟨d, m, o, ?_⟩
  rw [packSum_sum, packSum_sum]
  simp only [packSum_mul]
  rw [zero_add, zero_add, zero_add] at h
  rw [mul_sum, ← sum_add_distrib]
  simp only [mul_add] at h
  convert h using 4; ring
end loop

/-! ## Casting out -/
theorem cast255 (r : ℕ) (f : ℕ → ℕ) : packSum 8 r f % 255 = (∑ j ∈ range r, f j) % 255 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have e : packSum 8 (r + 1) f = packSum 8 r f + f r * 2 ^ (8 * r) := by unfold packSum; rw [sum_range_succ]
    have p : 2 ^ (8 * r) % 255 = 1 := by rw [pow_mul, Nat.pow_mod]; norm_num
    rw [e, sum_range_succ, Nat.add_mod, ih, Nat.mul_mod, p, mul_one, Nat.mod_mod, ← Nat.add_mod]
theorem modSum {M : ℕ} {f g : ℕ → ℕ} (h : ∀ v, f v ≡ g v [MOD M]) (n : ℕ) : ∑ v ∈ range n, f v ≡ ∑ v ∈ range n, g v [MOD M] := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, sum_range_succ]; exact ih.add (h n)
/-- the sums of the bytes in the 32 columns -/
theorem cast256 {f : ℕ → ℕ} (h : ∀ i, f i ≤ 1) : packSum 8 1024 f % 115792089237316195423570985008687907853269984665640564039457584007913129639935 = packSum 8 32 fun u => ∑ v ∈ range 32, f (v * 32 + u) := by
  have a : packSum 8 1024 f = packSum (8 * 32) 32 fun v => packSum 8 32 fun u => f (v * 32 + u) := pack_flat 8 32 f 32
  have b : packSum (8 * 32) 32 (fun v => packSum 8 32 fun u => f (v * 32 + u)) ≡ ∑ v ∈ range 32, packSum 8 32 (fun u => f (v * 32 + u)) [MOD 115792089237316195423570985008687907853269984665640564039457584007913129639935] := by
    refine modSum (f := fun v => (packSum 8 32 fun u => f (v * 32 + u)) * 2 ^ (8 * 32 * v)) (fun v => ?_) 32
    have h1 : 2 ^ 256 ≡ 1 [MOD 115792089237316195423570985008687907853269984665640564039457584007913129639935] := by decide +kernel
    have := (h1.pow v).mul_left (packSum 8 32 fun u => f (v * 32 + u))
    rwa [one_pow, mul_one, ← pow_mul] at this
  rw [a, b, ← packSum_sum]
  refine Nat.mod_eq_of_lt ?_
  have le : (packSum 8 32 fun u => ∑ v ∈ range 32, f (v * 32 + u)) ≤ packSum 8 32 fun _ => 32 := by
    unfold packSum
    exact sum_le_sum fun u _ => Nat.mul_le_mul_right _ ((sum_le_sum fun v _ => h _).trans (by simp))
  refine lt_of_le_of_lt le ?_
  rw [packSum_const, ← on_eq (by norm_num)]
  decide +kernel
theorem land7 : (all 33 fun c => all 8 fun b => oor (Nat.blt 0 (Nat.land (Nat.xor c b) 7)) (Nat.ble b c)) = true := by decide +kernel

/-- the vertices `u` with the byte 1 in `clo` have a degree, and at least so many known darts start there -/
theorem clo_ok {S : ℕ} {V : View} (E : Enc S V) {K : ℕ} {κ : ℕ → ℕ} (rK : Rep 8 1024 K κ 1) (k1 : ∀ i, κ i ≤ 1) :
    ∃ g : ℕ → ℕ, Rep 8 32 (clo Pc (s0 S) (km S) K) g 1 ∧ ∀ u < 32, g u ≠ 0 → (1 ≤ u ∧ V.lab u ≠ 0) ∧ V.lab u ≤ ∑ v ∈ range 32, κ (v * 32 + u) := by
  have rm := km_rep E
  have r1 : Rep 8 32 (K % 115792089237316195423570985008687907853269984665640564039457584007913129639935) (fun u => ∑ v ∈ range 32, κ (v * 32 + u)) 32 := by
    refine ⟨by rw [rK.eq, cast256 k1], fun u _ => (sum_le_sum fun v _ => k1 _).trans (by simp)⟩
  have r2 := fldS (p := 3) (by norm_num) (s0 S) (ro32.cst 7) (by norm_num)
  have r3 := r1.xor (by norm_num) r2 6 (by norm_num) (by norm_num) (by norm_num)
  have r4 := r3.and (rm.mulr 7) (by norm_num) (by norm_num)
  have r5 := (rm.mulr 32).sub r4 fun u hu => by
    by_cases c : 1 ≤ u ∧ V.lab u ≠ 0
    · rw [if_pos c]; exact Nat.and_le_right.trans (by norm_num)
    · rw [if_neg c]; simp
  have r6 := r5.fld (p := 5) (by norm_num) ro32 (by norm_num) (by norm_num)
  refine ⟨_, r6, fun u hu h => ?_⟩
  by_cases c : 1 ≤ u ∧ V.lab u ≠ 0
  · refine ⟨c, ?_⟩
    rw [if_pos c] at h
    have b : ((s0 S) >>> (8 * u + 3)) &&& 7 = V.lab u ∧ V.lab u < 8 := by
      have e : ((s0 S) >>> (8 * u + 3)) &&& 7 = (bt (s0 S) u >>> 3) &&& 7 := by
        show _ = ((((s0 S) >>> (8 * u)) &&& 255) >>> 3) &&& 7
        rw [Nat.shiftRight_and_distrib, ← Nat.shiftRight_add, Nat.and_assoc]; rfl
      rw [e, s0_bt S hu, if_neg (by omega)]
      rcases bt_lab E c.1 hu with h | ⟨⟨h1, h2⟩, h⟩
      · exact absurd h.1 c.2
      · rw [h]
        have : V.lab u = 4 ∨ V.lab u = 5 ∨ V.lab u = 6 ∨ V.lab u = 7 := by omega
        rcases this with k | k | k | k <;> rw [k] <;> exact ⟨rfl, by norm_num⟩
    rw [b.1] at h
    rcases oor_iff.mp (all_iff.mp (all_iff.mp land7 _ (Nat.lt_succ_of_le (r1.le u hu))) _ b.2) with k | k
    · exfalso
      have k : 0 < ((∑ v ∈ range 32, κ (v * 32 + u)) ^^^ V.lab u) &&& 7 := blt_iff.mp k
      have k' : ((∑ v ∈ range 32, κ (v * 32 + u)) ^^^ V.lab u) &&& 7 ≤ 7 := Nat.and_le_right
      apply h
      rw [Nat.mul_one, Nat.mul_one]
      generalize ((∑ v ∈ range 32, κ (v * 32 + u)) ^^^ V.lab u) &&& 7 = a at *
      interval_cases a <;> rfl
    · exact ble_iff.mp k
  · rw [if_neg c] at h; simp at h

/-! ## The list of all known faces -/
def Fa (V : View) : List (ℕ × ℕ × ℕ) := ((range 32 ×ˢ range 32).filter fun p => p.1 < p.2 ∧ p.1 < V.τ p.1 p.2).toList.map fun p => (p.1, p.2, V.τ p.1 p.2)
section faces
variable {nv : ℕ} {T : Atlas nv} {S : ℕ} {V : View} {φ : ℕ → Fin nv} {Hs : List (List ℕ)} {w : Fin nv → ℕ} {b : ℕ} {P0 : ℕ → Prop}
theorem mem_Fa {f : ℕ × ℕ × ℕ} : f ∈ Fa V ↔ (f.1 < 32 ∧ f.2.1 < 32) ∧ f.1 < f.2.1 ∧ f.1 < f.2.2 ∧ f.2.2 = V.τ f.1 f.2.1 := by
  unfold Fa
  rw [List.mem_map]
  constructor
  · rintro ⟨p, hp, rfl⟩
    have hp := mem_filter.mp (mem_toList.mp hp)
    have a := mem_product.mp hp.1
    exact ⟨⟨mem_range.mp a.1, mem_range.mp a.2⟩, hp.2.1, hp.2.2, rfl⟩
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨(f.1, f.2.1), mem_toList.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr h.1, mem_range.mpr h.2⟩, h1, by rw [← h3]; exact h2⟩), ?_⟩
    dsimp only; rw [← h3]
theorem part_all (E : Enc S V) (R : Wide.Real T w V b P0 Hs φ) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) : Part T V.n φ (Fa V) V.lab V.q := by
  have P := part_ok (FL := 0) (st := 10) (nf := 0) E R reg rfl
  refine ⟨P.inj, ?_, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, P.deg, P.reg, P.quo⟩
  · exact List.Nodup.map (fun p q h => by simp only [Prod.mk.injEq] at h; exact Prod.ext h.1 h.2.1) (nodup_toList _)
  · have := mem_Fa.mp hf; exact ⟨this.2.1, this.2.2.1⟩
  · obtain ⟨-, h1, h2, h3⟩ := mem_Fa.mp hf
    have d := R.map.dom f.1 f.2.1 (by omega)
    rw [← h3] at d
    exact ⟨d.1.1, d.2.1.2, d.2.2.2⟩
  · obtain ⟨-, h1, h2, e⟩ := mem_Fa.mp hf
    have t1 : V.τ f.1 f.2.1 ≠ 0 := by omega
    have a := R.map.dom _ _ t1
    rw [← e] at a
    have r1 := R.map.rot _ _ t1
    rw [← e] at r1
    have t2 : V.τ f.2.1 f.2.2 ≠ 0 := by rw [r1]; have := a.1.1; omega
    have r2 := R.map.rot _ _ t2
    rw [r1] at r2
    have t3 : V.τ f.2.2 f.1 ≠ 0 := by rw [r2]; have := a.2.1.1; omega
    have m1 := R.map.edge _ _ t1
    have m2 := R.map.edge _ _ t2
    have m3 := R.map.edge _ _ t3
    rw [← e] at m1
    rw [r1] at m2
    rw [r2] at m3
    exact ⟨⟨m1.1, m1.2⟩, ⟨m2.1, m2.2⟩, ⟨m3.1, m3.2⟩⟩
/-- every known dart belongs to a face of the list -/
theorem dart_Fa (E : Enc S V) (R : Wide.Real T w V b P0 Hs φ) (rg : T.Regular) {x y : ℕ} (h : V.τ x y ≠ 0) : (x, y) ∈ (Fa V).flatMap dl := by
  have n31 := E.n28
  have a := R.map.dom _ _ h
  have r1 := R.map.rot _ _ h
  have t2 : V.τ y (V.τ x y) ≠ 0 := by rw [r1]; have := a.1.1; omega
  have r2 := R.map.rot _ _ t2
  rw [r1] at r2
  have t3 : V.τ (V.τ x y) x ≠ 0 := by rw [r2]; have := a.2.1.1; omega
  have ne : ∀ {u v : ℕ}, V.τ u v ≠ 0 → u ≠ v := fun {u v} k e => rg.ne (R.map.edge _ _ k).1 (by rw [e])
  have n1 := ne h
  have n2 := ne t2
  have n3 := ne t3
  have ax := a.1; have ay := a.2.1; have az := a.2.2
  unfold View.id at ax ay az
  rw [List.mem_flatMap]
  generalize hz : V.τ x y = z at *
  by_cases c1 : x < y ∧ x < z
  · exact ⟨(x, y, z), mem_Fa.mpr ⟨⟨by simp only; omega, by simp only; omega⟩, c1.1, c1.2, hz.symm⟩, by simp [dl]⟩
  · by_cases c2 : y < z ∧ y < x
    · exact ⟨(y, z, x), mem_Fa.mpr ⟨⟨by simp only; omega, by simp only; omega⟩, c2.1, c2.2, r1.symm⟩, by simp [dl]⟩
    · exact ⟨(z, x, y), mem_Fa.mpr ⟨⟨by simp only; omega, by simp only; omega⟩, by simp only; omega, by simp only; omega, r2.symm⟩, by simp [dl]⟩
/-- a vertex is closed if as many known darts start there as its degree says -/
theorem closed_ok (E : Enc S V) (R : Wide.Real T w V b P0 Hs φ) (rg : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {u : ℕ} (u1 : 1 ≤ u) (u2 : u ≤ V.n) (h0 : V.lab u ≠ 0)
    (h : V.lab u ≤ ∑ v ∈ range 32, if tl' V (v * 32 + u) ≠ 0 then 1 else 0) : fc (Fa V) u = V.lab u := by
  have n31 := E.n28
  have P := part_all E R reg
  refine le_antisymm ((fc_le P rg u1 u2).trans (P.deg u u1 u2 h0).le) (h.trans ?_)
  rw [sum_boole]
  have e : fc (Fa V) u = (((Fa V).flatMap dl).map Prod.fst).count u := by
    unfold fc
    congr 1
    rw [List.map_flatMap]
    rfl
  rw [e, List.count, List.countP_map, List.countP_eq_length_filter]
  have c : ((range 32).filter fun v => tl' V (v * 32 + u) ≠ 0).card ≤ (((Fa V).flatMap dl).filter ((fun x => x == u) ∘ Prod.fst)).toFinset.card := by
    refine card_le_card_of_injOn (fun v => (u, v)) (fun v hv => ?_) fun v _ v' _ e => congrArg Prod.snd e
    have hv := mem_filter.mp hv
    have v32 := mem_range.mp hv.1
    have k := hv.2
    unfold tl' at k
    rw [show (v * 32 + u) % 32 = u by omega, show (v * 32 + u) / 32 = v by omega] at k
    split_ifs at k with q
    · rw [mem_coe, List.mem_toFinset, List.mem_filter]
      exact ⟨dart_Fa E R rg k, by simp⟩
    · exact absurd rfl k
  exact_mod_cast c.trans (List.toFinset_card_le _)
theorem land8 : (all 128 fun l => all 128 fun q => oor (Nat.ble l q) (Nat.beq (Nat.land (Nat.sub (Nat.add 128 q) l) 128) 0)) = true := by decide +kernel
theorem le_of_bit {l q : ℕ} (hl : l ≤ 127) (hq : q ≤ 127) (h : ((128 + q) - l) &&& 128 = 128) : l ≤ q := by
  rcases oor_iff.mp (all_iff.mp (all_iff.mp land8 l (by omega)) q (by omega)) with k | k
  · exact ble_iff.mp k
  · have k : ((128 + q) - l) &&& 128 = 0 := beq_iff.mp k
    omega
theorem and127 {l : ℕ} (h : l ≤ 127) : l &&& 127 = l := Nat.and_two_pow_sub_one_of_lt_two_pow (n := 7) (by omega)

/-- **The check PACK without a list of faces is sound**: a state of the search with an accepted certificate has no completion with the lower bounds `U` and the budget `B`. -/
theorem packS_ok {p : Fin nv → Fin nv → ℝ} (E : Enc S V) (Re : Wide.Real T w V b P0 Hs φ) (rg : T.Regular) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) (c : Cost T p)
    (clq : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x) {U : Vl} (H : VOk U T p) {B : ℕ} (hB : ds T p ≤ 3 * B) {r RW m z : ℕ}
    (h : packS Pc U B S r RW m z = true) : False := by
  have n31 := E.n28
  unfold packS at h
  dsimp only [lz] at h
  rw [nn_ok E] at h
  obtain ⟨d, μ, o, h⟩ := loopP_ok E h
  set A : ℕ → ℕ := fun R => (rowL S RW R).amt with hA
  set s := ∑ R ∈ range r, A R with hs
  obtain ⟨h1, h⟩ := an_iff.mp h
  obtain ⟨h2, h⟩ := an_iff.mp h
  obtain ⟨h3, h⟩ := an_iff.mp h
  obtain ⟨h4, h⟩ := an_iff.mp h
  have h := blt_iff.mp h
  have h1 := ble_iff.mp h1
  have h2 : 3 * m ≤ 127 := ble_iff.mp h2
  have h3 := beq_iff.mp h3
  have h4 := beq_iff.mp h4
  have s7 : s ≤ 127 := by
    refine le_trans ?_ h1
    show s ≤ (_ + 2 ^ 256 * s) >>> 256
    rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (Nat.two_pow_pos 256)]; omega
  have le1 : ∀ f : ℕ → ℕ, (∀ R < r, f R ≤ 1) → ∑ R ∈ range r, A R * f R ≤ 127 := fun f hf =>
    (sum_le_sum fun R hR => (Nat.mul_le_mul_left _ (hf R (mem_range.mp hR))).trans (Nat.mul_one _).le).trans s7
  have rL : Rep 8 1024 (packSum 8 1024 fun i => ∑ R ∈ range r, A R * d R i) (fun i => ∑ R ∈ range r, A R * d R i) 127 := ⟨rfl, fun i _ => le1 _ fun R hR => (o R hR).d1 i⟩
  have rW : Rep 8 32 (packSum 8 32 fun u => ∑ R ∈ range r, A R * μ R u) (fun u => ∑ R ∈ range r, A R * μ R u) 127 := ⟨rfl, fun i _ => le1 _ fun R hR => (o R hR).m1 i⟩
  -- the known darts
  set κ : ℕ → ℕ := fun i => if tl' V i ≠ 0 then 1 else 0 with hκ
  have k1 : ∀ i, κ i ≤ 1 := fun i => by simp only [hκ]; split_ifs <;> omega
  have rK : Rep 8 1024 (Nat.land (Nat.shiftRight (Nat.add (tv S) (Nat.mul Pc.o1 127)) 7) Pc.o1) κ 1 := by
    refine (((tv_rep E).add (ro1.cst 127)).fld (p := 7) (by norm_num) ro1 (by norm_num) (by norm_num)).congr fun i hi => ?_
    have := (tv_rep E).le i hi
    simp only [hκ]
    generalize tl' V i = a at *
    interval_cases a <;> rfl
  have faces : ∀ i < 1024, tl' V i ≠ 0 → ∑ R ∈ range r, A R * d R i ≤ 3 * m := by
    have q := ((rK.mulr (128 + 3 * m)).sub (rL.and (rK.mulr 127) (by norm_num) (by norm_num)) fun i hi => ?_).and (rK.mulr 128) (by omega) (by norm_num)
    · intro i hi t
      have e := packSum_injective 8 1024 _ _ (q.lt (by norm_num)) ((rK.mulr 128).lt (by norm_num)) (q.eq.symm.trans (h3.trans (rK.mulr 128).eq)) i hi
      have ki : κ i = 1 := if_pos t
      rw [ki, Nat.mul_one, Nat.mul_one, Nat.mul_one, and127 (rL.le i hi)] at e
      exact le_of_bit (rL.le i hi) h2 e
    · exact Nat.and_le_right.trans (Nat.mul_le_mul_right _ (by omega))
  -- the vertices
  obtain ⟨g, rg', hg⟩ := clo_ok E rK k1
  have verts : ∀ u < 32, g u = 0 → ∑ R ∈ range r, A R * μ R u ≤ m := by
    have r1 := (ro32.sub rg' fun u hu => rg'.le u hu).mulr 127
    have q := ((ro32.cst (128 + m)).sub (rW.and r1 (by norm_num) (by norm_num)) fun i hi => ?_).and (ro32.cst 128) (by omega) (by norm_num)
    · intro u hu t
      have ea : (packSum 8 32 fun u => ∑ R ∈ range r, A R * μ R u) + 2 ^ 256 * s &&& (Pc.o32 - clo Pc (s0 S) (km S) (Nat.land (Nat.shiftRight (Nat.add (tv S) (Nat.mul Pc.o1 127)) 7) Pc.o1)) * 127
          = (packSum 8 32 fun u => ∑ R ∈ range r, A R * μ R u) &&& (Pc.o32 - clo Pc (s0 S) (km S) (Nat.land (Nat.shiftRight (Nat.add (tv S) (Nat.mul Pc.o1 127)) 7) Pc.o1)) * 127 := by
        have l1 : (Pc.o32 - clo Pc (s0 S) (km S) (Nat.land (Nat.shiftRight (Nat.add (tv S) (Nat.mul Pc.o1 127)) 7) Pc.o1)) * 127 < 2 ^ 256 := by rw [r1.eq]; exact packSum_lt 8 32 _ (r1.lt (by norm_num))
        have l2 : (packSum 8 32 fun u => ∑ R ∈ range r, A R * μ R u) < 2 ^ 256 := packSum_lt 8 32 _ (rW.lt (by norm_num))
        rw [low_and l1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt l2]
      have h4' := h4
      rw [show ∀ a b : ℕ, Nat.land a b = a &&& b from fun _ _ => rfl] at h4'
      have e := packSum_injective 8 32 _ _ (q.lt (by norm_num)) ((ro32.cst 128).lt (by norm_num)) (q.eq.symm.trans ((congrArg (fun x => (Pc.o32 * (128 + m) - x) &&& Pc.o32 * 128) ea.symm).trans (h4.trans (ro32.cst 128).eq))) u hu
      rw [t, Nat.sub_zero, Nat.mul_one, and127 (rW.le u hu)] at e
      exact le_of_bit (rW.le u hu) (by omega) e
    · exact Nat.and_le_left.trans ((rW.le i hi).trans (by omega))
  have P := part_all E Re reg
  have good : ∀ R < r, (rowL S RW R).Good T V.n φ V.lab := fun R hR => row_good E Re rg (o R hR).ok
  -- the charges
  have cg : ∀ (D : Row → Prop) (f : ℕ → ℕ), (∀ R < r, D (rowL S RW R) → f R = 1) → chg (rows S RW r) D ≤ ∑ R ∈ range r, A R * f R := fun D f hf => by
    have a : chg (rows S RW r) D = ∑ R ∈ range r, lnv S RW D R := sum_rows _
    rw [a]
    refine sum_le_sum fun R hR => ?_
    unfold lnv
    split_ifs with k
    · rw [hf R (mem_range.mp hR) k, Nat.mul_one]
    · exact Nat.zero_le _
  refine Cut.pack P rg c clq H hB (rows := rows S RW r) (fun R hRr => ?_) (m := m) (z := z) (fun f hf => ?_) (fun i i1 i2 no => ?_) ?_
  · obtain ⟨R, hR, rfl⟩ := List.mem_map.mp hRr; exact good R (List.mem_range.mp hR)
  · obtain ⟨⟨a1, a2⟩, a3, a4, a5⟩ := mem_Fa.mp hf
    have l := P.lab f hf
    have m1 : (32 * f.2.1 + f.1) % 32 = f.1 := by omega
    have m2 : (32 * f.2.1 + f.1) / 32 = f.2.1 := by omega
    have t : tl' V (32 * f.2.1 + f.1) = f.2.2 := by unfold tl'; rw [m1, m2, if_pos ⟨by omega, by omega⟩, a5]
    refine (cg _ (fun R => d R (32 * f.2.1 + f.1)) fun R hR k => (o R hR).dm _ (by omega) ?_).trans (faces _ (by omega) (by rw [t]; omega))
    rw [m1, m2, t]; exact k
  · refine (cg _ (fun R => μ R i) fun R hR k => (o R hR).mm i (by omega) k).trans (verts i (by omega) ?_)
    by_contra k
    obtain ⟨⟨-, k1⟩, k2⟩ := hg i (by omega) k
    exact no ⟨k1, closed_ok E Re rg reg i1 i2 k1 k2⟩
  · have e1 : ((Icc 1 V.n).filter (V.lab · = 0)).card = V.n - km S % 255 := by
      have a : km S % 255 = ((Icc 1 V.n).filter fun x => ¬V.lab x = 0).card := by
        rw [(km_rep E).eq, cast255, sum_boole]
        have b : ((range 32).filter fun x => 1 ≤ x ∧ V.lab x ≠ 0) = (Icc 1 V.n).filter fun x => ¬V.lab x = 0 := by
          ext x
          simp only [mem_filter, mem_range, mem_Icc]
          constructor
          · rintro ⟨-, x1, x2⟩
            refine ⟨⟨x1, ?_⟩, x2⟩
            by_contra k; exact x2 (E.blank x (by omega)).1
          · rintro ⟨⟨x1, x2⟩, x3⟩; exact ⟨by omega, x1, x3⟩
        rw [b, Nat.cast_id]
        refine Nat.mod_eq_of_lt (lt_of_le_of_lt (card_filter_le _ _) ?_)
        rw [Nat.card_Icc]; omega
      have b := card_filter_add_card_filter_not (s := Icc 1 V.n) (V.lab · = 0)
      rw [Nat.card_Icc] at b
      rw [a]; omega
    have e2 : ((rows S RW r).map fun R => R.amt * R.pr U V.lab z).sum = ∑ R ∈ range r, prK U S z RW R := by
      rw [sum_rows]; exact sum_congr rfl fun R hR => (pr_eq E (good R (mem_range.mp hR))).symm
    have e3 : ∑ j ∈ Icc 4 7, V.q j * min (f64 U.L (j - 4)) z = sm4 fun j => Nat.mul (qu S j) (mn (f64 U.L j) z) := by
      rw [show (Icc 4 7 : Finset ℕ) = {4, 5, 6, 7} from rfl]
      show _ = Nat.mul (qu S 0) (mn (f64 U.L 0) z) + (Nat.mul (qu S 1) (mn (f64 U.L 1) z) + (Nat.mul (qu S 2) (mn (f64 U.L 2) z) + Nat.mul (qu S 3) (mn (f64 U.L 3) z)))
      rw [qu_ok E (by norm_num : 0 < 4), qu_ok E (by norm_num : 1 < 4), qu_ok E (by norm_num : 2 < 4), qu_ok E (by norm_num : 3 < 4), mn_eq, mn_eq, mn_eq, mn_eq,
        sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      rfl
    rw [e1, e2, e3]
    exact h
end faces
end Tammes.Big.C.Sl.Pk
