import Tammes.StarCov
import Tammes.FaceBox

/-! # Raised prices of the stars (worker B)

`SgS`, `PrS`, `RwS`: the number of a row is a lower bound for every hull. This follows from a row of `Tammes/StarK.lean` (`sgs_of`, `prs_of`, `rws_of`) or from a tree of boxes of `Tammes/FaceBoxK.lean`
(`sgb`, `prb`, `rwb`; such a row has no numbers but the degrees and the score). `vok_src`: the coverage of `Tammes/StarCov.lean` for lists with rows of both kinds. -/

noncomputable section
open Finset
open scoped Classical
namespace Tammes.Star
open Hull27 Hull27.Atlas StarK
open FaceK (force and2)
open CertK (and2_iff fast_force all_iff)

def SgS (c0 : ℝ) (nv : ℕ) (P : Pm) (r : Sg) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  ∀ v, (T.nbr v).card = r.n + 4 → (r.s : ℝ) ≤ st T (pc T c0 R g P) v
def PrS (c0 : ℝ) (nv : ℕ) (P : Pm) (r : Pr) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  ∀ v x, T.edge v x → (T.nbr v).card = r.n + 4 → (T.nbr x).card = r.k + 4 → (r.s : ℝ) ≤ Ds T (pc T c0 R g P) v x
def RwS (c0 : ℝ) (nv : ℕ) (P : Pm) (r : Rw) : Prop := ∀ (T : Atlas nv) (Y : Fin nv → Tammes.V) (R g : Fin nv → Fin nv → ℝ), Hyp T c0 Y R g P.q P.e (mark T) →
  ∀ v u, T.edge v u → Word T v u r.w → (r.s : ℝ) ≤ Rs T (pc T c0 R g P) v

variable {nv : ℕ} {T : Atlas nv} {c0 : ℝ} {R g : Fin nv → Fin nv → ℝ} {Y : Fin nv → V} {P : Pm} {m : ℕ} {l : List ℕ}

theorem sgs_of (G : Good c0 m l P.L) (B : base P = true) {S : List Sg} (h : allL (sgOK P) S = true) : ∀ r ∈ S, SgS c0 nv P r :=
  fun r hr _ _ _ _ H _ hv => sg_ok G B H (allL_iff.mp h r hr) hv
theorem prs_of (G : Good c0 m l P.L) (B : base P = true) {S : List Pr} (h : allL (prOK P) S = true) : ∀ r ∈ S, PrS c0 nv P r :=
  fun r hr _ _ _ _ H _ _ e hv hx => pr_ok G B H (allL_iff.mp h r hr) e hv hx
theorem rws_of (G : Good c0 m l P.L) (B : base P = true) {S : List Rw} (h : allL (ringOK P) S = true) : ∀ r ∈ S, RwS c0 nv P r :=
  fun r hr _ _ _ _ H _ _ e hw => ring_ok G B H (allL_iff.mp h r hr) e hw

theorem mem_app {α : Type} {f : α → Prop} {a b : List α} (h : ∀ x ∈ a, f x) (k : ∀ x ∈ b, f x) : ∀ x ∈ a ++ b, f x := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)

section box
variable {L : List BoxK.Bb} {d : List ℕ} {S b q e an : ℕ} {F : List Bk}
/-- the row of a star, a pair and a ring that only states the score -/
def sb (n s : ℕ) : Sg := ⟨n, 0, 0, 0, s⟩
def pb (n k s : ℕ) : Pr := ⟨n, k, 0, 0, 0, [], [], 0, 0, [], [], s⟩
def rb (w : List ℕ) (s : ℕ) : Rw := ⟨w, 0, [], [], [], [], [], [], [], s⟩
theorem sgb (G : BoxK.Good c0 m l d L) (hq : q < 65536) {n s : ℕ} {t : BoxK.Tr BoxK.Ls} (h : BoxK.starOK ⟨[], S, b, q, e, an⟩ L n s t = true) : SgS c0 nv ⟨F, S, b, q, e, an⟩ (sb n s) :=
  fun _ _ _ _ H _ hv => star_box (P := ⟨[], S, b, q, e, an⟩) G hq H h hv
theorem prb (G : BoxK.Good c0 m l d L) (hq : q < 65536) {n k s : ℕ} {t : BoxK.Tr BoxK.Lp} (h : BoxK.pairOK ⟨[], S, b, q, e, an⟩ L n k s t = true) : PrS c0 nv ⟨F, S, b, q, e, an⟩ (pb n k s) :=
  fun _ _ _ _ H _ _ e hv hx => pair_box (P := ⟨[], S, b, q, _, an⟩) G hq H h e hv hx
theorem rwb (G : BoxK.Good c0 m l d L) (hq : q < 65536) {w : List ℕ} {s : ℕ} {t : BoxK.Tr BoxK.Lr} (h : BoxK.ringOK ⟨[], S, b, q, e, an⟩ L w s t = true) : RwS c0 nv ⟨F, S, b, q, e, an⟩ (rb w s) :=
  fun _ _ _ _ H _ _ e hw => ring_box (P := ⟨[], S, b, q, _, an⟩) G hq H h e hw
end box

/-- **All bounds of a table hold**, for rows with any proof. -/
theorem vok_src (G : Good c0 m l P.L) (B : base P = true) (H : Hyp T c0 Y R g P.q P.e (mark T)) (reg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) {V : Vl}
    {S : List Sg} {U : List Pr} {W0 W1 W2 W3 : List (List Rw)} (hS : ∀ r ∈ S, SgS c0 nv P r) (hU : ∀ r ∈ U, PrS c0 nv P r)
    (h0 : ∀ l ∈ W0, ∀ r ∈ l, RwS c0 nv P r) (h1 : ∀ l ∈ W1, ∀ r ∈ l, RwS c0 nv P r) (h2 : ∀ l ∈ W2, ∀ r ∈ l, RwS c0 nv P r) (h3 : ∀ l ∈ W3, ∀ r ∈ l, RwS c0 nv P r)
    (cS : covS V S = true) (cU : covP V U = true) (k0 : covD V.R0 64 4 W0 = true) (k1 : covD V.R1 256 5 W1 = true) (k2 : covD V.R2 1024 6 W2 = true) (k3 : covD V.R3 4096 7 W3 = true) :
    VOk V T (pc T c0 R g P) := by
  have cl (v) : cd T v < 4 := by have := reg v; unfold cd; omega
  have ca (v) : (T.nbr v).card = cd T v + 4 := by have := reg v; unfold cd; omega
  have C := pos_ok G B H
  refine ⟨fun v => ?_, fun v x e => ?_, fun v u e => ?_⟩
  · obtain ⟨r, hr, h⟩ := exL_iff (all_iff.mp cS _ (cl v))
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have h1 : r.n = cd T v := Nat.eq_of_beq_eq_true h1
    have h2 : f64 V.L (cd T v) ≤ r.s := Nat.le_of_ble_eq_true h2
    exact (Nat.cast_le.mpr h2).trans (hS r hr T Y R g H v (by rw [ca, h1]))
  · have h := all_iff.mp (all_iff.mp cU _ (cl v)) _ (cl x)
    rw [fast_force] at h
    obtain ⟨r, hr, h⟩ := exL_iff h
    obtain ⟨h1, h2⟩ := and2_iff.mp h
    have h1 : f64 V.D (4 * cd T v + cd T x) ≤ r.s := Nat.le_of_ble_eq_true h1
    refine (Nat.cast_le.mpr h1).trans ?_
    cases b : and2 (Nat.beq r.n (cd T v)) (Nat.beq r.k (cd T x)) with
    | true =>
      obtain ⟨a, b⟩ := and2_iff.mp b
      exact hU r hr T Y R g H v x e (by rw [ca, Nat.eq_of_beq_eq_true a]) (by rw [ca, Nat.eq_of_beq_eq_true b])
    | false =>
      rw [b] at h2
      obtain ⟨a, b⟩ := and2_iff.mp h2
      have := hU r hr T Y R g H x v (H.r.rev e) (by rw [ca, Nat.eq_of_beq_eq_true a]) (by rw [ca, Nat.eq_of_beq_eq_true b])
      refine this.trans (le_of_eq ?_)
      unfold Ds; ring
  · have q (W : List (List Rw)) (hW : ∀ l ∈ W, ∀ r ∈ l, RwS c0 nv P r) : ∀ l' ∈ W, ∀ r ∈ l', ∀ z, Turn z r.w → (z = wd T v u → (r.s : ℝ) ≤ Rs T (pc T c0 R g P) v) := by
      rintro l' hl r hr z ⟨k, hk⟩ rfl
      exact ring_turn H (fun v => (reg v).1) C (fun T' R' g' H' v' u' e' w => hW l' hl r hr T' _ R' g' H' v' u' e' w) e hk
    have z4 : ∀ a ∈ wd T v u, a < 4 := by
      intro a ha
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp ha
      exact cl _
    have fin (t d : ℕ) (W : List (List Rw)) (hW : ∀ l ∈ W, ∀ r ∈ l, RwS c0 nv P r) (dd : (T.nbr v).card = d) (h : covD t (4 ^ (d - 1)) d W = true) :
        (f40 t (cod (wd T v u)) : ℝ) ≤ Rs T (pc T c0 R g P) v := by
      rcases covD_ok (Q := fun z s => z = wd T v u → (s : ℝ) ≤ Rs T (pc T c0 R g P) v) (by have := reg v; omega) (q W hW) h (by rw [wd_len, dd]) z4 with h | ⟨s, hs, h⟩
      · rw [h, Nat.cast_zero, Rs_eq H.r C]
        exact add_nonneg (st_nonneg C v) (sum_nonneg fun x hx => sum_nonneg fun b hb => by
          split_ifs
          · exact C.pos _ _ (mem_nbr.mp hb)
          · exact le_rfl)
      · exact (Nat.cast_le.mpr hs).trans (h rfl)
    have hc := ca v
    have h4 := cl v
    obtain h | h | h | h : cd T v = 0 ∨ cd T v = 1 ∨ cd T v = 2 ∨ cd T v = 3 := by omega
    all_goals rw [h] at hc ⊢
    · exact fin _ 4 W0 h0 hc k0
    · exact fin _ 5 W1 h1 hc k1
    · exact fin _ 6 W2 h2 hc k2
    · exact fin _ 7 W3 h3 hc k3

end Tammes.Star
