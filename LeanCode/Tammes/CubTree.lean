import Tammes.CubRel

/-! # Trees of boxes with cubic rows

`Emp Lo Hi`: no set of products with the angle sums lies in the box `Lo, Hi`. Four steps prove it: an exclusion, a pass, a pass after which two ends have changed places, a cut into two boxes. Every step is one
evaluation in the kernel; centre, anchor and preferred edges can be different in every step. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset

/-- the products `x` lie in the box -/
def InB (h : ℕ) (fs : List Fc) (Lo Hi : ℕ) (x : ℕ → ℝ) : Prop :=
  ∃ l u : ℕ → ℕ, Bx h Lo l ∧ Bx h Hi u ∧ ∃ X : ℕ → ℝ, (∀ e < h, (l e : ℝ) ≤ X e ∧ X e ≤ u e) ∧ ∀ f ∈ fs, ∀ o < 3, X (f.e o) = 2 ^ 42 * x (f.e o)
/-- the box is empty -/
def Emp (h nv : ℕ) (fs : List Fc) (Lo Hi : ℕ) : Prop := ∀ x : ℕ → ℝ, AngS nv fs x → ¬ InB h fs Lo Hi x

/-- **The static data of a map**, in one structure: the lists, the masks and the charge for rounding -/
structure Map where
  h : ℕ
  T : ℕ
  nv : ℕ
  fs : List Fc
  ls : List (List Ch)
  l0 : List ℕ
  l1 : List ℕ
  l2 : List ℕ
  ks : ℕ
  ch : ℕ
  ms : List (ℕ × ℕ × ℕ × ℕ)
structure Map.Ok (M : Map) : Prop where
  st : Stat M.h M.T M.nv M.fs M.ls M.l0 M.l1 M.l2
  hk : M.ks = kst (4 * (2 * M.h)) M.l0
  hm : M.ms = (List.range M.nv).map fun v => mk4 (4 * (2 * M.h)) M.l0 M.l1 M.l2 (v + 1)
  hc : 72 * 2 ^ 30 * (3 * M.fs.length) ≤ M.ch

/-- the anchor: `an` are the products `A`, up to one unit of 2^-56, and `A` has the angle sums -/
def Anc (M : Map) (an : ℕ) : Prop := ∃ A : ℕ → ℝ, AngS M.nv M.fs A ∧ ∀ f ∈ M.fs, ∀ o < 3, |2 ^ 56 * A (f.e o) - f6e an (f.e o)| ≤ 1

/-- what the proof of the tables gives (`face_line`) -/
def Tables : Prop := ∀ (t an pf Lo Hi a b c : ℕ) (A : ℕ → ℝ), FaceOk t an pf Lo Hi a b c A → FaceLine t an pf Lo Hi a b c A

theorem ck2_iff {t an pf Lo Hi : ℕ} : ∀ {l : List Ch}, ck2 t an pf Lo Hi l = true → ∀ x ∈ l, ck1 t an pf Lo Hi x = true
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (ck1 t an pf Lo Hi a) (ck2 t an pf Lo Hi l) = true from h)
    rcases List.mem_cons.mp hx with rfl | hx
    exacts [h1, ck2_iff h2 x hx]
theorem ckC_iff {t an pf Lo Hi : ℕ} : ∀ {ls : List (List Ch)}, ckC t an pf Lo Hi ls = true → ∀ x ∈ ls.flatten, ck1 t an pf Lo Hi x = true
  | [], _, x, hx => by simp at hx
  | a :: l, h, x, hx => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (ck2 t an pf Lo Hi a) (ckC t an pf Lo Hi l) = true from h)
    rw [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    exacts [ck2_iff h1 x hx, ckC_iff h2 x hx]

section
variable {M : Map} (m : M.Ok) (B : Tables) {t an pf Lo Hi : ℕ} (a : Anc M an) (c : ckC t an pf Lo Hi M.ls = true)
include m B a c

theorem lines : ∃ A : ℕ → ℝ, AngS M.nv M.fs A ∧ ∀ f ∈ M.fs, FaceLine t an pf Lo Hi f.a f.b f.c fun o => A (f.e o) := by
  obtain ⟨A, a1, a2⟩ := a
  refine ⟨A, a1, fun f hf => B _ _ _ _ _ _ _ _ _ ⟨fun o ho => ?_, fun o ho => a2 f hf o ho⟩⟩
  have e := m.st.ch f hf o ho
  have lt := m.st.lt (f.p M.h o) (List.mem_flatMap.mpr ⟨f, hf, by interval_cases o <;> simp⟩)
  refine ckC_iff c _ ?_
  rw [← e]
  have : f.p M.h o < M.ls.flatten.length := by
    by_contra! g
    unfold ge at e
    rw [List.getD_eq_default _ _ g] at e
    interval_cases o <;> simp [chk3] at e
  unfold ge
  rw [List.getD_eq_getElem _ _ this]
  exact List.getElem_mem _

/-- **An exclusion.** -/
theorem emp_excl (W : ℕ) (k : exc t an pf Lo Hi M.h M.ks M.ch M.ls M.ms W = true) : Emp M.h M.nv M.fs Lo Hi := fun x ax ⟨l, u, bl, bu, X, hX, hx⟩ => by
  obtain ⟨A, aA, FL⟩ := lines m B a c
  exact m.st.excl FL aA ax bl bu hX hx m.hk m.hm m.hc W k

/-- **A pass.** -/
theorem emp_pass (rs : List ℕ) (k : pas t an pf Lo Hi M.h M.ks M.ch M.ls M.ms rs = true) {Lo' Hi' : ℕ} (eL : nLo M.h Lo (acc rs 0) = Lo') (eH : nHi M.h Hi (acc rs 0) = Hi')
    (n : Emp M.h M.nv M.fs Lo' Hi') : Emp M.h M.nv M.fs Lo Hi := fun x ax ⟨l, u, bl, bu, X, hX, hx⟩ => by
  obtain ⟨A, aA, FL⟩ := lines m B a c
  obtain ⟨l', u', b1, b2, h'⟩ := m.st.pass FL aA ax bl bu hX hx m.hk m.hm m.hc rs k
  exact n x ax ⟨l', u', eL ▸ b1, eH ▸ b2, X, h', hx⟩

end

/-- two ends have changed places: the box is empty -/
theorem emp_cross {h nv : ℕ} {fs : List Fc} {Lo Hi : ℕ} (e : ℕ) (he : Nat.blt e h = true) (k : Nat.blt (fe Hi e) (fe Lo e) = true) : Emp h nv fs Lo Hi := fun x ax ⟨l, u, bl, bu, X, hX, hx⟩ => by
  have he := Nat.le_of_ble_eq_true he
  have k := Nat.le_of_ble_eq_true k
  obtain ⟨h1, h2⟩ := hX e he
  rw [fe_eq bl he, fe_eq bu he] at k
  have : (u e : ℝ) < l e := by exact_mod_cast k
  linarith

/-- the box with the lower end `c` at the edge `e` -/
def cutL (Lo e c : ℕ) : ℕ := Nat.add Lo (Nat.shiftLeft (Nat.sub c (fe Lo e)) (Nat.mul 48 e))
/-- the box with the upper end `c` at the edge `e` -/
def cutH (Hi e c : ℕ) : ℕ := Nat.sub Hi (Nat.shiftLeft (Nat.sub (fe Hi e) c) (Nat.mul 48 e))

theorem bx_cutL {n x : ℕ} {l : ℕ → ℕ} (b : Bx n x l) {e c : ℕ} (he : e < n) (hc : c < 2 ^ 48) : Bx n (cutL x e c) fun i => if i = e then max (l e) c else l i := by
  refine ⟨?_, fun i hi => ?_⟩
  · show x + (c - fe x e) <<< (48 * e) = _
    rw [fe_eq b he, lan_single he, b.eq, lan_add]
    refine lan_congr fun i _ => ?_
    split
    · next h => rw [h]; omega
    · rfl
  · split
    · have := b.lt e he; omega
    · exact b.lt i hi
theorem bx_cutH {n x : ℕ} {l : ℕ → ℕ} (b : Bx n x l) {e c : ℕ} (he : e < n) : Bx n (cutH x e c) fun i => if i = e then min (l e) c else l i := by
  refine ⟨?_, fun i hi => ?_⟩
  · show x - (fe x e - c) <<< (48 * e) = _
    rw [fe_eq b he, lan_single he, b.eq, lan_sub fun i _ => by split <;> [(next h => rw [h]; omega); omega]]
    refine lan_congr fun i _ => ?_
    split
    · next h => rw [h]; omega
    · rfl
  · split
    · have := b.lt e he; omega
    · exact b.lt i hi

/-- **A cut into two boxes.** -/
theorem emp_split {h nv : ℕ} {fs : List Fc} {Lo Hi : ℕ} (e c : ℕ) (he : Nat.blt e h = true) (hc : Nat.blt c 281474976710656 = true) {Lo' Hi' : ℕ} (eL : cutL Lo e c = Lo') (eH : cutH Hi e c = Hi')
    (a : Emp h nv fs Lo Hi') (b : Emp h nv fs Lo' Hi) : Emp h nv fs Lo Hi := fun x ax ⟨l, u, bl, bu, X, hX, hx⟩ => by
  have he := Nat.le_of_ble_eq_true he
  have hc : c < 2 ^ 48 := Nat.le_of_ble_eq_true hc
  have he : e < h := he
  subst eL eH
  rcases le_total (X e) c with le | le
  · refine a x ax ⟨l, _, bl, bx_cutH bu he, X, fun i hi => ⟨(hX i hi).1, ?_⟩, hx⟩
    split
    · next q => rw [q, Nat.cast_min]; exact le_min (hX e he).2 le
    · exact (hX i hi).2
  · refine b x ax ⟨_, u, bx_cutL bl he hc, bu, X, fun i hi => ⟨?_, (hX i hi).2⟩, hx⟩
    split
    · next q => rw [q, Nat.cast_max]; exact max_le (hX e he).1 le
    · exact (hX i hi).1
end Tammes.Cub
