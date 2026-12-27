import Tammes.CubFace

/-! # From the faces of a map to a pass

`Stat`: the static data of a map (faces, places of the chunks, lists of the corners), checked once for each map. `rel_of`: the lower bounds of the single faces (`FaceLine`) and the angle sums give the relation `Rel` of a
pass; `map_pass`: a pass shrinks the box of a configuration. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub
open CertK.Row Finset

/-- a face: corners, places of the opposite edges, side of the edge on which the face lies -/
structure Fc where
  v0 : ℕ
  v1 : ℕ
  v2 : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  s0 : ℕ
  s1 : ℕ
  s2 : ℕ
deriving DecidableEq
def Fc.v (f : Fc) : ℕ → ℕ := ed3 f.v0 f.v1 f.v2
def Fc.e (f : Fc) : ℕ → ℕ := ed3 f.a f.b f.c
/-- the place of the chunk of the own edge `o` -/
def Fc.p (h : ℕ) (f : Fc) (o : ℕ) : ℕ := f.e o + h * ed3 f.s0 f.s1 f.s2 o
def places (h : ℕ) (fs : List Fc) : List ℕ := fs.flatMap fun f => [f.p h 0, f.p h 1, f.p h 2]
def ge (ls : List (List Ch)) (c : ℕ) : Ch := ls.flatten.getD c .no
instance : DecidableEq Ch := fun x y => match x, y with
  | .no, .no => isTrue rfl
  | .no, .mk .. => isFalse (by simp)
  | .mk .., .no => isFalse (by simp)
  | .mk o a b c, .mk o' a' b' c' => if h : o = o' ∧ a = a' ∧ b = b' ∧ c = c' then isTrue (by simp [h]) else isFalse (by simpa using h)

/-- **the static data of a map fit together** -/
structure Stat (h T nv : ℕ) (fs : List Fc) (ls : List (List Ch)) (l0 l1 l2 : List ℕ) : Prop where
  two : 2 * h = 16 * T
  pos : 0 < h
  le : h ≤ 96
  n0 : l0.length = 2 * h
  n1 : l1.length = 2 * h
  n2 : l2.length = 2 * h
  tl : ls.length = T
  t16 : ∀ l ∈ ls, l.length = 16
  nd : (places h fs).Nodup
  lt : ∀ c ∈ places h fs, c < 2 * h
  no : ∀ c < 2 * h, c ∈ places h fs ∨ (l0.getD c 0 = 0 ∧ l1.getD c 0 = 0 ∧ l2.getD c 0 = 0 ∧ ge ls c = .no)
  ch : ∀ f ∈ fs, ∀ o < 3, ge ls (f.p h o) = chk3 f.a f.b f.c o
  co : ∀ f ∈ fs, ∀ o < 3, l0.getD (f.p h o) 0 = f.v0 + 1 ∧ l1.getD (f.p h o) 0 = f.v1 + 1 ∧ l2.getD (f.p h o) 0 = f.v2 + 1
  vl : ∀ f ∈ fs, f.v0 < nv ∧ f.v1 < nv ∧ f.v2 < nv
  el : ∀ f ∈ fs, ∀ o < 3, f.e o < h

section
variable {h T nv : ℕ} {fs : List Fc} {ls : List (List Ch)} {l0 l1 l2 : List ℕ} (S : Stat h T nv fs ls l0 l1 l2)
include S

theorem Stat.chunks : Chunks h T nv l0 l1 l2 := ⟨S.two, S.pos, S.le, S.n0, S.n1, S.n2, fun c hc => by
  rcases S.no c hc with m | ⟨a, b, d, -⟩
  · refine Or.inr ?_
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp m
    obtain ⟨v0, v1, v2⟩ := S.vl f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    have key : ∀ o < 3, c = f.p h o → (1 ≤ l0.getD c 0 ∧ l0.getD c 0 ≤ nv) ∧ (1 ≤ l1.getD c 0 ∧ l1.getD c 0 ≤ nv) ∧ (1 ≤ l2.getD c 0 ∧ l2.getD c 0 ≤ nv) := fun o ho e => by
      obtain ⟨a, b, d⟩ := S.co f hf o ho
      rw [e, a, b, d]; omega
    rcases hc with e | e | e
    exacts [key 0 (by norm_num) e, key 1 (by norm_num) e, key 2 (by norm_num) e]
  · exact Or.inl ⟨a, b, d⟩⟩

theorem Stat.real_eq : real h l0 = (places h fs).toFinset := by
  ext c
  rw [List.mem_toFinset, real, mem_filter, mem_range]
  constructor
  · rintro ⟨hc, h1⟩
    rcases S.no c hc with m | ⟨a, -⟩
    · exact m
    · omega
  · intro m
    refine ⟨S.lt c m, ?_⟩
    obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with e | e | e
    · rw [e, (S.co f hf 0 (by norm_num)).1]; omega
    · rw [e, (S.co f hf 1 (by norm_num)).1]; omega
    · rw [e, (S.co f hf 2 (by norm_num)).1]; omega

theorem Stat.card : (real h l0).card = 3 * fs.length := by
  rw [S.real_eq, List.toFinset_card_of_nodup S.nd]
  unfold places
  generalize fs = L
  induction L with
  | nil => rfl
  | cons f L ih => rw [List.flatMap_cons, List.length_append, ih]; simp; ring

theorem Stat.sum (F : ℕ → ℝ) : ∑ c ∈ real h l0, F c = (fs.map fun f => ∑ o ∈ range 3, F (f.p h o)).sum := by
  rw [S.real_eq, List.sum_toFinset _ S.nd]
  unfold places
  generalize fs = L
  induction L with
  | nil => rfl
  | cons f L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Finset.sum_range_succ, Finset.sum_range_zero]; ring
end

/-! ### The columns -/
theorem lan_P (b : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), lan b n f = TayK.P b n f
  | 0, _ => rfl
  | n + 1, f => by rw [lan, TayK.P_succ, lan_P b n]

/-- the field `j` of the column `c` of the corner `r` -/
def av (t an pf Lo Hi : ℕ) (ls : List (List Ch)) (r c j : ℕ) : ℕ := TayK.dg 96 (cl t an pf Lo Hi r (ge ls c)) j

theorem cls_eq (t an pf Lo Hi r : ℕ) (ls : List (List Ch)) : cls t an pf Lo Hi r ls = ls.map fun l => l.map (cl t an pf Lo Hi r) := by
  have one : ∀ l : List Ch, cl1 t an pf Lo Hi r l = l.map (cl t an pf Lo Hi r) := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => exact congrArg (List.cons _) ih
  induction ls with
  | nil => rfl
  | cons l ls ih => rw [List.map_cons, ← one l]; exact congrArg (List.cons _) ih

theorem flat16 : ∀ (ls : List (List Ch)), (∀ l ∈ ls, l.length = 16) → ∀ t < ls.length, ∀ j < 16, ge ls (16 * t + j) = (ls.getD t []).getD j .no
  | [], _, t, ht, _, _ => by simp at ht
  | l :: ls, h, 0, _, j, hj => by
    have := h l List.mem_cons_self
    unfold ge
    rw [List.flatten_cons, Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]; rfl
  | l :: ls, h, t + 1, ht, j, hj => by
    have e := h l List.mem_cons_self
    have ih := flat16 ls (fun l hl => h l (List.mem_cons_of_mem _ hl)) t (by simpa using ht) j hj
    unfold ge at ih ⊢
    rw [List.flatten_cons, List.getD_append_right _ _ _ _ (by omega), e, show 16 * (t + 1) + j - 16 = 16 * t + j by omega, ih]; rfl

section
variable {h T nv : ℕ} {fs : List Fc} {ls : List (List Ch)} {l0 l1 l2 : List ℕ} (S : Stat h T nv fs ls l0 l1 l2) {t an pf Lo Hi : ℕ} {A : ℕ → ℝ}
  (FL : ∀ f ∈ fs, FaceLine t an pf Lo Hi f.a f.b f.c fun o => A (f.e o))
include S FL

theorem Stat.cols {r : ℕ} (hr : r < 3) : Cols h T l0 (Zr (768 * h) t an pf Lo Hi ls r) (av t an pf Lo Hi ls r) := by
  have T64 : T * 64 = 8 * h := by have := S.two; omega
  have no0 : ∀ c, ge ls c = .no → ∀ j, av t an pf Lo Hi ls r c j = 0 := fun c e j => by
    unfold av; rw [e]; show TayK.dg 96 0 j = 0; simp [TayK.dg]
  have sz : ∀ c < 2 * h, cl t an pf Lo Hi r (ge ls c) < 2 ^ (96 * 64) ∧ ∀ j < 64, av t an pf Lo Hi ls r c j < 2 ^ 50 := fun c hc => by
    rcases S.no c hc with m | ⟨-, -, -, e⟩
    · obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp m
      have key : ∀ o < 3, c = f.p h o → cl t an pf Lo Hi r (ge ls c) < 2 ^ (96 * 64) ∧ ∀ j < 64, av t an pf Lo Hi ls r c j < 2 ^ 50 := fun o ho e => by
        have := (FL f hf).size o ho r hr
        unfold av; rw [e, S.ch f hf o ho]; exact this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with e | e | e
      exacts [key 0 (by norm_num) e, key 1 (by norm_num) e, key 2 (by norm_num) e]
    · exact ⟨by rw [e]; show (0:ℕ) < _; positivity, fun j _ => by rw [no0 c e]; positivity⟩
  refine ⟨?_, fun c hc j hj => (sz c hc).2 j hj, fun c hc h0 j hj => ?_⟩
  · unfold Zr
    rw [show 768 * h = 96 * (T * 64) by rw [T64]; ring]
    refine zz_eq (by rw [cls_eq, List.length_map, S.tl]) (fun i hi => ?_) (fun i hi j hj => ?_) fun c hc i hi => lt_trans ((sz c (by have := S.two; omega)).2 i hi) (by norm_num)
    · rw [cls_eq, List.getD_eq_getElem _ _ (by rw [List.length_map, S.tl]; exact hi), List.getElem_map, List.length_map]
      exact S.t16 _ (List.getElem_mem _)
    · have hi' : i < ls.length := by rw [S.tl]; exact hi
      have e : (ls.getD i []).getD j .no = ge ls (16 * i + j) := (flat16 ls S.t16 i hi' j hj).symm
      have l16 : (ls.getD i []).length = 16 := by rw [List.getD_eq_getElem _ _ hi']; exact S.t16 _ (List.getElem_mem _)
      have e0 : ls.getD i [] = ls[i] := List.getD_eq_getElem _ _ hi'
      have e1 : (cls t an pf Lo Hi r ls).getD i [] = (ls[i]).map (cl t an pf Lo Hi r) := by
        rw [cls_eq, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hi'), List.getElem_map]
      have e' : ls[i].getD j .no = ge ls (16 * i + j) := by rw [← e0]; exact e
      have l16' : ls[i].length = 16 := S.t16 _ (List.getElem_mem _)
      have e2 : ((cls t an pf Lo Hi r ls).getD i []).getD j 0 = cl t an pf Lo Hi r (ge ls (16 * i + j)) := by
        rw [e1, List.getD_eq_getElem _ _ (by rw [List.length_map, l16']; exact hj), List.getElem_map, ← e', List.getD_eq_getElem _ _ (by rw [l16']; exact hj)]
      rw [e2]
      show _ = lan 96 64 _
      rw [lan_P]
      exact TayK.eq_P (sz (16 * i + j) (by have := S.two; omega)).1
  · rcases S.no c hc with m | ⟨-, -, -, e⟩
    · obtain ⟨f, hf, hc⟩ := List.mem_flatMap.mp m
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with e | e | e
      · rw [e, (S.co f hf 0 (by norm_num)).1] at h0; omega
      · rw [e, (S.co f hf 1 (by norm_num)).1] at h0; omega
      · rw [e, (S.co f hf 2 (by norm_num)).1] at h0; omega
    · exact no0 c e j
end
end Tammes.Cub
