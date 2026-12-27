import Tammes.MainDeg

/-! # Searches for triangulations with exceptional degrees (worker D)

For 25 and 31 points not only one vertex of degree 8 is possible, but also one of degree 9, two of degree 8, or one of degree 3. Each case is a search for itself. -/

namespace Tammes
open Hull27
open scoped RealInnerProductSpace
variable {N : ℕ}

/-- the search under a condition `P` on the triangulation -/
def SSearchP (c0 : ℝ) (P : Atlas N → Prop) (L : List (List (Triple N))) : Prop := ∀ (Y : Fin N → V) (T : Atlas N) (R g : Fin N → Fin N → ℝ),
  Sep c0 Y → IsHull T c0 Y R g → P T → ∃ l ∈ L, ∃ σ, Shows T σ l ∨ Shows T.flip σ l

/-- the degrees of the vertices outside `S` are between 4 and 7 -/
def Others (T : Atlas N) (S : Finset (Fin N)) : Prop := ∀ v ∉ S, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7
/-- exactly one vertex of degree 9 -/
def OneNine (T : Atlas N) : Prop := Clique T ∧ ∃ a, (T.nbr a).card = 9 ∧ Others T {a}
/-- exactly two vertices of degree 8 -/
def TwoEight (T : Atlas N) : Prop := Clique T ∧ ∃ a b, a ≠ b ∧ (T.nbr a).card = 8 ∧ (T.nbr b).card = 8 ∧ Others T {a, b}
/-- one vertex `Z` of degree 3 with the neighbours `A`, `B`, `C`, whose degrees (in this order) are in the list `op`; its link is the only 3-cycle that is not a tile -/
structure Three (op : List (ℕ × ℕ × ℕ)) (T : Atlas N) (Z A B C : Fin N) : Prop where
  deg : (T.nbr Z).card = 3
  nbr : T.nbr Z = {A, B, C}
  ne : A ≠ B ∧ A ≠ C ∧ B ≠ C
  mem : ((T.nbr A).card, (T.nbr B).card, (T.nbr C).card) ∈ op
  others : Others T {Z, A, B, C}
  tile : ∀ x u y, T.edge x u → T.edge u y → T.edge y x → T.Tri x u y ∨ T.Tri y u x ∨ (T.edge Z x ∧ T.edge Z u ∧ T.edge Z y)
def OneThree (op : List (ℕ × ℕ × ℕ)) (T : Atlas N) : Prop := ∃ Z A B C, Three op T Z A B C

theorem SSearchP.mono {c0 : ℝ} {P Q : Atlas N → Prop} {L : List (List (Triple N))} (h : SSearchP c0 Q L) (k : ∀ T, P T → Q T) : SSearchP c0 P L :=
  fun Y T R g s H p => h Y T R g s H (k T p)
/-- a condition with several cases -/
theorem SSearchP.or {c0 : ℝ} {P Q : Atlas N → Prop} {L M : List (List (Triple N))} (a : SSearchP c0 P L) (b : SSearchP c0 Q M) : SSearchP c0 (fun T => P T ∨ Q T) (L ++ M) :=
  fun Y T R g s H p => by
    rcases p with p | p
    · obtain ⟨l, hl, e⟩ := a Y T R g s H p
      exact ⟨l, List.mem_append_left _ hl, e⟩
    · obtain ⟨l, hl, e⟩ := b Y T R g s H p
      exact ⟨l, List.mem_append_right _ hl, e⟩

/-- **The five searches together** -/
theorem five_searches {c0 : ℝ} {op : List (ℕ × ℕ × ℕ)} {L L8 L9 L88 L3 : List (List (Triple N))} (a : SSearchD c0 4 7 L) (b : SSearch8 c0 L8) (c : SSearchP c0 OneNine L9)
    (d : SSearchP c0 TwoEight L88) (e : SSearchP c0 (OneThree op) L3)
    (cases : ∀ {T : Atlas N} {Y : Fin N → V} {R g : Fin N → Fin N → ℝ}, IsHull T c0 Y R g → Sep c0 Y → (Clique T ∧ (Others T ∅ ∨ (∃ a, (T.nbr a).card = 8 ∧ Others T {a}) ∨
      (∃ a, (T.nbr a).card = 9 ∧ Others T {a}) ∨ ∃ a b, a ≠ b ∧ (T.nbr a).card = 8 ∧ (T.nbr b).card = 8 ∧ Others T {a, b})) ∨ OneThree op T) :
    SSearch c0 (L ++ (L8 ++ (L9 ++ (L88 ++ L3)))) := fun Y T R g s H => by
  have a' : SSearchP c0 (fun T => Clique T ∧ Others T ∅) L := fun Y T R g s H p => a Y T R g s H (fun v => p.2 v (Finset.notMem_empty v)) p.1
  have b' : SSearchP c0 (fun T => Clique T ∧ ∃ a, (T.nbr a).card = 8 ∧ Others T {a}) L8 := fun Y T R g s H p => by
    obtain ⟨cl, h, h8, o⟩ := p
    exact b Y T R g s H cl h h8 fun v ne => o v (by simpa using ne)
  refine a'.or (b'.or (c.or (d.or e))) Y T R g s H ?_
  rcases cases H s with ⟨cl, h | h | h | h⟩ | h
  · exact Or.inl ⟨cl, h⟩
  · exact Or.inr (Or.inl ⟨cl, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨cl, h⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨cl, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
end Tammes
#print axioms Tammes.five_searches
