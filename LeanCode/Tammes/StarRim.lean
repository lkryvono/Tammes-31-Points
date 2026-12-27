import Tammes.StarExc

/-! # The word 8, 4, 4, 4, 4, 4, 4, 4 around a vertex (worker D)

If all neighbours of `h` but one have degree 4, then one more vertex touches all neighbours of `h` (`rim4`). So this word is impossible around a vertex of degree 8 with a neighbour of
degree 8, when all other vertices have degree at most 7 (`no_rim4`). -/

namespace Tammes
open Finset Hull27
variable {nv : ℕ} {T : Atlas nv} {h z u : Fin nv}

theorem opp_step (r : T.Regular) {x : Fin nv} (e : T.edge h x) (n4 : (T.nbr (T.turn x h)).card = 4) :
    T.turn (T.turn x h) (T.turn (T.turn x h) h) = T.turn x (T.turn x h) := by
  have t := r.corner (r.rev e)
  have t' := r.corner (r.rev t.b.edge)
  have k := T.ringAt_add_card r (r.rev t'.c.edge) 0
  rw [n4, zero_add, Atlas.ringAt_succ, Atlas.ringAt_succ, Atlas.ringAt_succ, Atlas.ringAt_succ, Atlas.ringAt_zero, t'.c.next, t.b.next] at k
  have s := r.corner (r.rev t.c.edge)
  have c := r.corner (r.rev s.b.edge)
  rw [← k]
  exact (r.corner s.b.edge |> fun q => by
    have := (r.corner (x := T.turn x (T.turn x h)) (u := T.turn x h) (r.rev s.b.edge)).b.next
    exact this)

/-- one vertex touches all neighbours of `h` -/
theorem rim4 (r : T.Regular) (hz : T.edge h z) (d4 : ∀ v, T.edge h v → v ≠ z → (T.nbr v).card = 4) : ∃ o, o ≠ h ∧ ∀ v, T.edge h v → T.edge v o := by
  have all : ∀ v, T.edge v h → T.turn v (T.turn v h) = T.turn z (T.turn z h) := by
    refine r.cycle h (fun v => T.turn v (T.turn v h) = T.turn z (T.turn z h)) (fun x e p => ?_) z (r.rev hz) rfl
    by_cases q : T.turn x h = z
    · simp only [q]
    · have t := r.corner e
      exact (opp_step r (r.rev e) (d4 _ t.b.edge q)).trans p
  refine ⟨T.turn z (T.turn z h), fun e => ?_, fun v hv => ?_⟩
  · have t := r.corner (r.rev hz)
    have k := r.cycle (T.turn z h) (fun y => y = h ∨ y = z) (fun x _ p => by
      rcases p with rfl | rfl
      · exact Or.inr t.b.next
      · exact Or.inl e) h t.b.edge (Or.inl rfl)
    have s : T.nbr (T.turn z h) ⊆ {h, z} := fun y hy => by simpa using k y (r.rev (Atlas.mem_nbr.mp hy))
    have := (card_le_card s).trans card_le_two
    have := r.degree (T.turn z h)
    omega
  · have t := r.corner (r.rev hv)
    have s := r.corner (r.rev t.c.edge)
    rw [all v (r.rev hv)] at s
    exact r.rev s.c.edge

theorem no_rim4 (r : T.Regular) (h8 : (T.nbr h).card = 8) (z8 : (T.nbr z).card = 8) (hz : T.edge h z) (reg : ∀ v, v ≠ h → v ≠ z → (T.nbr v).card ≤ 7) (e : T.edge h u) :
    T.word h u ∉ Wide.imgs [8, 4, 4, 4, 4, 4, 4, 4] := fun w => by
  have im := T.ringAt_image r e
  have at' : ∀ v, T.edge h v → ∃ i < 8, T.ringAt h u i = v := fun v hv => by
    have := Atlas.mem_nbr.mpr hv
    rw [← im, h8] at this
    obtain ⟨i, hi, q⟩ := mem_image.mp this
    exact ⟨i, mem_range.mp hi, q⟩
  have gt : ∀ i < 8, (T.word h u).getD i 0 = (T.nbr (T.ringAt h u i)).card := fun i hi => by
    unfold Atlas.word
    rw [List.getD_eq_getElem _ _ (by simpa [h8] using hi)]
    simp
  have dc : ∀ w ∈ Wide.imgs [8, 4, 4, 4, 4, 4, 4, 4], ∀ i < 8, ∀ j < 8, i ≠ j → w.getD i 0 = 8 → w.getD j 0 = 4 := by decide
  obtain ⟨i, hi, qi⟩ := at' z hz
  obtain ⟨o, oh, ho⟩ := rim4 r hz fun v hv vz => by
    obtain ⟨j, hj, qj⟩ := at' v hv
    have k := dc _ w i hi j hj (fun ij => vz (by rw [← qj, ← ij, qi])) (by rw [gt i hi, qi, z8])
    rwa [gt j hj, qj] at k
  have s : T.nbr h ⊆ T.nbr o := fun v hv => Atlas.mem_nbr.mpr (r.rev (ho v (Atlas.mem_nbr.mp hv)))
  have a := card_le_card s
  have b := reg o oh (r.ne (ho z hz)).symm
  omega

end Tammes
#print axioms Tammes.no_rim4
