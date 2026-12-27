import Tammes.CubExit

/-! # The static data of a map, checked by evaluation -/
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
noncomputable section
namespace Tammes.Cub

/-- everything except the masks -/
def stB (M : Map) : Prop :=
  (2 * M.h = 16 * M.T ∧ 0 < M.h ∧ M.h ≤ 96 ∧ M.l0.length = 2 * M.h ∧ M.l1.length = 2 * M.h ∧ M.l2.length = 2 * M.h ∧ M.ls.length = M.T ∧ (∀ l ∈ M.ls, l.length = 16) ∧ (places M.h M.fs).Nodup
    ∧ (∀ c ∈ places M.h M.fs, c < 2 * M.h))
  ∧ (∀ c < 2 * M.h, c ∈ places M.h M.fs ∨ (M.l0.getD c 0 = 0 ∧ M.l1.getD c 0 = 0 ∧ M.l2.getD c 0 = 0 ∧ ge M.ls c = .no))
  ∧ (∀ f ∈ M.fs, (∀ o < 3, ge M.ls (f.p M.h o) = chk3 f.a f.b f.c o) ∧ (∀ o < 3, M.l0.getD (f.p M.h o) 0 = f.v0 + 1 ∧ M.l1.getD (f.p M.h o) 0 = f.v1 + 1 ∧ M.l2.getD (f.p M.h o) 0 = f.v2 + 1)
    ∧ (f.v0 < M.nv ∧ f.v1 < M.nv ∧ f.v2 < M.nv) ∧ ∀ o < 3, f.e o < M.h)
instance (M : Map) : Decidable (stB M) := by unfold stB; infer_instance

theorem stat_of {M : Map} (h : stB M) : Stat M.h M.T M.nv M.fs M.ls M.l0 M.l1 M.l2 := by
  obtain ⟨⟨a, b, c, d, e, f, g, i, j, k⟩, l, m⟩ := h
  exact ⟨a, b, c, d, e, f, g, i, j, k, l, fun f hf => (m f hf).1, fun f hf => (m f hf).2.1, fun f hf => (m f hf).2.2.1, fun f hf => (m f hf).2.2.2⟩

/-- the masks from vertex `v` on -/
def msB (n : ℕ) (l0 l1 l2 : List ℕ) (ms : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true) (fun m _ ih v => nd (nd (Nat.beq m.1 (mk1 n v l0)) (nd (Nat.beq m.2.1 (mk1 n v l1)) (nd (Nat.beq m.2.2.1 (mk1 n v l2)) (Nat.beq m.2.2.2 (bs n v l0 l1 l2))))) (ih (Nat.add v 1))) ms
theorem msB_iff {n : ℕ} {l0 l1 l2 : List ℕ} : ∀ {ms : List (ℕ × ℕ × ℕ × ℕ)} {k : ℕ}, msB n l0 l1 l2 ms (k + 1) = true → ms = (List.range' k ms.length).map fun v => mk4 n l0 l1 l2 (v + 1)
  | [], _, _ => rfl
  | m :: ms, k, h => by
    obtain ⟨h1, h2⟩ := nd_iff.mp (show nd (nd (Nat.beq m.1 (mk1 n (k + 1) l0)) (nd (Nat.beq m.2.1 (mk1 n (k + 1) l1)) (nd (Nat.beq m.2.2.1 (mk1 n (k + 1) l2)) (Nat.beq m.2.2.2 (bs n (k + 1) l0 l1 l2))))) (msB n l0 l1 l2 ms (k + 1 + 1)) = true from h)
    obtain ⟨a, h1⟩ := nd_iff.mp h1
    obtain ⟨b, h1⟩ := nd_iff.mp h1
    obtain ⟨c, d⟩ := nd_iff.mp h1
    rw [List.length_cons, List.range'_succ, List.map_cons, ← msB_iff h2]
    congr 1
    exact Prod.ext (Nat.eq_of_beq_eq_true a) (Prod.ext (Nat.eq_of_beq_eq_true b) (Prod.ext (Nat.eq_of_beq_eq_true c) (Nat.eq_of_beq_eq_true d)))

/-- **A map is ready**: three evaluations -/
theorem map_ok {M : Map} (h : stB M) (l : M.ms.length = M.nv) (m : msB (4 * (2 * M.h)) M.l0 M.l1 M.l2 M.ms 1 = true) (k : Nat.beq M.ks (kst (4 * (2 * M.h)) M.l0) = true) (c : 72 * 2 ^ 30 * (3 * M.fs.length) ≤ M.ch) : M.Ok :=
  ⟨stat_of h, Nat.eq_of_beq_eq_true k, by rw [List.range_eq_range', ← l]; exact msB_iff (k := 0) m, c⟩
end Tammes.Cub
