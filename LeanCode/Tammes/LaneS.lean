import Tammes.LaneC9
import Tammes.LaneD1
import Tammes.LaneD3

/-! # One lane: everything that the search side by side uses about the states of a triangulation -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Tammes.Big.W Hull27 Hull27.Atlas Finset
open Tammes.Big.Rep (ClosedR NoRep mix)
open scoped Classical

variable {nv : ℕ} {T : Atlas nv} {v0 : Fin nv × Fin nv} {s : ℕ → Fin nv → ℕ} {C : Big.Cls} {J K R : List ℕ → ℕ → Bool} {N r : List ℕ} {Q : Rt}

theorem sem_ok (hQ : RtOk nv C J K R N r Q) (X : Big.Ctx T z0 (free0 nv)) (cap : Cap T) (S : Big.W.Slk T s v0.1 C) (hN : ∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k)
    (no : Big.Never J T) (nc : Big.W.NoCut K T) (nr : NoRep R T v0) (e : T.edge v0.1 v0.2) (hd : T.word v0.1 v0.2 = r) :
    Sem Q (fun t => Weak T v0 t ∧ Full t) (fun t => Good T v0 t ∧ Full t) :=
  sem_of hQ X cap hN e hd (fun _ h _ hc _ h0 => price_ok hQ X S hN h hc h0) fun _ h b e => test_ok hQ X cap hN no nc nr (hide_ok hQ X cap hN h b) e
end Tammes.Lane
