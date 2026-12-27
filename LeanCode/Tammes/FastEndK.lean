import Tammes.BigEndK
import Tammes.WriteOut

/-! # The test of a finished map, written out

`JF` is the test `JB` of Tammes/BigEndK.lean with the auxiliary functions written out, except the loops and the list of maps; `JF_eq` is the proof (26 points: 2.0 ms instead of 2.2 ms for the
test of the colours). -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big

write_out JF := JB keep [Tammes.Gen.hullB, Tammes.Wide.dblV, Tammes.Wide.dblF, Tammes.Wide.vertF]

theorem JF_eq : @JF = @JB := by by_kernel_rfl

theorem JF_apply (n Q VN : Nat) (HB : Nat → Nat) (nH : Nat) : JF n Q VN HB nH = JB n Q VN HB nH := by rw [JF_eq]

end Tammes.Big
