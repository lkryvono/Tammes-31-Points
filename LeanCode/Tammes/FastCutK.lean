import Tammes.BigCutK
import Tammes.WriteOut

/-! # The tests PACK and ANGLE with all auxiliary functions written out

`cutF` is the test `cutK` of Tammes/BigCutK.lean, and `cutF_eq` is the proof. The kernel evaluates it almost twice as fast (26 points: PACK 3.5 ms instead of 7.7 ms, ANGLE with 16 levels 13.9 ms
instead of 28.8 ms). The two tests are definitions of their own, so that reading the data does not copy their bodies. -/

set_option maxRecDepth 100000
noncomputable section
namespace Tammes.Big.C

write_out packF := pack keep []
write_out angleF := angle keep []
write_out cutF := cutK keep [] using [pack => packF, angle => angleF]

theorem cutF_eq : @cutF = @cutK := by by_kernel_rfl

theorem cutF_apply (V : Tammes.StarK.Vl) (N B : Nat) (G G' : Gr) : cutF V N B G G' = cutK V N B G G' := by rw [cutF_eq]

end Tammes.Big.C
