import Tammes.ColBulkJ
import Tammes.SlimInst
import N31.StarJ.Fees

/-! # The colour test with all faces at once for 31 points (Init only)

`newF` is the test of Tammes/ColBulkK.lean for 31 vertices and 58 faces with the prices `StarJ.Q2`, written out for the kernel; `newF_eq`: nothing has changed. `J31 old`: the test of the finished states, the data `[C, F]` for the
new test, longer data for the test `old`. -/

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false
noncomputable section
namespace N31.Fin
open Tammes.ColB Tammes.WriteOut
open Tammes.Big.C (force fo fo_eq)
eval_lits K := ct 31 58
theorem K_eq : K = ct 31 58 := by by_kernel_rfl
-- the table of the prices after 4096 zeros
eval_lits R := Nat.shiftLeft N31.StarJ.Q2 131072
theorem R_eq : R = Nat.shiftLeft N31.StarJ.Q2 131072 := by decide +kernel
unroll j1 := colB K 31 58 R 161003960 20588742 32530212 366891377 375126874 using [R => R, force => force]
abstract_const j2 := j1 for force
unroll newF := colB K 31 58 R 161003960 20588742 32530212 366891377 375126874 using [R => R]
theorem e1 : j2 @force = colB K 31 58 R 161003960 20588742 32530212 366891377 375126874 := by by_kernel_rfl
theorem e2 : newF = j2 @fo := by by_kernel_rfl
theorem newF_eq : newF = colB (ct 31 58) 31 58 R 161003960 20588742 32530212 366891377 375126874 := by rw [e2, ← fo_eq, e1, ← K_eq]
/-- the test of the finished states -/
abbrev J31 (old : List Nat → Nat → Bool) : List Nat → Nat → Bool := JC newF old
end N31.Fin
