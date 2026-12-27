import Tammes.ColBulk8
import N31.ColFin
import N31.StarPrices
import N31.B.Data

/-! # The new colour test for 31 points: what the theorems about all classes need

`hF`, `wts`, `tab`: the hypotheses of `Tammes.ColB.found_allC` and `Tammes.Big.W.found8N` for `newF` (N31/ColFin.lean). `never`: the test `J31` accepts no finished state that is a clique hull or its mirror image. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N31.Fin
open Finset Tammes Tammes.ColB Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK
open Tammes.Wide (symQ qf mapOf)
open Tammes.Big (Never JB)
open Tammes.Big.W (GoodB)

theorem hF : ∀ C F w, newF C F w = true → colB (ct 31 58) 31 58 R 161003960 20588742 32530212 366891377 375126874 C F w = true := fun C F w h => by rwa [newF_eq] at h
theorem wts : Tammes.ColB.Wts B.VN 161003960 20588742 32530212 366891377 375126874 :=
  wts_of (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem tab : Tammes.ColB.Tab StarJ.Q2 R := R_eq ▸ tab_shl StarJ.Q2
theorem symQ2 : symQ StarJ.Q2 = true := by decide +kernel
theorem hVN : ∀ i < 4, Opp.V (4 + i) = -(qf B.VN i : ℤ) := by decide +kernel

/-- **The test accepts no finished state of a hull**, if the hull is not in the list. -/
theorem never {HB : ℕ → ℕ} {nH : ℕ} {T : Atlas 31} (G : Tammes.Star.Geo c0 T) (r : T.Regular) (deg : (∑ v, (T.nbr v).card) + 12 = 6 * 31) (good : GoodB 31 HB nH)
    (no : ∀ k < nH, ∀ σ, ¬Shows T σ (mapOf 31 (Gen.hullB 31 HB k)) ∧ ¬Shows T.flip σ (mapOf 31 (Gen.hullB 31 HB k))) :
    Never (J31 (JB 31 StarJ.Q2 B.VN HB nH)) T ∧ Never (J31 (JB 31 StarJ.Q2 B.VN HB nH)) (Wide.flip T) :=
  never_JC2 le_rfl (by norm_num) (by norm_num) r deg symQ2 hVN (StarJ.prices2 T G) good wts tab hF no
end N31.Fin
