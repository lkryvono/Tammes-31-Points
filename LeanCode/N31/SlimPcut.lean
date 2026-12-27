import Tammes.SlimPcuts
import N31.SlimCut
import N31.SlimPK

/-! # PACK without a list of faces in the test of the cuts of 31 points (worker A)

`cutsP`: no cut applies to a part of the triangulation of a hull. -/

noncomputable section
namespace N31.B
open Tammes Tammes.Big.C Tammes.StarK Hull27.Atlas

theorem cutsP0 : Tammes.Big.W.Cuts KP0 (Tammes.Star.Geo (nv := 31) c0) := cutsPl (by unfold c0; norm_num) StarJ.rowsF StarJ.budF cutsS0
/-- **No cut of the units applies to a part of the triangulation of a hull with degrees 4 to 7** (faster test, PACK without a list of faces). -/
theorem cutsP : Tammes.Big.W.Cuts KP (Tammes.Star.Geo (nv := 31) c0) := cutsP0.short Short.expands
end N31.B
end
