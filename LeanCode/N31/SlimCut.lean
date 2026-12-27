import Tammes.SlimAcuts
import Tammes.ShortCuts
import N31.SlimK
import N31.B.Cuts

/-! # The faster ANGLE and JOINT in the test of the cuts of 31 points (worker A)

`cutsS`: no cut applies to a part of the triangulation of a hull. -/

set_option maxRecDepth 100000
noncomputable section
namespace N31.B
open Tammes Tammes.Big.C Tammes.StarK Hull27.Atlas

theorem jt16 : JTab (Slim16.jointF StarJ.VF Jc CG16.G) StarJ.VF Jc CG16.G 16 T16.rows :=
  ⟨9, Slim16.B, [Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim16.jointF_eq]⟩
theorem jt32 : JTab (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF Jc CG32.G 32 T32.rows :=
  ⟨11, Slim32.B, [Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim32.jointF_eq]⟩

theorem at16 : ATab (Slim16.angleF CG16.G) CG16.G 16 T16.rows :=
  ⟨9, Slim16.B, [Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim16.angleF_eq]⟩
theorem at32 : ATab (Slim32.angleF CG32.G) CG32.G 32 T32.rows :=
  ⟨11, Slim32.B, [Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0, Sl.tb [] 0], by norm_num, by decide +kernel, by decide +kernel, by decide +kernel, by rw [Slim32.angleF_eq]⟩

theorem cutsS0 : Tammes.Big.W.Cuts KS0 (Tammes.Star.Geo (nv := 31) c0) := fun T I reg => by
  have e : KS0 = cutSk (Slim16.angleF CG16.G) (Slim32.angleF CG32.G) (Slim16.jointF StarJ.VF Jc CG16.G) (Slim32.jointF StarJ.VF Jc CG32.G) StarJ.VF 31 Jc.B := by unfold KS0; rw [cutSkF_eq]
  rw [e]; exact nocutsSk (by unfold c0; norm_num) (by unfold c0; norm_num) StarJ.rowsF StarJ.rowsJF jof (by decide) (by decide) (by decide) StarJ.budF CG16.ok CG32.ok at16 at32 jt16 jt32 I reg

/-- **No cut of the units applies to a part of the triangulation of a hull with degrees 4 to 7** (faster test). -/
theorem cutsS : Tammes.Big.W.Cuts KS (Tammes.Star.Geo (nv := 31) c0) := cutsS0.short Short.expands
end N31.B
end
#print axioms N31.B.cutsS
