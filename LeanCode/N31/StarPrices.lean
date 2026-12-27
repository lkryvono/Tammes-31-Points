import N31.StarJ.Rows
import N31.StarJ.OppH
import N31.Opp
import Tammes.StarPrice4
import N31.StarJ.C00
import N31.StarJ.C01
import N31.StarJ.C02
import N31.StarJ.C03
import N31.StarJ.C04
import N31.StarJ.C05
import N31.StarJ.C06
import N31.StarJ.C07
import N31.StarJ.C08
import N31.StarJ.C09
import N31.StarJ.C10
import N31.StarJ.C11
import N31.StarJ.C12
import N31.StarJ.C13
import N31.StarJ.C14
import N31.StarJ.C15
import N31.StarJ.C16
import N31.StarJ.C17
import N31.StarJ.C18
import N31.StarJ.C19
import N31.StarJ.C20
import N31.StarJ.C21
import N31.StarJ.C22
import N31.StarJ.C23
import N31.StarJ.C24
import N31.StarJ.C25
import N31.StarJ.C26
import N31.StarJ.C27
import N31.StarJ.C28
import N31.StarJ.C29
import N31.StarJ.C30
import N31.StarJ.C31
import N31.StarJ.C32
import N31.StarJ.C33
import N31.StarJ.C34
import N31.StarJ.C35
import N31.StarJ.C36
import N31.StarJ.C37
import N31.StarJ.C38
import N31.StarJ.C39
import N31.StarJ.C40
import N31.StarJ.C41
import N31.StarJ.C42
import N31.StarJ.C44
import N31.StarJ.C45
import N31.StarJ.C46
import N31.StarJ.C47
import N31.StarJ.C48
import N31.StarJ.C49
import N31.StarJ.C50
import N31.StarJ.C51
import N31.StarJ.C52
import N31.StarJ.C53
import N31.StarJ.C56
import N31.StarJ.C57
import N31.StarJ.C58
import N31.StarJ.C59
import N31.StarJ.C60
import N31.StarJ.C61
import N31.StarJ.C62
import N31.StarJ.C63
import N31.StarJ.C64
import N31.StarJ.C65
import N31.StarJ.C69
import N31.StarJ.C70
import N31.StarJ.C71
import N31.StarJ.C72
import N31.StarJ.C73
import N31.StarJ.C74
import N31.StarJ.C75
import N31.StarJ.C76
import N31.StarJ.C77
import N31.StarJ.C82
import N31.StarJ.C83
import N31.StarJ.C84
import N31.StarJ.C85
import N31.StarJ.C86
import N31.StarJ.C87
import N31.StarJ.C88
import N31.StarJ.C94
import N31.StarJ.C95
import N31.StarJ.C96
import N31.StarJ.C97
import N31.StarJ.C104
import N31.StarJ.C105

/-! # The prices of the stars for 31 points (written by work/face/star/genglue.py)

For each class of numbers of degrees that is searched, `N31.StarJ.C<i>.s1`, `s2`, `s3`: the three tables `X1`, `X2`, `X3` of N31/StarJ/T<i>.lean are prices of stars (`StarsP`) for every hull.
`X1`: prices with parts of neighbouring stars (data of X4), `X2`, `X3`: shares of the tiles (data of X1). `none`: the prices exclude the other classes. -/

set_option maxRecDepth 100000
set_option Elab.async false
noncomputable section
namespace N31
open Tammes Tammes.Wide Tammes.Hull27 Tammes.Hull27.Atlas Tammes.CertK

theorem geo (Y : Fin 31 → V) (T : Atlas 31) (R g : Fin 31 → Fin 31 → ℝ) (s : Sep c0 Y) (H : IsHull T c0 Y R g) (cl : Clique T) : Tammes.Star.Geo c0 T := ⟨⟨Y, R, g, s, H⟩, cl⟩

namespace StarJ
theorem prices2 (T : Atlas 31) (G : Tammes.Star.Geo c0 T) : Prices4 T Opp.V (gM4 Q2) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  have e : Opp.Q = Q2 := by decide +kernel
  rw [← e]; exact Opp.prices H s
def W3 (d : ℕ) : ℤ := 3 * OppH.V d
theorem prices3 (T : Atlas 31) (G : Tammes.Star.Geo c0 T) : Prices4 T W3 (gM4 Q3) := by
  obtain ⟨⟨Y, R, g, s, H⟩, -⟩ := G
  exact scale4 3 (OppH.prices H s) (fun i _ => by unfold W3; norm_num) (by decide +kernel)

theorem C00.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C00.X1 [0, 12, 19, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C00.fin C00.words
theorem C00.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C00.X2 [0, 12, 19, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C00.sy2 C00.fc2 C00.sc2 (by decide +kernel)
theorem C00.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C00.X3 [0, 12, 19, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C00.sy3 C00.fc3 C00.sc3 (by decide +kernel)
theorem C01.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C01.X1 [0, 13, 17, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C01.fin C01.words
theorem C01.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C01.X2 [0, 13, 17, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C01.sy2 C01.fc2 C01.sc2 (by decide +kernel)
theorem C01.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C01.X3 [0, 13, 17, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C01.sy3 C01.fc3 C01.sc3 (by decide +kernel)
theorem C02.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C02.X1 [0, 14, 15, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C02.fin C02.words
theorem C02.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C02.X2 [0, 14, 15, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C02.sy2 C02.fc2 C02.sc2 (by decide +kernel)
theorem C02.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C02.X3 [0, 14, 15, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C02.sy3 C02.fc3 C02.sc3 (by decide +kernel)
theorem C03.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C03.X1 [0, 15, 13, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C03.fin C03.words
theorem C03.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C03.X2 [0, 15, 13, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C03.sy2 C03.fc2 C03.sc2 (by decide +kernel)
theorem C03.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C03.X3 [0, 15, 13, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C03.sy3 C03.fc3 C03.sc3 (by decide +kernel)
theorem C04.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C04.X1 [0, 16, 11, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C04.fin C04.words
theorem C04.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C04.X2 [0, 16, 11, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C04.sy2 C04.fc2 C04.sc2 (by decide +kernel)
theorem C04.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C04.X3 [0, 16, 11, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C04.sy3 C04.fc3 C04.sc3 (by decide +kernel)
theorem C05.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C05.X1 [0, 17, 9, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C05.fin C05.words
theorem C05.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C05.X2 [0, 17, 9, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C05.sy2 C05.fc2 C05.sc2 (by decide +kernel)
theorem C05.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C05.X3 [0, 17, 9, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C05.sy3 C05.fc3 C05.sc3 (by decide +kernel)
theorem C10.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C10.X1 [1, 10, 20, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C10.fin C10.words
theorem C10.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C10.X2 [1, 10, 20, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C10.sy2 C10.fc2 C10.sc2 (by decide +kernel)
theorem C10.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C10.X3 [1, 10, 20, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C10.sy3 C10.fc3 C10.sc3 (by decide +kernel)
theorem C11.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C11.X1 [1, 11, 18, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C11.fin C11.words
theorem C11.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C11.X2 [1, 11, 18, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C11.sy2 C11.fc2 C11.sc2 (by decide +kernel)
theorem C11.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C11.X3 [1, 11, 18, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C11.sy3 C11.fc3 C11.sc3 (by decide +kernel)
theorem C12.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C12.X1 [1, 12, 16, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C12.fin C12.words
theorem C12.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C12.X2 [1, 12, 16, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C12.sy2 C12.fc2 C12.sc2 (by decide +kernel)
theorem C12.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C12.X3 [1, 12, 16, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C12.sy3 C12.fc3 C12.sc3 (by decide +kernel)
theorem C13.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C13.X1 [1, 13, 14, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C13.fin C13.words
theorem C13.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C13.X2 [1, 13, 14, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C13.sy2 C13.fc2 C13.sc2 (by decide +kernel)
theorem C13.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C13.X3 [1, 13, 14, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C13.sy3 C13.fc3 C13.sc3 (by decide +kernel)
theorem C14.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C14.X1 [1, 14, 12, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C14.fin C14.words
theorem C14.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C14.X2 [1, 14, 12, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C14.sy2 C14.fc2 C14.sc2 (by decide +kernel)
theorem C14.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C14.X3 [1, 14, 12, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C14.sy3 C14.fc3 C14.sc3 (by decide +kernel)
theorem C15.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C15.X1 [1, 15, 10, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C15.fin C15.words
theorem C15.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C15.X2 [1, 15, 10, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C15.sy2 C15.fc2 C15.sc2 (by decide +kernel)
theorem C15.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C15.X3 [1, 15, 10, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C15.sy3 C15.fc3 C15.sc3 (by decide +kernel)
theorem C16.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C16.X1 [1, 16, 8, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C16.fin C16.words
theorem C16.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C16.X2 [1, 16, 8, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C16.sy2 C16.fc2 C16.sc2 (by decide +kernel)
theorem C16.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C16.X3 [1, 16, 8, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C16.sy3 C16.fc3 C16.sc3 (by decide +kernel)
theorem C21.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C21.X1 [2, 8, 21, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C21.fin C21.words
theorem C21.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C21.X2 [2, 8, 21, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C21.sy2 C21.fc2 C21.sc2 (by decide +kernel)
theorem C21.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C21.X3 [2, 8, 21, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C21.sy3 C21.fc3 C21.sc3 (by decide +kernel)
theorem C22.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C22.X1 [2, 9, 19, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C22.fin C22.words
theorem C22.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C22.X2 [2, 9, 19, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C22.sy2 C22.fc2 C22.sc2 (by decide +kernel)
theorem C22.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C22.X3 [2, 9, 19, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C22.sy3 C22.fc3 C22.sc3 (by decide +kernel)
theorem C23.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C23.X1 [2, 10, 17, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C23.fin C23.words
theorem C23.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C23.X2 [2, 10, 17, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C23.sy2 C23.fc2 C23.sc2 (by decide +kernel)
theorem C23.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C23.X3 [2, 10, 17, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C23.sy3 C23.fc3 C23.sc3 (by decide +kernel)
theorem C24.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C24.X1 [2, 11, 15, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C24.fin C24.words
theorem C24.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C24.X2 [2, 11, 15, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C24.sy2 C24.fc2 C24.sc2 (by decide +kernel)
theorem C24.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C24.X3 [2, 11, 15, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C24.sy3 C24.fc3 C24.sc3 (by decide +kernel)
theorem C25.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C25.X1 [2, 12, 13, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C25.fin C25.words
theorem C25.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C25.X2 [2, 12, 13, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C25.sy2 C25.fc2 C25.sc2 (by decide +kernel)
theorem C25.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C25.X3 [2, 12, 13, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C25.sy3 C25.fc3 C25.sc3 (by decide +kernel)
theorem C26.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C26.X1 [2, 13, 11, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C26.fin C26.words
theorem C26.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C26.X2 [2, 13, 11, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C26.sy2 C26.fc2 C26.sc2 (by decide +kernel)
theorem C26.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C26.X3 [2, 13, 11, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C26.sy3 C26.fc3 C26.sc3 (by decide +kernel)
theorem C27.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C27.X1 [2, 14, 9, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C27.fin C27.words
theorem C27.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C27.X2 [2, 14, 9, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C27.sy2 C27.fc2 C27.sc2 (by decide +kernel)
theorem C27.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C27.X3 [2, 14, 9, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C27.sy3 C27.fc3 C27.sc3 (by decide +kernel)
theorem C32.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C32.X1 [3, 6, 22, 0] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C32.fin C32.words
theorem C32.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C32.X2 [3, 6, 22, 0] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C32.sy2 C32.fc2 C32.sc2 (by decide +kernel)
theorem C32.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C32.X3 [3, 6, 22, 0] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C32.sy3 C32.fc3 C32.sc3 (by decide +kernel)
theorem C33.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C33.X1 [3, 7, 20, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C33.fin C33.words
theorem C33.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C33.X2 [3, 7, 20, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C33.sy2 C33.fc2 C33.sc2 (by decide +kernel)
theorem C33.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C33.X3 [3, 7, 20, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C33.sy3 C33.fc3 C33.sc3 (by decide +kernel)
theorem C34.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C34.X1 [3, 8, 18, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C34.fin C34.words
theorem C34.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C34.X2 [3, 8, 18, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C34.sy2 C34.fc2 C34.sc2 (by decide +kernel)
theorem C34.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C34.X3 [3, 8, 18, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C34.sy3 C34.fc3 C34.sc3 (by decide +kernel)
theorem C35.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C35.X1 [3, 9, 16, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C35.fin C35.words
theorem C35.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C35.X2 [3, 9, 16, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C35.sy2 C35.fc2 C35.sc2 (by decide +kernel)
theorem C35.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C35.X3 [3, 9, 16, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C35.sy3 C35.fc3 C35.sc3 (by decide +kernel)
theorem C36.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C36.X1 [3, 10, 14, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C36.fin C36.words
theorem C36.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C36.X2 [3, 10, 14, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C36.sy2 C36.fc2 C36.sc2 (by decide +kernel)
theorem C36.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C36.X3 [3, 10, 14, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C36.sy3 C36.fc3 C36.sc3 (by decide +kernel)
theorem C37.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C37.X1 [3, 11, 12, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C37.fin C37.words
theorem C37.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C37.X2 [3, 11, 12, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C37.sy2 C37.fc2 C37.sc2 (by decide +kernel)
theorem C37.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C37.X3 [3, 11, 12, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C37.sy3 C37.fc3 C37.sc3 (by decide +kernel)
theorem C38.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C38.X1 [3, 12, 10, 6] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C38.fin C38.words
theorem C38.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C38.X2 [3, 12, 10, 6] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C38.sy2 C38.fc2 C38.sc2 (by decide +kernel)
theorem C38.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C38.X3 [3, 12, 10, 6] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C38.sy3 C38.fc3 C38.sc3 (by decide +kernel)
theorem C45.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C45.X1 [4, 5, 21, 1] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C45.fin C45.words
theorem C45.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C45.X2 [4, 5, 21, 1] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C45.sy2 C45.fc2 C45.sc2 (by decide +kernel)
theorem C45.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C45.X3 [4, 5, 21, 1] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C45.sy3 C45.fc3 C45.sc3 (by decide +kernel)
theorem C46.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C46.X1 [4, 6, 19, 2] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C46.fin C46.words
theorem C46.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C46.X2 [4, 6, 19, 2] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C46.sy2 C46.fc2 C46.sc2 (by decide +kernel)
theorem C46.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C46.X3 [4, 6, 19, 2] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C46.sy3 C46.fc3 C46.sc3 (by decide +kernel)
theorem C47.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C47.X1 [4, 7, 17, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C47.fin C47.words
theorem C47.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C47.X2 [4, 7, 17, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C47.sy2 C47.fc2 C47.sc2 (by decide +kernel)
theorem C47.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C47.X3 [4, 7, 17, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C47.sy3 C47.fc3 C47.sc3 (by decide +kernel)
theorem C48.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C48.X1 [4, 8, 15, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C48.fin C48.words
theorem C48.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C48.X2 [4, 8, 15, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C48.sy2 C48.fc2 C48.sc2 (by decide +kernel)
theorem C48.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C48.X3 [4, 8, 15, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C48.sy3 C48.fc3 C48.sc3 (by decide +kernel)
theorem C49.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C49.X1 [4, 9, 13, 5] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C49.fin C49.words
theorem C49.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C49.X2 [4, 9, 13, 5] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C49.sy2 C49.fc2 C49.sc2 (by decide +kernel)
theorem C49.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C49.X3 [4, 9, 13, 5] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C49.sy3 C49.fc3 C49.sc3 (by decide +kernel)
theorem C59.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C59.X1 [5, 5, 18, 3] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C59.fin C59.words
theorem C59.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C59.X2 [5, 5, 18, 3] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C59.sy2 C59.fc2 C59.sc2 (by decide +kernel)
theorem C59.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C59.X3 [5, 5, 18, 3] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C59.sy3 C59.fc3 C59.sc3 (by decide +kernel)
theorem C60.s1 : StarsP (Tammes.Star.Geo (nv := 31) c0) C60.X1 [5, 6, 16, 4] := Tammes.Star.slack c0_lt_one rowsF rowsG (by norm_num) C60.fin C60.words
theorem C60.s2 : StarsP (Tammes.Star.Geo (nv := 31) c0) C60.X2 [5, 6, 16, 4] :=
  starsP_of4 prices2 (W := Opp.V) (by decide +kernel) C60.sy2 C60.fc2 C60.sc2 (by decide +kernel)
theorem C60.s3 : StarsP (Tammes.Star.Geo (nv := 31) c0) C60.X3 [5, 6, 16, 4] :=
  starsP_of4 prices3 (W := W3) (by decide +kernel) C60.sy3 C60.fc3 C60.sc3 (by decide +kernel)
end StarJ

/-- the classes that are searched -/
def searched : List (List ℕ) := [[0, 12, 19, 0], [0, 13, 17, 1], [0, 14, 15, 2], [0, 15, 13, 3], [0, 16, 11, 4], [0, 17, 9, 5], [1, 10, 20, 0], [1, 11, 18, 1], [1, 12, 16, 2], [1, 13, 14, 3], [1, 14, 12, 4], [1, 15, 10, 5], [1, 16, 8, 6], [2, 8, 21, 0], [2, 9, 19, 1], [2, 10, 17, 2], [2, 11, 15, 3], [2, 12, 13, 4], [2, 13, 11, 5], [2, 14, 9, 6], [3, 6, 22, 0], [3, 7, 20, 1], [3, 8, 18, 2], [3, 9, 16, 3], [3, 10, 14, 4], [3, 11, 12, 5], [3, 12, 10, 6], [4, 5, 21, 1], [4, 6, 19, 2], [4, 7, 17, 3], [4, 8, 15, 4], [4, 9, 13, 5], [5, 5, 18, 3], [5, 6, 16, 4]]
/-- the classes that the prices of the stars exclude -/
def rest : List (List ℕ) := [[0, 18, 7, 6], [0, 19, 5, 7], [0, 20, 3, 8], [0, 21, 1, 9], [1, 17, 6, 7], [1, 18, 4, 8], [1, 19, 2, 9], [1, 20, 0, 10], [2, 15, 7, 7], [2, 16, 5, 8], [2, 17, 3, 9], [2, 18, 1, 10], [3, 13, 8, 7], [3, 14, 6, 8], [3, 15, 4, 9], [3, 16, 2, 10], [3, 17, 0, 11], [4, 4, 23, 0], [4, 10, 11, 6], [4, 11, 9, 7], [4, 12, 7, 8], [4, 13, 5, 9], [4, 14, 3, 10], [4, 15, 1, 11], [5, 2, 24, 0], [5, 3, 22, 1], [5, 4, 20, 2], [5, 7, 14, 5], [5, 8, 12, 6], [5, 9, 10, 7], [5, 10, 8, 8], [5, 11, 6, 9], [5, 12, 4, 10], [5, 13, 2, 11], [5, 14, 0, 12], [6, 0, 25, 0], [6, 1, 23, 1], [6, 2, 21, 2], [6, 3, 19, 3], [6, 4, 17, 4], [6, 5, 15, 5], [6, 6, 13, 6], [6, 7, 11, 7], [6, 8, 9, 8], [6, 9, 7, 9], [6, 10, 5, 10], [6, 11, 3, 11], [6, 12, 1, 12], [7, 0, 22, 2], [7, 1, 20, 3], [7, 2, 18, 4], [7, 3, 16, 5], [7, 4, 14, 6], [7, 5, 12, 7], [7, 6, 10, 8], [7, 7, 8, 9], [7, 8, 6, 10], [7, 9, 4, 11], [7, 10, 2, 12], [7, 11, 0, 13], [8, 0, 19, 4], [8, 1, 17, 5], [8, 2, 15, 6], [8, 3, 13, 7], [8, 4, 11, 8], [8, 5, 9, 9], [8, 6, 7, 10], [8, 7, 5, 11], [8, 8, 3, 12], [8, 9, 1, 13], [9, 0, 16, 6], [9, 1, 14, 7], [9, 2, 12, 8], [9, 3, 10, 9], [9, 4, 8, 10], [9, 5, 6, 11], [9, 6, 4, 12], [9, 7, 2, 13], [9, 8, 0, 14], [10, 0, 13, 8], [10, 1, 11, 9], [10, 2, 9, 10], [10, 3, 7, 11], [10, 4, 5, 12], [10, 5, 3, 13], [10, 6, 1, 14], [11, 0, 10, 10], [11, 1, 8, 11], [11, 2, 6, 12], [11, 3, 4, 13], [11, 4, 2, 14], [11, 5, 0, 15], [12, 0, 7, 12], [12, 1, 5, 13], [12, 2, 3, 14], [12, 3, 1, 15], [13, 0, 4, 14], [13, 1, 2, 15], [13, 2, 0, 16], [14, 0, 1, 16]]

theorem classes_all : ∀ a b c d, a + b + c + d = 31 → 2 * a + b = 12 + d → [a, b, c, d] ∈ searched ++ rest := by
  intro a b c d h1 h2
  have ha : a ≤ 14 := by omega
  have hd : d ≤ 16 := by omega
  obtain rfl : b = 12 + d - 2 * a := by omega
  obtain rfl : c = 31 - a - (12 + d - 2 * a) - d := by omega
  interval_cases a <;> interval_cases d <;> first | (exfalso; omega) | decide

/-- the prices of the stars exclude the other classes -/
theorem none : ∀ N ∈ rest, ∀ T : Atlas 31, T.Regular → (∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 7) → Counts T N → Tammes.Star.Geo c0 T → False := by
  intro N hN T r reg n G
  simp only [rest, List.mem_cons, List.not_mem_nil, or_false] at hN
  rcases hN with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C06.fin rfl StarJ.C06.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C07.fin rfl StarJ.C07.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C08.fin rfl StarJ.C08.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C09.fin rfl StarJ.C09.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C17.fin rfl StarJ.C17.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C18.fin rfl StarJ.C18.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C19.fin rfl StarJ.C19.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C20.fin rfl StarJ.C20.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C28.fin rfl StarJ.C28.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C29.fin rfl StarJ.C29.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C30.fin rfl StarJ.C30.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C31.fin rfl StarJ.C31.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C39.fin rfl StarJ.C39.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C40.fin rfl StarJ.C40.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C41.fin rfl StarJ.C41.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C42.fin rfl StarJ.C42.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 289551711) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C44.fin rfl StarJ.C44.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C50.fin rfl StarJ.C50.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C51.fin rfl StarJ.C51.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C52.fin rfl StarJ.C52.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C53.fin rfl StarJ.C53.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsF (B := 6999250304) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 139045620) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C56.fin rfl StarJ.C56.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C57.fin rfl StarJ.C57.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C58.fin rfl StarJ.C58.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C61.fin rfl StarJ.C61.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C62.fin rfl StarJ.C62.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C63.fin rfl StarJ.C63.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C64.fin rfl StarJ.C64.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C65.fin rfl StarJ.C65.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 260617757) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C69.fin rfl StarJ.C69.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C70.fin rfl StarJ.C70.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C71.fin rfl StarJ.C71.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C72.fin rfl StarJ.C72.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C73.fin rfl StarJ.C73.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C74.fin rfl StarJ.C74.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C75.fin rfl StarJ.C75.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C76.fin rfl StarJ.C76.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C77.fin rfl StarJ.C77.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 382189894) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 110111665) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C82.fin rfl StarJ.C82.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C83.fin rfl StarJ.C83.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C84.fin rfl StarJ.C84.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C85.fin rfl StarJ.C85.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C86.fin rfl StarJ.C86.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C87.fin rfl StarJ.C87.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C88.fin rfl StarJ.C88.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 231683803) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C94.fin rfl StarJ.C94.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C95.fin rfl StarJ.C95.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C96.fin rfl StarJ.C96.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C97.fin rfl StarJ.C97.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 353255940) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 81177711) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C104.fin rfl StarJ.C104.words r reg n G
  · exact Tammes.Star.none c0_lt_one StarJ.rowsF StarJ.rowsG (by norm_num) StarJ.C105.fin rfl StarJ.C105.words r reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 202749849) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 52243757) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G
  · exact Tammes.Star.none_sing c0_lt_one StarJ.rowsG (B := 0) (by decide +kernel) reg n G

end N31
end
