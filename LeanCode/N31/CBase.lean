import Tammes.GenBlocks
import Tammes.MainGrid
import N31.Base
import N31.CT16
import N31.PT32

/-! # The two tables of the single certificates (worker F, written by work/F/n26/gen26.py) -/

namespace N31
open Tammes Tammes.CertK
theorem gr16 : Grid c0 17 T16.rows := T16.cov.grid (by norm_num)
theorem gr32 : Grid c0 33 T32.rows := T32.cov.grid (by norm_num)
end N31
