import Tammes.DegCls
import N31.More
import N31.T64

/-! # 31 points: not two vertices of degree 9, not 9 and 8, not three vertices of degree 8

Weights and prices by worker X1; written by work/d/next/two/cls.py (worker D). Labels: degree at most 5 | higher | marked. -/

namespace N31
open Tammes Tammes.CertK Hull27
set_option maxRecDepth 100000
variable {T : Atlas 31} {Y : Fin 31 → V} {R g : Fin 31 → Fin 31 → ℝ}

theorem small64 : small 65 T64.rows = true := by decide +kernel
theorem idx65 : (idx 65).length = lanes 65 := by decide +kernel
theorem grid64 : Grid c0 65 T64.rows := fun f0 f1 f2 M a b c d e f h => Tammes.Grid.Cov.grid T64.cov (by norm_num) f0 f1 f2 M a b c d e f h
theorem rows_hold64 {L : List Row} (h : rowsOK (tbOf 65 T64.rows) L = true) : ∀ r ∈ L, Holds c0 r := rows_sound grid64 (small_sound small64) (tbOf_ok idx65 (small_sound small64)) h

def m98 : TagData := .of [-92, -98, -128, -120] [-6711152, -7150072, -8734816, -8347362] [[0, 0, 5, 0], [0, 0, 14, 14], [0, 0, 0, 8], [0, 0, 0, 0]] [[0, 2, 3, 5], [0, 6, 0, 0], [0, 0, 0, 10], [0, 0, 0, 0]] 0 0
theorem m98_rows : ∀ r ∈ m98.rowsL true, Holds c0 r := rows_hold (by decide +kernel)
theorem m98_num : m98.NumL (6874022) (2546493) 4 9 := by decide +kernel

theorem no98 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) {a b : Fin 31} (ha : (T.nbr a).card = 9) (hb : (T.nbr b).card = 8) : a = b :=
  TagData.no_two m98 (TagData.of_sym ..) c0_lt_one m98_rows m98_num (by decide +kernel) H s deg ha hb

def m99 : TagData := .of [-140, -149, -192, -192] [-10212624, -10871029, -13159694, -13159694] [[0, 0, 6, 6], [0, 0, 21, 21], [0, 0, 7, 7], [0, 0, 0, 7]] [[0, 3, 5, 5], [0, 9, 0, 0], [0, 0, 20, 20], [0, 0, 0, 20]] 0 0
theorem m99_rows : ∀ r ∈ m99.rowsL true, Holds c0 r := rows_hold (by decide +kernel)
theorem m99_num : m99.NumL (10457079) (3871716) 4 9 := by decide +kernel

theorem no99 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 9) {a b : Fin 31} (ha : (T.nbr a).card = 9) (hb : (T.nbr b).card = 9) : a = b :=
  TagData.no_two m99 (TagData.of_sym ..) c0_lt_one m99_rows m99_num (by decide +kernel) H s deg ha hb

def m888 : TagData := .of [-363, -386, -478, 0] [-26484478, -28162542, -33216311, 0] [[0, 0, 5, 0], [0, 0, 55, 0], [0, 0, 90, 0], [0, 0, 0, 0]] [[1, 7, 18, 0], [0, 17, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]] 0 0
theorem m888_rows : ∀ r ∈ m888.rowsL false, Holds c0 r := rows_hold64 (by decide +kernel)
theorem m888_num : m888.NumL (27082042) (10030149) 4 8 := by decide +kernel

theorem no888 (H : IsHull T c0 Y R g) (s : Sep c0 Y) (deg : ∀ v, 4 ≤ (T.nbr v).card ∧ (T.nbr v).card ≤ 8) {a b c : Fin 31} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (ha : (T.nbr a).card = 8) (hb : (T.nbr b).card = 8)
    (hc : (T.nbr c).card = 8) : False :=
  TagData.no_three_big m888 (TagData.of_sym ..) c0_lt_one m888_rows m888_num (by decide +kernel) H s deg ab ac bc ha hb hc

end N31
#print axioms N31.no98
#print axioms N31.no99
#print axioms N31.no888
