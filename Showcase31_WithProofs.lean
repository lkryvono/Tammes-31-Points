import Tammes.LeastDistance
import N31.Proof

/-!
# The Tammes problem for 31 points

The Tammes problem asks how `N` points have to be placed on the unit sphere of `ℝ³` so that the
least distance between two of the points is as large as possible. The distance is measured on the
sphere: it is the angle between the position vectors of the two points. This file states its
solution for `N = 31`: there is a best configuration, it is unique up to orthogonal
transformations and relabelling of the points, and its least distance is the angle
`37.7098291437…°` (`tammes_31_points`).

The definitions and the statement are the same as in `Showcase31.lean`. The proof uses the theorem
`N31.tammes31` of the library, which says the same in terms of inner products;
`Tammes.LeastDistance` translates it into angular distances.

This file imports only those parts of Mathlib that the library uses. All of Mathlib and the
modules of the proof for 31 points together would be more files than Linux lets one process map by
default (`vm.max_map_count`).
-/

noncomputable section

namespace Tammes31

/-! ## Configurations and their least distance -/

/-- Three-dimensional Euclidean space. -/
abbrev Point := EuclideanSpace ℝ (Fin 3)

/-- Thirty-one points on the unit sphere. The points have the labels `0, …, 30`, and `Y i` is the
point with the label `i`. -/
def IsConfiguration (Y : Fin 31 → Point) : Prop :=
  ∀ i, ‖Y i‖ = 1

/-- The distance of two points of the unit sphere, measured on the sphere: the angle between the
vectors `x` and `y`, in radians. Here `inner ℝ x y` is the inner product `⟨x, y⟩` of `ℝ³`. -/
def angularDistance (x y : Point) : ℝ :=
  Real.arccos (inner ℝ x y)

/-- The least distance of a configuration: the smallest of the distances of two points with
different labels. (`sInf S` is the greatest lower bound of the set `S` of real numbers. Here `S`
is finite and not empty, so that it is the smallest element of `S`.) -/
def leastDistance (Y : Fin 31 → Point) : ℝ :=
  sInf {d | ∃ i j, i ≠ j ∧ d = angularDistance (Y i) (Y j)}

/-- The points `Y i` and `Y j` touch each other: their distance is the least distance of the
configuration. -/
def IsContact (Y : Fin 31 → Point) (i j : Fin 31) : Prop :=
  angularDistance (Y i) (Y j) = leastDistance Y

/-- `Y` arises from `Z` by an orthogonal transformation and a permutation of the labels. Here
`Point ≃ₗᵢ[ℝ] Point` is the type of the linear isometries of `ℝ³` onto itself, that is, of the
orthogonal transformations, and `Equiv.Perm (Fin 31)` is the type of the permutations of the
labels `0, …, 30`. -/
def Congruent (Y Z : Fin 31 → Point) : Prop :=
  ∃ (U : Point ≃ₗᵢ[ℝ] Point) (σ : Equiv.Perm (Fin 31)),
    ∀ i, Y i = U (Z (σ i))

/-- `Z` is a configuration with the greatest possible least distance, and the configurations with
the same least distance are exactly its congruent copies. -/
def IsUniqueMaximizer (Z : Fin 31 → Point) : Prop :=
  IsConfiguration Z ∧ ∀ Y, IsConfiguration Y →
    leastDistance Y ≤ leastDistance Z ∧ (leastDistance Y = leastDistance Z ↔ Congruent Y Z)

/-- An angle `α`, given in radians, in degrees. -/
def inDegrees (α : ℝ) : ℝ :=
  α * 180 / Real.pi

/-! ## The maximizer in decimals -/

/-- Thirty-one points with explicit decimal coordinates, which approximate the maximizer. The
coordinates are exact rational numbers, not floating-point numbers. Here `!₂[x, y, z]` is the
Euclidean vector with coordinates `(x, y, z)`, and `![x₀, …, x₃₀]` is the family with the entries
`x₀, …, x₃₀`. -/
def X₀ : Fin 31 → Point :=
  ![!₂[ 0.180607312715, -0.057140273666,  0.981894081721],
    !₂[-0.789853184200,  0.572099813660, -0.220983598076],
    !₂[ 0.171917822759,  0.909599860641, -0.378249065749],
    !₂[ 0.738370740468,  0.616600293398, -0.273153304578],
    !₂[-0.784482784062, -0.025378447630,  0.619631096626],
    !₂[ 0.281914580375,  0.550377899555,  0.785880612469],
    !₂[ 0.838881912512, -0.501293461905,  0.212089608213],
    !₂[ 0.250119883142,  0.455317562500, -0.854474084648],
    !₂[ 0.744369603141, -0.050796911197,  0.665832987867],
    !₂[-0.797663530240,  0.030089088338, -0.602351674098],
    !₂[-0.305275153608, -0.936149305365, -0.174446434912],
    !₂[ 0.409516840227, -0.603331819735,  0.684314746930],
    !₂[-0.339657490015,  0.652078996612, -0.677809539365],
    !₂[-0.329951126316, -0.427792364419,  0.841502196781],
    !₂[-0.366417038695, -0.530069916778, -0.764698919236],
    !₂[-0.797843385675, -0.532089645370, -0.283419373411],
    !₂[ 0.278548893271,  0.924823904895,  0.259058408459],
    !₂[-0.320837578055,  0.338863016786,  0.884440560107],
    !₂[-0.262553285833,  0.076641783388, -0.961868914737],
    !₂[-0.999916714613,  0.006608836480,  0.011085446222],
    !₂[-0.326283374184,  0.944729380377,  0.032024327991],
    !₂[-0.117118996693, -0.889273270257,  0.442126895155],
    !₂[ 0.187571999511, -0.800055714322, -0.569848750968],
    !₂[-0.696724585860,  0.582585635448,  0.418531753667],
    !₂[ 0.771695394591,  0.520708099589,  0.365170224675],
    !₂[ 0.283889255592, -0.266152059589, -0.921178577549],
    !₂[-0.699150793058, -0.624192212053,  0.348672125326],
    !₂[ 0.382818903799, -0.923202312454,  0.033870004031],
    !₂[ 0.996198382643,  0.063841912126, -0.059270504270],
    !₂[ 0.746942533647, -0.509121242196, -0.427635840611],
    !₂[ 0.748998578694,  0.095674871493, -0.655627522363]]

/-- The 60 pairs of labels of points that touch each other in the maximizer, each with the smaller
label first. -/
def contacts : List (Fin 31 × Fin 31) :=
  [(0, 5), (0, 8), (0, 13), (0, 17), (1, 12), (1, 19), (1, 20), (1, 23), (2, 3), (2, 12), (2, 16),
   (2, 20), (3, 24), (3, 28), (3, 30), (4, 13), (4, 17), (4, 19), (4, 23), (5, 16), (5, 17),
   (5, 24), (6, 8), (6, 11), (6, 27), (6, 28), (6, 29), (7, 12), (7, 18), (7, 30), (8, 11),
   (8, 24), (9, 15), (9, 18), (9, 19), (10, 15), (10, 21), (10, 22), (11, 21), (12, 18), (13, 21),
   (13, 26), (14, 15), (14, 18), (14, 22), (15, 19), (15, 26), (16, 20), (16, 24), (17, 23),
   (18, 25), (20, 23), (21, 26), (21, 27), (22, 25), (22, 27), (22, 29), (25, 30), (28, 30),
   (29, 30)]

/-! ## Preparations for the proof -/

open Tammes.LeastDistance (degrees_between dist_eq_iff greatest least_congruent least_eq
  mem_list_of_card tableInner)

set_option maxHeartbeats 1000000 in
/-- The table of the library contains the same numbers, as integers with the unit `10⁻¹²`. -/
theorem X₀_eq (i : Fin 31) (k : Fin 3) : X₀ i k = (N31.table i k : ℝ) / 10 ^ 12 := by
  fin_cases i <;> fin_cases k <;> norm_num [X₀, N31.table]

/-- All pairs that are not in the list `contacts` have an inner product in the table that is
clearly smaller than the cosine of the least distance (integers with the unit `10⁻²⁴`). -/
theorem far : ∀ i j : Fin 31, i < j → (i, j) ∉ contacts →
    tableInner N31.table i j + 10 ^ 14 < 791118613298575 * 10 ^ 9 := by
  decide +kernel

/-! ## The main theorem -/

/-- **The Tammes problem for 31 points.** There is a configuration `X` with the following
properties.

* `X` is a configuration of 31 points on the unit sphere. No such configuration has a greater
  least distance, and a configuration `Y` has the same least distance exactly when it arises from
  `X` by an orthogonal transformation and a relabelling of the points.
* Every coordinate `X i k` of `X` agrees with the entry `X₀ i k` of the table up to `10⁻¹¹`. Here
  `i` runs through the labels `0, …, 30` of the points and `k` through the coordinates `0, 1, 2`.
* The least distance is `37.7098291437…` degrees, and its cosine is equal to `0.791118613298675`
  up to `10⁻¹³`.
* Two points of `X` have the least distance exactly when their pair of labels is in the list
  `contacts` of 60 pairs. -/
theorem tammes_31_points :
    ∃ X : Fin 31 → Point,
      IsUniqueMaximizer X ∧
      (∀ i k, |X i k - X₀ i k| < 1 / 10 ^ 11) ∧
      37.7098291437 < inDegrees (leastDistance X) ∧ inDegrees (leastDistance X) < 37.7098291438 ∧
      |Real.cos (leastDistance X) - 0.791118613298675| ≤ 1 / 10 ^ 13 ∧
      ∀ i j, i < j → (IsContact X i j ↔ (i, j) ∈ contacts) := by
  obtain ⟨c, X, lo, hi, sep, coord, card, unique⟩ := N31.tammes31
  -- the pairs with inner product `c` are those of the list
  have mem : ∀ i j, i < j → (inner ℝ (X i) (X j) = c ↔ (i, j) ∈ contacts) := fun i j h =>
    mem_list_of_card sep.1 coord (a := 791118613298575) (by push_cast; exact lo) card far h
  -- the least distance of `X` is `arccos c`
  have least : leastDistance X = Real.arccos c :=
    least_eq sep (a := 0) (b := 5) (by decide) ((mem 0 5 (by decide)).mpr (by decide))
  have h0 : -1 ≤ c := by linarith
  have h1 : c ≤ 1 := by linarith
  have cosine : Real.cos (leastDistance X) = c := by rw [least, Real.cos_arccos h0 h1]
  have degrees := degrees_between (d₁ := 37.7098291437) (d₂ := 37.7098291438)
    (r₁ := 0.6581606789220834) (r₂ := 0.6581606789231196) lo hi
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (by norm_num [Tammes.LeastDistance.cosSum]) (by norm_num [Tammes.LeastDistance.cosSum])
  refine ⟨X, ⟨sep.1, fun Y hY => ?_⟩, fun i k => ?_, ?_, ?_, ?_, fun i j h => ?_⟩
  · exact greatest h0 h1 least unique
      (fun Y _ h => least_congruent h) (a := 0) (b := 5) (by decide) hY
  · rw [X₀_eq]; exact coord i k
  · rw [least]; exact degrees.1
  · rw [least]; exact degrees.2
  · rw [cosine]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [IsContact, least, ← mem i j h]
    exact dist_eq_iff h0 h1 (sep.1 i) (sep.1 j)

end Tammes31

end

#print axioms Tammes31.tammes_31_points
