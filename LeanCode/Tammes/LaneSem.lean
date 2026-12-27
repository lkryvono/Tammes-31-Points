import Tammes.LaneK
import Tammes.RepUnit

/-! # What the states of the search side by side mean

`Rep`: the numbers of the state of ONE lane describe a partial triangulation (`View`) and its holes. `Weak`: such a state belongs to a part of the triangulation `T`;
`Good`: the numbers of known degrees are exact too. `Sem` collects what the steps and the ends of one lane do with such states; it is the border between the
two halves of the proof: Tammes/LaneC*.lean, LaneD*.lean prove `Sem` for a triangulation, Tammes/LaneA*.lean, LaneB*.lean prove that a list of accepted blocks
and `Sem` contradict each other. -/

noncomputable section
namespace Tammes.Lane
open Tammes.Wide Hull27 Hull27.Atlas Finset
open scoped Classical

variable {nv : ℕ}

/-- The numbers of the state of one lane. -/
structure Rep (s : St) (V : View) (Hs : List (List ℕ)) : Prop where
  n31 : V.n ≤ 31
  u : ∀ x, s.u.testBit x = true ↔ V.id x
  q : ∀ x y, (s.q x).testBit y = true ↔ V.τ x y ≠ 0
  t : ∀ x y, (s.t x).testBit y = true ↔ V.τ y x ≠ 0
  p : ∀ b < 5, ∀ x y, (s.p b y).testBit x = (V.τ x y).testBit b
  g0 : ∀ x, (s.g 0).testBit x = true ↔ 1 ≤ x ∧ x ≤ 31
  g : ∀ k, 1 ≤ k → k ≤ 8 → ∀ x, (s.g k).testBit x = true ↔ V.id x ∧ k ≤ V.kn x
  l : ∀ d < 4, ∀ x, (s.l d).testBit x = true ↔ V.id x ∧ V.lab x = d + 4
  n : ∀ d < 4, s.n d ≤ ((Icc 1 V.n).filter (V.lab · = d + 4)).card
  hu : ∀ j < 5, ∀ x, (s.h j).testBit x = true → V.id x
  h : ∀ j < 5, ∀ H ∈ Hs, (∀ x ∈ H, (s.h j).testBit x = true) ∨ ∀ x ∈ H, ∀ y ∈ H, (s.h j).testBit x = true → (s.h j).testBit y = true → x = y
  c : ∀ x, s.c.testBit x = true ↔ V.id x ∧ x ∉ Hs.flatten

/-- The case: at most 31 labels, the numbers of the vertices of the degrees. -/
structure CasOk (T : Atlas nv) (K : Cas) : Prop where
  all : K.all = 2 ^ (nv + 1) - 2
  nd : ∀ d < 4, K.nd d = num T (d + 4)
  nd31 : ∀ d < 4, K.nd d ≤ 31

/-- The state of one lane belongs to a part of the triangulation; `v0`: the root and its neighbour with the label 2. -/
def Weak (T : Atlas nv) (v0 : Fin nv × Fin nv) (s : St) : Prop :=
  ∃ V φ Hs, Wide.Real T Tammes.Big.W.z0 V 0 (fun _ => False) Hs φ ∧ V.Blank ∧ (∀ x, V.lab x = 0 ∨ 4 ≤ V.lab x ∧ V.lab x ≤ 7) ∧
    (∀ x y, V.τ x y ≠ 0 → V.τ y x ≠ 0 ∨ V.τ (V.τ x y) y ≠ 0 ∨ V.τ x (V.τ x y) ≠ 0) ∧
    (φ 1 = v0.1 ∧ 2 ≤ V.n ∧ φ 2 = v0.2) ∧ Rep s V Hs
/-- every closed label has a known degree -/
def Full (s : St) : Prop := ∀ x, s.c.testBit x = true → (lab s.l).testBit x = true
def Good (T : Atlas nv) (v0 : Fin nv × Fin nv) (s : St) : Prop := Weak T v0 s ∧ ∀ d < 4, s.n d = pop 1 (s.l d)

/-- the set with one label -/
abbrev bt (x : ℕ) : ℕ := 2 ^ x
/-- all bits of a lane for `d' = d`; the kernel functions treat every index above 3 as 3 -/
def onl (d d' : ℕ) : ℕ := if min d' 3 = d then F else 0

/-- The sum of the prices of stars; an entry of the list: centre and first neighbour, place in the list of pairs. `c`: number of the condition. -/
def foldS (K : Cas) (rs : ℕ) (s : St) (D : Tr) (c : ℕ) (l : List (ℕ × ℕ)) (z : Ss) : Ss :=
  l.foldl (fun z e => starC 1 K rs s F (if c.testBit 0 then F else 0) e.1 (ln e.2 D.a) (if c.testBit 1 then ln e.2 D.c else ln e.2 D.b) z 0) z

/-- a set of labels: below `2 ^ 32`, the bit 0 is free -/
def Fr (X : ℕ) : Prop := X < 2 ^ 32 ∧ X.testBit 0 = false
/-- all numbers of a state are clean, also outside the used rows -/
structure Cl (s : St) : Prop where
  q : ∀ i, Fr (s.q i)
  t : ∀ i, Fr (s.t i)
  p : ∀ b i, Fr (s.p b i)
  g : ∀ k, Fr (s.g k)
  l : ∀ d, Fr (s.l d)
  h : ∀ j, Fr (s.h j)
  u : Fr s.u
  c : Fr s.c
  n : ∀ d, s.n d ≤ 32
  g0 : s.g 0 = 0xfffffffe
  row : ∀ i, s.u.testBit i = false → s.q i = 0 ∧ s.t i = 0 ∧ ∀ b, s.p b i = 0

/-- **The border of the two halves of the proof.** `W`, `G`: properties of the state of one lane. Steps with the rows 0 .. 31. -/
structure Sem (R : Rt) (W G : St → Prop) : Prop where
  root : G R.root
  clean : Cl R.root
  all : Fr R.K.all
  nd31 : ∀ d < 4, R.K.nd d ≤ 31
  n32 : R.K.n ≤ 32
  rs : R.rs + 3 < 2 ^ 32
  hm32 : R.hm < 2 ^ 32
  /-- the beginning of a slot -/
  pass : ∀ s, G s → G (Lane.cnt 1 (Lane.pass 1 R.K s s.n))
  weak : ∀ s, G s → W s
  /-- choice of the degree of `x` -/
  deg : ∀ s x, G s → (∃ d < 4, (op 1 R.K s s.n d).testBit x = true) → ∃ d < 4, (op 1 R.K s s.n d).testBit x = true ∧ W (degS 1 s (bt x) (onl d))
  /-- a set of labels with the holes is divided -/
  spl : ∀ s P, P < 2 ^ 32 → G s → two 1 (wayS 1 32 s P F) = 0 → W (splS 1 32 s P F)
  /-- the second pass -/
  fix : ∀ s, W s → W (Lane.pass 1 R.K s s.n)
  /-- no triangle in this slot -/
  cnt : ∀ s, W s → G (Lane.cnt 1 s)
  /-- a triangle at the dart `x y` -/
  tri : ∀ s x y, W s → 1 ≤ x → x < 32 → 1 ≤ y → y < 32 →
    let f := filt F 1 ⟨32, R.K.all, R.K.nd⟩ s (bt x) (bt y)
    f.qx.testBit y = false → f.tx.testBit y = true → f.qy.testBit x = true → f.h.testBit x = true → f.h.testBit y = true →
    ∃ c, 1 ≤ c ∧ c < 32 ∧ f.a.testBit c = true ∧ G (Lane.cnt 1 (Lane.tri F 1 32 s f (bt x) (bt y) (bt c) (2 * x + 64 * y + 2048 * c)))
  /-- the ends -/
  dead : ∀ s, G s → Lane.dead 1 R.K s = 0
  price : ∀ s c l, G s → c < 4 → (foldS R.K R.rs s R.dic c l ⟨0, 0, 0, 0⟩).e = 0 → gt 1 (foldS R.K R.rs s R.dic c l ⟨0, 0, 0, 0⟩).sum (R.bs c) = 0
  test : ∀ s b e, G s → R.T e (recS R.K (hidS 1 (Nat.land b R.hm) s)) (hidS 1 (Nat.land b R.hm) s) = false

/-- the word of the first, of the last path of a block -/
def Blk.fst (B : Blk) : ℕ := get B.d (len B.l + 9)
def Blk.lst (B : Blk) : ℕ := get B.d (len B.l + 10)
/-- **A chain of accepted blocks**: the last path of a block is the first path of the next one; the first path of all has the first choices, the last one the last choices. -/
def Link (R : Rt) (B : Blk) : List Blk → Prop
  | [] => chk R B = true ∧ B.v = 1
  | B' :: Bs => chk R B = true ∧ B.v = 0 ∧ B.lst = B'.fst ∧ Link R B' Bs
def Chain (R : Rt) : List Blk → Prop
  | [] => False
  | B :: Bs => B.w = 1 ∧ Link R B Bs

/-! ## What has to be checked for a root -/
/-- the numbers of the first state: the closed star of the root -/
def rootOk (s : St) (r : List ℕ) (N : ℕ → ℕ) : Bool :=
  let V := stV r N
  let id := fun x => Nat.ble 1 x && Nat.ble x (r.length + 1)
  let hole := 2 ^ (r.length + 2) - 4
  Nat.ble (r.length + 1) 31 && s.c == 2 &&
  (List.range 32).all (fun x => s.u.testBit x == id x && (List.range 9).all (fun k => k == 0 || (s.g k).testBit x == (id x && Nat.ble k (V.kn x))) &&
    (List.range 4).all (fun d => (s.l d).testBit x == (id x && V.lab x == d + 4)) &&
    (List.range 32).all fun y =>
      ((s.q x).testBit y == !(V.τ x y == 0)) && ((s.t x).testBit y == !(V.τ y x == 0)) && (List.range 5).all (fun b => (s.p b y).testBit x == (V.τ x y).testBit b) &&
      (V.τ x y == 0 || !(V.τ y x == 0) || !(V.τ (V.τ x y) y == 0) || !(V.τ x (V.τ x y) == 0))) &&
  (List.range 4).all (fun d => s.n d == pop 1 (s.l d)) && (List.range 5).all fun j => s.h j == hole || s.h j == 0
/-- what has to be checked about the data of a root -/
structure RtOk (nv : ℕ) (C : Tammes.Big.Cls) (J K R : List ℕ → ℕ → Bool) (N r : List ℕ) (Q : Rt) : Prop where
  all : Q.K.all = 2 ^ (nv + 1) - 2
  n32 : Q.K.n ≤ 32
  clean : Cl Q.root
  nd : ∀ d < 4, Q.K.nd d = cn N (d + 4) ∧ cn N (d + 4) ≤ 31
  root : rootOk Q.root r (cn N) = true
  rs : Q.rs = 2 ^ (r.length + 2) - 4
  hm : r.length ≤ 7 ∨ Q.hm.testBit 1 = false
  hm32 : Q.hm < 2 ^ 32
  bs : ∀ c < 4, Q.bs c = 32767 - C.c / 2 ^ (16 * c) % 65536
  dic : ∀ i, pairOk C (ln i Q.dic.a) (ln i Q.dic.b) (ln i Q.dic.c) = true ∨ ln i Q.dic.a = 0 ∧ ln i Q.dic.b = 0 ∧ ln i Q.dic.c = 0
  test : ∀ e w s, Q.T e w s = true → (∃ d, e = .fin d ∧ s.c = s.u ∧ J d w = true) ∨ ∃ d, e = .cut d ∧ Tammes.Big.Rep.mix K R d (Lane.clr w) = true

end Tammes.Lane
