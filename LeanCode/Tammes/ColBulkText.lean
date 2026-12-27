import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Meta.WHNF
import Lean.Meta.Reduce
import Lean.Compiler.NoncomputableAttr
import Tammes.BigText2

/-! # Texts of units with the finished maps in the form of Tammes/ColBulkK.lean

`packedN "…"` reads the same strings as `packedC` (Tammes/BigText2.lean). Only the numbers of a finished map with colours are written in another way:
`[C, F]`, `C` the sum of `4^x` times the colour of the label `x`; `F` the sum of `2^(16 i)` times the place number `i`; the place of a face with the least corner `x` and its dart from `x` to `y` (`x < y`) is
`8192 (x mod 2) + 256 y + 8 (x - x mod 2)`, and the places are increasing (`F` is written as a number with 64 more bits, shifted). `newFin e` makes this form from an expression `End.fin [c, F]` of the old form.

Not trusted: every theorem about these numbers is checked by the kernel. -/

public meta section
open Lean Elab Command
namespace Tammes.BigText
open Tammes.Text Tammes.WideText

/-- the two numbers in the new form -/
def newNums (c F : Nat) : Nat × Nat := Id.run do
  let mut C := 0
  for x in [1:32] do C := C ||| (c >>> (8 * x) &&& 3) <<< (2 * x)
  let mut P : Array Nat := #[]
  let mut F := F
  while F != 0 do
    let k := F % 1024 + 1
    let a := k % 32
    P := P.push (a % 2 * 8192 + 256 * (k / 32) + 8 * (a - a % 2))
    F := F / 1024
  P := P.qsort (· < ·)
  let mut G := 0
  for i in [0:P.size] do G := G ||| P[i]! <<< (16 * i)
  return (C, G)
/-- the value of a numeral, also behind a shift -/
def numE? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal k) => some k
  | .app (.app (.const ``Nat.shiftRight _) a) b => do return (← a.rawNatLit?) >>> (← b.rawNatLit?)
  | _ => none
/-- an end `fin [c, F]` in the new form; every other end stays -/
def newFin (e : Expr) : Expr :=
  if e.isAppOfArity (endB ++ `fin) 1 then
    let d := e.appArg!
    if d.isAppOfArity ``List.cons 3 && d.appArg!.isAppOfArity ``List.cons 3 && d.appArg!.appArg!.isAppOf ``List.nil then
      match numE? (d.getArg! 1), numE? (d.appArg!.getArg! 1) with
      | some c, some F =>
        let (C, G) := newNums c F
        -- the kernel finds a stored number by its lowest 64 bits: different for every map
        mkApp e.appFn! (listE natE #[mkRawNatLit C, mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit (G <<< 64 ||| G % 18446744073709551557)) (mkRawNatLit 64)])
      | _, _ => e
    else e
  else e
def finishedN (b : ByteArray) (v p : Nat) (old : Array Nat) : Nat × Expr × Array Nat := let (q, e, g) := finishedC b v p old; (q, newFin e, g)

partial def recordsN (b : ByteArray) (p : Nat) : CommandElabM Unit := do
  if p ≥ b.size then return
  let l := (b.get! (p + 1)).toNat
  let nm := String.fromUTF8! (b.extract (p + 2) (p + 2 + l))
  let q := p + 2 + l
  let ns ← getCurrNamespace
  match (b.get! p).toNat with
  | 87 =>
    let n := num b q (q + 2)
    let r := q + 2 + n
    store natE ("w" ++ nm) (mkRawNatLit (num b (q + 2) r))
    store natE ("b" ++ nm) (mkRawNatLit (num b r (r + 8)))
    let mut hs := #[]
    let mut r := r + 9
    for _ in [0:(b.get! (r - 1)).toNat] do
      let k := (b.get! r).toNat
      hs := hs.push (num b (r + 1) (r + 1 + k))
      r := r + 1 + k
    store (mkApp (mkConst ``List [0]) natE) ("h" ++ nm) (natsE hs)
    recordsN b r
  | 90 =>
    let v := (b.get! q).toNat
    let q := q + 1
    let per := num b q (q + 2)
    let e := num b (q + 2) (q + 4)
    let mut E := #[]
    let mut r := q + 4
    for _ in [0:e] do
      let m := s!"{num b r (r + 2)}_{num b (r + 2) (r + 4)}"
      let c (x : String) := mkConst (ns ++ Name.mkSimple (x ++ m))
      E := E.push (mkApp3 (mkConst (endB ++ `st)) (c "w") (c "b") (c "h"))
      r := r + 4
    let c := num b r (r + 2)
    let f := num b (r + 2) (r + 6)
    let t := num b (r + 6) (r + 10)
    let (r', S) := tokensB b per t (r + 10) (e + c) e 0 0 0 #[]
    r := r'
    let mut g := Array.replicate ((v * (v - 1) / 2 + 7) / 8) 0
    let mut F := #[]
    for _ in [0:f] do
      let (r', x, g') := finishedN b v r g
      F := F.push x
      r := r'
      g := g'
    for _ in [0:c] do
      let k := (b.get! r).toNat
      r := r + 1
      let mut d := #[]
      for _ in [0:k] do
        let l := num b r (r + 2)
        d := d.push (num b (r + 2) (r + 2 + l))
        r := r + 2 + l
      E := E.push (mkApp (mkConst (endB ++ `cut)) (natsE d))
    store (mkApp (mkConst ``List [0]) natE) ("s" ++ nm) (natsE S)
    store (mkApp (mkConst ``List [0]) (mkConst endB)) ("E" ++ nm) (listE (mkConst endB) (E ++ F))
    recordsN b r
  | _ => throwError "packedN: unknown record at byte {p}"

syntax (name := packedNCmd) "packedN " str : command

@[command_elab packedNCmd] def elabPackedN : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  recordsN (inflate s.toUTF8 {} ByteArray.empty) 0

end Tammes.BigText
