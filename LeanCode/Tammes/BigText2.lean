module

public meta import Tammes.BigText

/-! # Compressed data of the searches with up to 31 labels, second form

`packedC "…"` reads the same strings as `packedB` of Tammes/BigText.lean. Only the numbers of a finished map with colours are written in another way, found by worker E (Tammes/BiggText.lean):
their lowest 64 bits differ from map to map. The kernel finds a stored number by these bits, and with equal bits the test of a map takes two to four times as long.
Not trusted: every theorem about the numerals is checked by the kernel. -/

public meta section
open Lean Elab Command
namespace Tammes.BigText
open Tammes.Text Tammes.WideText

def finishedC (b : ByteArray) (v p : Nat) (old : Array Nat) : Nat × Expr × Array Nat := Id.run do
  let g (i : Nat) : Nat := (b.get! i).toNat
  if g p != 3 then
    -- the first byte: 1 for a mirror image, and four times the third byte of the number of the map (lists with more than 65,536 maps)
    let (q, _) := finishedW b v p
    let mut P := 0
    let mut Q := 0
    for x in [1:v + 1] do
      let y := g (p + 2 + x)
      if y != 0 then
        P := P ||| (8 * y) <<< (8 * x)
        Q := Q ||| (8 * x) <<< (8 * y)
    let e := WideText.finE #[g p % 4, P, Q, num b (p + 1) (p + 3) + (g p / 4) <<< 16]
    return (q, conv e, old)
  let mut c := 0
  for x in [0:v] do c := c ||| (g (p + 1 + x / 4) >>> (2 * (x % 4)) &&& 3) <<< (8 * (x + 1))
  let q := p + 1 + (v + 3) / 4
  let new := old.mapIdx fun i a => a ^^^ g (q + i)
  let mut F := 0
  for y in [2:v + 1] do
    for x in [1:y] do
      let k := (y - 1) * (y - 2) / 2 + (x - 1)
      if new[k / 8]! >>> (k % 8) &&& 1 == 1 then F := F <<< 10 ||| (32 * y + (x - 1))
  -- the kernel finds a stored number by its lowest 64 bits: different for every map (unused bits of the colours; 64 bits below the faces, shifted away by the kernel)
  let e := F % 18446744073709551557
  c := c ||| e % 251 ||| (e % 61) <<< 10 ||| (e % 59) <<< 18
  let F' := mkApp2 (mkConst ``Nat.shiftRight) (mkRawNatLit (F <<< 64 ||| e)) (mkRawNatLit 64)
  let cons (x y : Expr) := mkApp3 (mkConst ``List.cons [0]) natE x y
  return (q + old.size, mkApp (mkConst (endB ++ `fin)) (cons (mkRawNatLit c) (cons F' (mkApp (mkConst ``List.nil [0]) natE))), new)

partial def recordsC (b : ByteArray) (p : Nat) : CommandElabM Unit := do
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
    recordsC b r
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
      let (r', x, g') := finishedC b v r g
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
    recordsC b r
  | _ => throwError "packedC: unknown record at byte {p}"

syntax (name := packedCCmd) "packedC " str : command

@[command_elab packedCCmd] def elabPackedC : CommandElab := fun stx => do
  let some s := stx[1].isStrLit? | throwUnsupportedSyntax
  recordsC (inflate s.toUTF8 {} ByteArray.empty) 0

end Tammes.BigText
