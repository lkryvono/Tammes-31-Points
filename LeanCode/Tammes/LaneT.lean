import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Meta.WHNF
import Lean.Meta.Reduce
import Lean.Compiler.NoncomputableAttr
import Tammes.LaneR

/-! # The data of the side-by-side search: numbers from files, the root

`nats NAME "file"` and `ends_file NAME "file"` define lists of numbers and of ends; the kernel only sees the numbers. -/

set_option maxRecDepth 100000
set_option linter.all false
noncomputable section
open Lean Elab Command Meta
def leW (b : ByteArray) (lo hi : Nat) : UInt64 := Id.run do
  let mut v : UInt64 := 0
  for i in [lo:hi] do v := (v <<< 8) ||| (b.get! (lo + hi - 1 - i)).toUInt64
  return v
partial def leV (b : ByteArray) (lo hi : Nat) : Nat :=
  if hi - lo ≤ 8 then (leW b lo hi).toNat
  else let mid := lo + (hi - lo + 1) / 2; ((leV b mid hi) <<< (8 * (mid - lo))) ||| leV b lo mid
elab "nats " n:ident s:str : command => do
  let ns ← getCurrNamespace
  let b ← IO.FS.readBinFile s.getString
  let k := (leW b 0 4).toNat
  let mut off := 4 + 8 * k
  let mut l : Array Expr := #[]
  for i in [0:k] do
    let len := (leW b (4 + 8 * i) (12 + 8 * i)).toNat
    l := l.push (mkRawNatLit (leV b off (off + len))); off := off + len
  let N := mkConst ``Nat
  let e := l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) N a r) (mkApp (mkConst ``List.nil [0]) N)
  liftCoreM <| addDecl <| .defnDecl { name := ns ++ n.getId, levelParams := [], type := mkApp (mkConst ``List [0]) N, value := e, hints := .abbrev, safety := .safe }
elab "ends_file " n:ident s:str : command => do
  let ns ← getCurrNamespace
  let b ← IO.FS.readBinFile s.getString
  let N := mkConst ``Nat
  let nil := mkApp (mkConst ``List.nil [0]) N
  let mut p := 4
  let mut l : Array Expr := #[]
  for _ in [0:(leW b 0 4).toNat] do
    let kd := b.get! p
    let k := (b.get! (p + 1)).toNat
    p := p + 2
    let mut d : Array Expr := #[]
    for _ in [0:k] do
      let len := (leW b p (p + 4)).toNat
      d := d.push (mkRawNatLit (leV b (p + 4) (p + 4 + len)))
      p := p + 4 + len
    if kd == 1 then d := d.set! 1 (mkApp2 (mkConst ``Nat.shiftRight) d[1]! (mkRawNatLit 64))
    let e := d.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) N a r) nil
    l := l.push (mkApp (mkConst (if kd == 0 then `Tammes.Big.End.cut else `Tammes.Big.End.fin)) e)
  let T := mkConst `Tammes.Big.End
  let e := l.foldr (fun a r => mkApp3 (mkConst ``List.cons [0]) T a r) (mkApp (mkConst ``List.nil [0]) T)
  liftCoreM <| addDecl <| .defnDecl { name := ns ++ n.getId, levelParams := [], type := mkApp (mkConst ``List [0]) T, value := e, hints := .abbrev, safety := .safe }

namespace Tammes.Lane
/-- `h`: all sets but the first one are empty -/
def mkRt (n all : Nat) (nd q t p0 p1 p2 p3 p4 g l m : List Nat) (u h c rs hm : Nat) (bs : List Nat) (d : Tr) (T : Tammes.Big.End → Nat → St → Bool) : Rt :=
  ⟨⟨n, all, nth nd⟩, ⟨nth q, nth t, fun b => nth (Nat.rec p0 (fun b _ => Nat.rec p1 (fun b _ => Nat.rec p2 (fun b _ => Nat.rec p3 (fun _ _ => p4) b) b) b) b), nth g, nth l, nth m, u, fun j => Nat.rec h (fun _ _ => 0) j, c⟩,
    rs, hm, nth bs, d, T⟩
/-- the tests of the ends: `J` for finished maps, `K` for cuts and for the rule of the representative -/
def tst (J K : List Nat → Nat → Bool) : Tammes.Big.End → Nat → St → Bool := fun a w s => Tammes.Big.End.rec (fun _ _ _ => false) (fun d => and (Nat.beq s.c s.u) (J d w)) (fun d => K d (Raw.clr w)) a
end Tammes.Lane
