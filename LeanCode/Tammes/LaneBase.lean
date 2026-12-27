module

/-! # Many lanes of 32 bits in one number: the operations for the kernel

A lane has 32 bits. A set of labels 1..31 is a lane with the bits of the labels, the bit 0 is free. `O`: 1 in every lane. What the operations do in a lane is
proved in `Tammes/LaneBits.lean`. The numerals are raw literals: the kernel finds a value again only if the term is the same. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option linter.all false
namespace Tammes.Lane
def F : Nat := (nat_lit 0xffffffff)
def LOW : Nat := (nat_lit 0x7fffffff)
local notation:max "sp " O:max i:max X:max => Nat.mul F (Nat.land (Nat.shiftRight X i) O)
local notation:max "no " O:max X:max => Nat.xor (Nat.mul F O) X
/-- lanes with a set that is not empty -/
local notation:max "nz " O:max X:max => Nat.mul F (Nat.land (Nat.shiftRight (Nat.add (Nat.shiftRight X (nat_lit 1)) (Nat.mul LOW O)) (nat_lit 31)) O)
/-- lanes with a value above `c` -/
def gt (O X c : Nat) : Nat := sp O (nat_lit 31) (Nat.add X (Nat.mul (Nat.sub LOW c) O))
/-- lanes with at least two elements -/
def two (O X : Nat) : Nat := sp O (nat_lit 31) (Nat.add (Nat.land (Nat.shiftRight X (nat_lit 1)) (Nat.sub (Nat.add (Nat.shiftRight X (nat_lit 1)) (Nat.mul (nat_lit 0x80000000) O)) O)) (Nat.mul LOW O))
def pat (i : Nat) : Nat := Nat.div F (Nat.succ (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft (nat_lit 1) i)))
def oh1 (O D b i s : Nat) : Nat := Nat.land s (Nat.xor (Nat.mul (pat i) O) (sp O (Nat.add b i) D))
/-- the set of the label in the bits `b .. b + 4`; empty for 0 -/
def oh (O D b : Nat) : Nat := oh1 O D b (nat_lit 4) (oh1 O D b (nat_lit 3) (oh1 O D b (nat_lit 2) (oh1 O D b (nat_lit 1) (oh1 O D b (nat_lit 0) (Nat.mul (nat_lit 0xfffffffe) O)))))
local notation:max "oh1' " O:max Z:max i:max S:max => Nat.land S (Nat.xor (Nat.mul (pat i) O) Z)
def orN (f : Nat → Nat) (n : Nat) : Nat := Nat.rec (nat_lit 0) (fun i s => Nat.lor s (f i)) n
/-- union of the rows `f i`, `i ∈ X` -/
def sel (O : Nat) (f : Nat → Nat) (X n : Nat) : Nat := orN (fun i => Nat.land (f i) (sp O i X)) n
/-- the row `i` is not used in this slot -/
local notation:max "off " U:max i:max => Nat.beq (Nat.land (Nat.shiftRight U i) (nat_lit 1)) (nat_lit 0)
/-- `sel` for `X` with labels in `U` only -/
def selU (U O : Nat) (f : Nat → Nat) (X n : Nat) : Nat := Nat.rec (motive := fun _ => Nat) (nat_lit 0) (fun i s => Bool.rec (motive := fun _ => Nat) (Nat.lor s (Nat.land (f i) (sp O i X))) s (off U i)) n
/-- number of elements -/
def pop3 (O b : Nat) : Nat := let c := Nat.land (Nat.add b (Nat.shiftRight b (nat_lit 4))) (Nat.mul (nat_lit 0x0f0f0f0f) O); let d := Nat.add c (Nat.shiftRight c (nat_lit 8)); Nat.land (Nat.add d (Nat.shiftRight d (nat_lit 16))) (Nat.mul (nat_lit 63) O)
def pop2 (O a : Nat) : Nat := pop3 O (Nat.add (Nat.land a (Nat.mul (nat_lit 0x33333333) O)) (Nat.land (Nat.shiftRight a (nat_lit 2)) (Nat.mul (nat_lit 0x33333333) O)))
def pop (O x : Nat) : Nat := pop2 O (Nat.sub x (Nat.land (Nat.shiftRight x (nat_lit 1)) (Nat.mul (nat_lit 0x55555555) O)))
/-- the elements below that of the singleton `C`, all labels for the empty set -/
def blw (O C : Nat) : Nat := Nat.shiftLeft (Nat.land (Nat.sub (Nat.lor (Nat.shiftRight C (nat_lit 1)) (Nat.mul (nat_lit 0x80000000) O)) O) (Nat.mul LOW O)) (nat_lit 1)

/-! ## Data to lanes. Nothing has to be proved about these numbers. -/
/-- sums over the lanes up to this one -/
def pre (O m M : Nat) : Nat := Nat.land (Nat.rec (motive := fun _ => Nat → Nat) (fun M => M) (fun k ih M => ih (Nat.add M (Nat.shiftLeft M (Nat.shiftLeft (nat_lit 32) k)))) m M) (Nat.mul F O)
/-- a lane keeps its value or takes that of the lane `2 ^ k` places before it -/
local notation:max "mv " O:max C:max k:max X:max => Nat.xor X (Nat.land (Nat.xor X (Nat.shiftLeft X (Nat.shiftLeft (nat_lit 32) k))) (sp O k C))
def net (O C m X : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun k ih X => ih (mv O C k X)) m X
/-- the lane numbers -/
def ids (O m : Nat) : Nat := Nat.sub (pre O m O) O
def ones (n : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.mul (nat_lit 32) n)) (nat_lit 1)) F
/-- the last lane of `M` as a number -/
def top (L M : Nat) : Nat := Nat.shiftRight M (Nat.mul (nat_lit 32) (Nat.pred L))
/-- numbers with the 1-bits of the first `2 ^ k` fields of `a` bits in every block of `2 ^ k` fields of `b` bits, `2 ^ m` fields -/
def msk (a b m k : Nat) : Nat := Nat.rec (Nat.sub (Nat.shiftLeft (nat_lit 1) (Nat.shiftLeft a k)) (nat_lit 1)) (fun i y => Nat.lor y (Nat.shiftLeft y (Nat.shiftLeft (Nat.shiftLeft b k) i))) (Nat.sub m k)
/-- fields of `a` bits become fields of `b` bits; `n = 2 ^ m` fields -/
def spread (a b m X : Nat) : Nat := Nat.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun k ih X => ih (Nat.land (Nat.lor X (Nat.shiftLeft X (Nat.shiftLeft (Nat.sub b a) k))) (msk a b m k))) m X
def swd (d M X : Nat) : Nat := (fun t => Nat.xor (Nat.xor X t) (Nat.shiftLeft t d)) (Nat.land (Nat.xor X (Nat.shiftRight X d)) M)
/-- exchange of the lanes at distance `2 ^ k` -/
def swp (k M X : Nat) : Nat := (fun t => Nat.xor (Nat.xor X t) (Nat.shiftLeft t (Nat.shiftLeft (nat_lit 32) k))) (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft (nat_lit 32) k))) M)
/-- exchange of the bits `p < q` of the numbers of the fields; `2 ^ n` fields of 32 bits -/
def bsw (n X p q : Nat) : Nat := swd (Nat.mul (nat_lit 32) (Nat.sub (Nat.shiftLeft (nat_lit 1) q) (Nat.shiftLeft (nat_lit 1) p)))
  (Nat.land (Nat.shiftLeft (msk (nat_lit 32) (nat_lit 64) (Nat.pred n) p) (Nat.shiftLeft (nat_lit 32) p)) (msk (nat_lit 32) (nat_lit 64) (Nat.pred n) q)) X
/-- the numbers of the fields are turned by 5 bits: from (lane, row) to (row, lane) -/
def turn (n X : Nat) (l : List (Nat × Nat)) : Nat := List.rec (motive := fun _ => Nat → Nat) (fun X => X) (fun a _ ih X => ih (bsw n X a.1 a.2)) l X
/-- the masks of the stages that move the lanes of `sl` down to the lanes 0, 1, .. -/
def ctl (O m C : Nat) : List Nat := (Nat.rec (motive := fun _ => Nat → List Nat) (fun _ => []) (fun j ih C =>
  let k := Nat.sub (Nat.pred m) j
  let d := Nat.shiftLeft (nat_lit 32) k
  let a := sp O k C
  let b := Nat.shiftRight a d
  List.cons b (ih (Nat.lor (Nat.land C (no O (Nat.lor a b))) (Nat.shiftRight (Nat.land C a) d)))) m) C
def down (l : List Nat) (X : Nat) : Nat := List.rec (motive := fun _ => Nat → Nat → Nat) (fun _ X => X) (fun b _ ih k X => ih (Nat.succ k) (Nat.xor X (Nat.land (Nat.xor X (Nat.shiftRight X (Nat.shiftLeft (nat_lit 32) k))) b))) l (nat_lit 0) X

end Tammes.Lane
