import Tammes.TayK
import Tammes.CubStepK
/-! Kernel part of the cubic rows (Init only): all tables of a pass from the centre, the anchor and the box.
Packed numbers: `t` centre, 48 bits for each edge, units 2^-42; `an` anchor, 64 bits, units 2^-56; `pf` one bit for each edge (preferred edges); `Lo`, `Hi` box, 48 bits, units 2^-42.
A chunk `mk o a b c`: a face with the own edge `a`, then its edges `b`, `c` in cyclic order; `o` = the place of the corner opposite to `a` in the face. -/
noncomputable section
namespace Tammes.Cub
open TayK (gram isq cen aux shf ds face faceOk tailOk fok fin col0 col1 col2 sqOk cenOk m7)
inductive Ch | no | mk (o a b c : Nat)
def f6e (x e : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul 64 e)) 18446744073709551615
/-- products of the box or centre in units 2^-56 -/
def f14 (x e : Nat) : Nat := Nat.shiftLeft (fe x e) 14
def gD (t a b c : Nat) : Nat := gram (fe t a) (fe t b) (fe t c)
def qD (t a b c : Nat) : Nat := Nat.div (Nat.pow 2 318) (gD t a b c)
def sD (t a b c : Nat) : Nat := isq (qD t a b c)
def cC (t a b c : Nat) : Nat := cen (fe t a) (fe t b) (fe t c) (sD t a b c) (gD t a b c)
def xC (t a b c : Nat) : Nat := aux (fe t a) (fe t b) (fe t c) (sD t a b c) (gD t a b c)
/-- anchor minus centre, residue modulo 2^768 -/
def dl (t an e : Nat) : Nat := Nat.land (Nat.sub (Nat.add (f6e an e) (Nat.pow 2 768)) (f14 t e)) m7
def cN (t an a b c : Nat) : Nat := shf (cC t a b c) (dl t an a) (dl t an b) (dl t an c)
/-- end of the box minus anchor, plus 2^53 -/
def en (an x e : Nat) : Nat := Nat.sub (Nat.add (f14 x e) 9007199254740992) (f6e an e)
def mx2 (x y : Nat) : Nat := Nat.add x (Nat.sub y x)
/-- the radius about the centre that contains the box and the anchor (which is known up to one unit) -/
def rad (t an Lo Hi e : Nat) : Nat := Nat.add (mx2 (ds (f6e an e) (f14 t e)) (mx2 (ds (f14 Lo e) (f14 t e)) (ds (f14 Hi e) (f14 t e)))) 1
def fC (t an Lo Hi a b c : Nat) : Nat := face (fe t a) (fe t b) (fe t c) (xC t a b c) (xC t b c a) (xC t c a b) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c)
def fcOk (t an Lo Hi a b c : Nat) : Bool := faceOk (fe t a) (fe t b) (fe t c) (xC t a b c) (xC t b c a) (xC t c a b) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c)
def bt (pf e : Nat) : Nat := Nat.land (Nat.shiftRight pf e) 1
/-- the factors for the products of the increments, 8 x 10 fields of 8 bits -/
def FT : Nat := 142717683745992539944298342277301468905202996584243545229364958086218161188757625772484278679762197338886262819300531771585727365981873139583394113763188967082968342839982803810677617167043608
def Fa (pf a b c : Nat) : Nat := Nat.land (Nat.shiftRight FT (Nat.mul 80 (Nat.add (bt pf a) (Nat.add (Nat.mul 2 (bt pf b)) (Nat.mul 4 (bt pf c)))))) 1208925819614629174706175
/-- the three columns of a chunk, own corner first (before the change of the width of the fields) -/
def zc (t an pf Lo Hi a b c j : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (col0 (Fa pf a b c) (cN t an a b c) (xC t a b c) (fC t an Lo Hi a b c) (fe t a) (rad t an Lo Hi a) (en an Lo a) (en an Hi a) (en an Lo b) (en an Hi b) (en an Lo c) (en an Hi c)) (fun j' _ =>
  Nat.rec (motive := fun _ => Nat) (col1 (Fa pf a b c) (cN t an a b c) (xC t a b c) (fC t an Lo Hi a b c) (fe t a) (fe t b) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c) (en an Lo a) (en an Hi a) (en an Lo b) (en an Hi b) (en an Lo c) (en an Hi c))
    (fun _ _ => col2 (Fa pf a b c) (cN t an a b c) (xC t a b c) (fC t an Lo Hi a b c) (fe t a) (fe t c) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c) (en an Lo a) (en an Hi a) (en an Lo b) (en an Hi b) (en an Lo c) (en an Hi c)) j') j
/-- all tests of a chunk; the first one: anchor and box are at most 1/16 away from the centre -/
def ck1 (t an pf Lo Hi : Nat) (x : Ch) : Bool := Ch.rec (motive := fun _ => Bool) true (fun _ a b c =>
  nd (Nat.ble (rad t an Lo Hi a) 4503599627370496) (nd (sqOk (qD t a b c) (sD t a b c)) (nd (cenOk (fe t a) (fe t b) (fe t c) (gD t a b c)) (nd (fcOk t an Lo Hi a b c) (nd (tailOk (xC t a b c) (fC t an Lo Hi a b c) (rad t an Lo Hi a) (rad t an Lo Hi b) (rad t an Lo Hi c))
    (nd (fok (zc t an pf Lo Hi a b c 0)) (nd (fok (zc t an pf Lo Hi a b c 1)) (fok (zc t an pf Lo Hi a b c 2))))))))) x
def ck2 (t an pf Lo Hi : Nat) (l : List Ch) : Bool := List.rec (motive := fun _ => Bool) true (fun x _ ih => nd (ck1 t an pf Lo Hi x) ih) l
def ckC (t an pf Lo Hi : Nat) (ls : List (List Ch)) : Bool := List.rec (motive := fun _ => Bool) true (fun x _ ih => nd (ck2 t an pf Lo Hi x) ih) ls
/-- `r - o` modulo 3 -/
def ro (r o : Nat) : Nat := Nat.mod (Nat.sub (Nat.add r 3) o) 3
def cl (t an pf Lo Hi r : Nat) (x : Ch) : Nat := Ch.rec (motive := fun _ => Nat) 0 (fun o a b c => fin (zc t an pf Lo Hi a b c (ro r o))) x
def cl1 (t an pf Lo Hi r : Nat) (l : List Ch) : List Nat := List.rec (motive := fun _ => List Nat) [] (fun x _ ih => List.cons (cl t an pf Lo Hi r x) ih) l
def cls (t an pf Lo Hi r : Nat) (ls : List (List Ch)) : List (List Nat) := List.rec (motive := fun _ => List (List Nat)) [] (fun x _ ih => List.cons (cl1 t an pf Lo Hi r x) ih) ls
/-- the columns of the corner `r` of all chunks; `w` = bits of a block -/
def Zr (w t an pf Lo Hi : Nat) (ls : List (List Ch)) (r : Nat) : Nat := zz w (cls t an pf Lo Hi r ls)
/-- **a pass** -/
def pas (t an pf Lo Hi h ks ch : Nat) (ls : List (List Ch)) (ms : List (Nat × Nat × Nat × Nat)) (rs : List Nat) : Bool :=
  chk (k0 ks (Zr (Nat.mul 768 h) t an pf Lo Hi ls 0) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 1) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 2))
    (tbs (Zr (Nat.mul 768 h) t an pf Lo Hi ls 0) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 1) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 2) ms) (Nat.mul 2 h) h ch Lo Hi rs 0
/-- an exclusion -/
def exc (t an pf Lo Hi h ks ch : Nat) (ls : List (List Ch)) (ms : List (Nat × Nat × Nat × Nat)) (W : Nat) : Bool :=
  ex (Nat.mul 2 h) h ch (dot (k0 ks (Zr (Nat.mul 768 h) t an pf Lo Hi ls 0) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 1) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 2))
    (tbs (Zr (Nat.mul 768 h) t an pf Lo Hi ls 0) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 1) (Zr (Nat.mul 768 h) t an pf Lo Hi ls 2) ms) W)
end Tammes.Cub
