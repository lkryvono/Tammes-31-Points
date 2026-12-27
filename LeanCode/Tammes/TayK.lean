/-! # Tables of the cheap rows in the kernel (worker B), Init only

Signed integers are kept as residues modulo a power of 2 (two's complement) or with a bias; only `Nat` operations of the kernel. Units: products of points (`t`, box) 2^-42, anchor 2^-56, coefficients of a centre 2^-58,
tables 2^-50. A coefficient number has 30 fields of 256 bits: field `col + 3 m`, `m` = the ten jets `j0 jx jy jz jxx jxy jxz jyy jyz jzz` divided by 72, `col` = the corner in the own frame.
Every number is a small definition with the same few arguments: the kernel stores the value of a closed term, so nothing is computed twice, and there are no long chains of binders (they cost ten times more).
Proofs: `Tammes/TayCen.lean`, `Tammes/TayPass.lean`. -/
namespace Tammes.TayK

/-- evaluates the number once -/
def fvI {α : Type} (e : Nat) (f : Nat → α) : α := f e
@[implemented_by fvI] def fv {α : Type} (e : Nat) (f : Nat → α) : α := Nat.rec (motive := fun _ => α) (f 0) (fun n _ => f n) (Nat.add e 1)
def ndI (a b : Bool) : Bool := a && b
@[implemented_by ndI] def nd (a b : Bool) : Bool := Bool.rec (motive := fun _ => Bool) false b a
def msk (b : Nat) : Nat := Nat.sub (Nat.pow 2 b) 1
def sl (x n : Nat) : Nat := Nat.shiftLeft x n
/-- the field `i` of `w` bits -/
def fld (w x i : Nat) : Nat := Nat.land (Nat.shiftRight x (Nat.mul w i)) (msk w)
/-- `n` fields of `w` bits with the entry `x` -/
def rep (w n x : Nat) : Nat := Nat.mul x (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul w n)) 1) (Nat.sub (Nat.pow 2 w) 1))

/-! ## Centre: `t = (a, b, c)` in units 2^-42, own edge `a`; residues modulo 2^3072, the three corners have the weights 1, 2^1024, 2^2048 -/
def m3 : Nat := msk 3072
def M3 : Nat := Nat.pow 2 3072
def ml (x y : Nat) : Nat := Nat.land (Nat.mul x y) m3
/-- `-x` -/
def ng (x : Nat) : Nat := Nat.land (Nat.mul x m3) m3
def w1 : Nat := Nat.pow 2 1024
def w2 : Nat := Nat.pow 2 2048
def u : Nat := 4398046511104
def uu : Nat := 19342813113834066795298816

/-- the Gram determinant in units 2^-126 -/
def gram (a b c : Nat) : Nat := Nat.sub (Nat.add (Nat.pow 2 126) (Nat.mul 2 (Nat.mul a (Nat.mul b c)))) (Nat.mul u (Nat.add (Nat.mul a a) (Nat.add (Nat.mul b b) (Nat.mul c c))))
/-- `b c - a` in units 2^-84, residue -/
def alp (a b c : Nat) : Nat := Nat.land (Nat.add (Nat.mul b c) (Nat.mul (Nat.mul u a) m3)) m3
def nwt (x s : Nat) : Nat := Nat.div (Nat.add s (Nat.div x s)) 2
/-- `√x` rounded down (tested in `cenOk`) -/
def isq (x : Nat) : Nat := nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (nwt x (Nat.pow 2 101))))))))))))

def cR (a : Nat) : Nat := Nat.sub (Nat.pow 2 84) (Nat.mul a a)
def cRD (a D : Nat) : Nat := Nat.mul (cR a) D
def cR2 (a : Nat) : Nat := Nat.mul (cR a) (cR a)
def cD2 (D : Nat) : Nat := Nat.mul D D
def cQ (a D : Nat) : Nat := Nat.mul (cR2 a) (cD2 D)
def cR2D (a D : Nat) : Nat := Nat.mul (cR a) (cRD a D)
def cKp (a b c : Nat) : Nat := ng (Nat.land (Nat.add (cR a) (Nat.add (Nat.mul (alp c a b) w1) (Nat.mul (alp b c a) w2))) m3)
def cKx (a b c : Nat) : Nat := Nat.add (Nat.mul 2 a) (ng (Nat.add (Nat.mul b w1) (Nat.mul c w2)))
def cKy (a : Nat) : Nat := Nat.add (Nat.mul u w2) (ng (Nat.mul a w1))
def cKz (a : Nat) : Nat := Nat.add (Nat.mul u w1) (ng (Nat.mul a w2))
def cN (a b c D : Nat) : Nat := Nat.land (Nat.add (Nat.mul (Nat.mul 2 a) D) (ng (ml (alp a b c) (cR a)))) m3
def cf (a s D : Nat) : Nat := Nat.div (sl s 522) (Nat.mul 144 (Nat.mul (cR a) (cQ a D)))

/-- the ten numerators over the common denominator `2 R^3 D^2` -/
def p0 (a b c D : Nat) : Nat := ml (Nat.mul 2 (cKp a b c)) (cQ a D)
def p1 (a b c D : Nat) : Nat := ml (Nat.mul (Nat.mul 2 u) (cRD a D)) (Nat.add (ml (cKx a b c) (cRD a D)) (ml (cKp a b c) (cN a b c D)))
def p2 (a b c D : Nat) : Nat := ml (Nat.mul (Nat.mul 2 u) (cR2D a D)) (Nat.add (ml (cKy a) D) (ng (ml (cKp a b c) (alp b c a))))
def p3 (a b c D : Nat) : Nat := ml (Nat.mul (Nat.mul 2 u) (cR2D a D)) (Nat.add (ml (cKz a) D) (ng (ml (cKp a b c) (alp c a b))))
def p4 (a b c D : Nat) : Nat := ml uu (Nat.add (Nat.mul 2 (cQ a D)) (Nat.add (ml (Nat.mul 2 (cRD a D)) (ml (cKx a b c) (cN a b c D)))
  (ml (cKp a b c) (Nat.add (Nat.mul (Nat.mul 2 (cR a)) (cD2 D)) (Nat.add (Nat.mul (Nat.mul 8 (Nat.mul a a)) (cD2 D)) (Nat.add (Nat.mul u (cR2D a D))
    (Nat.add (ml (Nat.mul 3 (cR2 a)) (ml (alp a b c) (alp a b c))) (ng (ml (Nat.mul (Nat.mul 4 a) (cRD a D)) (alp a b c))))))))))
def p5 (a b c D : Nat) : Nat := ml (Nat.mul 2 uu) (Nat.add (ng (Nat.mul (cQ a D) w1)) (Nat.add (ng (ml (cR2D a D) (ml (cKx a b c) (alp b c a)))) (Nat.add (ml (cRD a D) (ml (cKy a) (cN a b c D)))
  (ml (cKp a b c) (Nat.add (ng (Nat.mul c (cR2D a D))) (Nat.add (ml (Nat.mul 3 (cR2 a)) (ml (alp a b c) (alp b c a))) (ng (ml (Nat.mul (Nat.mul 2 a) (cRD a D)) (alp b c a)))))))))
def p6 (a b c D : Nat) : Nat := ml (Nat.mul 2 uu) (Nat.add (ng (Nat.mul (cQ a D) w2)) (Nat.add (ng (ml (cR2D a D) (ml (cKx a b c) (alp c a b)))) (Nat.add (ml (cRD a D) (ml (cKz a) (cN a b c D)))
  (ml (cKp a b c) (Nat.add (ng (Nat.mul b (cR2D a D))) (Nat.add (ml (Nat.mul 3 (cR2 a)) (ml (alp a b c) (alp c a b))) (ng (ml (Nat.mul (Nat.mul 2 a) (cRD a D)) (alp c a b)))))))))
def p7 (a b c D : Nat) : Nat := ml uu (Nat.add (ng (ml (Nat.mul 2 (cR2D a D)) (ml (cKy a) (alp b c a)))) (ml (cKp a b c) (Nat.add (Nat.mul u (cR2D a D)) (ml (Nat.mul 3 (cR2 a)) (ml (alp b c a) (alp b c a))))))
def p8 (a b c D : Nat) : Nat := ml (Nat.mul 2 uu) (Nat.add (ng (ml (cR2D a D) (Nat.add (ml (cKy a) (alp c a b)) (ml (cKz a) (alp b c a)))))
  (ml (cKp a b c) (Nat.add (ng (Nat.mul a (cR2D a D))) (ml (Nat.mul 3 (cR2 a)) (ml (alp b c a) (alp c a b))))))
def p9 (a b c D : Nat) : Nat := ml uu (Nat.add (ng (ml (Nat.mul 2 (cR2D a D)) (ml (cKz a) (alp c a b)))) (ml (cKp a b c) (Nat.add (Nat.mul u (cR2D a D)) (ml (Nat.mul 3 (cR2 a)) (ml (alp c a b) (alp c a b))))))

/-- numerator times factor, rounded to the nearest, bias 2^79, fields of 1024 bits -/
def rnd (f p : Nat) : Nat := Nat.land (Nat.shiftRight (Nat.land (Nat.add (Nat.mul f p) (rep 1024 3 (Nat.add (Nat.pow 2 639) (Nat.pow 2 559)))) m3) 560) (rep 1024 3 (msk 464))
/-- to fields of 256 bits -/
def rpk (x : Nat) : Nat := Nat.land (Nat.add x (Nat.add (Nat.shiftRight x 768) (Nat.shiftRight x 1536))) (msk 768)
def ap (x y : Nat) : Nat := Nat.add x (sl y 768)

/-- **the coefficients of an own edge**, `s = √(2^318 / D)` -/
def cen (a b c s D : Nat) : Nat :=
  ap (rpk (rnd (cf a s D) (p0 a b c D))) (ap (rpk (rnd (cf a s D) (p1 a b c D))) (ap (rpk (rnd (cf a s D) (p2 a b c D))) (ap (rpk (rnd (cf a s D) (p3 a b c D))) (ap (rpk (rnd (cf a s D) (p4 a b c D)))
    (ap (rpk (rnd (cf a s D) (p5 a b c D))) (ap (rpk (rnd (cf a s D) (p6 a b c D))) (ap (rpk (rnd (cf a s D) (p7 a b c D))) (ap (rpk (rnd (cf a s D) (p8 a b c D))) (rpk (rnd (cf a s D) (p9 a b c D)))))))))))
/-- the centre is not too flat: `1 - a² ≥ 1/4`, and the determinant `D ≥ 1/32` -/
def cenOk (a b c D : Nat) : Bool := nd (Nat.ble (Nat.mul a a) (Nat.mul 3 (Nat.pow 2 82))) (nd (Nat.ble (Nat.mul b b) (Nat.mul 3 (Nat.pow 2 82))) (nd (Nat.ble (Nat.mul c c) (Nat.mul 3 (Nat.pow 2 82))) (Nat.ble (Nat.pow 2 121) D)))
def sqOk (x s : Nat) : Bool := nd (Nat.ble (Nat.mul s s) x) (Nat.blt x (Nat.mul (Nat.add s 1) (Nat.add s 1)))

/-- upper bounds for the tail of an own edge, fields of 128 bits in units 2^-64: `1/R`, `Z0/3`, `|Da|`, `|mu|`, `1/D`; then the `alp` of the two other edges in units 2^-84 with bias 2^85 -/
def aR (a : Nat) : Nat := Nat.add (Nat.div (Nat.pow 2 148) (cR a)) 1
def aD (D : Nat) : Nat := Nat.add (Nat.div (Nat.pow 2 190) D) 1
def al (a b c : Nat) : Nat := Nat.sub (Nat.add (Nat.pow 2 85) (Nat.mul b c)) (Nat.mul u a)
def ds (x y : Nat) : Nat := Nat.add (Nat.sub x y) (Nat.sub y x)
def ax (x y : Nat) : Nat := Nat.add x (sl y 128)
def aux (a b c s D : Nat) : Nat :=
  ax (aR a) (ax (Nat.add (Nat.div (Nat.mul (Nat.add s 1) (Nat.pow 2 52)) (Nat.mul 3 (cR a))) 1) (ax (Nat.add (Nat.shiftRight (Nat.mul (ds (Nat.mul b c) (Nat.mul u a)) (aD D)) 83) 1)
    (ax (Nat.add (Nat.shiftRight (Nat.mul a (aR a)) 41) 1) (ax (aD D) (ax (al b c a) (al c a b))))))

/-! ## Shift to the anchor: `d e f` = anchor - centre in units 2^-56, residues modulo 2^768; result: fields of 256 bits with bias 2^200 -/
def m7 : Nat := msk 768
def mm (x y : Nat) : Nat := Nat.land (Nat.mul x y) m7
def jt (C m : Nat) : Nat := Nat.land (Nat.add (Nat.land (Nat.shiftRight C (Nat.mul 768 m)) m7) (Nat.sub (Nat.pow 2 768) (rep 256 3 (Nat.pow 2 79)))) m7
def v : Nat := 72057594037927936
def up (x : Nat) : Nat := Nat.land (Nat.add x (rep 256 3 (Nat.pow 2 200))) m7
def s0 (C d e f : Nat) : Nat := up (Nat.add (Nat.mul v (Nat.add (Nat.mul v (jt C 0)) (Nat.add (mm (jt C 1) d) (Nat.add (mm (jt C 2) e) (mm (jt C 3) f)))))
  (Nat.add (mm d (Nat.add (mm (jt C 4) d) (Nat.add (mm (jt C 5) e) (mm (jt C 6) f)))) (Nat.add (mm e (Nat.add (mm (jt C 7) e) (mm (jt C 8) f))) (mm f (mm (jt C 9) f)))))
def s1 (C d e f : Nat) : Nat := up (Nat.add (Nat.mul v (jt C 1)) (Nat.add (Nat.mul 2 (mm (jt C 4) d)) (Nat.add (mm (jt C 5) e) (mm (jt C 6) f))))
def s2 (C d e f : Nat) : Nat := up (Nat.add (Nat.mul v (jt C 2)) (Nat.add (mm (jt C 5) d) (Nat.add (Nat.mul 2 (mm (jt C 7) e)) (mm (jt C 8) f))))
def s3 (C d e f : Nat) : Nat := up (Nat.add (Nat.mul v (jt C 3)) (Nat.add (mm (jt C 6) d) (Nat.add (mm (jt C 8) e) (Nat.mul 2 (mm (jt C 9) f)))))
def shf (C d e f : Nat) : Nat := ap (s0 C d e f) (ap (s1 C d e f) (ap (s2 C d e f) (ap (s3 C d e f) (Nat.add (Nat.shiftRight C 3072) (rep 256 18 (Nat.sub (Nat.pow 2 200) (Nat.pow 2 79)))))))

/-! ## Controls: 36 fields of 256 bits, field `s + 4 h + 12 k`; residues modulo 2^9216. `l, h` = ends of the box minus the anchor + 2^53, units 2^-56 -/
def M9 : Nat := Nat.pow 2 9216
def m9 : Nat := msk 9216
def mv (x y : Nat) : Nat := Nat.land (Nat.mul x y) m9
def b1 : Nat := Nat.pow 2 256
def b2 : Nat := Nat.pow 2 512
def b3 : Nat := Nat.pow 2 768
def o : Nat := 9007199254740992
/-- square of a number with bias `o` -/
def sq (l : Nat) : Nat := Nat.sub (Nat.add (Nat.mul l l) (Nat.mul o o)) (Nat.mul (Nat.mul 2 o) l)
/-- product of two numbers with bias `o`, plus `o * (l + h)` -/
def pr (l h : Nat) : Nat := Nat.add (Nat.mul l h) (Nat.mul o o)
/-- `y` in degree 2, times 2; `B` = the step of the fields -/
def y1 (B l h : Nat) : Nat := Nat.land (Nat.add (Nat.add (Nat.mul l (Nat.add 2 B)) (Nat.mul h (Nat.add B (Nat.mul 2 (Nat.mul B B))))) (Nat.mul (Nat.mul (Nat.mul 2 o) (Nat.add 1 (Nat.add B (Nat.mul B B)))) m9)) m9
def y2 (B l h : Nat) : Nat := Nat.land (Nat.add (Nat.add (sq l) (Nat.add (Nat.mul (pr l h) B) (Nat.mul (sq h) (Nat.mul B B)))) (Nat.mul (Nat.mul (Nat.mul o (Nat.add l h)) B) m9)) m9
/-- `x, x²` in degree 3, times 3, and `x³` -/
def x1 (l h : Nat) : Nat := Nat.land (Nat.add (Nat.add (Nat.mul l (Nat.add 3 (Nat.add (Nat.mul 2 b1) b2))) (Nat.mul h (Nat.add b1 (Nat.add (Nat.mul 2 b2) (Nat.mul 3 b3)))))
  (Nat.mul (Nat.mul (Nat.mul 3 o) (Nat.add 1 (Nat.add b1 (Nat.add b2 b3)))) m9)) m9
def x2 (l h : Nat) : Nat := Nat.land (Nat.add (Nat.add (Nat.mul (sq l) (Nat.add 3 b1)) (Nat.add (Nat.mul (Nat.mul 2 (pr l h)) (Nat.add b1 b2)) (Nat.mul (sq h) (Nat.add b2 (Nat.mul 3 b3)))))
  (Nat.mul (Nat.mul (Nat.mul 2 (Nat.mul o (Nat.add l h))) (Nat.add b1 b2)) m9)) m9
def x3p (l h : Nat) : Nat := Nat.add (sq l) (Nat.mul (sq h) b2)
def x3 (l h : Nat) : Nat := Nat.land (Nat.add (Nat.mul (x3p l h) (Nat.add l (Nat.mul h b1))) (Nat.mul (Nat.mul (Nat.mul o (x3p l h)) (Nat.add 1 b1)) m9)) m9
/-- the same number in three fields at the distance `B`, `C` -/
def o1 : Nat := rep 1024 3 1
def o2 : Nat := rep 3072 3 1
def sB : Nat := Nat.pow 2 1024
def sC : Nat := Nat.pow 2 3072
def x1h (l h : Nat) : Nat := mv (x1 l h) o1
def x2h (l h : Nat) : Nat := mv (x2 l h) o1
def y1k (l h : Nat) : Nat := mv (y1 sB l h) o2

/-- the ten products of controls with their factors (fields of 8 bits of `F`), and their sum times 2^200 -/
def t0 (F l h : Nat) : Nat := Nat.mul (fld 8 F 0) (mv (x1h l h) o2)
def t1 (F l h : Nat) : Nat := Nat.mul (fld 8 F 1) (mv (x2h l h) o2)
def t2 (F l h l' h' : Nat) : Nat := Nat.mul (fld 8 F 2) (mv (x1 l h) (y1k l' h'))
def t3 (F l h l' h' : Nat) : Nat := Nat.mul (fld 8 F 3) (mv (x1h l h) (y1 sC l' h'))
def t4 (F l h : Nat) : Nat := Nat.mul (fld 8 F 4) (mv (mv (x3 l h) o1) o2)
def t5 (F l h l' h' : Nat) : Nat := Nat.mul (fld 8 F 5) (mv (x2 l h) (y1k l' h'))
def t6 (F l h l' h' : Nat) : Nat := Nat.mul (fld 8 F 6) (mv (x2h l h) (y1 sC l' h'))
def t7 (F l h l' h' : Nat) : Nat := Nat.mul (fld 8 F 7) (mv (x1 l h) (mv (y2 sB l' h') o2))
def t8 (F l h l' h' l'' h'' : Nat) : Nat := Nat.mul (fld 8 F 8) (mv (x1 l h) (mv (y1 sB l' h') (y1 sC l'' h'')))
def t9 (F l h l' h' : Nat) : Nat := Nat.mul (fld 8 F 9) (mv (x1h l h) (y2 sC l' h'))
def tT (F l h l' h' l'' h'' : Nat) : Nat := sl (Nat.add (t0 F l h) (Nat.add (t1 F l h) (Nat.add (t2 F l h l' h') (Nat.add (t3 F l h l'' h'') (Nat.add (t4 F l h) (Nat.add (t5 F l h l' h')
  (Nat.add (t6 F l h l'' h'') (Nat.add (t7 F l h l' h') (Nat.add (t8 F l h l' h' l'' h'') (t9 F l h l'' h'')))))))))) 200
/-- bias of a field before rounding -/
def bi : Nat := Nat.add (Nat.pow 2 255) (Nat.add (Nat.pow 2 225) (Nat.pow 2 175))
/-- one column of controls; `c` = the coefficients at the anchor -/
def ctl (F c q l h l' h' l'' h'' : Nat) : Nat :=
  Nat.land (Nat.add (Nat.sub (Nat.add (Nat.mul (Nat.pow 2 220) M9) (rep 256 36 bi)) (tT F l h l' h' l'' h''))
    (Nat.add (Nat.mul (fld 256 c q) (t0 F l h)) (Nat.add (Nat.mul (fld 256 c (Nat.add 3 q)) (t1 F l h)) (Nat.add (Nat.mul (fld 256 c (Nat.add 6 q)) (t2 F l h l' h'))
    (Nat.add (Nat.mul (fld 256 c (Nat.add 9 q)) (t3 F l h l'' h'')) (Nat.add (Nat.mul (fld 256 c (Nat.add 12 q)) (t4 F l h)) (Nat.add (Nat.mul (fld 256 c (Nat.add 15 q)) (t5 F l h l' h'))
    (Nat.add (Nat.mul (fld 256 c (Nat.add 18 q)) (t6 F l h l'' h'')) (Nat.add (Nat.mul (fld 256 c (Nat.add 21 q)) (t7 F l h l' h')) (Nat.add (Nat.mul (fld 256 c (Nat.add 24 q)) (t8 F l h l' h' l'' h''))
      (Nat.mul (fld 256 c (Nat.add 27 q)) (t9 F l h l'' h'')))))))))))) m9

/-! ## From 64 fields of 256 bits to 64 fields of 96 bits -/
/-- blocks of `96 j` bits at the distance `256 j` become pairs -/
def cE (j n : Nat) : Nat := rep (Nat.mul 512 j) n (msk (Nat.mul 96 j))
def cmp (j n x : Nat) : Nat := Nat.add (Nat.land x (cE j n)) (Nat.land (Nat.shiftRight x (Nat.mul 160 j)) (sl (cE j n) (Nat.mul 96 j)))
def rd (z : Nat) : Nat := Nat.land (Nat.shiftRight z 176) (rep 256 64 (msk 80))
/-- the rounded numbers are below 2^49 -/
def fok (z : Nat) : Bool := Nat.beq (Nat.land (rd z) (rep 256 64 (Nat.sub (msk 80) (msk 50)))) (rep 256 64 (Nat.pow 2 79))
def fin (z : Nat) : Nat := cmp 32 1 (cmp 16 2 (cmp 8 4 (cmp 4 8 (cmp 2 16 (cmp 1 32 (Nat.land (rd z) (rep 256 64 (msk 50))))))))

/-! ## Tail -/
def mu (x y : Nat) : Nat := Nat.add (Nat.shiftRight (Nat.mul x y) 64) 1
def one : Nat := 18446744073709551616
/-- `x y / 2^n` rounded up -/
def us (x n : Nat) : Nat := Nat.add (Nat.shiftRight x n) 1
/-- the parts `q1 q2 q3` of a face; `a b c` centre, `x y z` = `aux` of the three edges, `X Y Z` radii in units 2^-56 -/
def f1 (x y z X Y Z : Nat) : Nat := us (Nat.add (Nat.mul (fld 128 x 2) X) (Nat.add (Nat.mul (fld 128 y 2) Y) (Nat.mul (fld 128 z 2) Z))) 56
def f2 (a b c x X Y Z : Nat) : Nat := us (Nat.mul (fld 128 x 4) (Nat.add (Nat.mul 2 (Nat.add (Nat.mul a (Nat.mul Y Z)) (Nat.add (Nat.mul b (Nat.mul Z X)) (Nat.mul c (Nat.mul X Y)))))
    (sl (Nat.add (Nat.mul X X) (Nat.add (Nat.mul Y Y) (Nat.mul Z Z))) 42))) 154
def f3 (x X Y Z : Nat) : Nat := us (Nat.mul (fld 128 x 4) (Nat.mul 2 (Nat.mul X (Nat.mul Y Z)))) 168
/-- the third remainder of `1/√(1 - q)`, times 256 -/
def fh (q : Nat) : Nat := mu (mu q (mu q q)) (Nat.add (Nat.mul 80 one) (Nat.add (Nat.mul 70 q) (Nat.mul 63 (mu (mu q q) (Nat.add (Nat.div (Nat.mul one one) (Nat.sub one q)) 1)))))
/-- three numbers of 128 bits: `q1/2`, `G - 1 - q1/2`, `G - 1 - q1/2 - q2/2 - 3 q1²/8` -/
def fac (q1 q2 q3 : Nat) : Nat := ax (us q1 1) (ax (us (Nat.add (Nat.mul 128 (Nat.add q2 q3)) (Nat.add (Nat.mul 96 (mu (Nat.add q1 (Nat.add q2 q3)) (Nat.add q1 (Nat.add q2 q3)))) (fh (Nat.add q1 (Nat.add q2 q3))))) 8)
    (us (Nat.add (Nat.mul 128 q3) (Nat.add (Nat.mul 96 (mu (Nat.add q2 q3) (Nat.add q1 (Nat.add q1 (Nat.add q2 q3))))) (fh (Nat.add q1 (Nat.add q2 q3))))) 8))
def face (a b c x y z X Y Z : Nat) : Nat := fac (f1 x y z X Y Z) (f2 a b c x X Y Z) (f3 x X Y Z)
/-- `q1 + q2 + q3 ≤ 3/4` -/
def faceOk (a b c x y z X Y Z : Nat) : Bool := Nat.ble (Nat.add (f1 x y z X Y Z) (Nat.add (f2 a b c x X Y Z) (f3 x X Y Z))) 13835058055282163712

/-- own edge: `U = |mu| X`, `V = X²/R`, `P = U + V`, `r = 1/(1 - P)` -/
def gU (x X : Nat) : Nat := us (Nat.mul (fld 128 x 3) X) 56
def gV (x X : Nat) : Nat := us (Nat.mul (fld 128 x 0) (Nat.mul X X)) 112
def gP (x X : Nat) : Nat := Nat.add (gU x X) (gV x X)
def gr (x X : Nat) : Nat := Nat.add (Nat.div (Nat.mul one one) (Nat.sub one (gP x X))) 1
def gg (f : Nat) : Nat := Nat.add (fld 128 f 0) (fld 128 f 1)
/-- `T2, T1, T0`, divided by 3; `f` = `face` -/
def e2 (x f X : Nat) : Nat := mu (fld 128 x 1) (Nat.add (mu (mu (gP x X) (gr x X)) (Nat.add one (gg f))) (gg f))
def e1 (x f X : Nat) : Nat := mu (fld 128 x 1) (Nat.add (mu (Nat.add (gV x X) (mu (gP x X) (mu (gP x X) (gr x X)))) (Nat.add one (gg f))) (Nat.add (mu (gU x X) (gg f)) (fld 128 f 1)))
def e0 (x f X : Nat) : Nat := mu (fld 128 x 1) (Nat.add (mu (Nat.add (mu (gP x X) (mu (gP x X) (mu (gP x X) (gr x X)))) (Nat.add (Nat.mul 2 (mu (gU x X) (gV x X))) (mu (gV x X) (gV x X)))) (Nat.add one (gg f)))
  (Nat.add (mu (Nat.add (gV x X) (mu (gU x X) (gU x X))) (gg f)) (Nat.add (mu (gU x X) (fld 128 f 1)) (fld 128 f 2))))
def g1 (x f X W : Nat) : Nat := us (Nat.mul (e1 x f X) W) 56
def g2 (x f X W : Nat) : Nat := us (Nat.mul (e2 x f X) (Nat.mul X W)) 112
/-- `P ≤ 1/2`, and the sizes of the tail -/
def tailOk (x f X Y Z : Nat) : Bool := nd (Nat.ble (gP x X) 9223372036854775808)
  (Nat.ble (Nat.add (e0 x f X) (Nat.add (g1 x f X X) (Nat.add (g1 x f X Y) (Nat.add (g1 x f X Z) (Nat.add (g2 x f X X) (Nat.add (g2 x f X Y) (g2 x f X Z))))))) (Nat.pow 2 72))

/-- test of an edge: the radius `X` is at most `1/8`, the ends of the box minus the anchor (bias 2^53) are inside `(-1/8, 1/8]` -/
def boxOk (X l h : Nat) : Bool := nd (Nat.ble X o) (nd (Nat.ble 1 l) (nd (Nat.ble 1 h) (nd (Nat.ble l 18014398509481984) (Nat.ble h 18014398509481984))))
/-- distances to the anchor at the four own controls, times 3 * 2^22 -/
def dd (l h : Nat) : Nat := sl (Nat.add (Nat.mul 3 (ds l o)) (Nat.add (sl (Nat.add (Nat.mul 2 (ds l o)) (ds h o)) 256) (Nat.add (sl (Nat.add (ds l o) (Nat.mul 2 (ds h o))) 512) (sl (Nat.mul 3 (ds h o)) 768)))) 22
/-- the 28 tail fields of a column: `p - n` times the distances -/
def tl (p n l h : Nat) : Nat := Nat.sub (Nat.add (Nat.mul p (dd l h)) (rep 256 28 bi)) (Nat.mul n (dd l h))
def gu (x f X : Nat) : Nat := sl (Nat.mul (g1 x f X X) u) 1024
def n0 (x f X : Nat) : Nat := Nat.mul (e0 x f X) (Nat.pow 2 85)
/-- `a` own centre, `b c` the others -/
def k0 (a x f X l h : Nat) : Nat := tl (Nat.add (Nat.mul (e0 x f X) (cR a)) (Nat.add (Nat.mul (gu x f X) (Nat.mul 2 a)) (sl (g2 x f X X) 4180))) 0 l h
def k1 (a b x f X Y Z l h : Nat) : Nat := tl (Nat.add (Nat.mul (e0 x f X) (fld 128 x 6)) (Nat.add (sl (g1 x f X Z) 3156) (sl (g2 x f X Y) 5204)))
  (Nat.add (n0 x f X) (Nat.add (Nat.mul (gu x f X) b) (sl (Nat.mul (g1 x f X Y) (Nat.mul a u)) 2048))) l h
def k2 (a c x f X Y Z l h : Nat) : Nat := tl (Nat.add (Nat.mul (e0 x f X) (fld 128 x 5)) (Nat.add (sl (g1 x f X Y) 2132) (sl (g2 x f X Z) 6228)))
  (Nat.add (n0 x f X) (Nat.add (Nat.mul (gu x f X) c) (sl (Nat.mul (g1 x f X Z) (Nat.mul a u)) 3072))) l h

/-- **the three columns of an own edge**: `F` factors, `c` coefficients at the anchor, `x` = `aux`, `f` = `face`, `a b c'` centre, `l h` .. ends minus anchor + 2^53, `X Y Z` radii -/
def col0 (F c x f a X l h l' h' l'' h'' : Nat) : Nat := Nat.add (ctl F c 0 l h l' h' l'' h'') (sl (k0 a x f X l h) 9216)
def col1 (F c x f a b X Y Z l h l' h' l'' h'' : Nat) : Nat := Nat.add (ctl F c 1 l h l' h' l'' h'') (sl (k1 a b x f X Y Z l h) 9216)
def col2 (F c x f a c' X Y Z l h l' h' l'' h'' : Nat) : Nat := Nat.add (ctl F c 2 l h l' h' l'' h'') (sl (k2 a c' x f X Y Z l h) 9216)
end Tammes.TayK
