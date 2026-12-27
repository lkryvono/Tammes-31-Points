import Tammes.SlimF2

/-! # The known faces: the operations on the lanes (worker A) -/

set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
noncomputable section
namespace Tammes.Big.C.Sl
open Finset
open scoped Classical
open Tammes.Packed

/-! ## One lane -/
theorem land4 : (all 32 fun y => all 32 fun z => Nat.beq (Nat.land (Nat.sub (Nat.add z 31) y) 32) (ite (Nat.blt y z) 32 0)) = true := by decide +kernel
theorem bit32 {y z : ℕ} (hy : y < 32) (hz : z < 32) : (z + 31 - y) &&& 32 = if y < z then 32 else 0 := by
  have := beq_iff.mp (all_iff.mp (all_iff.mp land4 y hy) z hz)
  rw [ite_eq] at this
  simp only [blt_iff] at this
  exact this
theorem Rep.psub {W n H P R b : ℕ} {p q : ℕ → ℕ} (W0 : 51 ≤ W) (rH : Rep W n H (fun _ => 2 ^ 49) (2 ^ 49)) (rP : Rep W n P p b) (rR : Rep W n R q b) (hb : b < 2 ^ 49) :
    Rep W n (psub H P R) (fun j => p j - q j) b := by
  have k : 2 ^ 51 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) W0
  have rD := (rP.add rH).sub rR fun j hj => by have := rR.le j hj; omega
  have rm := rD.and rH (by omega) (by omega)
  have fm : ∀ j < n, (p j + 2 ^ 49 - q j) &&& 2 ^ 49 = 2 ^ 49 * if q j ≤ p j then 1 else 0 := fun j hj => by
    have h1 := rP.le j hj
    have h2 := rR.le j hj
    rw [Nat.and_two_pow, Nat.testBit_eq_decide_div_mod_eq]
    split_ifs with c
    · rw [show (p j + 2 ^ 49 - q j) / 2 ^ 49 = 1 by omega]; simp
    · rw [show (p j + 2 ^ 49 - q j) / 2 ^ 49 = 0 by omega]; simp
  have rm := rm.congr fm
  have rs : Rep W n (((P + H - R) &&& H) >>> 49) (fun j => if q j ≤ p j then 1 else 0) 1 := by
    refine ⟨?_, fun j _ => by split_ifs <;> omega⟩
    rw [Nat.shiftRight_eq_div_pow, rm.eq, packSum_mul, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 49)]
  have rx := rD.and (rm.sub rs fun j _ => by split_ifs <;> norm_num) (by omega) (by omega)
  refine ⟨rx.eq.trans (packSum_congr _ _ fun j hj => ?_), fun j hj => (Nat.sub_le _ _).trans (rP.le j hj)⟩
  have h1 := rP.le j hj
  have h2 := rR.le j hj
  split_ifs with c
  · rw [show 2 ^ 49 * 1 - 1 = 2 ^ 49 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; omega
  · rw [show 2 ^ 49 * 0 - 0 = 0 by norm_num, Nat.and_zero]; omega
theorem cat3_comp {n k : ℕ} (F : ℕ → ℕ) (f g h : ℕ → ℕ) : cat3 n (fun i => F (f i)) (fun i => F (g i)) (fun i => F (h i)) k = F (cat3 n f g h k) := by unfold cat3; split_ifs <;> rfl
/-- the fields of a record without its flag -/
theorem fields (e : ℕ) : e &&& 67108863 = ra (e % 2 ^ 107) ∧ (e >>> 26) &&& 134217727 = rb (e % 2 ^ 107) ∧ (e >>> 53) &&& 134217727 = rc (e % 2 ^ 107) ∧ (e >>> 80) &&& 134217727 = rt (e % 2 ^ 107) := by
  refine ⟨?_, (cut_fd (A := e) (n := 107) (p := 26) (w := 27) (by norm_num)).symm, (cut_fd (A := e) (n := 107) (p := 53) (w := 27) (by norm_num)).symm, (cut_fd (A := e) (n := 107) (p := 80) (w := 27) (by norm_num)).symm⟩
  have := cut_fd (A := e) (n := 107) (p := 0) (w := 26) (by norm_num)
  exact this.symm
/-- the factors of a side: `E` the record, `w` the weights of its ends, `f`, `ev` the loads of the face and the edge -/
def lvv (Sc q K E w f ev c : ℕ) : ℕ := match c with
  | 0 => Sc * (ra E + 2 * f) - Sc * (w + 2 * K)
  | 1 => Sc * (w + 2 * K) - Sc * (ra E + 2 * f)
  | 2 => Sc * pos (rb E)
  | 3 => Sc * neg (rb E)
  | 4 => (Sc * pos (rc E) + q * ev) - (Sc * neg (rc E) + q * f)
  | 5 => (Sc * neg (rc E) + q * f) - (Sc * pos (rc E) + q * ev)
  | 6 => Sc * pos (rt E)
  | _ => Sc * neg (rt E)
theorem pn_le {x : ℕ} (hx : x < 2 ^ 27) : pos x ≤ 67108863 ∧ neg x ≤ 67108863 := by
  unfold neg pos; rw [ite_eq, ite_eq]; simp only [ble_iff]
  split_ifs
  · exact ⟨by omega, by show x - 67108864 ≤ _; omega⟩
  · exact ⟨by omega, by omega⟩

/-- the numbers of a side: vertices `a1`, `a2`, third vertex `a3`; `e` the record with its flag -/
def fF (S YS r RR a1 a2 a3 : ℕ) : ℕ := Jn.ya YS a1 + Jn.ya YS a2 + Jn.ya YS a3 + rsum S RR r fun R => (a1 ∈ R.marks ∨ a2 ∈ R.marks) ∨ a3 ∈ R.marks
def fE (S YS r RR K e a1 a2 : ℕ) : ℕ := if e >>> 107 &&& 1 = 1 then Jn.ya YS a1 + Jn.ya YS a2 + rsum S RR r (fun R => a1 ∈ R.marks ∨ a2 ∈ R.marks) else K
/-- the record of a side, the sign of the transfer changed at the sides to the smaller label -/
def eks (n : ℕ) (e0 e1 e2 y z : ℕ → ℕ) : ℕ → ℕ := cat3 n e0 (fun i => e1 i ^^^ (if y i < z i then 0 else 2 ^ 106)) (fun i => e2 i ^^^ 2 ^ 106)

/-! numbers of one lane -/
theorem n26 (a : ℕ) : a &&& 1048575 = a % 2 ^ 20 := Nat.and_two_pow_sub_one_eq_mod a 20
section lane
variable {S WL YS r RR : ℕ} (r8 : r ≤ 8) (a1 a2 a3 : ℕ)
include r8
theorem ln3 : (vx S WL YS r RR a1 + vx S WL YS r RR a2 + vx S WL YS r RR a3) >>> 26 &&& 1048575 = Jn.ya YS a1 + Jn.ya YS a2 + Jn.ya YS a3 := by
  have b1 := wt_lt (WL := WL) a1; have b2 := wt_lt (WL := WL) a2; have b3 := wt_lt (WL := WL) a3
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2; have c3 := ya_lt (YS := YS) a3
  have d1 := rgx_lt (S := S) (RR := RR) r8 a1; have d2 := rgx_lt (S := S) (RR := RR) r8 a2; have d3 := rgx_lt (S := S) (RR := RR) r8 a3
  rw [n26, Nat.shiftRight_eq_div_pow]; unfold vx; omega
theorem ln2 : (vx S WL YS r RR a1 + vx S WL YS r RR a2) >>> 26 &&& 1048575 = Jn.ya YS a1 + Jn.ya YS a2 := by
  have b1 := wt_lt (WL := WL) a1; have b2 := wt_lt (WL := WL) a2
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2
  have d1 := rgx_lt (S := S) (RR := RR) r8 a1; have d2 := rgx_lt (S := S) (RR := RR) r8 a2
  rw [n26, Nat.shiftRight_eq_div_pow]; unfold vx; omega
omit r8 in
theorem lnw : (vx S WL YS r RR a1 + vx S WL YS r RR a2) &&& 67108863 = wt WL a1 + wt WL a2 := by
  have b1 := wt_lt (WL := WL) a1; have b2 := wt_lt (WL := WL) a2
  rw [show (67108863 : ℕ) = 2 ^ 26 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod]; unfold vx; omega
omit r8 in
theorem fF_rot (a1 a2 a3 : ℕ) : fF S YS r RR a2 a3 a1 = fF S YS r RR a1 a2 a3 := by
  unfold fF
  rw [show (fun R : Cut.Row => (a2 ∈ R.marks ∨ a3 ∈ R.marks) ∨ a1 ∈ R.marks) = fun R => (a1 ∈ R.marks ∨ a2 ∈ R.marks) ∨ a3 ∈ R.marks by funext R; exact propext (by tauto)]; ring
theorem fF_le : fF S YS r RR a1 a2 a3 ≤ 1048575 := by
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2; have c3 := ya_lt (YS := YS) a3
  have := rsum_le (S := S) (RR := RR) r8 fun R => (a1 ∈ R.marks ∨ a2 ∈ R.marks) ∨ a3 ∈ R.marks
  unfold fF; omega
theorem fE_ln {K e : ℕ} (hK : K ≤ 262144) : (((vx S WL YS r RR a1 + vx S WL YS r RR a2) >>> 26 &&& 1048575) + rsum S RR r (fun R => a1 ∈ R.marks ∨ a2 ∈ R.marks) &&& 1048575 * (e >>> 107 &&& 1)) + K * (1 - (e >>> 107 &&& 1))
    = fE S YS r RR K e a1 a2 ∧ fE S YS r RR K e a1 a2 ≤ 1048575 := by
  have c1 := ya_lt (YS := YS) a1; have c2 := ya_lt (YS := YS) a2
  have := rsum_le (S := S) (RR := RR) r8 fun R => a1 ∈ R.marks ∨ a2 ∈ R.marks
  rw [ln2 r8]; unfold fE
  have l : e >>> 107 &&& 1 ≤ 1 := Nat.and_le_right
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp l with c | c
  · rw [c, if_neg (by norm_num)]; simp; omega
  · rw [c, if_pos rfl, mul_one, n26, Nat.mod_eq_of_lt (by omega)]; constructor <;> omega
end lane
local macro "fx " a:ident b:ident h:ident : tactic => `(tactic| (have h' := Jn.force_ex $h; clear $h; obtain ⟨$a, $b, $h⟩ := h'))
local macro "fa " a:ident h:ident : tactic => `(tactic| (have h' := an_iff.mp $h; clear $h; obtain ⟨$a, $h⟩ := h'))

variable {g m nc nf r RR K M E0 E1 E2 X Y Z S WL YS : ℕ} {J : Jn.Jc} {B : List (List ℕ)} {T0 : List T8} {k : Bool} {e0 e1 e2 x y z Mf : ℕ → ℕ}

set_option maxHeartbeats 4000000 in
/-- **The operations on the lanes are right.** -/
theorem simd_ok (g3 : 3 ≤ g) (hB : ∀ L ∈ B, L.length ≤ g) (hT : ∀ L ∈ B, ∀ r ∈ L, ∀ i ≤ m, ∀ c, tf c r i ≤ 524287) (hR : T0.length = B.length) (JS : J.S ≤ 1048576) (Jq : J.q ≤ 1048576) (Jb : J.b ≤ 2 ^ 60)
    (r8 : r ≤ 8) (hK : K ≤ 262144) (hn : nf ≤ 4 * nc)
    (r0 : Rep (50 * g) (4 * nc) E0 e0 (2 ^ 108 - 1)) (r1 : Rep (50 * g) (4 * nc) E1 e1 (2 ^ 108 - 1)) (r2 : Rep (50 * g) (4 * nc) E2 e2 (2 ^ 108 - 1))
    (hx : ∀ i < 4 * nc, x i < 32) (hy : ∀ i < 4 * nc, y i < 32) (hz : ∀ i < 4 * nc, z i < 32)
    (rx : Rep (50 * g) (4 * nc) X (fun i => vx S WL YS r RR (x i)) (2 ^ 64 - 1)) (ry : Rep (50 * g) (4 * nc) Y (fun i => vx S WL YS r RR (y i)) (2 ^ 64 - 1))
    (rz : Rep (50 * g) (4 * nc) Z (fun i => vx S WL YS r RR (z i)) (2 ^ 64 - 1)) (rM : Rep (50 * g) (4 * nc) M Mf (2 ^ 48))
    (h : simd g J (core (tabs m B) T0) nc nf r RR K M E0 E1 E2 X Y Z k = true) :
    k = true ∧ (∀ i < nf, x i < y i ∧ x i < z i)
    ∧ (∀ j < 3 * (4 * nc), 3 * neg (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107)) ≤ 2 * ra (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107) + 3 * pos (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107))
        ∧ 3 * neg (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107)) + 9 * neg (rc (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107))
          ≤ ra (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107) + (3 * pos (rb (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107)) + 9 * pos (rc (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107))))
    ∧ ∃ v : ℕ → ℕ → ℕ, (∀ c j, v c j = lvv J.S J.q K (eks (4 * nc) e0 e1 e2 y z j % 2 ^ 107) (wt WL (cat3 (4 * nc) x y z j) + wt WL (cat3 (4 * nc) y z x j))
          (fF S YS r RR (cat3 (4 * nc) x y z j) (cat3 (4 * nc) y z x j) (cat3 (4 * nc) z x y j)) (fE S YS r RR K (eks (4 * nc) e0 e1 e2 y z j) (cat3 (4 * nc) x y z j) (cat3 (4 * nc) y z x j)) c)
        ∧ ∀ i < nf, ∀ L ∈ B, ∀ r' ∈ L, ∀ i0 i1 i2, i0 + i1 + i2 = m → cval v i r' i0 + cval v (4 * nc + i) r' i1 + cval v (2 * (4 * nc) + i) r' i2 + 70368744177664
            ≤ Mf i + J.b * fF S YS r RR (x i) (y i) (z i) + 262144 * ((∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (4 * nc + i)) + ∑ c ∈ range 8, v c (2 * (4 * nc) + i)) := by
  obtain ⟨n, hn'⟩ : ∃ n, n = 4 * nc := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = 50 * g := ⟨_, rfl⟩
  have W0 : 150 ≤ W := by omega
  have P : ∀ t ≤ 150, 2 ^ t ≤ 2 ^ W := fun t ht => Nat.pow_le_pow_right (by norm_num) (by omega)
  have P1 := P 150 le_rfl
  unfold simd at h
  fx s hs h
  fx one hone h
  fx o1 ho1 h
  fx on1 hon1 h
  fx o ho h
  fx o31 ho31 h
  fx h32 hh32 h
  fx xs hxs h
  fx ys hys h
  fx zs hzs h
  fa t1 h
  fa t2 h
  fx fl hfl h
  fx E hE h
  fx Fl hFl h
  fx a ha h
  fx gb hgb h
  fx gc hgc h
  fx gt hgt h
  fx bp hbp h
  fx bn hbn h
  fx cp hcp h
  fx cn hcn h
  fx H4 hH4 h
  fa t3 h
  fa t4 h
  fx V1 hV1 h
  fx V2 hV2 h
  fx V3 hV3 h
  fx s2 hs2 h
  fx o2 ho2 h
  fx m20 hm20 h
  fx f hf h
  fx e he h
  fx H5 hH5 h
  fx pa hpa h
  fx na hna h
  fx pc hpc h
  fx nq hnq h
  fx AU hAU h
  fx AL hAL h
  fx QU hQU h
  fx QL hQL h
  fx NU hNU h
  fx NL hNL h
  fx XU hXU h
  fx XL hXL h
  fx ss hss h
  fa t5 h
  fx sf hsf h
  fx Zf hZf h
  fa t6 h
  fa hC h
  have hk := h
  clear h
  have hs : s = W * n := by rw [← hs, hn', hW]; show 4 * (50 * g) * nc = _; ring
  have hone : one = 2 ^ (W * n) - 1 := by rw [← hone, pw_eq, hs]; rfl
  rw [← hn', ← hW] at r0 r1 r2 rx ry rz rM
  rw [← hn'] at hn hx hy hz ⊢
  -- ones
  have O1 : Rep W n o1 (fun _ => 1) 1 := by
    rw [← ho1, show on (Nat.mul 50 g) (Nat.mul 4 nc) = on W n by rw [hW, hn']; rfl]; exact rep_on (by omega) n
  clear ho1
  have ON : Rep W nf on1 (fun _ => 1) 1 := by
    rw [← hon1, show on (Nat.mul 50 g) nf = on W nf by rw [hW]; rfl]; exact rep_on (by omega) nf
  clear hon1
  have O : Rep W (3 * n) o (fun _ => 1) 1 := by rw [← ho, hs]; exact O1.cat1
  clear ho
  have O31 : Rep W n o31 (fun _ => 31) 31 := by rw [← ho31]; exact O1.cst 31
  clear ho31
  have R32 : Rep W nf h32 (fun _ => 2 ^ 5) 32 := by rw [← hh32]; exact ON.cst 32
  clear hh32
  -- the numbers of the vertices
  have lab : ∀ a < 32, vx S WL YS r RR a >>> 56 &&& 31 = a := fun a ha => by
    have h1 := wt_lt (WL := WL) a; have h2 := ya_lt (YS := YS) a; have h3 := rgx_lt (S := S) (RR := RR) r8 a
    rw [show (31 : ℕ) = 2 ^ 5 - 1 by norm_num, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]; unfold vx; omega
  have fl56 : ∀ {A : ℕ} {q : ℕ → ℕ}, (∀ i < n, q i < 32) → Rep W n A (fun i => vx S WL YS r RR (q i)) (2 ^ 64 - 1) → Rep W n ((A >>> 56) &&& o31) q 31 := fun {A q} hq rA =>
    (rA.fld (p := 56) (by omega) O31 (by have := P 64 (by norm_num); omega) (lt_of_lt_of_le (by norm_num) (P 62 (by norm_num)))).congr fun i hi => lab _ (hq i hi)
  have Rxs : Rep W n xs x 31 := by rw [← hxs]; exact fl56 hx rx
  clear hxs
  have Rys : Rep W n ys y 31 := by rw [← hys]; exact fl56 hy ry
  clear hys
  have Rzs : Rep W n zs z 31 := by rw [← hzs]; exact fl56 hz rz
  clear hzs
  have lt5 : ∀ a < 2 ^ 10, a < 2 ^ W := fun a ha => ha.trans_le (P 10 (by norm_num))
  have c1 : ∀ i < nf, x i < y i := fun i hi => by
    have := ((Rys.add O31).sub Rxs fun i hi => by have := hx i hi; omega).has (t := 5) (by omega) (lt5 _ (by norm_num)) R32 (by omega) hn t1 i hi
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t1
  have c2 : ∀ i < nf, x i < z i := fun i hi => by
    have := ((Rzs.add O31).sub Rxs fun i hi => by have := hx i hi; omega).has (t := 5) (by omega) (lt5 _ (by norm_num)) R32 (by omega) hn t2 i hi
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t2
  -- the records
  have Rfl : Rep W n fl (fun i => if y i < z i then 0 else 2 ^ 106) (2 ^ 106) := by
    rw [← hfl]
    have q := ((O1.cst 32).sub (((Rzs.add O31).sub Rys fun i hi => by have := hy i hi; omega).and (O1.cst 32) (lt5 _ (by norm_num)) (lt5 _ (by norm_num))) fun i _ => Nat.and_le_right).shl 101
    refine (q.congr (g := fun i => if y i < z i then 0 else 2 ^ 106) fun i hi => ?_).mono fun i _ => by split_ifs <;> norm_num
    rw [bit32 (hy i hi) (hz i hi)]
    split_ifs <;> norm_num
  clear hfl
  have RE : Rep W (3 * n) E (eks n e0 e1 e2 y z) (2 ^ 108 - 1) := by
    rw [← hE, hs]
    exact r0.cat (r1.xor (by omega) Rfl 108 (by norm_num) (by norm_num) (by omega)) (r2.xor (by omega) (O1.cst 81129638414606681695789005144064) 108 (by norm_num) (by norm_num) (by omega)) (2 ^ 108 - 1) le_rfl le_rfl le_rfl
  clear hE
  have hE108 : 2 ^ 108 - 1 < 2 ^ W := by have := P 108 (by norm_num); omega
  have RFl : Rep W (3 * n) Fl (fun j => eks n e0 e1 e2 y z j >>> 107 &&& 1) 1 := by rw [← hFl]; exact RE.fld (by omega) O hE108 (lt_of_lt_of_le (by norm_num) (P 108 (by norm_num)))
  clear hFl
  generalize eks n e0 e1 e2 y z = ek at *
  have Ra : Rep W (3 * n) a (fun j => ra (ek j % 2 ^ 107)) 67108863 := by
    rw [← ha]; exact (RE.and (O.cst 67108863) hE108 (lt_of_lt_of_le (by norm_num) (P 27 (by norm_num)))).congr fun j _ => (fields _).1
  have Rgb : Rep W (3 * n) gb (fun j => rb (ek j % 2 ^ 107)) 134217727 := by
    rw [← hgb]; exact (RE.fld (p := 26) (by omega) (O.cst 134217727) hE108 (lt_of_lt_of_le (by norm_num) (P 53 (by norm_num)))).congr fun j _ => (fields _).2.1
  clear hgb
  have Rgc : Rep W (3 * n) gc (fun j => rc (ek j % 2 ^ 107)) 134217727 := by
    rw [← hgc]; exact (RE.fld (p := 53) (by omega) (O.cst 134217727) hE108 (lt_of_lt_of_le (by norm_num) (P 80 (by norm_num)))).congr fun j _ => (fields _).2.2.1
  clear hgc
  have Rgt : Rep W (3 * n) gt (fun j => rt (ek j % 2 ^ 107)) 134217727 := by
    rw [← hgt]; exact (RE.fld (p := 80) (by omega) (O.cst 134217727) hE108 (lt_of_lt_of_le (by norm_num) (P 107 (by norm_num)))).congr fun j _ => (fields _).2.2.2
  clear hgt
  have Rbp : Rep W (3 * n) bp (fun j => pos (rb (ek j % 2 ^ 107))) 67108863 := by rw [← hbp]; exact (Rep.sgn (by omega) O Rgb (by norm_num)).2
  clear hbp
  have Rbn : Rep W (3 * n) bn (fun j => neg (rb (ek j % 2 ^ 107))) 67108863 := by rw [← hbn]; exact (Rep.sgn (by omega) O Rgb (by norm_num)).1
  clear hbn
  have Rcp : Rep W (3 * n) cp (fun j => pos (rc (ek j % 2 ^ 107))) 67108863 := by rw [← hcp]; exact (Rep.sgn (by omega) O Rgc (by norm_num)).2
  clear hcp
  have Rcn : Rep W (3 * n) cn (fun j => neg (rc (ek j % 2 ^ 107))) 67108863 := by rw [← hcn]; exact (Rep.sgn (by omega) O Rgc (by norm_num)).1
  clear hcn
  have Rtp : Rep W (3 * n) (pst o gt) (fun j => pos (rt (ek j % 2 ^ 107))) 67108863 := (Rep.sgn (by omega) O Rgt (by norm_num)).2
  have Rtn : Rep W (3 * n) (ngt o gt) (fun j => neg (rt (ek j % 2 ^ 107))) 67108863 := (Rep.sgn (by omega) O Rgt (by norm_num)).1
  -- the multipliers
  have RH4 : Rep W (3 * n) H4 (fun _ => 2 ^ 40) (2 ^ 40) := by rw [← hH4]; exact (O.shl 40).congr fun _ _ => by norm_num
  clear hH4
  have p60 : ∀ a < 2 ^ 60, a < 2 ^ W := fun a ha => ha.trans_le (P 60 (by norm_num))
  have c3 : ∀ j < 3 * n, 3 * neg (rb (ek j % 2 ^ 107)) ≤ 2 * ra (ek j % 2 ^ 107) + 3 * pos (rb (ek j % 2 ^ 107)) := fun j hj => by
    have := (((RH4.add (Ra.mul 2)).add (Rbp.mul 3)).sub (Rbn.mul 3) fun j hj => by have := Rbn.le j hj; omega).has (by omega) (p60 _ (by norm_num)) RH4 (by omega) le_rfl t3 j hj
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t3
  have c4 : ∀ j < 3 * n, 3 * neg (rb (ek j % 2 ^ 107)) + 9 * neg (rc (ek j % 2 ^ 107)) ≤ ra (ek j % 2 ^ 107) + (3 * pos (rb (ek j % 2 ^ 107)) + 9 * pos (rc (ek j % 2 ^ 107))) := fun j hj => by
    have := (((RH4.add Ra).add ((Rbp.mul 3).add (Rcp.mul 9))).sub ((Rbn.mul 3).add (Rcn.mul 9)) fun j hj => by have := Rbn.le j hj; have := Rcn.le j hj; omega).has (by omega) (p60 _ (by norm_num)) RH4 (by omega) le_rfl t4 j hj
    have := Nat.ge_two_pow_of_testBit this; omega
  clear t4
  -- the loads
  have vv : ∀ {A A' A'' : ℕ} {q q' q'' : ℕ → ℕ}, Rep W n A (fun i => vx S WL YS r RR (q i)) (2 ^ 64 - 1) → Rep W n A' (fun i => vx S WL YS r RR (q' i)) (2 ^ 64 - 1) → Rep W n A'' (fun i => vx S WL YS r RR (q'' i)) (2 ^ 64 - 1) →
      Rep W (3 * n) (A + (A' <<< s + A'' <<< (2 * s))) (fun j => vx S WL YS r RR (cat3 n q q' q'' j)) (2 ^ 64 - 1) := fun rA rA' rA'' => by
    rw [hs]; exact (rA.cat rA' rA'' _ le_rfl le_rfl le_rfl).congr fun j _ => cat3_comp _ _ _ _
  have RV1 : Rep W (3 * n) V1 (fun j => vx S WL YS r RR (cat3 n x y z j)) (2 ^ 64 - 1) := by rw [← hV1]; exact vv rx ry rz
  clear hV1
  have RV2 : Rep W (3 * n) V2 (fun j => vx S WL YS r RR (cat3 n y z x j)) (2 ^ 64 - 1) := by rw [← hV2]; exact vv ry rz rx
  clear hV2
  have RV3 : Rep W (3 * n) V3 (fun j => vx S WL YS r RR (cat3 n z x y j)) (2 ^ 64 - 1) := by rw [← hV3]; exact vv rz rx ry
  clear hV3
  have ca : ∀ {q q' q'' : ℕ → ℕ}, (∀ i < n, q i < 32) → (∀ i < n, q' i < 32) → (∀ i < n, q'' i < 32) → ∀ j < 3 * n, cat3 n q q' q'' j < 32 := fun h1 h2 h3 j hj => by
    obtain ⟨i, hi, rfl | rfl | rfl⟩ := lane3 hj
    · rw [cat3_0 hi]; exact h1 _ hi
    · rw [cat3_1 hi]; exact h2 _ hi
    · rw [cat3_2 hi]; exact h3 _ hi
  have ha1 := ca hx hy hz
  have ha2 := ca hy hz hx
  have ha3 := ca hz hx hy
  have cc : ∀ i < n, cat3 n x y z i = x i ∧ cat3 n y z x i = y i ∧ cat3 n z x y i = z i := fun i hi => ⟨cat3_0 hi, cat3_0 hi, cat3_0 hi⟩
  have ff1 : ∀ i < n, fF S YS r RR (cat3 n x y z (n + i)) (cat3 n y z x (n + i)) (cat3 n z x y (n + i)) = fF S YS r RR (x i) (y i) (z i) := fun i hi => by
    rw [cat3_1 hi, cat3_1 hi, cat3_1 hi]; exact fF_rot _ _ _
  generalize cat3 n x y z = a1 at *
  generalize cat3 n y z x = a2 at *
  generalize cat3 n z x y = a3 at *
  have p70 : ∀ a < 2 ^ 70, a < 2 ^ W := fun a ha => ha.trans_le (P 70 (by norm_num))
  have Rs2 : Rep W (3 * n) s2 (fun j => vx S WL YS r RR (a1 j) + vx S WL YS r RR (a2 j)) (2 ^ 64 - 1 + (2 ^ 64 - 1)) := by rw [← hs2]; exact RV1.add RV2
  clear hs2
  have Ro2 : Rep W (3 * n) o2 (fun j => vx S WL YS r RR (a1 j) ||| vx S WL YS r RR (a2 j)) (2 ^ 64 - 1) := by rw [← ho2]; exact RV1.or RV2 64 (by norm_num) (by norm_num) (by omega)
  clear ho2
  have R20 : Rep W (3 * n) m20 (fun _ => 1048575) 1048575 := by rw [← hm20]; exact O.cst _
  clear hm20
  have Rf : Rep W (3 * n) f (fun j => fF S YS r RR (a1 j) (a2 j) (a3 j)) 1048575 := by
    rw [← hf]
    have q1 := (Rs2.add RV3).fld (p := 26) (by omega) R20 (p70 _ (by norm_num)) (p70 _ (by norm_num))
    have q2 := rgs_rep (S := S) (RR := RR) (by omega) r8 O (Ro2.or RV3 64 (by norm_num) (by norm_num) (by omega)) (p70 _ (by norm_num)) (fun j R => (a1 j ∈ R.marks ∨ a2 j ∈ R.marks) ∨ a3 j ∈ R.marks) fun j _ i hi => by
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, vx_bit r8 _ hi, vx_bit r8 _ hi, vx_bit r8 _ hi]
    exact ((q1.add q2).congr (g := fun j => fF S YS r RR (a1 j) (a2 j) (a3 j)) fun j _ => by rw [ln3 r8]; rfl).mono fun j _ => fF_le r8 _ _ _
  clear hf
  have Re : Rep W (3 * n) e (fun j => fE S YS r RR K (ek j) (a1 j) (a2 j)) 1048575 := by
    rw [← he]
    have q1 := Rs2.fld (p := 26) (by omega) R20 (p70 _ (by norm_num)) (p70 _ (by norm_num))
    have q2 := rgs_rep (S := S) (RR := RR) (by omega) r8 O Ro2 (p70 _ (by norm_num)) (fun j R => a1 j ∈ R.marks ∨ a2 j ∈ R.marks) fun j _ i hi => by
      rw [Nat.testBit_or, Bool.or_eq_true, vx_bit r8 _ hi, vx_bit r8 _ hi]
    have q3 := ((q1.add q2).and (RFl.mulr 1048575) (p70 _ (by norm_num)) (p70 _ (by norm_num))).add ((O.sub RFl fun j hj => RFl.le j hj).mul K)
    exact (q3.congr (g := fun j => fE S YS r RR K (ek j) (a1 j) (a2 j)) fun j _ => (fE_ln r8 (a1 j) (a2 j) hK).1).mono fun j _ => (fE_ln (WL := WL) r8 (a1 j) (a2 j) hK).2
  clear he
  have RH5 : Rep W (3 * n) H5 (fun _ => 2 ^ 49) (2 ^ 49) := by rw [← hH5]; exact (O.shl 49).congr fun _ _ => by norm_num
  clear hH5
  -- the factors
  let M1 := J.S * 134217728 + J.q * 1048576
  have hM1 : M1 < 2 ^ 49 := by
    have h1 : J.S * 134217728 ≤ 1048576 * 134217728 := Nat.mul_le_mul_right _ JS
    have h2 : J.q * 1048576 ≤ 1048576 * 1048576 := Nat.mul_le_mul_right _ Jq
    show J.S * 134217728 + J.q * 1048576 < _; omega
  have Rpa : Rep W (3 * n) pa (fun j => J.S * (ra (ek j % 2 ^ 107) + 2 * fF S YS r RR (a1 j) (a2 j) (a3 j))) M1 := by
    rw [← hpa]; exact ((Ra.add (Rf.mul 2)).mul J.S).mono fun j hj => (((Ra.add (Rf.mul 2)).mul J.S).le j hj).trans ((Nat.mul_le_mul_left _ (by norm_num)).trans (Nat.le_add_right _ _))
  clear hpa
  have Rna : Rep W (3 * n) na (fun j => J.S * (wt WL (a1 j) + wt WL (a2 j) + 2 * K)) M1 := by
    rw [← hna]
    have q := (((Rs2.and (O.cst 67108863) (p70 _ (by norm_num)) (p70 _ (by norm_num))).add (O.mul (2 * K))).mul J.S)
    have q := q.congr (g := fun j => J.S * (wt WL (a1 j) + wt WL (a2 j) + 2 * K)) fun j _ => by rw [lnw, mul_one]
    exact q.mono fun j _ => (Nat.mul_le_mul_left _ (show _ ≤ 134217728 by have := wt_lt (WL := WL) (a1 j); have := wt_lt (WL := WL) (a2 j); omega)).trans (Nat.le_add_right _ _)
  clear hna
  have Rpc : Rep W (3 * n) pc (fun j => J.S * pos (rc (ek j % 2 ^ 107)) + J.q * fE S YS r RR K (ek j) (a1 j) (a2 j)) M1 := by
    rw [← hpc]; exact ((Rcp.mul J.S).add (Re.mul J.q)).mono fun j hj => add_le_add (Nat.mul_le_mul_left _ ((Rcp.le j hj).trans (by norm_num))) (Nat.mul_le_mul_left _ ((Re.le j hj).trans (by norm_num)))
  clear hpc
  have Rnq : Rep W (3 * n) nq (fun j => J.S * neg (rc (ek j % 2 ^ 107)) + J.q * fF S YS r RR (a1 j) (a2 j) (a3 j)) M1 := by
    rw [← hnq]; exact ((Rcn.mul J.S).add (Rf.mul J.q)).mono fun j hj => add_le_add (Nat.mul_le_mul_left _ ((Rcn.le j hj).trans (by norm_num))) (Nat.mul_le_mul_left _ ((Rf.le j hj).trans (by norm_num)))
  clear hnq
  have sm : ∀ {A : ℕ} {q : ℕ → ℕ}, Rep W (3 * n) A q 67108863 → Rep W (3 * n) (J.S * A) (fun j => J.S * q j) M1 := fun r => (r.mul J.S).mono fun j hj => (Nat.mul_le_mul_left _ ((r.le j hj).trans (by norm_num))).trans (Nat.le_add_right _ _)
  let v : ℕ → ℕ → ℕ := fun c j => lvv J.S J.q K (ek j % 2 ^ 107) (wt WL (a1 j) + wt WL (a2 j)) (fF S YS r RR (a1 j) (a2 j) (a3 j)) (fE S YS r RR K (ek j) (a1 j) (a2 j)) c
  have F : Fac g n ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩ v M1 := by
    constructor <;> rw [← hW]
    · show Rep _ _ AU _ _; rw [← hAU]; exact RH5.psub (by omega) Rpa Rna hM1
    · show Rep _ _ AL _ _; rw [← hAL]; exact RH5.psub (by omega) Rna Rpa hM1
    · show Rep _ _ NU _ _; rw [← hNU]; exact sm Rbp
    · show Rep _ _ NL _ _; rw [← hNL]; exact sm Rbn
    · show Rep _ _ QU _ _; rw [← hQU]; exact RH5.psub (by omega) Rpc Rnq hM1
    · show Rep _ _ QL _ _; rw [← hQL]; exact RH5.psub (by omega) Rnq Rpc hM1
    · show Rep _ _ XU _ _; rw [← hXU]; exact sm Rtp
    · show Rep _ _ XL _ _; rw [← hXL]; exact sm Rtn
  clear hAU hAL hQU hQL hNU hNL hXU hXL
  obtain ⟨f0, f1, f2, f3, f4, f5, f6, f7⟩ := id F
  rw [← hW] at f0 f1 f2 f3 f4 f5 f6 f7
  have Rss : Rep W (3 * n) ss (fun j => ∑ c ∈ range 8, v c j) (8 * M1) := by
    rw [← hss]
    refine (((f0.add f1).add ((f2.add f3).add ((f4.add f5).add (f6.add f7)))).congr fun j _ => ?_).mono fun j hj => ?_
    · simp only [sum_range_succ, range_zero, sum_empty, zero_add]; ring
    · have := f0.le j hj; have := f1.le j hj; have := f2.le j hj; have := f3.le j hj; have := f4.le j hj; have := f5.le j hj; have := f6.le j hj; have := f7.le j hj
      simp only [sum_range_succ, range_zero, sum_empty, zero_add]; omega
  clear hss
  have hv : ∀ j < 3 * n, ∑ c ∈ range 8, v c j < 2 ^ 28 := Rss.below (by omega) (p70 _ (by omega)) (t := 28) (by have := O.cst (2 ^ W - 2 ^ 28); rwa [show 2 ^ W - 2 ^ 28 = Nat.sub (pw (Nat.mul 50 g)) 268435456 by rw [pw_eq, hW]; rfl] at this ⊢) (by omega) (beq_iff.mp t5)
  clear t5
  have Rss := Rss.mono fun j hj => (hv j hj).le
  have Rsf : Rep W n sf (fun i => (∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (n + i)) + ∑ c ∈ range 8, v c (2 * n + i)) (3 * 2 ^ 28) := by
    rw [← hsf, hone, hs]
    obtain ⟨q1, q2, q3⟩ := Rss.side (p70 _ (by norm_num))
    refine ((q1.add (q2.add q3)).congr fun i _ => by rw [← add_assoc]).mono fun i hi => ?_
    have := hv i (by omega); have := hv (n + i) (by omega); have := hv (2 * n + i) (by omega); omega
  clear hsf
  let zf : ℕ → ℕ := fun i => Mf i + J.b * fF S YS r RR (x i) (y i) (z i) + 262144 * ((∑ c ∈ range 8, v c i) + (∑ c ∈ range 8, v c (n + i)) + ∑ c ∈ range 8, v c (2 * n + i))
  have p90 : ∀ a < 2 ^ 90, a < 2 ^ W := fun a ha => ha.trans_le (P 90 (by norm_num))
  clear ha
  have RZ : Rep W n Zf zf (2 ^ 48 + (2 ^ 60 * 1048575 + 262144 * (3 * 2 ^ 28))) := by
    rw [← hZf, hone]
    refine ((rM.add (((Rf.side (p70 _ (by norm_num))).1.mul J.b).add (Rsf.mul 262144))).congr fun i hi => ?_).mono fun i hi => ?_
    · obtain ⟨h1, h2, h3⟩ := cc i hi
      show _ = Mf i + _ + _
      rw [h1, h2, h3, ← add_assoc]
    · have h1 := rM.le i hi
      have h2 := Rf.le i (by omega)
      have h3 := Rsf.le i hi
      obtain ⟨k1, k2, k3⟩ := cc i hi
      rw [k1, k2, k3] at h2
      have h4 := Nat.mul_le_mul Jb h2
      show Mf i + _ + 262144 * _ ≤ _
      omega
  clear hZf
  have hz' : ∀ i < n, zf i < 2 ^ 49 := RZ.below (by omega) (p90 _ (by norm_num)) (t := 49) (by have := O1.cst (2 ^ W - 2 ^ 49); rwa [show 2 ^ W - 2 ^ 49 = Nat.sub (pw (Nat.mul 50 g)) 562949953421312 by rw [pw_eq, hW]; rfl] at this ⊢) (by omega) (beq_iff.mp t6)
  clear t6
  have RZ := RZ.mono (c := 562949953421311) fun i hi => by have := hz' i hi; omega
  refine ⟨hk, fun i hi => ⟨c1 i hi, c2 i hi⟩, fun j hj => ⟨c3 j hj, c4 j hj⟩, v, fun _ _ => rfl, fun i hi L hL r' hr i0 i1 i2 him => ?_⟩
  rw [hone] at hC
  clear hone
  rw [hs] at hC
  clear hs
  rw [hW] at hC O1 ON RZ
  exact core_ok (H := 0) (V := ⟨AU, AL, NU, NL, QU, QL, XU, XL⟩) (by omega) (by omega) hB hT F (fun j hj => (hv j hj).le) hR hn rfl RZ (fun i _ => Nat.le_add_left _ _) O1 ON hC i hi L hL r' hr i0 i1 i2 him
end Tammes.Big.C.Sl
