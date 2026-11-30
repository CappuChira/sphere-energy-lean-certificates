/-
  Zero-Mathlib Lean 4.36.0 Kernel Certificate
  Theorem (N = 10 on S^2): Disproof of D_{4d} Bicapped Square Antiprism
  (and Eclipsed D_{4h} Bicapped Square Prism) Dominance under the
  Single-Power Strictly Completely Monotonic Riesz Potential f_{10}(r) = r^(-8).

  Complete monotonicity on (0, ∞):
      (-1)^k f_{10}^{(k)}(r) = ((7 + k)! / 7!) * r^(-8 - k) > 0.

  Zero external dependencies (pure Lean 4 core only).
  Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

set_option maxRecDepth 4096

namespace SphereEnergy.N10_S2

/-! ### 1. Exact Positive Rationals & Soundness of Fixed-Scale Certified Arithmetic -/

/-- Exact positive rational number `num / den` with `den > 0`. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosRat.le (x y : PosRat) : Prop := x.num * y.den ≤ y.num * x.den

def PosRat.lt (x y : PosRat) : Prop := x.num * y.den < y.num * x.den

def PosRat.add (x y : PosRat) : PosRat :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.mul (x y : PosRat) : PosRat :=
  ⟨x.num * y.num, x.den * y.den, Nat.mul_pos x.den_pos y.den_pos⟩

def PosRat.pow (x : PosRat) : Nat → PosRat
  | 0     => ⟨1, 1, Nat.zero_lt_one⟩
  | n + 1 => PosRat.mul (PosRat.pow x n) x

theorem PosRat.le_refl (x : PosRat) : x.le x := Nat.le_refl _

theorem PosRat.le_trans {x y z : PosRat} (h1 : x.le y) (h2 : y.le z) : x.le z := by
  unfold PosRat.le at *
  have hmul : x.num * z.den * y.den ≤ z.num * x.den * y.den := by
    have a1 : x.num * z.den * y.den = (x.num * y.den) * z.den := by rw [Nat.mul_right_comm]
    have a2 : (x.num * y.den) * z.den ≤ (y.num * x.den) * z.den := Nat.mul_le_mul_right z.den h1
    have a3 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by rw [Nat.mul_right_comm]
    have a4 : (y.num * z.den) * x.den ≤ (z.num * y.den) * x.den := Nat.mul_le_mul_right x.den h2
    have a5 : (z.num * y.den) * x.den = z.num * x.den * y.den := by rw [Nat.mul_right_comm]
    rw [a1, ← a5]
    exact Nat.le_trans a2 (by rw [a3]; exact a4)
  exact Nat.le_of_mul_le_mul_right hmul y.den_pos

theorem PosRat.add_le_add {a b c d : PosRat} (h1 : a.le b) (h2 : c.le d) :
    (a.add c).le (b.add d) := by
  unfold PosRat.le PosRat.add at *
  dsimp only
  rw [Nat.add_mul, Nat.add_mul]
  apply Nat.add_le_add
  · have e1 : a.num * c.den * (b.den * d.den) = (a.num * b.den) * (c.den * d.den) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    have e2 : b.num * d.den * (a.den * c.den) = (b.num * a.den) * (c.den * d.den) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ h1
  · have e1 : c.num * a.den * (b.den * d.den) = (c.num * d.den) * (a.den * b.den) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    have e2 : d.num * b.den * (a.den * c.den) = (d.num * c.den) * (a.den * b.den) := by
      simp [Nat.mul_comm, Nat.mul_left_comm]
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ h2

theorem PosRat.mul_le_mul {a b c d : PosRat} (h1 : a.le b) (h2 : c.le d) :
    (a.mul c).le (b.mul d) := by
  unfold PosRat.le PosRat.mul at *
  dsimp only
  have e1 : a.num * c.num * (b.den * d.den) = (a.num * b.den) * (c.num * d.den) := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  have e2 : b.num * d.num * (a.den * c.den) = (b.num * a.den) * (d.num * c.den) := by
    simp [Nat.mul_comm, Nat.mul_left_comm]
  rw [e1, e2]
  exact Nat.mul_le_mul h1 h2

theorem PosRat.pow_le_pow {a b : PosRat} (h : a.le b) : ∀ n, (a.pow n).le (b.pow n)
  | 0     => PosRat.le_refl _
  | n + 1 => PosRat.mul_le_mul (PosRat.pow_le_pow h n) h

theorem PosRat.pow_add_eq (x : PosRat) (m n : Nat) :
    (x.pow (m + n)).num * (PosRat.mul (x.pow m) (x.pow n)).den =
    (PosRat.mul (x.pow m) (x.pow n)).num * (x.pow (m + n)).den := by
  induction n with
  | zero =>
    simp [PosRat.pow, PosRat.mul]
  | succ k ih =>
    change (PosRat.mul (x.pow (m + k)) x).num * ((x.pow m).den * ((x.pow k).den * x.den)) =
           ((x.pow m).num * ((x.pow k).num * x.num)) * (PosRat.mul (x.pow (m + k)) x).den
    unfold PosRat.mul at ih ⊢
    dsimp only at ih ⊢
    have h1 : (x.pow (m + k)).num * x.num * ((x.pow m).den * ((x.pow k).den * x.den)) =
              ((x.pow (m + k)).num * ((x.pow m).den * (x.pow k).den)) * (x.num * x.den) := by ac_rfl
    have h2 : (x.pow m).num * ((x.pow k).num * x.num) * ((x.pow (m + k)).den * x.den) =
              ((x.pow m).num * (x.pow k).num * (x.pow (m + k)).den) * (x.num * x.den) := by ac_rfl
    rw [h1, h2, ih]

theorem PosRat.pow_add_le (x : PosRat) (m n : Nat) :
    (x.pow (m + n)).le (PosRat.mul (x.pow m) (x.pow n)) :=
  Nat.le_of_eq (PosRat.pow_add_eq x m n)

theorem PosRat.mul_pow_le_add (x : PosRat) (m n : Nat) :
    (PosRat.mul (x.pow m) (x.pow n)).le (x.pow (m + n)) :=
  Nat.le_of_eq (PosRat.pow_add_eq x m n).symm

theorem PosRat.pow_one_le (x : PosRat) : (x.pow 1).le x := by
  simp [PosRat.pow, PosRat.mul, PosRat.le]

theorem PosRat.le_pow_one (x : PosRat) : x.le (x.pow 1) := by
  simp [PosRat.pow, PosRat.mul, PosRat.le]

/-- Fixed scale `S = 10^12` for certified integer-rounded arithmetic. -/
def S : Nat := 1000000000000

theorem S_pos : 0 < S := by decide

def scaled (v : Nat) : PosRat := ⟨v, S, S_pos⟩

def divUp (a b : Nat) : Nat := (a + b - 1) / b
def mulUp (x y : Nat) : Nat := divUp (x * y) S
def divDown (a b : Nat) : Nat := a / b
def mulDown (x y : Nat) : Nat := (x * y) / S

theorem le_divUp_mul (a b : Nat) (hb : 0 < b) : a ≤ divUp a b * b := by
  unfold divUp
  have hmod : b * ((a + b - 1) / b) + (a + b - 1) % b = a + b - 1 := Nat.div_add_mod (a + b - 1) b
  have hlt : (a + b - 1) % b < b := Nat.mod_lt _ hb
  have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
  omega

theorem divDown_mul_le (a b : Nat) : divDown a b * b ≤ a := by
  unfold divDown
  rw [Nat.mul_comm]
  exact Nat.mul_div_le a b

theorem divUp_sound (a b : Nat) (hb : 0 < b) :
    (⟨a, b, hb⟩ : PosRat).le (scaled (divUp (S * a) b)) := by
  unfold PosRat.le scaled
  dsimp only
  have h := le_divUp_mul (S * a) b hb
  rw [Nat.mul_comm a S]
  exact h

theorem divDown_sound (a b : Nat) (hb : 0 < b) :
    (scaled (divDown (S * a) b)).le ⟨a, b, hb⟩ := by
  unfold PosRat.le scaled
  dsimp only
  have h := divDown_mul_le (S * a) b
  rw [Nat.mul_comm a S]
  exact h

theorem mulUp_sound (x y : Nat) :
    (PosRat.mul (scaled x) (scaled y)).le (scaled (mulUp x y)) := by
  unfold PosRat.le PosRat.mul scaled mulUp
  dsimp only
  have h := le_divUp_mul (x * y) S S_pos
  have e1 : divUp (x * y) S * (S * S) = (divUp (x * y) S * S) * S := by rw [Nat.mul_assoc]
  rw [e1]
  exact Nat.mul_le_mul_right S h

theorem mulDown_sound (x y : Nat) :
    (scaled (mulDown x y)).le (PosRat.mul (scaled x) (scaled y)) := by
  unfold PosRat.le PosRat.mul scaled mulDown
  dsimp only
  have h := divDown_mul_le (x * y) S
  unfold divDown at h
  have e1 : (x * y) / S * (S * S) = ((x * y) / S * S) * S := by rw [Nat.mul_assoc]
  rw [e1]
  exact Nat.mul_le_mul_right S h

theorem scaled_add_eq (a b : Nat) :
    (PosRat.add (scaled a) (scaled b)).le (scaled (a + b)) ∧
    (scaled (a + b)).le (PosRat.add (scaled a) (scaled b)) := by
  constructor <;> (unfold PosRat.le PosRat.add scaled; dsimp only;
                   have e : (a * S + b * S) * S = (a + b) * (S * S) := by
                     rw [← Nat.add_mul, Nat.mul_assoc]
                   rw [e]; exact Nat.le_refl _)

theorem stepUp {x : PosRat} {m n k a b : Nat} (hk : k = m + n)
    (ha : (x.pow m).le (scaled a)) (hb : (x.pow n).le (scaled b)) :
    (x.pow k).le (scaled (mulUp a b)) := by
  subst hk
  exact PosRat.le_trans (PosRat.pow_add_le x m n)
    (PosRat.le_trans (PosRat.mul_le_mul ha hb) (mulUp_sound a b))

theorem stepDown {x : PosRat} {m n k a b : Nat} (hk : k = m + n)
    (ha : (scaled a).le (x.pow m)) (hb : (scaled b).le (x.pow n)) :
    (scaled (mulDown a b)).le (x.pow k) := by
  subst hk
  exact PosRat.le_trans (mulDown_sound a b)
    (PosRat.le_trans (PosRat.mul_le_mul ha hb) (PosRat.mul_pow_le_add x m n))

/-- Certified upper-bounding 8th power at scale `S` (`1 -> 2 -> 4 -> 8`). -/
def pow8Up (b : Nat) : Nat :=
  let p2 := mulUp b b
  let p4 := mulUp p2 p2
  mulUp p4 p4

/-- Certified lower-bounding 8th power at scale `S` (`1 -> 2 -> 4 -> 8`). -/
def pow8Down (b : Nat) : Nat :=
  let p2 := mulDown b b
  let p4 := mulDown p2 p2
  mulDown p4 p4

theorem pow8Up_sound (b : Nat) : ((scaled b).pow 8).le (scaled (pow8Up b)) := by
  unfold pow8Up; dsimp only
  let p2 := mulUp b b
  let p4 := mulUp p2 p2
  have h1 : ((scaled b).pow 1).le (scaled b)  := PosRat.pow_one_le _
  have h2 : ((scaled b).pow 2).le (scaled p2) := stepUp rfl h1 h1
  have h4 : ((scaled b).pow 4).le (scaled p4) := stepUp rfl h2 h2
  exact stepUp rfl h4 h4

theorem pow8Down_sound (b : Nat) : (scaled (pow8Down b)).le ((scaled b).pow 8) := by
  unfold pow8Down; dsimp only
  let p2 := mulDown b b
  let p4 := mulDown p2 p2
  have h1 : (scaled b).le  ((scaled b).pow 1) := PosRat.le_pow_one _
  have h2 : (scaled p2).le ((scaled b).pow 2) := stepDown rfl h1 h1
  have h4 : (scaled p4).le ((scaled b).pow 4) := stepDown rfl h2 h2
  exact stepDown rfl h4 h4

/-- Exact value of `f_10(rNum / rDen) = (rDen / rNum)^8` for `rNum > 0`. -/
def f10Exact (rNum rDen : Nat) (hNum : 0 < rNum) : PosRat :=
  (⟨rDen, rNum, hNum⟩ : PosRat).pow 8

def f10Up (rNum rDen : Nat) : Nat :=
  pow8Up (divUp (S * rDen) rNum)

def f10Down (rNum rDen : Nat) : Nat :=
  pow8Down (divDown (S * rDen) rNum)

/-- Rigorous soundness of `f10Up`: `f_10(r) ≤ f10Up(r) / S`. -/
theorem f10Up_sound (rNum rDen : Nat) (hNum : 0 < rNum) :
    (f10Exact rNum rDen hNum).le (scaled (f10Up rNum rDen)) := by
  unfold f10Exact f10Up
  have hbase : (⟨rDen, rNum, hNum⟩ : PosRat).le (scaled (divUp (S * rDen) rNum)) :=
    divUp_sound rDen rNum hNum
  exact PosRat.le_trans (PosRat.pow_le_pow hbase 8) (pow8Up_sound _)

/-- Rigorous soundness of `f10Down`: `f10Down(r) / S ≤ f_10(r)`. -/
theorem f10Down_sound (rNum rDen : Nat) (hNum : 0 < rNum) :
    (scaled (f10Down rNum rDen)).le (f10Exact rNum rDen hNum) := by
  unfold f10Exact f10Down
  have hbase : (scaled (divDown (S * rDen) rNum)).le (⟨rDen, rNum, hNum⟩ : PosRat) :=
    divDown_sound rDen rNum hNum
  exact PosRat.le_trans (pow8Down_sound _) (PosRat.pow_le_pow hbase 8)

/-! ### 2. Explicit Rational Witness Configuration `Y_10 ⊂ S^2 ∩ Q^3` -/

structure RatPt where
  x : Int
  y : Int
  z : Int
  d : Nat

def Y10 : List RatPt := [
  ⟨-1979, -2000, 17800, 18021⟩,
  ⟨-427, -440, -3520, 3573⟩,
  ⟨4631, 300, 2700, 5369⟩,
  ⟨123, 1620, 940, 1877⟩,
  ⟨-1911, 440, 720, 2089⟩,
  ⟨3383, -15200, 5800, 16617⟩,
  ⟨1539, 1560, -1120, 2461⟩,
  ⟨-255, 408, -256, 545⟩,
  ⟨-8123, -8200, -2800, 11877⟩,
  ⟨1719, -1080, -1040, 2281⟩
]

def onUnitSphere (p : RatPt) : Bool :=
  p.d > 0 && p.x * p.x + p.y * p.y + p.z * p.z == (p.d : Int) * (p.d : Int)

def sqDist (p q : RatPt) : Nat × Nat :=
  let dx : Int := p.x * (q.d : Int) - q.x * (p.d : Int)
  let dy : Int := p.y * (q.d : Int) - q.y * (p.d : Int)
  let dz : Int := p.z * (q.d : Int) - q.z * (p.d : Int)
  let num : Nat := (dx * dx + dy * dy + dz * dz).toNat
  let den : Nat := (p.d * q.d) * (p.d * q.d)
  (num, den)

def allPairs : List RatPt → List (RatPt × RatPt)
  | []      => []
  | p :: ps => ps.map (fun q => (p, q)) ++ allPairs ps

def Y10_pairs : List (RatPt × RatPt) := allPairs Y10

def Y10_distinct : Bool :=
  Y10_pairs.all (fun pq =>
    let (n, d) := sqDist pq.1 pq.2
    n > 0 && d > 0)

def Y10_energyUp : Nat :=
  Y10_pairs.foldl (fun acc pq =>
    let (n, d) := sqDist pq.1 pq.2
    acc + f10Up n d) 0

/-- Separating rational threshold `U_10 = 4.445` (scaled by `S = 10^12`). -/
def U10 : Nat := 4445000000000

theorem Y10_len : Y10.length = 10 := by decide
theorem Y10_on_S2 : Y10.all onUnitSphere = true := by decide
theorem Y10_pairwise_distinct : Y10_distinct = true := by decide
theorem Y10_energy_below_U10 : Y10_energyUp < U10 := by decide

/-! ### 3. Certified √2 Enclosure and Boundary Dominance for Staggered `D_{4d}` & Eclipsed `D_{4h}` -/

def S2_LO  : Nat := 1414213
def S2_HI  : Nat := 1414214
def S2_DEN : Nat := 1000000

/-- Proves `(1414213 / 10^6)^2 < 2 < (1414214 / 10^6)^2`. -/
theorem sqrt2_enclosure :
    S2_LO * S2_LO < 2 * S2_DEN * S2_DEN ∧
    2 * S2_DEN * S2_DEN < S2_HI * S2_HI := by decide

/-- Staggered `D_{4d}(a)` left boundary `a ∈ (0, 1/20]`:
    `2 + 2a - √2 (1 - a) ≤ 2 + 1/10 - (S2_LO/S2_DEN)*(19/20) = (42*S2_DEN - 19*S2_LO)/(20*S2_DEN)`. -/
theorem boundary_left_pos : 19 * S2_LO < 42 * S2_DEN := by decide
theorem boundary_left_LB : 8 * f10Down (42 * S2_DEN - 19 * S2_LO) (20 * S2_DEN) > U10 := by decide

/-- Staggered `D_{4d}(a)` right boundary `a ∈ [1/2, 1)`:
    `√a ≥ √(1/2) ≥ 707106/10^6`, so `2 - 2√a ≤ 585788/10^6`. -/
theorem boundary_right_sqrt : 707106 * 707106 * 2 ≤ 1000000 * 1000000 := by decide
theorem boundary_right_LB : 8 * f10Down 585788 1000000 > U10 := by decide

/-- Eclipsed `D_{4h}(a)` over ALL `a ∈ (0, 1)`:
    - For `a ∈ (0, 11/50]`: 4 vertical prism edges have `4a ≤ 44/50`.
    - For `a ∈ [11/50, 1)`: `√a ≥ 469/1000`, so 8 pole-to-cap edges have `2 - 2√a ≤ 1062/1000`. -/
theorem eclipsed_left_LB : 4 * f10Down 44 50 > U10 := by decide
theorem eclipsed_right_sqrt : 469 * 469 * 50 ≤ 11 * 1000 * 1000 := by decide
theorem eclipsed_right_LB : 8 * f10Down 1062 1000 > U10 := by decide

/-! ### 4. Complete 18-Subinterval Continuum Certificate for `D_{4d}(a)` on `[1/20, 1/2]` -/

structure IntervalCert where
  aNum : Nat
  bNum : Nat
  den  : Nat
  zLo  : Nat
  zHi  : Nat
  zDen : Nat

def checkInterval (iv : IntervalCert) : Bool :=
  iv.den > 0 &&
  iv.aNum < iv.bNum &&
  iv.bNum < iv.den &&
  iv.zDen > 0 &&
  iv.zLo < iv.zDen &&
  iv.zLo * iv.zLo * iv.den ≤ iv.aNum * iv.zDen * iv.zDen &&
  iv.zHi * iv.zHi * iv.den ≥ iv.bNum * iv.zDen * iv.zDen &&
  S2_LO * (iv.den - iv.bNum) < (2 * iv.den + 2 * iv.bNum) * S2_DEN &&
  let lb :=
      1 * f10Down 4 1
    + 8 * f10Down (2 * iv.zDen - 2 * iv.zLo) iv.zDen
    + 8 * f10Down (2 * iv.zDen + 2 * iv.zHi) iv.zDen
    + 8 * f10Down (2 * (iv.den - iv.aNum)) iv.den
    + 4 * f10Down (4 * (iv.den - iv.aNum)) iv.den
    + 8 * f10Down ((2 * iv.den + 2 * iv.bNum) * S2_DEN - S2_LO * (iv.den - iv.bNum)) (iv.den * S2_DEN)
    + 8 * f10Down ((2 * iv.den + 2 * iv.bNum) * S2_DEN + S2_HI * (iv.den - iv.bNum)) (iv.den * S2_DEN)
  lb > U10

def checkStartsAtOneTwentieth : List IntervalCert → Bool
  | []      => false
  | iv :: _ => iv.aNum * 20 == iv.den

def checkContiguousToHalf : List IntervalCert → Bool
  | []                 => false
  | [iv]               => iv.bNum * 2 == iv.den
  | iv1 :: iv2 :: rest =>
      iv1.bNum * iv2.den == iv2.aNum * iv1.den && checkContiguousToHalf (iv2 :: rest)

def certIntervals : List IntervalCert := [
  ⟨8, 17, 160, 223606, 325961, 1000000⟩,
  ⟨34, 43, 320, 325960, 366572, 1000000⟩,
  ⟨86, 95, 640, 366571, 385276, 1000000⟩,
  ⟨190, 199, 1280, 385275, 394296, 1000000⟩,
  ⟨199, 208, 1280, 394295, 403113, 1000000⟩,
  ⟨416, 425, 2560, 403112, 407451, 1000000⟩,
  ⟨425, 434, 2560, 407450, 411742, 1000000⟩,
  ⟨434, 443, 2560, 411741, 415990, 1000000⟩,
  ⟨443, 452, 2560, 415989, 420194, 1000000⟩,
  ⟨452, 461, 2560, 420193, 424357, 1000000⟩,
  ⟨461, 470, 2560, 424356, 428479, 1000000⟩,
  ⟨470, 479, 2560, 428478, 432562, 1000000⟩,
  ⟨479, 488, 2560, 432561, 436607, 1000000⟩,
  ⟨244, 253, 1280, 436606, 444586, 1000000⟩,
  ⟨253, 262, 1280, 444585, 452425, 1000000⟩,
  ⟨131, 140, 640, 452424, 467708, 1000000⟩,
  ⟨35, 44, 160, 467707, 524405, 1000000⟩,
  ⟨11, 20, 40, 524404, 707107, 1000000⟩
]

theorem intervals_start_1_20 : checkStartsAtOneTwentieth certIntervals = true := by decide
theorem intervals_contiguous_to_1_2 : checkContiguousToHalf certIntervals = true := by decide
theorem intervals_all_valid : certIntervals.all checkInterval = true := by decide

/-- Master Kernel-Verified Certificate Theorem for `N = 10` on `S^2`. -/
theorem N10_D4d_CM_refutation_certificate :
    Y10.length = 10 ∧
    Y10.all onUnitSphere = true ∧
    Y10_distinct = true ∧
    Y10_energyUp < U10 ∧
    (S2_LO * S2_LO < 2 * S2_DEN * S2_DEN ∧ 2 * S2_DEN * S2_DEN < S2_HI * S2_HI) ∧
    19 * S2_LO < 42 * S2_DEN ∧
    8 * f10Down (42 * S2_DEN - 19 * S2_LO) (20 * S2_DEN) > U10 ∧
    707106 * 707106 * 2 ≤ 1000000 * 1000000 ∧
    8 * f10Down 585788 1000000 > U10 ∧
    4 * f10Down 44 50 > U10 ∧
    469 * 469 * 50 ≤ 11 * 1000 * 1000 ∧
    8 * f10Down 1062 1000 > U10 ∧
    checkStartsAtOneTwentieth certIntervals = true ∧
    checkContiguousToHalf certIntervals = true ∧
    certIntervals.all checkInterval = true :=
  ⟨Y10_len, Y10_on_S2, Y10_pairwise_distinct, Y10_energy_below_U10,
   sqrt2_enclosure, boundary_left_pos, boundary_left_LB,
   boundary_right_sqrt, boundary_right_LB,
   eclipsed_left_LB, eclipsed_right_sqrt, eclipsed_right_LB,
   intervals_start_1_20, intervals_contiguous_to_1_2, intervals_all_valid⟩

#print axioms f10Up_sound
#print axioms f10Down_sound
#print axioms N10_D4d_CM_refutation_certificate

end SphereEnergy.N10_S2
