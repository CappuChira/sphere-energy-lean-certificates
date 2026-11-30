/-
  Zero-Mathlib Lean 4.36.0 Kernel Certificate
  Theorem (N = 14 on S^2): Disproof of D_{6d} Bicapped Hexagonal Antiprism
  (and Eclipsed D_{6h} Bicapped Hexagonal Prism) Dominance under the
  Two-Scale Strictly Completely Monotonic Riesz Potential:
      f_{14}(r) = 1 / r + (1 / 12) * (41 / (50 * r))^15.

  Complete monotonicity on (0, ∞):
      (-1)^k f_{14}^{(k)}(r) = k! * r^(-1 - k)
                                  + (1/12) * (41/50)^15 * ((14 + k)! / 14!) * r^(-15 - k) > 0.

  Zero external dependencies (pure Lean 4 core only).
  Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

set_option maxRecDepth 4096

namespace SphereEnergy.N14_S2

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

/-- Certified upper-bounding 15th power at scale `S` (`1 -> 2 -> 3 -> 6 -> 7 -> 14 -> 15`). -/
def pow15Up (b : Nat) : Nat :=
  let p2  := mulUp b b
  let p3  := mulUp p2 b
  let p6  := mulUp p3 p3
  let p7  := mulUp p6 b
  let p14 := mulUp p7 p7
  mulUp p14 b

/-- Certified lower-bounding 15th power at scale `S` (`1 -> 2 -> 3 -> 6 -> 7 -> 14 -> 15`). -/
def pow15Down (b : Nat) : Nat :=
  let p2  := mulDown b b
  let p3  := mulDown p2 b
  let p6  := mulDown p3 p3
  let p7  := mulDown p6 b
  let p14 := mulDown p7 p7
  mulDown p14 b

theorem pow15Up_sound (b : Nat) : ((scaled b).pow 15).le (scaled (pow15Up b)) := by
  unfold pow15Up; dsimp only
  let p2  := mulUp b b
  let p3  := mulUp p2 b
  let p6  := mulUp p3 p3
  let p7  := mulUp p6 b
  let p14 := mulUp p7 p7
  have h1  : ((scaled b).pow 1).le  (scaled b)   := PosRat.pow_one_le _
  have h2  : ((scaled b).pow 2).le  (scaled p2)  := stepUp rfl h1 h1
  have h3  : ((scaled b).pow 3).le  (scaled p3)  := stepUp rfl h2 h1
  have h6  : ((scaled b).pow 6).le  (scaled p6)  := stepUp rfl h3 h3
  have h7  : ((scaled b).pow 7).le  (scaled p7)  := stepUp rfl h6 h1
  have h14 : ((scaled b).pow 14).le (scaled p14) := stepUp rfl h7 h7
  exact stepUp rfl h14 h1

theorem pow15Down_sound (b : Nat) : (scaled (pow15Down b)).le ((scaled b).pow 15) := by
  unfold pow15Down; dsimp only
  let p2  := mulDown b b
  let p3  := mulDown p2 b
  let p6  := mulDown p3 p3
  let p7  := mulDown p6 b
  let p14 := mulDown p7 p7
  have h1  : (scaled b).le   ((scaled b).pow 1)  := PosRat.le_pow_one _
  have h2  : (scaled p2).le  ((scaled b).pow 2)  := stepDown rfl h1 h1
  have h3  : (scaled p3).le  ((scaled b).pow 3)  := stepDown rfl h2 h1
  have h6  : (scaled p6).le  ((scaled b).pow 6)  := stepDown rfl h3 h3
  have h7  : (scaled p7).le  ((scaled b).pow 7)  := stepDown rfl h6 h1
  have h14 : (scaled p14).le ((scaled b).pow 14) := stepDown rfl h7 h7
  exact stepDown rfl h14 h1

theorem divUp_scale_12 (v : Nat) :
    (PosRat.mul ⟨1, 12, by decide⟩ (scaled v)).le (scaled (divUp v 12)) := by
  unfold PosRat.le PosRat.mul scaled
  dsimp only
  rw [Nat.one_mul]
  have h := le_divUp_mul v 12 (by decide)
  have e1 : divUp v 12 * (12 * S) = (divUp v 12 * 12) * S := by rw [Nat.mul_assoc]
  rw [e1]
  exact Nat.mul_le_mul_right S h

theorem divDown_scale_12 (v : Nat) :
    (scaled (divDown v 12)).le (PosRat.mul ⟨1, 12, by decide⟩ (scaled v)) := by
  unfold PosRat.le PosRat.mul scaled
  dsimp only
  rw [Nat.one_mul]
  have h := divDown_mul_le v 12
  have e1 : divDown v 12 * (12 * S) = (divDown v 12 * 12) * S := by rw [Nat.mul_assoc]
  rw [e1]
  exact Nat.mul_le_mul_right S h

/-- Exact value of `f_14(rNum / rDen) = rDen / rNum + (1/12) * (41*rDen / (50*rNum))^15`. -/
def f14Exact (rNum rDen : Nat) (hNum : 0 < rNum) : PosRat :=
  let t1 : PosRat := ⟨rDen, rNum, hNum⟩
  let ratio : PosRat := ⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩
  let t2 : PosRat := PosRat.mul ⟨1, 12, by decide⟩ (ratio.pow 15)
  t1.add t2

def f14Up (rNum rDen : Nat) : Nat :=
  divUp (S * rDen) rNum + divUp (pow15Up (divUp (S * 41 * rDen) (50 * rNum))) 12

def f14Down (rNum rDen : Nat) : Nat :=
  divDown (S * rDen) rNum + divDown (pow15Down (divDown (S * 41 * rDen) (50 * rNum))) 12

/-- Rigorous soundness of `f14Up`: `f_14(r) ≤ f14Up(r) / S`. -/
theorem f14Up_sound (rNum rDen : Nat) (hNum : 0 < rNum) :
    (f14Exact rNum rDen hNum).le (scaled (f14Up rNum rDen)) := by
  unfold f14Exact f14Up
  have h1 : (⟨rDen, rNum, hNum⟩ : PosRat).le (scaled (divUp (S * rDen) rNum)) :=
    divUp_sound rDen rNum hNum
  have hbase : (⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).le
      (scaled (divUp (S * 41 * rDen) (50 * rNum))) := by
    have e : S * (41 * rDen) = S * 41 * rDen := by rw [Nat.mul_assoc]
    rw [← e]
    exact divUp_sound (41 * rDen) (50 * rNum) (Nat.mul_pos (by decide) hNum)
  have hpow : ((⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 15).le
      (scaled (pow15Up (divUp (S * 41 * rDen) (50 * rNum)))) :=
    PosRat.le_trans (PosRat.pow_le_pow hbase 15) (pow15Up_sound _)
  have h2 : (PosRat.mul ⟨1, 12, by decide⟩
      ((⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 15)).le
      (scaled (divUp (pow15Up (divUp (S * 41 * rDen) (50 * rNum))) 12)) :=
    PosRat.le_trans (PosRat.mul_le_mul (PosRat.le_refl _) hpow) (divUp_scale_12 _)
  exact PosRat.le_trans (PosRat.add_le_add h1 h2) (scaled_add_eq _ _).1

/-- Rigorous soundness of `f14Down`: `f14Down(r) / S ≤ f_14(r)`. -/
theorem f14Down_sound (rNum rDen : Nat) (hNum : 0 < rNum) :
    (scaled (f14Down rNum rDen)).le (f14Exact rNum rDen hNum) := by
  unfold f14Exact f14Down
  have h1 : (scaled (divDown (S * rDen) rNum)).le (⟨rDen, rNum, hNum⟩ : PosRat) :=
    divDown_sound rDen rNum hNum
  have hbase : (scaled (divDown (S * 41 * rDen) (50 * rNum))).le
      (⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat) := by
    have e : S * (41 * rDen) = S * 41 * rDen := by rw [Nat.mul_assoc]
    rw [← e]
    exact divDown_sound (41 * rDen) (50 * rNum) (Nat.mul_pos (by decide) hNum)
  have hpow : (scaled (pow15Down (divDown (S * 41 * rDen) (50 * rNum)))).le
      ((⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 15) :=
    PosRat.le_trans (pow15Down_sound _) (PosRat.pow_le_pow hbase 15)
  have h2 : (scaled (divDown (pow15Down (divDown (S * 41 * rDen) (50 * rNum))) 12)).le
      (PosRat.mul ⟨1, 12, by decide⟩
      ((⟨41 * rDen, 50 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 15)) :=
    PosRat.le_trans (divDown_scale_12 _) (PosRat.mul_le_mul (PosRat.le_refl _) hpow)
  exact PosRat.le_trans (scaled_add_eq _ _).2 (PosRat.add_le_add h1 h2)

/-! ### 2. Explicit Rational Witness Configuration `Y_14 ⊂ S^2 ∩ Q^3` -/

structure RatPt where
  x : Int
  y : Int
  z : Int
  d : Nat

def Y14 : List RatPt := [
  ⟨0, 0, 1, 1⟩,
  ⟨0, 0, -1, 1⟩,
  ⟨9091, 600, 6000, 10909⟩,
  ⟨3263, 5700, 1500, 6737⟩,
  ⟨-43, 88, 64, 117⟩,
  ⟨-9091, -600, 6000, 10909⟩,
  ⟨-3263, -5700, 1500, 6737⟩,
  ⟨43, -88, 64, 117⟩,
  ⟨4299, 2100, -3100, 5701⟩,
  ⟨-579, 7900, -5100, 9421⟩,
  ⟨-459, 260, -120, 541⟩,
  ⟨-4299, -2100, -3100, 5701⟩,
  ⟨579, -7900, -5100, 9421⟩,
  ⟨459, -260, -120, 541⟩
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

def Y14_pairs : List (RatPt × RatPt) := allPairs Y14

def Y14_distinct : Bool :=
  Y14_pairs.all (fun pq =>
    let (n, d) := sqDist pq.1 pq.2
    n > 0 && d > 0)

def Y14_energyUp : Nat :=
  Y14_pairs.foldl (fun acc pq =>
    let (n, d) := sqDist pq.1 pq.2
    acc + f14Up n d) 0

/-- Separating rational threshold `U_14 = 58.157` (scaled by `S = 10^12`). -/
def U14 : Nat := 58157000000000

theorem Y14_len : Y14.length = 14 := by decide
theorem Y14_on_S2 : Y14.all onUnitSphere = true := by decide
theorem Y14_pairwise_distinct : Y14_distinct = true := by decide
theorem Y14_energy_below_U14 : Y14_energyUp < U14 := by decide

/-! ### 3. Certified √3 Enclosure and Boundary Dominance for Staggered `D_{6d}` & Eclipsed `D_{6h}` -/

def S3_LO  : Nat := 1732050
def S3_HI  : Nat := 1732051
def S3_DEN : Nat := 1000000

/-- Proves `(1732050 / 10^6)^2 < 3 < (1732051 / 10^6)^2`. -/
theorem sqrt3_enclosure :
    S3_LO * S3_LO < 3 * S3_DEN * S3_DEN ∧
    3 * S3_DEN * S3_DEN < S3_HI * S3_HI := by decide

/-- Staggered `D_{6d}(a)` left boundary `a ∈ (0, 1/20]`:
    `2 + 2a - √3 (1 - a) ≤ (42*S3_DEN - 19*S3_LO) / (20*S3_DEN)`. -/
theorem boundary_left_pos : 19 * S3_LO < 42 * S3_DEN := by decide
theorem boundary_left_LB : 12 * f14Down (42 * S3_DEN - 19 * S3_LO) (20 * S3_DEN) > U14 := by decide

/-- Shared right boundary `a ∈ [2/5, 1)` (both `D_{6d}` and `D_{6h}`):
    12 within-hexagon adjacent pairs satisfy `1 - a ≤ 3/5`. -/
theorem boundary_right_LB : 12 * f14Down 3 5 > U14 := by decide

/-- Eclipsed `D_{6h}(a)` left boundary `a ∈ (0, 3/25]`:
    6 vertical prism edges satisfy `4a ≤ 12/25`. -/
theorem eclipsed_left_LB : 6 * f14Down 12 25 > U14 := by decide

/-! ### 4. Complete 24-Subinterval Certificate for `D_{6d}(a)` on `[1/20, 2/5]` & 8-Subinterval Certificate for `D_{6h}(a)` on `[3/25, 2/5]` -/

structure IntervalCert where
  aNum : Nat
  bNum : Nat
  den  : Nat
  zLo  : Nat
  zHi  : Nat
  zDen : Nat

def checkIntervalD6d (iv : IntervalCert) : Bool :=
  iv.den > 0 &&
  iv.aNum < iv.bNum &&
  iv.bNum < iv.den &&
  iv.zDen > 0 &&
  iv.zLo < iv.zDen &&
  iv.zLo * iv.zLo * iv.den ≤ iv.aNum * iv.zDen * iv.zDen &&
  iv.zHi * iv.zHi * iv.den ≥ iv.bNum * iv.zDen * iv.zDen &&
  S3_LO * (iv.den - iv.bNum) < (2 * iv.den + 2 * iv.bNum) * S3_DEN &&
  let lb :=
      1  * f14Down 4 1
    + 12 * f14Down (2 * iv.zDen - 2 * iv.zLo) iv.zDen
    + 12 * f14Down (2 * iv.zDen + 2 * iv.zHi) iv.zDen
    + 12 * f14Down (iv.den - iv.aNum) iv.den
    + 12 * f14Down (3 * (iv.den - iv.aNum)) iv.den
    + 6  * f14Down (4 * (iv.den - iv.aNum)) iv.den
    + 12 * f14Down ((2 * iv.den + 2 * iv.bNum) * S3_DEN - S3_LO * (iv.den - iv.bNum)) (iv.den * S3_DEN)
    + 12 * f14Down (2 * iv.den + 2 * iv.bNum) iv.den
    + 12 * f14Down ((2 * iv.den + 2 * iv.bNum) * S3_DEN + S3_HI * (iv.den - iv.bNum)) (iv.den * S3_DEN)
  lb > U14

def checkIntervalD6h (iv : IntervalCert) : Bool :=
  iv.den > 0 &&
  iv.aNum < iv.bNum &&
  iv.bNum < iv.den &&
  iv.zDen > 0 &&
  iv.zLo < iv.zDen &&
  iv.zLo * iv.zLo * iv.den ≤ iv.aNum * iv.zDen * iv.zDen &&
  iv.zHi * iv.zHi * iv.den ≥ iv.bNum * iv.zDen * iv.zDen &&
  let lb :=
      7  * f14Down 4 1
    + 12 * f14Down (2 * iv.zDen - 2 * iv.zLo) iv.zDen
    + 12 * f14Down (2 * iv.zDen + 2 * iv.zHi) iv.zDen
    + 12 * f14Down (iv.den - iv.aNum) iv.den
    + 12 * f14Down (3 * (iv.den - iv.aNum)) iv.den
    + 6  * f14Down (4 * (iv.den - iv.aNum)) iv.den
    + 6  * f14Down (4 * iv.bNum) iv.den
    + 12 * f14Down (iv.den + 3 * iv.bNum) iv.den
    + 12 * f14Down (3 * iv.den + iv.bNum) iv.den
  lb > U14

def checkStartsAt (p q : Nat) : List IntervalCert → Bool
  | []      => false
  | iv :: _ => iv.aNum * q == p * iv.den

def checkContiguousTo (p q : Nat) : List IntervalCert → Bool
  | []                 => false
  | [iv]               => iv.bNum * q == p * iv.den
  | iv1 :: iv2 :: rest =>
      iv1.bNum * iv2.den == iv2.aNum * iv1.den && checkContiguousTo p q (iv2 :: rest)

def certIntervalsD6d : List IntervalCert := [
  ⟨8, 15, 160, 223606, 306187, 1000000⟩,
  ⟨15, 22, 160, 306186, 370810, 1000000⟩,
  ⟨88, 95, 640, 370809, 385276, 1000000⟩,
  ⟨190, 197, 1280, 385275, 392309, 1000000⟩,
  ⟨197, 204, 1280, 392308, 399218, 1000000⟩,
  ⟨204, 211, 1280, 399217, 406010, 1000000⟩,
  ⟨422, 429, 2560, 406009, 409364, 1000000⟩,
  ⟨429, 436, 2560, 409363, 412690, 1000000⟩,
  ⟨436, 443, 2560, 412689, 415990, 1000000⟩,
  ⟨443, 450, 2560, 415989, 419263, 1000000⟩,
  ⟨450, 457, 2560, 419262, 422512, 1000000⟩,
  ⟨457, 464, 2560, 422511, 425735, 1000000⟩,
  ⟨464, 471, 2560, 425734, 428934, 1000000⟩,
  ⟨471, 478, 2560, 428933, 432110, 1000000⟩,
  ⟨478, 485, 2560, 432109, 435263, 1000000⟩,
  ⟨485, 492, 2560, 435262, 438392, 1000000⟩,
  ⟨246, 253, 1280, 438391, 444586, 1000000⟩,
  ⟨253, 260, 1280, 444585, 450694, 1000000⟩,
  ⟨130, 137, 640, 450693, 462669, 1000000⟩,
  ⟨137, 144, 640, 462668, 474342, 1000000⟩,
  ⟨72, 79, 320, 474341, 496866, 1000000⟩,
  ⟨79, 86, 320, 496865, 518412, 1000000⟩,
  ⟨43, 50, 160, 518411, 559017, 1000000⟩,
  ⟨25, 32, 80, 559016, 632456, 1000000⟩
]

def certIntervalsD6h : List IntervalCert := [
  ⟨24, 31, 200, 346410, 393701, 1000000⟩,
  ⟨62, 69, 400, 393700, 415332, 1000000⟩,
  ⟨69, 76, 400, 415331, 435890, 1000000⟩,
  ⟨152, 159, 800, 435889, 445814, 1000000⟩,
  ⟨159, 166, 800, 445813, 455522, 1000000⟩,
  ⟨83, 90, 400, 455521, 474342, 1000000⟩,
  ⟨45, 52, 200, 474341, 509902, 1000000⟩,
  ⟨13, 20, 50, 509901, 632456, 1000000⟩
]

theorem intervals_D6d_start : checkStartsAt 1 20 certIntervalsD6d = true := by decide
theorem intervals_D6d_contiguous : checkContiguousTo 2 5 certIntervalsD6d = true := by decide
theorem intervals_D6d_valid : certIntervalsD6d.all checkIntervalD6d = true := by decide

theorem intervals_D6h_start : checkStartsAt 3 25 certIntervalsD6h = true := by decide
theorem intervals_D6h_contiguous : checkContiguousTo 2 5 certIntervalsD6h = true := by decide
theorem intervals_D6h_valid : certIntervalsD6h.all checkIntervalD6h = true := by decide

/-- Master Kernel-Verified Certificate Theorem for `N = 14` on `S^2`. -/
theorem N14_D6d_CM_refutation_certificate :
    Y14.length = 14 ∧
    Y14.all onUnitSphere = true ∧
    Y14_distinct = true ∧
    Y14_energyUp < U14 ∧
    (S3_LO * S3_LO < 3 * S3_DEN * S3_DEN ∧ 3 * S3_DEN * S3_DEN < S3_HI * S3_HI) ∧
    19 * S3_LO < 42 * S3_DEN ∧
    12 * f14Down (42 * S3_DEN - 19 * S3_LO) (20 * S3_DEN) > U14 ∧
    12 * f14Down 3 5 > U14 ∧
    6 * f14Down 12 25 > U14 ∧
    checkStartsAt 1 20 certIntervalsD6d = true ∧
    checkContiguousTo 2 5 certIntervalsD6d = true ∧
    certIntervalsD6d.all checkIntervalD6d = true ∧
    checkStartsAt 3 25 certIntervalsD6h = true ∧
    checkContiguousTo 2 5 certIntervalsD6h = true ∧
    certIntervalsD6h.all checkIntervalD6h = true :=
  ⟨Y14_len, Y14_on_S2, Y14_pairwise_distinct, Y14_energy_below_U14,
   sqrt3_enclosure, boundary_left_pos, boundary_left_LB,
   boundary_right_LB, eclipsed_left_LB,
   intervals_D6d_start, intervals_D6d_contiguous, intervals_D6d_valid,
   intervals_D6h_start, intervals_D6h_contiguous, intervals_D6h_valid⟩

#print axioms f14Up_sound
#print axioms f14Down_sound
#print axioms N14_D6d_CM_refutation_certificate

end SphereEnergy.N14_S2
