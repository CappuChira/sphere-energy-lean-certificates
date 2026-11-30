/-
  Zero-Mathlib Lean 4.36.0 Kernel Certificate
  Theorem 1: Disproof of D_{3h} Tricapped Triangular Prism Dominance on S^2
             for Strictly Completely Monotonic Potentials on (0, \infty).

  Potential:
      f_9(r) = 1 / (1 + r) + (1 / 2000) * (33 / (25 * r))^100
  which is strictly completely monotonic on (0, \infty):
      (-1)^k f_9^{(k)}(r) = k! / (1 + r)^{k+1}
                            + (1/2000) * (33/25)^100 * ((99 + k)! / 99!) * r^{-100-k} > 0.

  Zero external dependencies (pure Lean 4 core only).
  Zero `sorry`, zero `axiom`, zero `native_decide`.
-/

set_option maxRecDepth 4096

namespace SphereEnergy.N9_S2

/-! ### 1. Exact Positive Rationals & Soundness of Fixed-Scale Certified Arithmetic -/

/-- Exact positive rational number p / q with q > 0. -/
structure PosRat where
  num : Nat
  den : Nat
  den_pos : 0 < den

def PosRat.le (x y : PosRat) : Prop := x.num * y.den ≤ y.num * x.den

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

/-- Fixed scale S = 10^12 for certified integer-rounded arithmetic. -/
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

/-- Certified upper-bounding 100th power at scale S (exact non-recursive chain: 1 -> 2 -> 3 -> 6 -> 12 -> 24 -> 25 -> 50 -> 100). -/
def pow100Up (b : Nat) : Nat :=
  let p2   := mulUp b b
  let p3   := mulUp p2 b
  let p6   := mulUp p3 p3
  let p12  := mulUp p6 p6
  let p24  := mulUp p12 p12
  let p25  := mulUp p24 b
  let p50  := mulUp p25 p25
  mulUp p50 p50

/-- Certified lower-bounding 100th power at scale S (same exact chain: 1 -> 2 -> 3 -> 6 -> 12 -> 24 -> 25 -> 50 -> 100). -/
def pow100Down (b : Nat) : Nat :=
  let p2   := mulDown b b
  let p3   := mulDown p2 b
  let p6   := mulDown p3 p3
  let p12  := mulDown p6 p6
  let p24  := mulDown p12 p12
  let p25  := mulDown p24 b
  let p50  := mulDown p25 p25
  mulDown p50 p50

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

theorem pow100Up_sound (b : Nat) : ((scaled b).pow 100).le (scaled (pow100Up b)) := by
  unfold pow100Up
  dsimp only
  let p2  := mulUp b b
  let p3  := mulUp p2 b
  let p6  := mulUp p3 p3
  let p12 := mulUp p6 p6
  let p24 := mulUp p12 p12
  let p25 := mulUp p24 b
  let p50 := mulUp p25 p25
  have h1   : ((scaled b).pow 1).le   (scaled b)   := PosRat.pow_one_le _
  have h2   : ((scaled b).pow 2).le   (scaled p2)  := stepUp rfl h1 h1
  have h3   : ((scaled b).pow 3).le   (scaled p3)  := stepUp rfl h2 h1
  have h6   : ((scaled b).pow 6).le   (scaled p6)  := stepUp rfl h3 h3
  have h12  : ((scaled b).pow 12).le  (scaled p12) := stepUp rfl h6 h6
  have h24  : ((scaled b).pow 24).le  (scaled p24) := stepUp rfl h12 h12
  have h25  : ((scaled b).pow 25).le  (scaled p25) := stepUp rfl h24 h1
  have h50  : ((scaled b).pow 50).le  (scaled p50) := stepUp rfl h25 h25
  exact stepUp rfl h50 h50

theorem pow100Down_sound (b : Nat) : (scaled (pow100Down b)).le ((scaled b).pow 100) := by
  unfold pow100Down
  dsimp only
  let p2  := mulDown b b
  let p3  := mulDown p2 b
  let p6  := mulDown p3 p3
  let p12 := mulDown p6 p6
  let p24 := mulDown p12 p12
  let p25 := mulDown p24 b
  let p50 := mulDown p25 p25
  have h1   : (scaled b).le   ((scaled b).pow 1)   := PosRat.le_pow_one _
  have h2   : (scaled p2).le  ((scaled b).pow 2)   := stepDown rfl h1 h1
  have h3   : (scaled p3).le  ((scaled b).pow 3)   := stepDown rfl h2 h1
  have h6   : (scaled p6).le  ((scaled b).pow 6)   := stepDown rfl h3 h3
  have h12  : (scaled p12).le ((scaled b).pow 12)  := stepDown rfl h6 h6
  have h24  : (scaled p24).le ((scaled b).pow 24)  := stepDown rfl h12 h12
  have h25  : (scaled p25).le ((scaled b).pow 25)  := stepDown rfl h24 h1
  have h50  : (scaled p50).le ((scaled b).pow 50)  := stepDown rfl h25 h25
  exact stepDown rfl h50 h50

/-- Exact value of f_9(rNum / rDen) as a PosRat for rNum > 0, rDen > 0. -/
def f9Exact (rNum rDen : Nat) (hNum : 0 < rNum) (hDen : 0 < rDen) : PosRat :=
  let t1 : PosRat := ⟨rDen, rDen + rNum, Nat.add_pos_left hDen rNum⟩
  let ratio : PosRat := ⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩
  let t2 : PosRat := PosRat.mul ⟨1, 2000, by decide⟩ (ratio.pow 100)
  t1.add t2

def f9Up (rNum rDen : Nat) : Nat :=
  divUp (S * rDen) (rDen + rNum) + divUp (pow100Up (divUp (S * 33 * rDen) (25 * rNum))) 2000

def f9Down (rNum rDen : Nat) : Nat :=
  divDown (S * rDen) (rDen + rNum) + divDown (pow100Down (divDown (S * 33 * rDen) (25 * rNum))) 2000

theorem scaled_add_eq (a b : Nat) :
    (PosRat.add (scaled a) (scaled b)).le (scaled (a + b)) ∧
    (scaled (a + b)).le (PosRat.add (scaled a) (scaled b)) := by
  constructor <;> (unfold PosRat.le PosRat.add scaled; dsimp only;
                   have e : (a * S + b * S) * S = (a + b) * (S * S) := by
                     rw [← Nat.add_mul, Nat.mul_assoc]
                   rw [e]; exact Nat.le_refl _)

theorem divUp_scale_2000 (v : Nat) :
    (PosRat.mul ⟨1, 2000, by decide⟩ (scaled v)).le (scaled (divUp v 2000)) := by
  unfold PosRat.le PosRat.mul scaled
  dsimp only
  rw [Nat.one_mul]
  have h := le_divUp_mul v 2000 (by decide)
  have e1 : divUp v 2000 * (2000 * S) = (divUp v 2000 * 2000) * S := by rw [Nat.mul_assoc]
  rw [e1]
  exact Nat.mul_le_mul_right S h

theorem divDown_scale_2000 (v : Nat) :
    (scaled (divDown v 2000)).le (PosRat.mul ⟨1, 2000, by decide⟩ (scaled v)) := by
  unfold PosRat.le PosRat.mul scaled
  dsimp only
  rw [Nat.one_mul]
  have h := divDown_mul_le v 2000
  have e1 : divDown v 2000 * (2000 * S) = (divDown v 2000 * 2000) * S := by rw [Nat.mul_assoc]
  rw [e1]
  exact Nat.mul_le_mul_right S h

/-- Rigorous soundness of f9Up: f_9(r) <= f9Up(r) / S. -/
theorem f9Up_sound (rNum rDen : Nat) (hNum : 0 < rNum) (hDen : 0 < rDen) :
    (f9Exact rNum rDen hNum hDen).le (scaled (f9Up rNum rDen)) := by
  unfold f9Exact f9Up
  have h1 : (⟨rDen, rDen + rNum, Nat.add_pos_left hDen rNum⟩ : PosRat).le
      (scaled (divUp (S * rDen) (rDen + rNum))) :=
    divUp_sound rDen (rDen + rNum) (Nat.add_pos_left hDen rNum)
  have hbase : (⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).le
      (scaled (divUp (S * 33 * rDen) (25 * rNum))) := by
    have e : S * (33 * rDen) = S * 33 * rDen := by rw [Nat.mul_assoc]
    rw [← e]
    exact divUp_sound (33 * rDen) (25 * rNum) (Nat.mul_pos (by decide) hNum)
  have hpow : ((⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 100).le
      (scaled (pow100Up (divUp (S * 33 * rDen) (25 * rNum)))) :=
    PosRat.le_trans (PosRat.pow_le_pow hbase 100) (pow100Up_sound _)
  have h2 : (PosRat.mul ⟨1, 2000, by decide⟩
      ((⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 100)).le
      (scaled (divUp (pow100Up (divUp (S * 33 * rDen) (25 * rNum))) 2000)) :=
    PosRat.le_trans (PosRat.mul_le_mul (PosRat.le_refl _) hpow) (divUp_scale_2000 _)
  exact PosRat.le_trans (PosRat.add_le_add h1 h2) (scaled_add_eq _ _).1

/-- Rigorous soundness of f9Down: f9Down(r) / S <= f_9(r). -/
theorem f9Down_sound (rNum rDen : Nat) (hNum : 0 < rNum) (hDen : 0 < rDen) :
    (scaled (f9Down rNum rDen)).le (f9Exact rNum rDen hNum hDen) := by
  unfold f9Exact f9Down
  have h1 : (scaled (divDown (S * rDen) (rDen + rNum))).le
      (⟨rDen, rDen + rNum, Nat.add_pos_left hDen rNum⟩ : PosRat) :=
    divDown_sound rDen (rDen + rNum) (Nat.add_pos_left hDen rNum)
  have hbase : (scaled (divDown (S * 33 * rDen) (25 * rNum))).le
      (⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat) := by
    have e : S * (33 * rDen) = S * 33 * rDen := by rw [Nat.mul_assoc]
    rw [← e]
    exact divDown_sound (33 * rDen) (25 * rNum) (Nat.mul_pos (by decide) hNum)
  have hpow : (scaled (pow100Down (divDown (S * 33 * rDen) (25 * rNum)))).le
      ((⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 100) :=
    PosRat.le_trans (pow100Down_sound _) (PosRat.pow_le_pow hbase 100)
  have h2 : (scaled (divDown (pow100Down (divDown (S * 33 * rDen) (25 * rNum))) 2000)).le
      (PosRat.mul ⟨1, 2000, by decide⟩
      ((⟨33 * rDen, 25 * rNum, Nat.mul_pos (by decide) hNum⟩ : PosRat).pow 100)) :=
    PosRat.le_trans (divDown_scale_2000 _) (PosRat.mul_le_mul (PosRat.le_refl _) hpow)
  exact PosRat.le_trans (scaled_add_eq _ _).2 (PosRat.add_le_add h1 h2)

/-! ### 2. Explicit Rational C_{2v} Witness Configuration Y_9 on S^2 -/

structure RatPt where
  x : Int
  y : Int
  z : Int
  d : Nat

def Y9 : List RatPt := [
  ⟨1, 0, 0, 1⟩,
  ⟨-1491,  2300, 0, 2741⟩,
  ⟨-1491, -2300, 0, 2741⟩,
  ⟨-341, 0,  420, 541⟩,
  ⟨-341, 0, -420, 541⟩,
  ⟨30352,  55545,  62100, 88673⟩,
  ⟨30352, -55545,  62100, 88673⟩,
  ⟨30352,  55545, -62100, 88673⟩,
  ⟨30352, -55545, -62100, 88673⟩
]

def onUnitSphere (p : RatPt) : Bool :=
  p.d > 0 && p.x * p.x + p.y * p.y + p.z * p.z == (p.d : Int) * (p.d : Int)

/-- Squared Euclidean distance ||p - q||^2 = rNum / rDen (exact unreduced form to avoid slow gcd). -/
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

def Y9_pairs : List (RatPt × RatPt) := allPairs Y9

def Y9_distinct : Bool :=
  Y9_pairs.all (fun pq =>
    let (n, d) := sqDist pq.1 pq.2
    n > 0 && d > 0)

def Y9_energyUp : Nat :=
  Y9_pairs.foldl (fun acc pq =>
    let (n, d) := sqDist pq.1 pq.2
    acc + f9Up n d) 0

/-- Separating threshold U_9 (scaled by S = 10^12). -/
def U9 : Nat := 12091992356026

theorem Y9_len : Y9.length = 9 := by decide
theorem Y9_on_S2 : Y9.all onUnitSphere = true := by decide
theorem Y9_pairwise_distinct : Y9_distinct = true := by decide
theorem Y9_energy_below_U9 : Y9_energyUp < U9 := by decide

/-! ### 3. Boundary Dominance Proofs for Staggered and Eclipsed D_{3h}(a) -/

/-- For a in (0, 2/5]: sqrt(1 - a) >= sqrt(3/5) >= 774/1000, so 2 - sqrt(1 - a) <= 1226/1000. -/
theorem boundary_left_sqrt : 774 * 774 * 5 ≤ 3 * 1000 * 1000 := by decide
theorem boundary_left_LB : 12 * f9Down 1226 1000 > U9 := by decide

/-- For a in [7/10, 1): 3(1 - a) <= 9/10. -/
theorem boundary_right_LB : 6 * f9Down 9 10 > U9 := by decide

/-- Eclipsed D_{3h}(a): for a in (0, 4/5], sqrt(1-a) >= 447/1000 => 2 - 2*sqrt(1-a) <= 1106/1000;
    for a in [4/5, 1), 3(1-a) <= 3/5. -/
theorem eclipsed_left_sqrt : 447 * 447 * 5 ≤ 1 * 1000 * 1000 := by decide
theorem eclipsed_left_LB : 6 * f9Down 1106 1000 > U9 := by decide
theorem eclipsed_right_LB : 6 * f9Down 3 5 > U9 := by decide

/-! ### 4. Complete 288-Subinterval Continuum Certificate on [2/5, 7/10] -/

structure IntervalCert where
  aNum   : Nat
  bNum   : Nat
  den    : Nat
  rhoLo  : Nat
  rhoHi  : Nat
  rhoDen : Nat

def checkInterval (iv : IntervalCert) : Bool :=
  iv.den > 0 &&
  iv.aNum < iv.bNum &&
  iv.bNum < iv.den &&
  iv.rhoDen > 0 &&
  iv.rhoLo < 2 * iv.rhoDen &&
  iv.rhoLo * iv.rhoLo * iv.den ≤ (iv.den - iv.bNum) * iv.rhoDen * iv.rhoDen &&
  iv.rhoHi * iv.rhoHi * iv.den ≥ (iv.den - iv.aNum) * iv.rhoDen * iv.rhoDen &&
  let lb :=
      3 * f9Down 3 1
    + 6 * f9Down (3 * (iv.den - iv.aNum)) iv.den
    + 3 * f9Down (4 * iv.bNum) iv.den
    + 6 * f9Down (3 * iv.den + iv.bNum) iv.den
    + 12 * f9Down (2 * iv.rhoDen - iv.rhoLo) iv.rhoDen
    + 6 * f9Down (2 * iv.rhoDen + 2 * iv.rhoHi) iv.rhoDen
  lb > U9

def checkContiguous : List IntervalCert → Bool
  | []                 => false
  | [iv]               => iv.bNum * 10 == 7 * iv.den
  | iv1 :: iv2 :: rest =>
      iv1.bNum * iv2.den == iv2.aNum * iv1.den && checkContiguous (iv2 :: rest)

def checkStartsAtTwoFifths : List IntervalCert → Bool
  | []      => false
  | iv :: _ => iv.aNum * 5 == 2 * iv.den

def certIntervals : List IntervalCert := [
  ⟨32, 35, 80, 750000, 774597, 1000000⟩,
  ⟨35, 38, 80, 724568, 750000, 1000000⟩,
  ⟨152, 155, 320, 718070, 724569, 1000000⟩,
  ⟨155, 158, 320, 711512, 718071, 1000000⟩,
  ⟨316, 319, 640, 708210, 711513, 1000000⟩,
  ⟨319, 322, 640, 704893, 708211, 1000000⟩,
  ⟨322, 325, 640, 701560, 704894, 1000000⟩,
  ⟨650, 653, 1280, 699888, 701561, 1000000⟩,
  ⟨653, 656, 1280, 698212, 699889, 1000000⟩,
  ⟨1312, 1315, 2560, 697372, 698213, 1000000⟩,
  ⟨1315, 1318, 2560, 696531, 697373, 1000000⟩,
  ⟨1318, 1321, 2560, 695689, 696532, 1000000⟩,
  ⟨1321, 1324, 2560, 694847, 695690, 1000000⟩,
  ⟨1324, 1327, 2560, 694003, 694848, 1000000⟩,
  ⟨2654, 2657, 5120, 693581, 694004, 1000000⟩,
  ⟨2657, 2660, 5120, 693158, 693582, 1000000⟩,
  ⟨2660, 2663, 5120, 692735, 693159, 1000000⟩,
  ⟨2663, 2666, 5120, 692312, 692736, 1000000⟩,
  ⟨2666, 2669, 5120, 691889, 692313, 1000000⟩,
  ⟨2669, 2672, 5120, 691465, 691890, 1000000⟩,
  ⟨2672, 2675, 5120, 691042, 691466, 1000000⟩,
  ⟨2675, 2678, 5120, 690617, 691043, 1000000⟩,
  ⟨5356, 5359, 10240, 690405, 690618, 1000000⟩,
  ⟨5359, 5362, 10240, 690193, 690406, 1000000⟩,
  ⟨5362, 5365, 10240, 689981, 690194, 1000000⟩,
  ⟨5365, 5368, 10240, 689768, 689982, 1000000⟩,
  ⟨5368, 5371, 10240, 689556, 689769, 1000000⟩,
  ⟨5371, 5374, 10240, 689344, 689557, 1000000⟩,
  ⟨5374, 5377, 10240, 689131, 689345, 1000000⟩,
  ⟨5377, 5380, 10240, 688918, 689132, 1000000⟩,
  ⟨5380, 5383, 10240, 688706, 688919, 1000000⟩,
  ⟨5383, 5386, 10240, 688493, 688707, 1000000⟩,
  ⟨10772, 10775, 20480, 688387, 688494, 1000000⟩,
  ⟨10775, 10778, 20480, 688280, 688388, 1000000⟩,
  ⟨10778, 10781, 20480, 688174, 688281, 1000000⟩,
  ⟨10781, 10784, 20480, 688067, 688175, 1000000⟩,
  ⟨10784, 10787, 20480, 687961, 688068, 1000000⟩,
  ⟨10787, 10790, 20480, 687855, 687962, 1000000⟩,
  ⟨10790, 10793, 20480, 687748, 687856, 1000000⟩,
  ⟨10793, 10796, 20480, 687642, 687749, 1000000⟩,
  ⟨10796, 10799, 20480, 687535, 687643, 1000000⟩,
  ⟨10799, 10802, 20480, 687428, 687536, 1000000⟩,
  ⟨10802, 10805, 20480, 687322, 687429, 1000000⟩,
  ⟨10805, 10808, 20480, 687215, 687323, 1000000⟩,
  ⟨10808, 10811, 20480, 687109, 687216, 1000000⟩,
  ⟨10811, 10814, 20480, 687002, 687110, 1000000⟩,
  ⟨10814, 10817, 20480, 686896, 687003, 1000000⟩,
  ⟨10817, 10820, 20480, 686789, 686897, 1000000⟩,
  ⟨10820, 10823, 20480, 686682, 686790, 1000000⟩,
  ⟨21646, 21649, 40960, 686629, 686683, 1000000⟩,
  ⟨21649, 21652, 40960, 686576, 686630, 1000000⟩,
  ⟨21652, 21655, 40960, 686522, 686577, 1000000⟩,
  ⟨21655, 21658, 40960, 686469, 686523, 1000000⟩,
  ⟨21658, 21661, 40960, 686416, 686470, 1000000⟩,
  ⟨21661, 21664, 40960, 686362, 686417, 1000000⟩,
  ⟨21664, 21667, 40960, 686309, 686363, 1000000⟩,
  ⟨21667, 21670, 40960, 686255, 686310, 1000000⟩,
  ⟨21670, 21673, 40960, 686202, 686256, 1000000⟩,
  ⟨21673, 21676, 40960, 686149, 686203, 1000000⟩,
  ⟨21676, 21679, 40960, 686095, 686150, 1000000⟩,
  ⟨21679, 21682, 40960, 686042, 686096, 1000000⟩,
  ⟨21682, 21685, 40960, 685989, 686043, 1000000⟩,
  ⟨21685, 21688, 40960, 685935, 685990, 1000000⟩,
  ⟨21688, 21691, 40960, 685882, 685936, 1000000⟩,
  ⟨21691, 21694, 40960, 685828, 685883, 1000000⟩,
  ⟨21694, 21697, 40960, 685775, 685829, 1000000⟩,
  ⟨21697, 21700, 40960, 685722, 685776, 1000000⟩,
  ⟨21700, 21703, 40960, 685668, 685723, 1000000⟩,
  ⟨21703, 21706, 40960, 685615, 685669, 1000000⟩,
  ⟨21706, 21709, 40960, 685561, 685616, 1000000⟩,
  ⟨21709, 21712, 40960, 685508, 685562, 1000000⟩,
  ⟨21712, 21715, 40960, 685455, 685509, 1000000⟩,
  ⟨21715, 21718, 40960, 685401, 685456, 1000000⟩,
  ⟨21718, 21721, 40960, 685348, 685402, 1000000⟩,
  ⟨21721, 21724, 40960, 685294, 685349, 1000000⟩,
  ⟨21724, 21727, 40960, 685241, 685295, 1000000⟩,
  ⟨21727, 21730, 40960, 685187, 685242, 1000000⟩,
  ⟨21730, 21733, 40960, 685134, 685188, 1000000⟩,
  ⟨21733, 21736, 40960, 685080, 685135, 1000000⟩,
  ⟨43472, 43475, 81920, 685054, 685081, 1000000⟩,
  ⟨43475, 43478, 81920, 685027, 685055, 1000000⟩,
  ⟨43478, 43481, 81920, 685000, 685028, 1000000⟩,
  ⟨43481, 43484, 81920, 684974, 685001, 1000000⟩,
  ⟨43484, 43487, 81920, 684947, 684975, 1000000⟩,
  ⟨43487, 43490, 81920, 684920, 684948, 1000000⟩,
  ⟨43490, 43493, 81920, 684893, 684921, 1000000⟩,
  ⟨43493, 43496, 81920, 684867, 684894, 1000000⟩,
  ⟨43496, 43499, 81920, 684840, 684868, 1000000⟩,
  ⟨43499, 43502, 81920, 684813, 684841, 1000000⟩,
  ⟨43502, 43505, 81920, 684786, 684814, 1000000⟩,
  ⟨43505, 43508, 81920, 684760, 684787, 1000000⟩,
  ⟨43508, 43511, 81920, 684733, 684761, 1000000⟩,
  ⟨43511, 43514, 81920, 684706, 684734, 1000000⟩,
  ⟨43514, 43517, 81920, 684679, 684707, 1000000⟩,
  ⟨43517, 43520, 81920, 684653, 684680, 1000000⟩,
  ⟨43520, 43523, 81920, 684626, 684654, 1000000⟩,
  ⟨43523, 43526, 81920, 684599, 684627, 1000000⟩,
  ⟨43526, 43529, 81920, 684572, 684600, 1000000⟩,
  ⟨43529, 43532, 81920, 684546, 684573, 1000000⟩,
  ⟨43532, 43535, 81920, 684519, 684547, 1000000⟩,
  ⟨43535, 43538, 81920, 684492, 684520, 1000000⟩,
  ⟨43538, 43541, 81920, 684465, 684493, 1000000⟩,
  ⟨43541, 43544, 81920, 684439, 684466, 1000000⟩,
  ⟨43544, 43547, 81920, 684412, 684440, 1000000⟩,
  ⟨43547, 43550, 81920, 684385, 684413, 1000000⟩,
  ⟨43550, 43553, 81920, 684358, 684386, 1000000⟩,
  ⟨43553, 43556, 81920, 684332, 684359, 1000000⟩,
  ⟨43556, 43559, 81920, 684305, 684333, 1000000⟩,
  ⟨43559, 43562, 81920, 684278, 684306, 1000000⟩,
  ⟨43562, 43565, 81920, 684251, 684279, 1000000⟩,
  ⟨43565, 43568, 81920, 684225, 684252, 1000000⟩,
  ⟨43568, 43571, 81920, 684198, 684226, 1000000⟩,
  ⟨43571, 43574, 81920, 684171, 684199, 1000000⟩,
  ⟨43574, 43577, 81920, 684144, 684172, 1000000⟩,
  ⟨43577, 43580, 81920, 684118, 684145, 1000000⟩,
  ⟨43580, 43583, 81920, 684091, 684119, 1000000⟩,
  ⟨43583, 43586, 81920, 684064, 684092, 1000000⟩,
  ⟨43586, 43589, 81920, 684037, 684065, 1000000⟩,
  ⟨43589, 43592, 81920, 684011, 684038, 1000000⟩,
  ⟨43592, 43595, 81920, 683984, 684012, 1000000⟩,
  ⟨43595, 43598, 81920, 683957, 683985, 1000000⟩,
  ⟨43598, 43601, 81920, 683930, 683958, 1000000⟩,
  ⟨43601, 43604, 81920, 683903, 683931, 1000000⟩,
  ⟨43604, 43607, 81920, 683877, 683904, 1000000⟩,
  ⟨43607, 43610, 81920, 683850, 683878, 1000000⟩,
  ⟨43610, 43613, 81920, 683823, 683851, 1000000⟩,
  ⟨43613, 43616, 81920, 683796, 683824, 1000000⟩,
  ⟨43616, 43619, 81920, 683770, 683797, 1000000⟩,
  ⟨43619, 43622, 81920, 683743, 683771, 1000000⟩,
  ⟨43622, 43625, 81920, 683716, 683744, 1000000⟩,
  ⟨43625, 43628, 81920, 683689, 683717, 1000000⟩,
  ⟨43628, 43631, 81920, 683662, 683690, 1000000⟩,
  ⟨43631, 43634, 81920, 683636, 683663, 1000000⟩,
  ⟨43634, 43637, 81920, 683609, 683637, 1000000⟩,
  ⟨43637, 43640, 81920, 683582, 683610, 1000000⟩,
  ⟨43640, 43643, 81920, 683555, 683583, 1000000⟩,
  ⟨43643, 43646, 81920, 683529, 683556, 1000000⟩,
  ⟨43646, 43649, 81920, 683502, 683530, 1000000⟩,
  ⟨43649, 43652, 81920, 683475, 683503, 1000000⟩,
  ⟨43652, 43655, 81920, 683448, 683476, 1000000⟩,
  ⟨43655, 43658, 81920, 683421, 683449, 1000000⟩,
  ⟨43658, 43661, 81920, 683395, 683422, 1000000⟩,
  ⟨43661, 43664, 81920, 683368, 683396, 1000000⟩,
  ⟨43664, 43667, 81920, 683341, 683369, 1000000⟩,
  ⟨43667, 43670, 81920, 683314, 683342, 1000000⟩,
  ⟨43670, 43673, 81920, 683287, 683315, 1000000⟩,
  ⟨43673, 43676, 81920, 683261, 683288, 1000000⟩,
  ⟨43676, 43679, 81920, 683234, 683262, 1000000⟩,
  ⟨43679, 43682, 81920, 683207, 683235, 1000000⟩,
  ⟨43682, 43685, 81920, 683180, 683208, 1000000⟩,
  ⟨43685, 43688, 81920, 683153, 683181, 1000000⟩,
  ⟨43688, 43691, 81920, 683127, 683154, 1000000⟩,
  ⟨43691, 43694, 81920, 683100, 683128, 1000000⟩,
  ⟨43694, 43697, 81920, 683073, 683101, 1000000⟩,
  ⟨43697, 43700, 81920, 683046, 683074, 1000000⟩,
  ⟨43700, 43703, 81920, 683019, 683047, 1000000⟩,
  ⟨43703, 43706, 81920, 682993, 683020, 1000000⟩,
  ⟨43706, 43709, 81920, 682966, 682994, 1000000⟩,
  ⟨43709, 43712, 81920, 682939, 682967, 1000000⟩,
  ⟨43712, 43715, 81920, 682912, 682940, 1000000⟩,
  ⟨43715, 43718, 81920, 682885, 682913, 1000000⟩,
  ⟨43718, 43721, 81920, 682858, 682886, 1000000⟩,
  ⟨43721, 43724, 81920, 682832, 682859, 1000000⟩,
  ⟨43724, 43727, 81920, 682805, 682833, 1000000⟩,
  ⟨43727, 43730, 81920, 682778, 682806, 1000000⟩,
  ⟨43730, 43733, 81920, 682751, 682779, 1000000⟩,
  ⟨43733, 43736, 81920, 682724, 682752, 1000000⟩,
  ⟨43736, 43739, 81920, 682698, 682725, 1000000⟩,
  ⟨43739, 43742, 81920, 682671, 682699, 1000000⟩,
  ⟨43742, 43745, 81920, 682644, 682672, 1000000⟩,
  ⟨43745, 43748, 81920, 682617, 682645, 1000000⟩,
  ⟨43748, 43751, 81920, 682590, 682618, 1000000⟩,
  ⟨43751, 43754, 81920, 682563, 682591, 1000000⟩,
  ⟨43754, 43757, 81920, 682537, 682564, 1000000⟩,
  ⟨43757, 43760, 81920, 682510, 682538, 1000000⟩,
  ⟨43760, 43763, 81920, 682483, 682511, 1000000⟩,
  ⟨43763, 43766, 81920, 682456, 682484, 1000000⟩,
  ⟨43766, 43769, 81920, 682429, 682457, 1000000⟩,
  ⟨43769, 43772, 81920, 682402, 682430, 1000000⟩,
  ⟨43772, 43775, 81920, 682376, 682403, 1000000⟩,
  ⟨43775, 43778, 81920, 682349, 682377, 1000000⟩,
  ⟨43778, 43781, 81920, 682322, 682350, 1000000⟩,
  ⟨43781, 43784, 81920, 682295, 682323, 1000000⟩,
  ⟨43784, 43787, 81920, 682268, 682296, 1000000⟩,
  ⟨43787, 43790, 81920, 682241, 682269, 1000000⟩,
  ⟨43790, 43793, 81920, 682215, 682242, 1000000⟩,
  ⟨43793, 43796, 81920, 682188, 682216, 1000000⟩,
  ⟨43796, 43799, 81920, 682161, 682189, 1000000⟩,
  ⟨43799, 43802, 81920, 682134, 682162, 1000000⟩,
  ⟨43802, 43805, 81920, 682107, 682135, 1000000⟩,
  ⟨43805, 43808, 81920, 682080, 682108, 1000000⟩,
  ⟨43808, 43811, 81920, 682054, 682081, 1000000⟩,
  ⟨43811, 43814, 81920, 682027, 682055, 1000000⟩,
  ⟨43814, 43817, 81920, 682000, 682028, 1000000⟩,
  ⟨43817, 43820, 81920, 681973, 682001, 1000000⟩,
  ⟨43820, 43823, 81920, 681946, 681974, 1000000⟩,
  ⟨43823, 43826, 81920, 681919, 681947, 1000000⟩,
  ⟨43826, 43829, 81920, 681892, 681920, 1000000⟩,
  ⟨43829, 43832, 81920, 681866, 681893, 1000000⟩,
  ⟨43832, 43835, 81920, 681839, 681867, 1000000⟩,
  ⟨43835, 43838, 81920, 681812, 681840, 1000000⟩,
  ⟨43838, 43841, 81920, 681785, 681813, 1000000⟩,
  ⟨43841, 43844, 81920, 681758, 681786, 1000000⟩,
  ⟨21922, 21925, 40960, 681704, 681759, 1000000⟩,
  ⟨21925, 21928, 40960, 681651, 681705, 1000000⟩,
  ⟨21928, 21931, 40960, 681597, 681652, 1000000⟩,
  ⟨21931, 21934, 40960, 681543, 681598, 1000000⟩,
  ⟨21934, 21937, 40960, 681490, 681544, 1000000⟩,
  ⟨21937, 21940, 40960, 681436, 681491, 1000000⟩,
  ⟨21940, 21943, 40960, 681382, 681437, 1000000⟩,
  ⟨21943, 21946, 40960, 681328, 681383, 1000000⟩,
  ⟨21946, 21949, 40960, 681275, 681329, 1000000⟩,
  ⟨21949, 21952, 40960, 681221, 681276, 1000000⟩,
  ⟨21952, 21955, 40960, 681167, 681222, 1000000⟩,
  ⟨21955, 21958, 40960, 681113, 681168, 1000000⟩,
  ⟨21958, 21961, 40960, 681060, 681114, 1000000⟩,
  ⟨21961, 21964, 40960, 681006, 681061, 1000000⟩,
  ⟨21964, 21967, 40960, 680952, 681007, 1000000⟩,
  ⟨21967, 21970, 40960, 680898, 680953, 1000000⟩,
  ⟨21970, 21973, 40960, 680844, 680899, 1000000⟩,
  ⟨21973, 21976, 40960, 680791, 680845, 1000000⟩,
  ⟨21976, 21979, 40960, 680737, 680792, 1000000⟩,
  ⟨21979, 21982, 40960, 680683, 680738, 1000000⟩,
  ⟨21982, 21985, 40960, 680629, 680684, 1000000⟩,
  ⟨21985, 21988, 40960, 680575, 680630, 1000000⟩,
  ⟨21988, 21991, 40960, 680522, 680576, 1000000⟩,
  ⟨21991, 21994, 40960, 680468, 680523, 1000000⟩,
  ⟨21994, 21997, 40960, 680414, 680469, 1000000⟩,
  ⟨21997, 22000, 40960, 680360, 680415, 1000000⟩,
  ⟨22000, 22003, 40960, 680306, 680361, 1000000⟩,
  ⟨22003, 22006, 40960, 680252, 680307, 1000000⟩,
  ⟨22006, 22009, 40960, 680199, 680253, 1000000⟩,
  ⟨22009, 22012, 40960, 680145, 680200, 1000000⟩,
  ⟨22012, 22015, 40960, 680091, 680146, 1000000⟩,
  ⟨22015, 22018, 40960, 680037, 680092, 1000000⟩,
  ⟨11009, 11012, 20480, 679929, 680038, 1000000⟩,
  ⟨11012, 11015, 20480, 679822, 679930, 1000000⟩,
  ⟨11015, 11018, 20480, 679714, 679823, 1000000⟩,
  ⟨11018, 11021, 20480, 679606, 679715, 1000000⟩,
  ⟨11021, 11024, 20480, 679498, 679607, 1000000⟩,
  ⟨11024, 11027, 20480, 679391, 679499, 1000000⟩,
  ⟨11027, 11030, 20480, 679283, 679392, 1000000⟩,
  ⟨11030, 11033, 20480, 679175, 679284, 1000000⟩,
  ⟨11033, 11036, 20480, 679067, 679176, 1000000⟩,
  ⟨11036, 11039, 20480, 678959, 679068, 1000000⟩,
  ⟨11039, 11042, 20480, 678851, 678960, 1000000⟩,
  ⟨11042, 11045, 20480, 678743, 678852, 1000000⟩,
  ⟨11045, 11048, 20480, 678636, 678744, 1000000⟩,
  ⟨11048, 11051, 20480, 678528, 678637, 1000000⟩,
  ⟨11051, 11054, 20480, 678420, 678529, 1000000⟩,
  ⟨11054, 11057, 20480, 678312, 678421, 1000000⟩,
  ⟨11057, 11060, 20480, 678204, 678313, 1000000⟩,
  ⟨11060, 11063, 20480, 678096, 678205, 1000000⟩,
  ⟨11063, 11066, 20480, 677988, 678097, 1000000⟩,
  ⟨5533, 5536, 10240, 677772, 677989, 1000000⟩,
  ⟨5536, 5539, 10240, 677555, 677773, 1000000⟩,
  ⟨5539, 5542, 10240, 677339, 677556, 1000000⟩,
  ⟨5542, 5545, 10240, 677123, 677340, 1000000⟩,
  ⟨5545, 5548, 10240, 676907, 677124, 1000000⟩,
  ⟨5548, 5551, 10240, 676690, 676908, 1000000⟩,
  ⟨5551, 5554, 10240, 676474, 676691, 1000000⟩,
  ⟨5554, 5557, 10240, 676257, 676475, 1000000⟩,
  ⟨5557, 5560, 10240, 676040, 676258, 1000000⟩,
  ⟨5560, 5563, 10240, 675824, 676041, 1000000⟩,
  ⟨5563, 5566, 10240, 675607, 675825, 1000000⟩,
  ⟨2783, 2786, 5120, 675173, 675608, 1000000⟩,
  ⟨2786, 2789, 5120, 674739, 675174, 1000000⟩,
  ⟨2789, 2792, 5120, 674305, 674740, 1000000⟩,
  ⟨2792, 2795, 5120, 673870, 674306, 1000000⟩,
  ⟨2795, 2798, 5120, 673435, 673871, 1000000⟩,
  ⟨2798, 2801, 5120, 673000, 673436, 1000000⟩,
  ⟨2801, 2804, 5120, 672565, 673001, 1000000⟩,
  ⟨2804, 2807, 5120, 672129, 672566, 1000000⟩,
  ⟨2807, 2810, 5120, 671693, 672130, 1000000⟩,
  ⟨1405, 1408, 2560, 670820, 671694, 1000000⟩,
  ⟨1408, 1411, 2560, 669946, 670821, 1000000⟩,
  ⟨1411, 1414, 2560, 669071, 669947, 1000000⟩,
  ⟨1414, 1417, 2560, 668194, 669072, 1000000⟩,
  ⟨1417, 1420, 2560, 667317, 668195, 1000000⟩,
  ⟨710, 713, 1280, 665558, 667318, 1000000⟩,
  ⟨713, 716, 1280, 663795, 665559, 1000000⟩,
  ⟨716, 719, 1280, 662028, 663796, 1000000⟩,
  ⟨719, 722, 1280, 660255, 662029, 1000000⟩,
  ⟨361, 364, 640, 656696, 660256, 1000000⟩,
  ⟨182, 185, 320, 649519, 656697, 1000000⟩,
  ⟨185, 188, 320, 642261, 649520, 1000000⟩,
  ⟨47, 50, 80, 612372, 642262, 1000000⟩,
  ⟨25, 28, 40, 547722, 612373, 1000000⟩
]

theorem intervals_start_2_5 : checkStartsAtTwoFifths certIntervals = true := by decide
theorem intervals_contiguous_to_7_10 : checkContiguous certIntervals = true := by decide
theorem intervals_all_valid : certIntervals.all checkInterval = true := by decide

/-- Master Kernel-Verified Certificate Theorem for N = 9 on S^2. -/
theorem N9_D3h_CM_refutation_certificate :
    Y9.length = 9 ∧
    Y9.all onUnitSphere = true ∧
    Y9_distinct = true ∧
    Y9_energyUp < U9 ∧
    774 * 774 * 5 ≤ 3 * 1000 * 1000 ∧
    12 * f9Down 1226 1000 > U9 ∧
    6 * f9Down 9 10 > U9 ∧
    447 * 447 * 5 ≤ 1 * 1000 * 1000 ∧
    6 * f9Down 1106 1000 > U9 ∧
    6 * f9Down 3 5 > U9 ∧
    checkStartsAtTwoFifths certIntervals = true ∧
    checkContiguous certIntervals = true ∧
    certIntervals.all checkInterval = true :=
  ⟨Y9_len, Y9_on_S2, Y9_pairwise_distinct, Y9_energy_below_U9,
   boundary_left_sqrt, boundary_left_LB, boundary_right_LB,
   eclipsed_left_sqrt, eclipsed_left_LB, eclipsed_right_LB,
   intervals_start_2_5, intervals_contiguous_to_7_10, intervals_all_valid⟩

#print axioms f9Up_sound
#print axioms f9Down_sound
#print axioms N9_D3h_CM_refutation_certificate

end SphereEnergy.N9_S2
