module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Emergent Spacetime Six-Bridge Closure

Authors: InfoGeometry Engine Contributors

Formalizes the missing algebraic and information-geometric bridges connecting pre-geometric
Clifford/CAR vacua to emergent Klein-quadric coordinates, Lorentzian DeWitt signature, Clausius
entanglement first law, and bulk-vs-horizon metriplectic dissipation:

1. **Compact `Cl(2, 0)` vs. Split `Cl(1, 1)` Quadratures & Wick Rotation (`CompactVsSplitCliffordQuadratures`)**:
   - Proves exact `Cl(1, 1)` squares (`+1`, `-1`) for real CAR quadratures `splitX = c + cd`,
     `splitY = c - cd`, exact `Cl(2, 0)` squares (`+1`, `+1`) for Majorana quadratures
     `majorana1 = c + cd`, `majorana2 = (-I) • (c - cd)`, and the Wick identity `splitY = I • majorana2`.
2. **Nilpotent Exponential Chart `n_+^3 = 0` & Klein Quadric (`NilpotentChartKleinQuadric`)**:
   - Proves `polyExp2_mul_neg` and `polyExp2_add_of_comm` for quadratic termination `X^3 = 0`,
     and verifies `kleinChart_on_null_quadric` (`2 u v + t^2 - x^2 - y^2 - z^2 = 0`).
3. **Lorentzian DeWitt Signature & Clausius Entanglement Law (`DeWittLorentzianAndClausiusFirstLaw`)**:
   - Proves `dewitt_lorentzian_signature_split`:
     `τ(X)^2 - τ(X^2) = n (n - 1) δφ^2 - τ(X_0^2)`, separating the timelike Weyl ray (`+`)
     from spacelike traceless shear (`-`), plus `entanglement_first_law_clausius` (`T δS = δQ`).
4. **Bulk Reversible Euler–Arnold vs. Horizon Viscous Dissipation (`BulkPureVsHorizonMetriplectic`)**:
   - Proves `bulk_pure_state_dissipation_zero` (`[R, G] = 0 ⇒ [R, [R, G]] = 0`) and
     `horizon_mixed_state_dissipation_strict` (`[R, E] ≠ 0 ⇒ τ(E ([Ω, R] - [R, [R, E]])) < 0`).
-/

namespace InfoGeometry.OperatorAlgebra.EmergentSpacetimeSixBridgeClosure

noncomputable section

/-! ## Section 1: Compact `Cl(2, 0)` vs. Split `Cl(1, 1)` Quadratures -/

section CompactVsSplitCliffordQuadratures

/-- Real Krein quadrature `x = c + c†`. -/
def splitX {A : Type*} [Ring A] (c cd : A) : A := c + cd

/-- Real Krein quadrature `y = c - c†`. -/
def splitY {A : Type*} [Ring A] (c cd : A) : A := c - cd

theorem splitX_sq {A : Type*} [Ring A] {c cd : A}
    (hc : c * c = 0) (hcd : cd * cd = 0) (hcar : c * cd + cd * c = 1) :
    splitX c cd * splitX c cd = 1 := by
  dsimp [splitX]
  calc
    (c + cd) * (c + cd) = c * c + (c * cd + cd * c) + cd * cd := by noncomm_ring
    _ = 0 + 1 + 0 := by rw [hc, hcd, hcar]
    _ = 1 := by abel

theorem splitY_sq {A : Type*} [Ring A] {c cd : A}
    (hc : c * c = 0) (hcd : cd * cd = 0) (hcar : c * cd + cd * c = 1) :
    splitY c cd * splitY c cd = -1 := by
  dsimp [splitY]
  calc
    (c - cd) * (c - cd) = c * c - (c * cd + cd * c) + cd * cd := by noncomm_ring
    _ = 0 - 1 + 0 := by rw [hc, hcd, hcar]
    _ = -1 := by abel

theorem splitXY_anticomm {A : Type*} [Ring A] {c cd : A}
    (hc : c * c = 0) (hcd : cd * cd = 0) :
    splitX c cd * splitY c cd + splitY c cd * splitX c cd = 0 := by
  dsimp [splitX, splitY]
  calc
    (c + cd) * (c - cd) + (c - cd) * (c + cd) = (c * c + c * c) - (cd * cd + cd * cd) := by
      noncomm_ring
    _ = (0 + 0) - (0 + 0) := by rw [hc, hcd]
    _ = 0 := by abel

/-- Compact Majorana quadrature `γ_1 = c + c†`. -/
def majorana1 {A : Type*} [Ring A] [Algebra ℂ A] (c cd : A) : A := c + cd

/-- Compact Majorana quadrature `γ_2 = (-i)(c - c†)`. -/
def majorana2 {A : Type*} [Ring A] [Algebra ℂ A] (c cd : A) : A := (-Complex.I) • (c - cd)

theorem majorana1_sq {A : Type*} [Ring A] [Algebra ℂ A] {c cd : A}
    (hc : c * c = 0) (hcd : cd * cd = 0) (hcar : c * cd + cd * c = 1) :
    majorana1 c cd * majorana1 c cd = 1 :=
  splitX_sq hc hcd hcar

theorem majorana2_sq {A : Type*} [Ring A] [Algebra ℂ A] {c cd : A}
    (hc : c * c = 0) (hcd : cd * cd = 0) (hcar : c * cd + cd * c = 1) :
    majorana2 c cd * majorana2 c cd = 1 := by
  dsimp [majorana2]
  have hcm : splitY c cd * splitY c cd = -1 := splitY_sq hc hcd hcar
  dsimp [splitY] at hcm
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, hcm]
  have hI2 : (-Complex.I) * (-Complex.I) = -1 := by
    calc
      (-Complex.I) * (-Complex.I) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  rw [hI2, neg_one_smul, neg_neg]

theorem majorana12_anticomm {A : Type*} [Ring A] [Algebra ℂ A] {c cd : A}
    (hc : c * c = 0) (hcd : cd * cd = 0) :
    majorana1 c cd * majorana2 c cd + majorana2 c cd * majorana1 c cd = 0 := by
  dsimp [majorana1, majorana2]
  have hanti := splitXY_anticomm hc hcd
  dsimp [splitX, splitY] at hanti
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hanti, smul_zero]

/-- Wick rotation links split signature `y` (`y^2 = -1`) to compact Majorana `γ_2` (`γ_2^2 = +1`). -/
theorem wick_splitY_eq_I_smul_majorana2 {A : Type*} [Ring A] [Algebra ℂ A] (c cd : A) :
    splitY c cd = Complex.I • majorana2 c cd := by
  dsimp [splitY, majorana2]
  rw [smul_smul]
  have hI : Complex.I * (-Complex.I) = 1 := by
    calc
      Complex.I * (-Complex.I) = -(Complex.I ^ 2) := by ring
      _ = 1 := by rw [Complex.I_sq]; ring
  rw [hI, one_smul]

end CompactVsSplitCliffordQuadratures

/-! ## Section 2: Nilpotent Chart `n_+^3 = 0` & Klein Quadric -/

section NilpotentChartKleinQuadric

/-- Exact quadratic polynomial exponential `1 + X + (1/2) X^2` on degree-2 nilpotents `X^3 = 0`. -/
def polyExp2 {A : Type*} [Ring A] [Algebra ℝ A] (X : A) : A :=
  1 + X + (1 / 2 : ℝ) • (X * X)

theorem polyExp2_mul_neg {A : Type*} [Ring A] [Algebra ℝ A] {X : A} (hX3 : X * X * X = 0) :
    polyExp2 X * polyExp2 (-X) = 1 := by
  dsimp [polyExp2]
  set X2 : A := X * X
  have hXX2 : X * X2 = 0 := by
    calc
      X * X2 = X * X * X := by simp only [X2, mul_assoc]
      _ = 0 := hX3
  have hX2X : X2 * X = 0 := hX3
  have hX2X2 : X2 * X2 = 0 := by
    calc
      X2 * X2 = (X * X * X) * X := by simp only [X2, mul_assoc]
      _ = 0 := by rw [hX3, zero_mul]
  have hnegX2 : (-X) * (-X) = X2 := by simp only [X2]; noncomm_ring
  rw [hnegX2]
  have hmid :
      (1 + X + (1 / 2 : ℝ) • X2) * (1 + (-X) + (1 / 2 : ℝ) • X2) =
        (1 + X - X + (1 / 2 : ℝ) • X2 + (1 / 2 : ℝ) • X2 - X2) -
          (1 / 2 : ℝ) • (X2 * X) + (1 / 2 : ℝ) • (X * X2) +
            (1 / 4 : ℝ) • (X2 * X2) := by
    have h4 : ((1 / 2 : ℝ) • X2) * ((1 / 2 : ℝ) • X2) = (1 / 4 : ℝ) • (X2 * X2) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    have h12 : (1 + X + (1 / 2 : ℝ) • X2) * (1 + (-X) + (1 / 2 : ℝ) • X2) =
        1 - X + (1 / 2 : ℝ) • X2 + X - X * X + X * ((1 / 2 : ℝ) • X2) +
          ((1 / 2 : ℝ) • X2) - ((1 / 2 : ℝ) • X2) * X + ((1 / 2 : ℝ) • X2) * ((1 / 2 : ℝ) • X2) := by
      simp only [add_mul, mul_add, one_mul, mul_one, mul_neg]
      abel
    rw [h12, mul_smul_comm, smul_mul_assoc, h4]
    change _ = _
    simp only [X2]
    abel
  rw [hmid, hX2X, hXX2, hX2X2]
  simp only [smul_zero]
  have hhalf : (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X) = X * X := by
    rw [← add_smul]; norm_num
  calc
    (1 + X - X + (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X) - X * X) - 0 + 0 + 0
        = 1 + ((1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (X * X) - X * X) := by abel
    _ = 1 + (X * X - X * X) := by rw [hhalf]
    _ = 1 := by abel

theorem polyExp2_add_of_comm {A : Type*} [Ring A] [Algebra ℝ A] {X Y : A}
    (hcomm : X * Y = Y * X)
    (hXXY : X * X * Y = 0) (hXYY : X * Y * Y = 0) :
    polyExp2 (X + Y) = polyExp2 X * polyExp2 Y := by
  dsimp [polyExp2]
  have hXY2 : X * (Y * Y) = 0 := by rw [← mul_assoc]; exact hXYY
  have hX2Y : (X * X) * Y = 0 := hXXY
  have hX2Y2 : (X * X) * (Y * Y) = 0 := by
    calc
      (X * X) * (Y * Y) = X * (X * Y * Y) := by simp only [mul_assoc]
      _ = 0 := by rw [hXYY, mul_zero]
  have hlhs :
      1 + (X + Y) + (1 / 2 : ℝ) • ((X + Y) * (X + Y)) =
        1 + X + Y + X * Y + (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (Y * Y) := by
    have hsq : (X + Y) * (X + Y) = (X * X + Y * Y) + (2 : ℝ) • (X * Y) := by
      calc
        (X + Y) * (X + Y) = X * X + X * Y + Y * X + Y * Y := by noncomm_ring
        _ = X * X + X * Y + X * Y + Y * Y := by rw [hcomm]
        _ = (X * X + Y * Y) + (2 : ℝ) • (X * Y) := by rw [two_smul]; abel
    rw [hsq, smul_add, smul_add, smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
    abel
  have hrhs :
      (1 + X + (1 / 2 : ℝ) • (X * X)) * (1 + Y + (1 / 2 : ℝ) • (Y * Y)) =
        1 + X + Y + X * Y + (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (Y * Y) := by
    have hexp :
        (1 + X + (1 / 2 : ℝ) • (X * X)) * (1 + Y + (1 / 2 : ℝ) • (Y * Y)) =
          1 + X + Y + X * Y + (1 / 2 : ℝ) • (X * X) + (1 / 2 : ℝ) • (Y * Y) +
            X * ((1 / 2 : ℝ) • (Y * Y)) + ((1 / 2 : ℝ) • (X * X)) * Y +
              ((1 / 2 : ℝ) • (X * X)) * ((1 / 2 : ℝ) • (Y * Y)) := by
      simp only [add_mul, mul_add, one_mul, mul_one]
      abel
    rw [hexp, mul_smul_comm, smul_mul_assoc, hXY2, hX2Y]
    have h4 : ((1 / 2 : ℝ) • (X * X)) * ((1 / 2 : ℝ) • (Y * Y)) = (1 / 4 : ℝ) • ((X * X) * (Y * Y)) := by
      rw [smul_mul_assoc, mul_smul_comm, smul_smul]; norm_num
    rw [h4, hX2Y2]
    simp only [smul_zero]
    abel
  rw [hlhs, hrhs]

/-- Minkowski quadratic form `t^2 - x^2 - y^2 - z^2` on `ℝ⁴`. -/
def minkQuad (t x y z : ℝ) : ℝ := t ^ 2 - x ^ 2 - y ^ 2 - z ^ 2

/-- Homogeneous `(1, 4, 1)` Klein-quadric exponential chart `exp(x^μ P_μ) e_+`. -/
def kleinChart (t x y z : ℝ) : ℝ × (ℝ × ℝ × ℝ × ℝ) × ℝ :=
  (1, (t, x, y, z), -(1 / 2 : ℝ) * minkQuad t x y z)

theorem kleinChart_on_null_quadric (t x y z : ℝ) :
    let (u, v4, v) := kleinChart t x y z
    let (t', x', y', z') := v4
    2 * u * v + minkQuad t' x' y' z' = 0 := by
  dsimp [kleinChart, minkQuad]
  ring

end NilpotentChartKleinQuadric

/-! ## Section 3: DeWitt Lorentzian Signature & Clausius Entanglement Law -/

section DeWittLorentzianAndClausiusFirstLaw

/-- Real linear cyclic trace functional normalized so `τ(1) = n`. -/
structure RealTrace (A : Type*) [Ring A] [Algebra ℝ A] where
  toFun : A → ℝ
  dim : ℝ
  map_add' : ∀ a b : A, toFun (a + b) = toFun a + toFun b
  map_smul' : ∀ (r : ℝ) (a : A), toFun (r • a) = r * toFun a
  toFun_one' : toFun 1 = dim

theorem dewitt_lorentzian_signature_split {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : RealTrace A) {X X0 : A} {δφ : ℝ}
    (hX : X = δφ • (1 : A) + X0) (h0 : τ.toFun X0 = 0) :
    τ.toFun X ^ 2 - τ.toFun (X * X) =
      τ.dim * (τ.dim - 1) * δφ ^ 2 - τ.toFun (X0 * X0) := by
  have htrX : τ.toFun X = δφ * τ.dim := by
    rw [hX, τ.map_add', τ.map_smul', τ.toFun_one', h0, add_zero]
  have hXsq :
      X * X = (δφ ^ 2) • (1 : A) + (2 * δφ) • X0 + X0 * X0 := by
    rw [hX]
    have h1 : (δφ • (1 : A)) * (δφ • (1 : A)) = (δφ ^ 2) • (1 : A) := by
      rw [smul_mul_assoc, mul_smul_comm, mul_one, smul_smul, ← sq]
    have h2 : (δφ • (1 : A)) * X0 = δφ • X0 := by rw [smul_mul_assoc, one_mul]
    have h3 : X0 * (δφ • (1 : A)) = δφ • X0 := by rw [mul_smul_comm, mul_one]
    calc
      (δφ • (1 : A) + X0) * (δφ • (1 : A) + X0)
          = (δφ • (1 : A)) * (δφ • (1 : A)) + ((δφ • (1 : A)) * X0 + X0 * (δφ • (1 : A))) +
              X0 * X0 := by simp only [add_mul, mul_add]; abel
      _ = (δφ ^ 2) • (1 : A) + (δφ • X0 + δφ • X0) + X0 * X0 := by rw [h1, h2, h3]
      _ = (δφ ^ 2) • (1 : A) + (2 * δφ) • X0 + X0 * X0 := by
            rw [← add_smul, show δφ + δφ = 2 * δφ by ring]
  have htrX2 : τ.toFun (X * X) = δφ ^ 2 * τ.dim + τ.toFun (X0 * X0) := by
    rw [hXsq, τ.map_add', τ.map_add', τ.map_smul', τ.toFun_one', τ.map_smul', h0, mul_zero, add_zero]
  rw [htrX, htrX2]
  ring

theorem dewitt_weyl_ray_timelike {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : RealTrace A) (hdim : 2 ≤ τ.dim) {δφ : ℝ} (hφ : δφ ≠ 0) :
    let X : A := δφ • (1 : A)
    0 < τ.toFun X ^ 2 - τ.toFun (X * X) := by
  have hsplit := dewitt_lorentzian_signature_split τ (X := δφ • (1 : A)) (X0 := (0 : A)) (δφ := δφ)
    (by abel) (by
      have hz := τ.map_smul' 0 (0 : A)
      rw [zero_smul, zero_mul] at hz
      exact hz)
  have h00 : τ.toFun ((0 : A) * 0) = 0 := by
    have hz := τ.map_smul' 0 (0 : A)
    rw [zero_smul, zero_mul] at hz
    simpa [zero_mul] using hz
  dsimp only
  rw [hsplit, h00, sub_zero]
  have hsq : 0 < δφ ^ 2 := sq_pos_iff.mpr hφ
  have hdimpos : 0 < τ.dim * (τ.dim - 1) := by nlinarith
  exact mul_pos hdimpos hsq

theorem dewitt_traceless_shear_spacelike {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : RealTrace A) {X0 : A} (h0 : τ.toFun X0 = 0) (hpos : 0 < τ.toFun (X0 * X0)) :
    τ.toFun X0 ^ 2 - τ.toFun (X0 * X0) < 0 := by
  rw [h0]
  linarith

/-- Clausius / entanglement first law `T δS = δQ` for thermal modular Hamiltonian `K = (1 / T) • H`. -/
theorem entanglement_first_law_clausius {A : Type*} [Ring A] [Algebra ℝ A]
    (τ : RealTrace A) {T : ℝ} (hT : T ≠ 0) (H K δρ : A) (hK : K = (1 / T) • H) :
    T * τ.toFun (K * δρ) = τ.toFun (H * δρ) := by
  rw [hK, smul_mul_assoc, τ.map_smul', ← mul_assoc, mul_one_div_cancel hT, one_mul]

end DeWittLorentzianAndClausiusFirstLaw

/-! ## Section 4: Bulk Reversible Euler–Arnold vs. Horizon Viscous Dissipation -/

section BulkPureVsHorizonMetriplectic

def commBr {A : Type*} [Ring A] (X Y : A) : A := X * Y - Y * X

/-- Positive faithful star-trace on `[Ring A] [StarRing A]`. -/
structure FaithfulStarTrace (A : Type*) [Ring A] [StarRing A] where
  toFun : A → ℝ
  map_add' : ∀ a b : A, toFun (a + b) = toFun a + toFun b
  map_neg' : ∀ a : A, toFun (-a) = -toFun a
  map_mul_comm' : ∀ a b : A, toFun (a * b) = toFun (b * a)
  star_sq_pos' : ∀ a : A, a ≠ 0 → 0 < toFun (star a * a)

theorem FaithfulStarTrace.map_sub {A : Type*} [Ring A] [StarRing A]
    (τ : FaithfulStarTrace A) (a b : A) : τ.toFun (a - b) = τ.toFun a - τ.toFun b := by
  rw [sub_eq_add_neg, τ.map_add', τ.map_neg', ← sub_eq_add_neg]

/-- Bulk pure-state vanishing of metriplectic double-bracket dissipation when `[R, G] = 0`. -/
theorem bulk_pure_state_dissipation_zero {A : Type*} [Ring A]
    {R Ω G : A} (hcomm : R * G = G * R) :
    commBr Ω R - commBr R (commBr R G) = commBr Ω R := by
  have hRG : commBr R G = 0 := by
    dsimp [commBr]
    rw [hcomm, sub_self]
  rw [hRG]
  dsimp [commBr]
  rw [mul_zero, zero_mul, sub_self, sub_zero]

/-- Horizon / mixed-state strict dissipation whenever `[R, E] ≠ 0` and `[E, Ω] = 0`. -/
theorem horizon_mixed_state_dissipation_strict {A : Type*} [Ring A] [StarRing A]
    (τ : FaithfulStarTrace A) {R Ω E : A}
    (hR : star R = R) (hE : star E = E)
    (hcomm : commBr E Ω = 0) (hne : commBr R E ≠ 0) :
    τ.toFun (E * (commBr Ω R - commBr R (commBr R E))) < 0 := by
  have horth : τ.toFun (E * commBr Ω R) = 0 := by
    dsimp [commBr] at hcomm ⊢
    rw [mul_sub, τ.map_sub]
    have hcyc : τ.toFun (E * (R * Ω)) = τ.toFun (Ω * E * R) := by
      calc
        τ.toFun (E * (R * Ω)) = τ.toFun ((E * R) * Ω) := by rw [mul_assoc]
        _ = τ.toFun (Ω * (E * R)) := τ.map_mul_comm' _ _
        _ = τ.toFun (Ω * E * R) := by rw [← mul_assoc]
    rw [hcyc, ← mul_assoc, ← τ.map_sub]
    have halg : E * Ω * R - Ω * E * R = (E * Ω - Ω * E) * R := by noncomm_ring
    rw [halg, hcomm, zero_mul]
    have hz := τ.map_sub (0 : A) 0
    rw [sub_self] at hz
    linarith
  have hdouble :
      τ.toFun (E * commBr R (commBr R E)) = τ.toFun (star (commBr R E) * commBr R E) := by
    dsimp [commBr]
    rw [mul_sub, τ.map_sub]
    have h1 : τ.toFun (E * (R * (R * E - E * R))) = τ.toFun ((E * R) * (R * E - E * R)) := by
      rw [mul_assoc]
    have h2 : τ.toFun (E * ((R * E - E * R) * R)) = τ.toFun ((R * E) * (R * E - E * R)) := by
      calc
        τ.toFun (E * ((R * E - E * R) * R))
            = τ.toFun ((E * (R * E - E * R)) * R) := by rw [mul_assoc]
        _ = τ.toFun (R * (E * (R * E - E * R))) := τ.map_mul_comm' _ _
        _ = τ.toFun ((R * E) * (R * E - E * R)) := by rw [← mul_assoc]
    rw [h1, h2, ← τ.map_sub]
    have halg : (E * R) * (R * E - E * R) - (R * E) * (R * E - E * R) =
        -(R * E - E * R) * (R * E - E * R) := by noncomm_ring
    have hstar : star (R * E - E * R) = -(R * E - E * R) := by
      rw [star_sub, star_mul, star_mul, hR, hE]
      noncomm_ring
    rw [halg, ← hstar]
  rw [mul_sub, τ.map_sub, horth, zero_sub, hdouble]
  have hpos := τ.star_sq_pos' (commBr R E) hne
  linarith

end BulkPureVsHorizonMetriplectic

end

end InfoGeometry.OperatorAlgebra.EmergentSpacetimeSixBridgeClosure
