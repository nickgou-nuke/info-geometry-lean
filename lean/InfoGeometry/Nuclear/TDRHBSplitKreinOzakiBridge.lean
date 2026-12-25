/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
import InfoGeometry.SuperGrassmannian.SuperMetriplecticGrassmannian
import InfoGeometry.Nuclear.DualFAMContourCayleyBridge
import InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
import InfoGeometry.Canonical.OzakiIICRTExactness
import InfoGeometry.Canonical.OzakiISliceExactness
import InfoGeometry.Physics.HfbOrthogonalGrassmannian
import InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB

set_option autoImplicit false

/-!
# Split-Krein Cayley Metriplectic Rotor, J-Commutant Symmetrization, & SO(2M) TD-RHB Ozaki Bridge

Connects the five preexisting Lean 4.36.0 owners (plus `OzakiISliceExactness`,
`HfbOrthogonalGrassmannian`, and `RelativisticNambuPeirceKreinRHB`) without duplicating any of
their definitions or theorems:

1. **Split-Krein Metric, Cayley Rotor & `[2/2]` Padé-Cayley Propagator (`R1.1`)**:
   - `cayleyRotor τ Ω inv := cayleyTransform ((τ / 2 : ℝ) • Ω) inv` and
     `pade22Cayley a invP := (1 - a + (1 / 3 : ℝ) • (a * a)) * invP`.
   - Krein-skew parity of `Ω_eff := [R, H]`, `K + Ω_eff`, `K - Ω_eff`, and Krein-unitarity /
     Euclidean unitarity of both `cayleyRotor` and `pade22Cayley`.

2. **Double-Bracket Sign Guard (`R1.2`)**:
   - `[[R, H], R] = -[R, [R, H]]` and `[K, R] - [R, [R, H]] = [K + [R, H], R]`.
   - Exact separation of the descent (`- [R, [R, H]]`, nonpositive energy trace) vs. uphill
     (`+ [R, [R, H]]`, nonnegative energy trace) branches, with concrete `M₂(ℝ)` witness
     `-2 < 0 < 2` and non-commutativity witnesses on `M_d(ℝ)` and `M_d(ℤ)` (`2 ≤ d`).

3. **`J`-Commutant Symmetrization & Energy Monotonicity (`R1.3`)**:
   - `omegaComm J Ω := (1 / 2 : ℝ) • (Ω + J * Ω * J)` and `hamJCommSymm J H := (1 / 2 : ℝ) • (H + J * H * J)`.
   - Jacobi relation `[[R, H], J] = [R, [H, J]]` when `[R, J] = 0`, `omegaComm J [R, H] = [R, hamJCommSymm J H]`,
     commutation `[Ω_comm, J] = 0`, simultaneous Krein-skew and Euclidean skew-adjointness,
     Cayley preservation of `R² = R`, `R⋆ = R`, `R^♯ = R`, `[R, J] = 0`, abstract cyclic-trace
     energy monotonicity `τ (H * [Ω_comm, R]) = τ (Ω_comm^2) = -τ (Ω_comm⋆ Ω_comm) ≤ 0`,
     and concrete `Matrix ι ι ℝ` / `NambuMat n` Frobenius norm and `HasDerivAt` energy laws.

4. **Three-Layer Stack & `SO(2M)` TD-RHB Generalized Density Propagator (`R1.4`)**:
   - Layer 1: Doubled-real Krein embedding on `NambuMat n`, `splitKreinDoubled`, `K_parakahler`
     compatibility, and energy descent.
   - Layer 2: Ozaki-II CRT Peirce matrix/commutator splitting (`crtMatrixProdEquiv`,
     `crt_peirce_parallel_gemm`), Garner mixed-radix matrix product & commutator recovery over
     `gb10Moduli15` / `gb10Moduli16`, and Ozaki-I Cantor cylinder matrix entry slicing.
   - Layer 3: Complex Bogoliubov symmetry lift `sigmaEff` on doubled-real space, `IsHfbProjector`
     / `IsHfbHamiltonian` commutation with `Ω_comm`, and unified `cayleyRotor` / `pade22Cayley`
     `SO(2M)` TD-RHB preservation + energy descent.
-/

namespace InfoGeometry.Nuclear.TDRHBSplitKreinOzakiBridge

open scoped BigOperators
open Matrix
open InfoGeometry.OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic
open InfoGeometry.SuperGrassmannian
open InfoGeometry.Nuclear.DualFAMContourCayleyBridge
open InfoGeometry.Canonical.OzakiCantorProfinitePeirceBridge
open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiISliceExactness
open InfoGeometry.Physics.HfbOrthogonalGrassmannian
open InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB

/-! ## Part 1: Split-Krein Metric, Cayley Rotor & `[2/2]` Padé-Cayley Propagator -/

section SplitKreinCayleyAndPade

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- Scalar time-step Cayley rotor `C(τ Ω) = (1 - (τ / 2) • Ω) * (1 + (τ / 2) • Ω)⁻¹`. -/
noncomputable def cayleyRotor (τ : ℝ) (Ω inv : A) : A :=
  cayleyTransform ((τ / 2 : ℝ) • Ω) inv

/-- `[2/2]` diagonal Padé-Cayley propagator `(1 - a + (1 / 3) • a²) * (1 + a + (1 / 3) • a²)⁻¹`. -/
noncomputable def pade22Cayley (a invP : A) : A :=
  (1 - a + (1 / 3 : ℝ) • (a * a)) * invP

/-- Real scalar multiplication commutes with the Krein adjoint `X^♯ = J * star X * J`. -/
theorem kreinAdjoint_smul (J : A) (c : ℝ) (X : A) :
    kreinAdjoint J (c • X) = c • kreinAdjoint J X := by
  unfold kreinAdjoint
  rw [star_smul, star_trivial, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

omit [Algebra ℝ A] [StarModule ℝ A] in
/-- For Krein-skew `K`, Krein-symmetric projector `R`, and Krein-symmetric boost `H`,
`Ω_eff := [R, H]`, `K + Ω_eff`, and `K - Ω_eff` are all Krein-skew. -/
theorem omegaEff_krein_skew {J K R H : A}
    (hJsq : J * J = 1) (hK : kreinAdjoint J K = -K)
    (hH : kreinAdjoint J H = H) (hR_ksym : kreinAdjoint J R = R) :
    let Ω_eff := comm R H
    kreinAdjoint J Ω_eff = -Ω_eff ∧
      kreinAdjoint J (K + Ω_eff) = -(K + Ω_eff) ∧
      kreinAdjoint J (K - Ω_eff) = -(K - Ω_eff) := by
  intro Ω_eff
  have hΩ : kreinAdjoint J Ω_eff = -Ω_eff :=
    krein_boost_comm_is_skew hJsq hR_ksym hH
  refine ⟨hΩ, ?_, ?_⟩
  · rw [kreinAdjoint_add, hK, hΩ]
    abel
  · rw [kreinAdjoint_sub, hK, hΩ]
    abel

/-- Scalar-step Cayley rotor `cayleyRotor τ Ω inv` is Krein-unitary whenever `Ω^♯ = -Ω`. -/
theorem cayleyRotor_krein_unitary {J Ω inv : A} (τ : ℝ)
    (hJsq : J * J = 1) (hΩ : kreinAdjoint J Ω = -Ω)
    (hL : inv * (1 + (τ / 2 : ℝ) • Ω) = 1)
    (hR : (1 + (τ / 2 : ℝ) • Ω) * inv = 1) :
    cayleyRotor τ Ω inv * kreinAdjoint J (cayleyRotor τ Ω inv) = 1 ∧
      kreinAdjoint J (cayleyRotor τ Ω inv) * cayleyRotor τ Ω inv = 1 := by
  have hscaled : kreinAdjoint J ((τ / 2 : ℝ) • Ω) = -((τ / 2 : ℝ) • Ω) := by
    rw [kreinAdjoint_smul, hΩ, smul_neg]
  exact cayleyTransform_krein_unitary hJsq hscaled hL hR

omit [StarRing A] in
/-- Left and right `[2/2]` Padé-Cayley forms commute with the denominator inverse `invP`. -/
theorem pade22Cayley_comm_inv (a invP : A)
    (hL : invP * (1 + a + (1 / 3 : ℝ) • (a * a)) = 1)
    (hR : (1 + a + (1 / 3 : ℝ) • (a * a)) * invP = 1) :
    (1 - a + (1 / 3 : ℝ) • (a * a)) * invP = invP * (1 - a + (1 / 3 : ℝ) • (a * a)) := by
  let S : A := 1 + (1 / 3 : ℝ) • (a * a)
  have haS : a * S = S * a := by
    dsimp [S]
    rw [mul_add, add_mul, mul_one, one_mul, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
    rw [mul_assoc]
  have hD : 1 + a + (1 / 3 : ℝ) • (a * a) = S + a := by
    dsimp [S]
    abel
  have hN : 1 - a + (1 / 3 : ℝ) • (a * a) = S - a := by
    dsimp [S]
    abel
  have hDN : (S + a) * (S - a) = (S - a) * (S + a) := by
    calc (S + a) * (S - a)
        = S * S - S * a + a * S - a * a := by noncomm_ring
      _ = S * S - a * S + S * a - a * a := by rw [haS]
      _ = (S - a) * (S + a) := by noncomm_ring
  rw [hN]
  rw [hD] at hL hR
  calc (S - a) * invP
      = 1 * ((S - a) * invP) := by rw [one_mul]
    _ = (invP * (S + a)) * ((S - a) * invP) := by rw [hL]
    _ = invP * ((S + a) * (S - a)) * invP := by simp only [mul_assoc]
    _ = invP * ((S - a) * (S + a)) * invP := by rw [hDN]
    _ = invP * (S - a) * ((S + a) * invP) := by simp only [mul_assoc]
    _ = invP * (S - a) := by rw [hR, mul_one]

omit [StarRing A] in
/-- Any symmetry `S` commuting with `a` commutes with `pade22Cayley a invP`. -/
theorem pade22Cayley_comm_symmetry {S a invP : A}
    (hSa : S * a = a * S)
    (hL : invP * (1 + a + (1 / 3 : ℝ) • (a * a)) = 1)
    (hR : (1 + a + (1 / 3 : ℝ) • (a * a)) * invP = 1) :
    S * pade22Cayley a invP = pade22Cayley a invP * S := by
  have hSaa : S * (a * a) = (a * a) * S := by
    calc S * (a * a) = (S * a) * a := by simp only [mul_assoc]
      _ = (a * S) * a := by rw [hSa]
      _ = a * (S * a) := by simp only [mul_assoc]
      _ = (a * a) * S := by rw [hSa]; simp only [mul_assoc]
  have hSsmul : S * ((1 / 3 : ℝ) • (a * a)) = ((1 / 3 : ℝ) • (a * a)) * S := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hSaa]
  have hSD : (1 + a + (1 / 3 : ℝ) • (a * a)) * S = S * (1 + a + (1 / 3 : ℝ) • (a * a)) := by
    rw [add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, hSa, hSsmul]
  have hSinv : S * invP = invP * S := by
    calc S * invP
        = (invP * (1 + a + (1 / 3 : ℝ) • (a * a))) * S * invP := by rw [hL, one_mul]
      _ = invP * ((1 + a + (1 / 3 : ℝ) • (a * a)) * S) * invP := by simp only [mul_assoc]
      _ = invP * (S * (1 + a + (1 / 3 : ℝ) • (a * a))) * invP := by rw [hSD]
      _ = invP * S * ((1 + a + (1 / 3 : ℝ) • (a * a)) * invP) := by simp only [mul_assoc]
      _ = invP * S := by rw [hR, mul_one]
  have hSN : S * (1 - a + (1 / 3 : ℝ) • (a * a)) = (1 - a + (1 / 3 : ℝ) • (a * a)) * S := by
    rw [mul_add, mul_sub, add_mul, sub_mul, mul_one, one_mul, hSa, hSsmul]
  unfold pade22Cayley
  calc S * ((1 - a + (1 / 3 : ℝ) • (a * a)) * invP)
      = (S * (1 - a + (1 / 3 : ℝ) • (a * a))) * invP := by simp only [mul_assoc]
    _ = ((1 - a + (1 / 3 : ℝ) • (a * a)) * S) * invP := by rw [hSN]
    _ = (1 - a + (1 / 3 : ℝ) • (a * a)) * (S * invP) := by simp only [mul_assoc]
    _ = ((1 - a + (1 / 3 : ℝ) • (a * a)) * invP) * S := by rw [hSinv]; simp only [mul_assoc]

/-- `[2/2]` Padé-Cayley propagator `pade22Cayley a invP` is Krein-unitary whenever `a^♯ = -a`. -/
theorem pade22Cayley_krein_unitary {J a invP : A}
    (hJsq : J * J = 1) (ha : kreinAdjoint J a = -a)
    (hL : invP * (1 + a + (1 / 3 : ℝ) • (a * a)) = 1)
    (hR : (1 + a + (1 / 3 : ℝ) • (a * a)) * invP = 1) :
    pade22Cayley a invP * kreinAdjoint J (pade22Cayley a invP) = 1 ∧
      kreinAdjoint J (pade22Cayley a invP) * pade22Cayley a invP = 1 := by
  let D : A := 1 + a + (1 / 3 : ℝ) • (a * a)
  let N : A := 1 - a + (1 / 3 : ℝ) • (a * a)
  have ha2 : kreinAdjoint J (a * a) = a * a := by
    rw [kreinAdjoint_mul hJsq, ha]
    noncomm_ring
  have hasmul : kreinAdjoint J ((1 / 3 : ℝ) • (a * a)) = (1 / 3 : ℝ) • (a * a) := by
    rw [kreinAdjoint_smul, ha2]
  have hkd_D : kreinAdjoint J D = N := by
    dsimp [D, N]
    rw [kreinAdjoint_add, kreinAdjoint_add, kreinAdjoint_one hJsq, ha, hasmul]
    abel
  have hkd_N : kreinAdjoint J N = D := by
    dsimp [D, N]
    rw [kreinAdjoint_add, kreinAdjoint_sub, kreinAdjoint_one hJsq, ha, hasmul]
    abel
  have hkd_L : N * kreinAdjoint J invP = 1 := by
    calc N * kreinAdjoint J invP
        = kreinAdjoint J D * kreinAdjoint J invP := by rw [hkd_D]
      _ = kreinAdjoint J (invP * D) := (kreinAdjoint_mul hJsq invP D).symm
      _ = kreinAdjoint J 1 := by rw [hL]
      _ = 1 := kreinAdjoint_one hJsq
  have hkd_R : kreinAdjoint J invP * N = 1 := by
    calc kreinAdjoint J invP * N
        = kreinAdjoint J invP * kreinAdjoint J D := by rw [hkd_D]
      _ = kreinAdjoint J (D * invP) := (kreinAdjoint_mul hJsq D invP).symm
      _ = kreinAdjoint J 1 := by rw [hR]
      _ = 1 := kreinAdjoint_one hJsq
  have hkd_C : kreinAdjoint J (pade22Cayley a invP) = kreinAdjoint J invP * D := by
    change kreinAdjoint J (N * invP) = _
    rw [kreinAdjoint_mul hJsq, hkd_N]
  have hcomm_inv : pade22Cayley a invP = invP * N :=
    pade22Cayley_comm_inv a invP hL hR
  refine ⟨?_, ?_⟩
  · rw [hkd_C, hcomm_inv]
    calc (invP * N) * (kreinAdjoint J invP * D)
        = invP * (N * kreinAdjoint J invP) * D := by simp only [mul_assoc]
      _ = invP * D := by rw [hkd_L, mul_one]
      _ = 1 := hL
  · have hcomm_DN : D * (N * invP) = (D * invP) * N := by
      have h' : N * invP = invP * N := hcomm_inv
      rw [h', mul_assoc]
    rw [hkd_C]
    change (kreinAdjoint J invP * D) * (N * invP) = 1
    calc (kreinAdjoint J invP * D) * (N * invP)
        = kreinAdjoint J invP * (D * (N * invP)) := by simp only [mul_assoc]
      _ = kreinAdjoint J invP * ((D * invP) * N) := by rw [hcomm_DN]
      _ = kreinAdjoint J invP * N := by rw [hR, one_mul]
      _ = 1 := hkd_R

/-- `[2/2]` Padé-Cayley propagator `pade22Cayley a invP` is Euclidean unitary whenever `star a = -a`. -/
theorem pade22Cayley_star_unitary {a invP : A}
    (ha : star a = -a)
    (hL : invP * (1 + a + (1 / 3 : ℝ) • (a * a)) = 1)
    (hR : (1 + a + (1 / 3 : ℝ) • (a * a)) * invP = 1) :
    pade22Cayley a invP * star (pade22Cayley a invP) = 1 ∧
      star (pade22Cayley a invP) * pade22Cayley a invP = 1 := by
  let D : A := 1 + a + (1 / 3 : ℝ) • (a * a)
  let N : A := 1 - a + (1 / 3 : ℝ) • (a * a)
  have ha2 : star (a * a) = a * a := by
    rw [star_mul, ha]
    noncomm_ring
  have hasmul : star ((1 / 3 : ℝ) • (a * a)) = (1 / 3 : ℝ) • (a * a) := by
    rw [star_smul, star_trivial, ha2]
  have hst_D : star D = N := by
    dsimp [D, N]
    rw [star_add, star_add, star_one, ha, hasmul]
    abel
  have hst_N : star N = D := by
    dsimp [D, N]
    rw [star_add, star_sub, star_one, ha, hasmul]
    abel
  have hst_L : N * star invP = 1 := by
    calc N * star invP = star D * star invP := by rw [hst_D]
      _ = star (invP * D) := (star_mul _ _).symm
      _ = 1 := by rw [hL, star_one]
  have hst_R : star invP * N = 1 := by
    calc star invP * N = star invP * star D := by rw [hst_D]
      _ = star (D * invP) := (star_mul _ _).symm
      _ = 1 := by rw [hR, star_one]
  have hst_C : star (pade22Cayley a invP) = star invP * D := by
    change star (N * invP) = _
    rw [star_mul, hst_N]
  have hcomm_inv : pade22Cayley a invP = invP * N :=
    pade22Cayley_comm_inv a invP hL hR
  refine ⟨?_, ?_⟩
  · rw [hst_C, hcomm_inv]
    calc (invP * N) * (star invP * D)
        = invP * (N * star invP) * D := by simp only [mul_assoc]
      _ = invP * D := by rw [hst_L, mul_one]
      _ = 1 := hL
  · have hcomm_DN : D * (N * invP) = (D * invP) * N := by
      have h' : N * invP = invP * N := hcomm_inv
      rw [h', mul_assoc]
    rw [hst_C]
    change (star invP * D) * (N * invP) = 1
    calc (star invP * D) * (N * invP)
        = star invP * (D * (N * invP)) := by simp only [mul_assoc]
      _ = star invP * ((D * invP) * N) := by rw [hcomm_DN]
      _ = star invP * N := by rw [hR, one_mul]
      _ = 1 := hst_R

end SplitKreinCayleyAndPade

/-! ## Part 2: Double-Bracket Sign Guard -/

section DoubleBracketSignGuard

variable {A : Type*} [Ring A]

/-- Sign-guard identity: `[Ω_eff, R] = [[R, H], R] = -[R, [R, H]]`. -/
theorem comm_omegaEff_eq_neg_doubleComm (R H : A) :
    comm (comm R H) R = -doubleComm R H := by
  unfold doubleComm OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  noncomm_ring

/-- Gradient-descent flow combination: `[K, R] - [R, [R, H]] = [K + [R, H], R]`. -/
theorem metriplectic_sign_guard_descent (K R H : A) :
    comm K R - doubleComm R H = comm (K + comm R H) R := by
  unfold doubleComm OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  noncomm_ring

/-- Exact cyclic-trace sign separation between the Brockett gradient-descent branch
`[K, R] - [R, [R, H]]` and the uphill branch `[K, R] + [R, [R, H]]`. -/
theorem metriplectic_uphill_vs_descent_trace [StarRing A] (τ : A →+ ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {K R H : A} (hR : star R = R) (hH : star H = H) :
    τ (H * (comm K R - doubleComm R H)) =
        τ (H * comm K R) - τ (star (comm R H) * comm R H) ∧
      τ (H * (comm K R + doubleComm R H)) =
        τ (H * comm K R) + τ (star (comm R H) * comm R H) := by
  have hbrock := (brockett_rotor_trace_nonpos τ hcyc hpos hR hH).1
  have hneg : comm K R - doubleComm R H = comm K R + comm (comm R H) R := by
    rw [sub_eq_add_neg, ← comm_omegaEff_eq_neg_doubleComm R H]
  have hposBranch : comm K R + doubleComm R H = comm K R - comm (comm R H) R := by
    rw [comm_omegaEff_eq_neg_doubleComm R H, sub_neg_eq_add]
  constructor
  · rw [hneg, mul_add, map_add, hbrock, sub_eq_add_neg]
  · rw [hposBranch, mul_sub, map_sub, hbrock, sub_neg_eq_add]

/-- When the reversible term contributes zero energy rate (`τ (H * [K, R]) = 0`),
the descent branch is nonpositive (`≤ 0`) while the uphill branch is nonnegative (`≥ 0`). -/
theorem metriplectic_uphill_vs_descent_trace_conservative [StarRing A] (τ : A →+ ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {K R H : A} (hR : star R = R) (hH : star H = H)
    (hKH : τ (H * comm K R) = 0) :
    τ (H * (comm K R - doubleComm R H)) ≤ 0 ∧
      0 ≤ τ (H * (comm K R + doubleComm R H)) := by
  have hsep := metriplectic_uphill_vs_descent_trace (K := K) τ hcyc hpos hR hH
  have hnn := hpos (comm R H)
  constructor <;> linarith [hsep.1, hsep.2, hKH, hnn]

end DoubleBracketSignGuard

section ConcreteSignGuardAndNoncommWitness

/-- Concrete matrix non-commutativity witness (`A * B ≠ B * A`) for `Matrix (Fin d) (Fin d) R`
over any nontrivial ring `R` and dimension `2 ≤ d`. -/
theorem matrix_ring_noncomm_witness {R : Type*} [Ring R] [Nontrivial R] {d : ℕ} (hd : 2 ≤ d) :
    ∃ A B : Matrix (Fin d) (Fin d) R, A * B ≠ B * A := by
  let i₀ : Fin d := ⟨0, lt_of_lt_of_le (by decide : 0 < 2) hd⟩
  let i₁ : Fin d := ⟨1, lt_of_lt_of_le (by decide : 1 < 2) hd⟩
  have hi : i₀ ≠ i₁ := by
    intro h
    have hv := congrArg Fin.val h
    norm_num [i₀, i₁] at hv
  let A : Matrix (Fin d) (Fin d) R := fun i j => if i = i₀ ∧ j = i₁ then 1 else 0
  let B : Matrix (Fin d) (Fin d) R := fun i j => if i = i₁ ∧ j = i₀ then 1 else 0
  have hAB : (A * B) i₀ i₀ = 1 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i₁]
    · simp [A, B, i₀, i₁]
    · intro k _ hk
      simp [A, i₀, i₁, hk]
    · simp
  have hBA : (B * A) i₀ i₀ = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro k _
    simp [A, B, i₀, i₁, hi]
  refine ⟨A, B, ?_⟩
  intro heq
  have hval := congrArg (fun M : Matrix (Fin d) (Fin d) R => M i₀ i₀) heq
  rw [hAB, hBA] at hval
  exact one_ne_zero hval

/-- Concrete `2 × 2` real matrix non-commutativity witness (`A * B ≠ B * A`). -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_ring_noncomm_witness (R := ℝ) (by decide)

/-- Concrete `2 × 2` block-matrix non-commutativity witness over `Matrix (Fin n) (Fin n) ℝ`
(`NeZero n`). -/
theorem mat2_nambu_block_noncomm_witness {n : ℕ} [NeZero n] :
    ∃ A B : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℝ), A * B ≠ B * A := by
  have : Nontrivial (Matrix (Fin n) (Fin n) ℝ) := by
    refine ⟨⟨1, 0, ?_⟩⟩
    intro h
    have h0 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M 0 0) h
    simp at h0
  exact matrix_ring_noncomm_witness (R := Matrix (Fin n) (Fin n) ℝ) (by decide)

/-- Concrete `2 × 2` strict sign-guard separation witness (`-2 < 0 < 2`) together with
explicit Trap T16 non-commutativity witnesses for `M_d(ℝ)` and `M_d(ℤ)` (`2 ≤ d`). -/
theorem sign_guard_strict_witness_mat2 {d : ℕ} (hd : 2 ≤ d) :
    let R : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    (H * (-doubleComm R H)).trace = -2 ∧
      (H * doubleComm R H).trace = 2 ∧
      (H * (-doubleComm R H)).trace < 0 ∧
      0 < (H * doubleComm R H).trace ∧
      (∃ A B : Matrix (Fin d) (Fin d) ℝ, A * B ≠ B * A) ∧
      (∃ A B : Matrix (Fin d) (Fin d) ℤ, A * B ≠ B * A) := by
  intro R H
  have hdc : doubleComm R H = H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [doubleComm, OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm,
        R, H, Matrix.mul_apply, Fin.sum_univ_two]
  have htr_pos : (H * doubleComm R H).trace = 2 := by
    rw [hdc]
    simp [Matrix.trace, Matrix.diag, H, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have htr_neg : (H * (-doubleComm R H)).trace = -2 := by
    rw [Matrix.mul_neg, Matrix.trace_neg, htr_pos]
  refine ⟨htr_neg, htr_pos, ?_, ?_,
    matrix_ring_noncomm_witness (R := ℝ) hd, matrix_ring_noncomm_witness (R := ℤ) hd⟩
  · linarith
  · linarith

end ConcreteSignGuardAndNoncommWitness

/-! ## Part 3: `J`-Commutant Symmetrization & Energy Monotonicity -/

section JCommutantSymmetrization

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- `J`-commutant projection `Ω_comm := (1 / 2) • (Ω + J * Ω * J)`. -/
noncomputable def omegaComm (J Ω : A) : A :=
  (1 / 2 : ℝ) • (Ω + J * Ω * J)

/-- `J`-commutant symmetrization of the Hamiltonian/boost `H_sym := (1 / 2) • (H + J * H * J)`. -/
noncomputable def hamJCommSymm (J H : A) : A :=
  (1 / 2 : ℝ) • (H + J * H * J)

omit [StarRing A] [Algebra ℝ A] [StarModule ℝ A] in
/-- Jacobi identity specialization: when `[R, J] = 0`, `[[R, H], J] = [R, [H, J]]`. -/
theorem comm_omegaEff_J_eq_jacobi {R H J : A} (hRJ : R * J = J * R) :
    comm (comm R H) J = comm R (comm H J) := by
  unfold OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  calc (R * H - H * R) * J - J * (R * H - H * R)
      = R * (H * J) - H * (R * J) - ((J * R) * H - J * H * R) := by noncomm_ring
    _ = R * (H * J) - H * (J * R) - ((R * J) * H - J * H * R) := by rw [hRJ]
    _ = R * (H * J - J * H) - (H * J - J * H) * R := by noncomm_ring

omit [StarRing A] [StarModule ℝ A] in
/-- When `[R, J] = 0`, `omegaComm J [R, H] = [R, hamJCommSymm J H]`. -/
theorem omegaComm_eq_comm_hamJCommSymm {J R H : A} (hRJ : R * J = J * R) :
    omegaComm J (comm R H) = comm R (hamJCommSymm J H) := by
  unfold omegaComm hamJCommSymm OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
  have hconj : J * (R * H - H * R) * J = R * (J * H * J) - (J * H * J) * R := by
    calc J * (R * H - H * R) * J
        = (J * R) * H * J - J * H * (R * J) := by noncomm_ring
      _ = (R * J) * H * J - J * H * (J * R) := by rw [hRJ]
      _ = R * (J * H * J) - (J * H * J) * R := by noncomm_ring
  rw [hconj]
  rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, ← smul_sub]
  congr 1
  noncomm_ring

omit [StarRing A] [StarModule ℝ A] in
/-- `omegaComm J Ω` strictly commutes with `J` whenever `J² = 1`. -/
theorem omegaComm_comm_J {J : A} (hJsq : J * J = 1) (Ω : A) :
    omegaComm J Ω * J = J * omegaComm J Ω := by
  unfold omegaComm
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  congr 1
  calc (Ω + J * Ω * J) * J
      = 1 * Ω * J + J * Ω * (J * J) := by noncomm_ring
    _ = (J * J) * Ω * J + J * Ω * 1 := by rw [hJsq]
    _ = J * (Ω + J * Ω * J) := by noncomm_ring

/-- For any Krein-skew `Ω` (`Ω^♯ = -Ω`), `omegaComm J Ω` is simultaneously Krein-skew
and Euclidean skew-adjoint (`star Ω_comm = -Ω_comm`). -/
theorem omegaComm_krein_and_star_skew {J Ω : A}
    (hJsq : J * J = 1) (hJstar : star J = J) (hΩ : kreinAdjoint J Ω = -Ω) :
    kreinAdjoint J (omegaComm J Ω) = -omegaComm J Ω ∧
      star (omegaComm J Ω) = -omegaComm J Ω := by
  have hJΩJ : kreinAdjoint J (J * Ω * J) = -(J * Ω * J) := by
    calc kreinAdjoint J (J * Ω * J)
        = J * (star J * (star Ω * star J)) * J := by
            unfold kreinAdjoint; rw [star_mul, star_mul]
      _ = J * (J * star Ω * J) * J := by rw [hJstar]; noncomm_ring
      _ = J * kreinAdjoint J Ω * J := rfl
      _ = J * (-Ω) * J := by rw [hΩ]
      _ = -(J * Ω * J) := by noncomm_ring
  have hkd : kreinAdjoint J (omegaComm J Ω) = -omegaComm J Ω := by
    unfold omegaComm
    rw [kreinAdjoint_smul, kreinAdjoint_add, hΩ, hJΩJ, ← neg_add, smul_neg]
  have hcomm : omegaComm J Ω * J = J * omegaComm J Ω := omegaComm_comm_J hJsq Ω
  have hst : star (omegaComm J Ω) = -omegaComm J Ω := by
    have hkd' : J * star (omegaComm J Ω) * J = -omegaComm J Ω := hkd
    calc star (omegaComm J Ω)
        = 1 * star (omegaComm J Ω) * 1 := by noncomm_ring
      _ = (J * J) * star (omegaComm J Ω) * (J * J) := by rw [hJsq]
      _ = J * (J * star (omegaComm J Ω) * J) * J := by noncomm_ring
      _ = J * (-omegaComm J Ω) * J := by rw [hkd']
      _ = -(J * (omegaComm J Ω * J)) := by noncomm_ring
      _ = -(J * (J * omegaComm J Ω)) := by rw [hcomm]
      _ = -((J * J) * omegaComm J Ω) := by noncomm_ring
      _ = -omegaComm J Ω := by rw [hJsq]; noncomm_ring
  exact ⟨hkd, hst⟩

omit [StarRing A] [StarModule ℝ A] in
/-- The Cayley rotor generated by `omegaComm J Ω` strictly commutes with `J`. -/
theorem cayleyRotor_omegaComm_comm_J {J Ω inv : A} (hJsq : J * J = 1) (τ : ℝ)
    (hL : inv * (1 + (τ / 2 : ℝ) • omegaComm J Ω) = 1)
    (hR : (1 + (τ / 2 : ℝ) • omegaComm J Ω) * inv = 1) :
    J * cayleyRotor τ (omegaComm J Ω) inv = cayleyRotor τ (omegaComm J Ω) inv * J := by
  have hK : J * ((τ / 2 : ℝ) • omegaComm J Ω) = ((τ / 2 : ℝ) • omegaComm J Ω) * J := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, omegaComm_comm_J hJsq Ω]
  exact cayleyTransform_comm_symmetry hK hL hR

/-- Cayley propagation by `C = cayleyRotor τ (omegaComm J [R, H]) inv` is simultaneously
Euclidean unitary and Krein-unitary, commutes with `J`, and preserves `R² = R`, `R⋆ = R`,
`R^♯ = R`, and `[R, J] = 0` for `R' := C * R * star C` (and `R'' := star C * R * C`). -/
theorem cayleyRotor_omegaComm_preserves_projector_and_J {J R H inv : A} (τ : ℝ)
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hR_idem : R * R = R) (hR_ksym : kreinAdjoint J R = R) (hRJ : R * J = J * R)
    (hH : kreinAdjoint J H = H)
    (hL : inv * (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) = 1)
    (hR_inv : (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) * inv = 1) :
    let Ω_comm := omegaComm J (comm R H)
    let C := cayleyRotor τ Ω_comm inv
    let R' := C * R * star C
    (C * star C = 1 ∧ star C * C = 1 ∧ kreinAdjoint J C * C = 1 ∧ J * C = C * J) ∧
      (R' * R' = R' ∧ star R' = R' ∧ kreinAdjoint J R' = R' ∧ J * R' = R' * J) := by
  intro Ω_comm C R'
  have hΩeff : kreinAdjoint J (comm R H) = -comm R H :=
    krein_boost_comm_is_skew hJsq hR_ksym hH
  have hΩ_skew := omegaComm_krein_and_star_skew hJsq hJstar hΩeff
  have hscaled_star : star ((τ / 2 : ℝ) • Ω_comm) = -((τ / 2 : ℝ) • Ω_comm) := by
    rw [star_smul, star_trivial, hΩ_skew.2, smul_neg]
  have hCu : C * star C = 1 ∧ star C * C = 1 :=
    cayleyTransform_unitary hscaled_star hL hR_inv
  have hJC : J * C = C * J := cayleyRotor_omegaComm_comm_J hJsq τ hL hR_inv
  have hJCstar : J * star C = star C * J := by
    calc J * star C = star J * star C := by rw [hJstar]
      _ = star (C * J) := (star_mul C J).symm
      _ = star (J * C) := by rw [hJC]
      _ = star C * star J := star_mul J C
      _ = star C * J := by rw [hJstar]
  have hCk_eq : kreinAdjoint J C = star C := by
    unfold kreinAdjoint
    calc J * star C * J = (star C * J) * J := by rw [hJCstar]
      _ = star C * (J * J) := by simp only [mul_assoc]
      _ = star C := by rw [hJsq, mul_one]
  have hCkC : kreinAdjoint J C * C = 1 := by
    rw [hCk_eq]
    exact hCu.2
  have hR_star : star R = R := by
    have hRk : J * star R * J = R := hR_ksym
    calc star R = 1 * star R * 1 := by noncomm_ring
      _ = (J * J) * star R * (J * J) := by rw [hJsq]
      _ = J * (J * star R * J) * J := by noncomm_ring
      _ = J * R * J := by rw [hRk]
      _ = R * (J * J) := by rw [← hRJ]; noncomm_ring
      _ = R := by rw [hJsq, mul_one]
  have hR'_idem : R' * R' = R' :=
    tdrhb_cayley_preserves_idem C R hCu.2 hR_idem
  have hR'_star : star R' = R' :=
    tdrhb_cayley_preserves_hermitian C R hR_star
  have hR'_J : J * R' = R' * J :=
    (tdrhb_cayley_preserves_krein_comm C R J hRJ hJC.symm hJCstar.symm).symm
  have hR'_ksym : kreinAdjoint J R' = R' := by
    unfold kreinAdjoint
    calc J * star R' * J = J * R' * J := by rw [hR'_star]
      _ = R' * (J * J) := by rw [hR'_J]; noncomm_ring
      _ = R' := by rw [hJsq, mul_one]
  exact ⟨⟨hCu.1, hCu.2, hCkC, hJC⟩, ⟨hR'_idem, hR'_star, hR'_ksym, hR'_J⟩⟩

/-- Forward energy-descent Cayley step `R'' := star C * R * C` (which moves along
`R + τ [Ω_comm, R] + O(τ²)` when `C = cayleyRotor τ Ω_comm inv`) also preserves all
projector, Hermiticity, Krein-symmetry, and `J`-commutation invariants. -/
theorem cayleyRotor_omegaComm_preserves_projector_and_J_descent {J R H inv : A} (τ : ℝ)
    (hJsq : J * J = 1) (hJstar : star J = J)
    (hR_idem : R * R = R) (hR_ksym : kreinAdjoint J R = R) (hRJ : R * J = J * R)
    (hH : kreinAdjoint J H = H)
    (hL : inv * (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) = 1)
    (hR_inv : (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) * inv = 1) :
    let Ω_comm := omegaComm J (comm R H)
    let C := cayleyRotor τ Ω_comm inv
    let R'' := star C * R * C
    R'' * R'' = R'' ∧ star R'' = R'' ∧ kreinAdjoint J R'' = R'' ∧ J * R'' = R'' * J := by
  intro Ω_comm C R''
  have hpres := cayleyRotor_omegaComm_preserves_projector_and_J τ hJsq hJstar hR_idem hR_ksym hRJ
    hH hL hR_inv
  rcases hpres with ⟨⟨hC1, _, _, hJC⟩, _⟩
  have hJCstar : J * star C = star C * J := by
    calc J * star C = star J * star C := by rw [hJstar]
      _ = star (C * J) := (star_mul C J).symm
      _ = star (J * C) := by rw [hJC]
      _ = star C * star J := star_mul J C
      _ = star C * J := by rw [hJstar]
  have hR_star : star R = R := by
    have hRk : J * star R * J = R := hR_ksym
    calc star R = 1 * star R * 1 := by noncomm_ring
      _ = (J * J) * star R * (J * J) := by rw [hJsq]
      _ = J * (J * star R * J) * J := by noncomm_ring
      _ = J * R * J := by rw [hRk]
      _ = R * (J * J) := by rw [← hRJ]; noncomm_ring
      _ = R := by rw [hJsq, mul_one]
  have hR''_idem : R'' * R'' = R'' := by
    simpa [R'', star_star] using tdrhb_cayley_preserves_idem (star C) R (by simpa [star_star] using hC1) hR_idem
  have hR''_star : star R'' = R'' := by
    simpa [R'', star_star] using tdrhb_cayley_preserves_hermitian (star C) R hR_star
  have hR''_J : J * R'' = R'' * J := by
    simpa [R'', star_star] using
      (tdrhb_cayley_preserves_krein_comm (star C) R J hRJ hJCstar.symm (by simpa [star_star] using hJC.symm)).symm
  have hR''_ksym : kreinAdjoint J R'' = R'' := by
    unfold kreinAdjoint
    calc J * star R'' * J = J * R'' * J := by rw [hR''_star]
      _ = R'' * (J * J) := by rw [hR''_J]; noncomm_ring
      _ = R'' := by rw [hJsq, mul_one]
  exact ⟨hR''_idem, hR''_star, hR''_ksym, hR''_J⟩

/-- **Abstract Cyclic-Trace Energy Monotonicity under `Ω_comm`**:
Even when `[H, J] ≠ 0`, `τ (H * [Ω_comm, R]) = τ (Ω_comm * Ω_comm) = -τ (Ω_comm⋆ * Ω_comm) ≤ 0`. -/
theorem omegaComm_cyclic_trace_energy_nonpos (τ : A →ₗ[ℝ] ℝ)
    (hcyc : ∀ X Y : A, τ (X * Y) = τ (Y * X))
    (hpos : ∀ X : A, 0 ≤ τ (star X * X))
    {J R H : A} (hJsq : J * J = 1) (hJstar : star J = J)
    (hR_ksym : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H) :
    let Ω_comm := omegaComm J (comm R H)
    τ (H * comm Ω_comm R) = τ (Ω_comm * Ω_comm) ∧
      τ (Ω_comm * Ω_comm) = -τ (star Ω_comm * Ω_comm) ∧
      τ (H * comm Ω_comm R) ≤ 0 := by
  intro Ω_comm
  have hΩeff : kreinAdjoint J (comm R H) = -comm R H :=
    krein_boost_comm_is_skew hJsq hR_ksym hH
  have hΩcomm_skew := (omegaComm_krein_and_star_skew hJsq hJstar hΩeff).2
  have hJΩ : Ω_comm * J = J * Ω_comm := omegaComm_comm_J hJsq (comm R H)
  have hΩcomm_J : J * Ω_comm * J = Ω_comm := by
    calc J * Ω_comm * J = J * (Ω_comm * J) := by simp only [mul_assoc]
      _ = J * (J * Ω_comm) := by rw [hJΩ]
      _ = (J * J) * Ω_comm := by simp only [mul_assoc]
      _ = Ω_comm := by rw [hJsq, one_mul]
  have h_step1 : τ (H * comm Ω_comm R) = τ (comm R H * Ω_comm) := by
    unfold OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm
    have ha : H * (Ω_comm * R - R * Ω_comm) = (H * Ω_comm) * R - (H * R) * Ω_comm := by
      noncomm_ring
    rw [ha, map_sub, hcyc (H * Ω_comm) R, ← map_sub]
    congr 1
    noncomm_ring
  have h_conj_tr : τ ((J * comm R H * J) * Ω_comm) = τ (comm R H * Ω_comm) := by
    calc τ ((J * comm R H * J) * Ω_comm)
        = τ (J * (comm R H * (J * Ω_comm))) := by
            congr 1; noncomm_ring
      _ = τ ((comm R H * (J * Ω_comm)) * J) := hcyc J _
      _ = τ (comm R H * (J * Ω_comm * J)) := by
            congr 1; noncomm_ring
      _ = τ (comm R H * Ω_comm) := by rw [hΩcomm_J]
  have h_step2 : τ (Ω_comm * Ω_comm) = τ (comm R H * Ω_comm) := by
    calc τ (Ω_comm * Ω_comm)
        = τ (((1 / 2 : ℝ) • (comm R H + J * comm R H * J)) * Ω_comm) := rfl
      _ = (1 / 2 : ℝ) * (τ (comm R H * Ω_comm) + τ ((J * comm R H * J) * Ω_comm)) := by
            rw [Algebra.smul_mul_assoc, map_smul, add_mul, map_add, smul_eq_mul]
      _ = (1 / 2 : ℝ) * (τ (comm R H * Ω_comm) + τ (comm R H * Ω_comm)) := by
            rw [h_conj_tr]
      _ = τ (comm R H * Ω_comm) := by ring
  have h_sq : τ (Ω_comm * Ω_comm) = -τ (star Ω_comm * Ω_comm) := by
    rw [hΩcomm_skew]
    have hneg : (-Ω_comm) * Ω_comm = -(Ω_comm * Ω_comm) := by noncomm_ring
    rw [hneg, map_neg, neg_neg]
  have h_eq : τ (H * comm Ω_comm R) = τ (Ω_comm * Ω_comm) := h_step1.trans h_step2.symm
  refine ⟨h_eq, h_sq, ?_⟩
  rw [h_eq, h_sq]
  exact neg_nonpos.mpr (hpos Ω_comm)

/-- Concrete `Matrix ι ι ℝ` Frobenius norm energy-descent identity:
`Tr(H [Ω_comm, R]) = -Tr(Ω_commᵀ Ω_comm) = -∑ i j, (Ω_comm i j)² ≤ 0`. -/
theorem matrix_omegaComm_trace_eq_neg_frobSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {J R H : Matrix ι ι ℝ} (hJsq : J * J = 1) (hJsym : Jᵀ = J)
    (hR_ksym : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H) :
    let Ω_comm := omegaComm J (comm R H)
    (H * comm Ω_comm R).trace = -(Ω_commᵀ * Ω_comm).trace ∧
      -(Ω_commᵀ * Ω_comm).trace = -∑ i : ι, ∑ j : ι, (Ω_comm i j) ^ 2 ∧
      (H * comm Ω_comm R).trace ≤ 0 := by
  intro Ω_comm
  let trMap : Matrix ι ι ℝ →ₗ[ℝ] ℝ :=
    { toFun := Matrix.trace
      map_add' := Matrix.trace_add
      map_smul' := Matrix.trace_smul }
  have hcyc : ∀ X Y : Matrix ι ι ℝ, trMap (X * Y) = trMap (Y * X) := Matrix.trace_mul_comm
  have hpos : ∀ X : Matrix ι ι ℝ, 0 ≤ trMap (star X * X) := by
    intro X
    change 0 ≤ (Xᴴ * X).trace
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (X j i)
  have hJstar : star J = J := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hJsym]
  have habs := omegaComm_cyclic_trace_energy_nonpos trMap hcyc hpos hJsq hJstar hR_ksym hH
  have hstar_tr : (star Ω_comm * Ω_comm).trace = (Ω_commᵀ * Ω_comm).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hfrob : (Ω_commᵀ * Ω_comm).trace = ∑ i : ι, ∑ j : ι, (Ω_comm i j) ^ 2 := by
    unfold Matrix.trace Matrix.diag
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  refine ⟨?_, ?_, habs.2.2⟩
  · calc (H * comm Ω_comm R).trace
        = trMap (H * comm Ω_comm R) := rfl
      _ = -trMap (star Ω_comm * Ω_comm) := habs.1.trans habs.2.1
      _ = -(Ω_commᵀ * Ω_comm).trace := by rw [← hstar_tr]; rfl
  · rw [hfrob]

/-- Specialization of `matrix_omegaComm_trace_eq_neg_frobSq` to `NambuMat n` using
`SuperMetriplecticGrassmannian.frobInner`. -/
theorem nambu_omegaComm_trace_eq_neg_frobInner {n : ℕ}
    {J R H : NambuMat n} (hJsq : J * J = 1) (hJsym : Jᵀ = J)
    (hR_ksym : kreinAdjoint J R = R) (hH : kreinAdjoint J H = H) :
    let Ω_comm := omegaComm J (comm R H)
    (H * comm Ω_comm R).trace = -frobInner Ω_comm Ω_comm ∧
      (H * comm Ω_comm R).trace ≤ 0 := by
  have hm := matrix_omegaComm_trace_eq_neg_frobSq hJsq hJsym hR_ksym hH
  exact ⟨hm.1, hm.2.2⟩

/-- **Differential Energy Monotonicity (`HasDerivAt`)**:
Along any curve `R_curve : ℝ → Matrix ι ι ℝ` tangent to `[Ω_comm, R_curve t]` at time `t`,
`d/dt Tr(H * R_curve t) = -Tr(Ω_commᵀ Ω_comm) ≤ 0`. -/
theorem matrix_hasDerivAt_trace_HR_omegaComm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H J : Matrix ι ι ℝ) (R_curve : ℝ → Matrix ι ι ℝ) (t : ℝ)
    (hJsq : J * J = 1) (hJsym : Jᵀ = J)
    (hR_ksym : kreinAdjoint J (R_curve t) = R_curve t) (hH : kreinAdjoint J H = H)
    (hR' : ∀ i j, HasDerivAt (fun s => R_curve s i j)
      ((comm (omegaComm J (comm (R_curve t) H)) (R_curve t)) i j) t) :
    let Ω_comm := omegaComm J (comm (R_curve t) H)
    HasDerivAt (fun s => (H * R_curve s).trace) (-(Ω_commᵀ * Ω_comm).trace) t ∧
      -(Ω_commᵀ * Ω_comm).trace ≤ 0 := by
  intro Ω_comm
  have htrace_eq : ∀ s : ℝ,
      (H * R_curve s).trace = ∑ i : ι, ∑ j : ι, H i j * R_curve s j i := by
    intro s
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hterm : ∀ i j : ι,
      HasDerivAt (fun s => H i j * R_curve s j i)
        (H i j * comm Ω_comm (R_curve t) j i) t :=
    fun i j => (hR' j i).const_mul (H i j)
  have hsum :
      HasDerivAt (fun s => ∑ i : ι, ∑ j : ι, H i j * R_curve s j i)
        (∑ i : ι, ∑ j : ι, H i j * comm Ω_comm (R_curve t) j i) t :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  have hfun_eq :
      (fun s => (H * R_curve s).trace) =
        (fun s => ∑ i : ι, ∑ j : ι, H i j * R_curve s j i) :=
    funext htrace_eq
  rw [hfun_eq]
  have hderiv_tr :
      (∑ i : ι, ∑ j : ι, H i j * comm Ω_comm (R_curve t) j i) =
        (H * comm Ω_comm (R_curve t)).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have hm := matrix_omegaComm_trace_eq_neg_frobSq hJsq hJsym hR_ksym hH
  rw [hderiv_tr, hm.1] at hsum
  refine ⟨hsum, ?_⟩
  rw [← hm.1]
  exact hm.2.2

end JCommutantSymmetrization

/-! ## Part 4: Three-Layer Stack, Doubled-Real Krein Embedding, Ozaki-I/II CRT & `SO(2M)` TD-RHB -/

section DoubledRealKreinLayer1

/-- Doubled-real block embedding `Φ(A, B) = [[A, -B], [B, A]]` on `NambuMat n`. -/
def doubledRealBlock {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : NambuMat n :=
  Matrix.fromBlocks A (-B) B A

theorem doubledRealBlock_mul {n : ℕ} (A₁ B₁ A₂ B₂ : Matrix (Fin n) (Fin n) ℝ) :
    doubledRealBlock A₁ B₁ * doubledRealBlock A₂ B₂ =
      doubledRealBlock (A₁ * A₂ - B₁ * B₂) (A₁ * B₂ + B₁ * A₂) := by
  simp only [doubledRealBlock, Matrix.fromBlocks_multiply, Matrix.mul_neg, Matrix.neg_mul]
  congr 1 <;> abel

theorem doubledRealBlock_transpose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (doubledRealBlock A B)ᵀ = doubledRealBlock Aᵀ (-Bᵀ) := by
  simp [doubledRealBlock, Matrix.fromBlocks_transpose]

/-- Doubled-real split-Krein fundamental symmetry `diag(η₀, η₀)` on `NambuMat n`. -/
def splitKreinDoubled {n : ℕ} (η₀ : Matrix (Fin n) (Fin n) ℝ) : NambuMat n :=
  Matrix.fromBlocks η₀ 0 0 η₀

theorem splitKreinDoubled_sq_and_symm {n : ℕ} {η₀ : Matrix (Fin n) (Fin n) ℝ}
    (hηsq : η₀ * η₀ = 1) (hηsym : η₀ᵀ = η₀) (A B : Matrix (Fin n) (Fin n) ℝ) :
    splitKreinDoubled η₀ * splitKreinDoubled η₀ = 1 ∧
      (splitKreinDoubled η₀)ᵀ = splitKreinDoubled η₀ ∧
      splitKreinDoubled η₀ * doubledRealBlock A B = doubledRealBlock (η₀ * A) (η₀ * B) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [splitKreinDoubled, Matrix.fromBlocks_multiply, hηsq, Matrix.fromBlocks_one]
  · simp [splitKreinDoubled, Matrix.fromBlocks_transpose, hηsym]
  · simp [splitKreinDoubled, doubledRealBlock, Matrix.fromBlocks_multiply]

/-- Canonical flattening of `2 × 2` block matrices over `M_n(ℝ)` to `NambuMat n`. -/
def block2ToNambu {n : ℕ}
    (M : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℝ)) : NambuMat n :=
  Matrix.fromBlocks (M 0 0) (M 0 1) (M 1 0) (M 1 1)

theorem block2ToNambu_mul {n : ℕ}
    (M N : Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) ℝ)) :
    block2ToNambu (M * N) = block2ToNambu M * block2ToNambu N := by
  simp [block2ToNambu, Matrix.fromBlocks_multiply, Matrix.mul_apply, Fin.sum_univ_two]

theorem block2ToNambu_doubledReal {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    block2ToNambu (doubledReal A B) = doubledRealBlock A B := by
  simp [block2ToNambu, doubledReal, doubledRealBlock]

theorem block2ToNambu_eta_doubled {n : ℕ} (η₀ : Matrix (Fin n) (Fin n) ℝ) :
    block2ToNambu (eta_doubled η₀) = splitKreinDoubled η₀ := by
  simp [block2ToNambu, eta_doubled, splitKreinDoubled]

/-- Para-Kähler involution `K_parakahler η₀` from `RelativisticNambuPeirceKreinRHB` lifts to
a split-signature involution (`K² = +1`) on `NambuMat n`. -/
theorem block2ToNambu_K_parakahler_sq {n : ℕ} {η₀ : Matrix (Fin n) (Fin n) ℝ}
    (hηsq : η₀ * η₀ = 1) :
    block2ToNambu (K_parakahler η₀) * block2ToNambu (K_parakahler η₀) = 1 := by
  rw [← block2ToNambu_mul, K_parakahler_sq hηsq]
  simp [block2ToNambu, Matrix.fromBlocks_one]

/-- Concrete instantiation of Part 3 energy monotonicity on `NambuMat n` with
doubled-real split-Krein fundamental symmetry `J = splitKreinDoubled η₀`. -/
theorem doubledReal_splitKrein_omegaComm_energy_descent {n : ℕ}
    {η₀ : Matrix (Fin n) (Fin n) ℝ} (hηsq : η₀ * η₀ = 1) (hηsym : η₀ᵀ = η₀)
    {R H : NambuMat n}
    (hR_ksym : kreinAdjoint (splitKreinDoubled η₀) R = R)
    (hH_ksym : kreinAdjoint (splitKreinDoubled η₀) H = H) :
    let J := splitKreinDoubled η₀
    let Ω_comm := omegaComm J (comm R H)
    (H * comm Ω_comm R).trace = -frobInner Ω_comm Ω_comm ∧
      (H * comm Ω_comm R).trace ≤ 0 := by
  have hJ := splitKreinDoubled_sq_and_symm hηsq hηsym (0 : Matrix (Fin n) (Fin n) ℝ) 0
  exact nambu_omegaComm_trace_eq_neg_frobInner hJ.1 hJ.2.1 hR_ksym hH_ksym

end DoubledRealKreinLayer1

section OzakiCantorCRTLayer2

/-- **Ozaki-II Profinite CRT Matrix, Commutator & Split-Krein Peirce Decomposition**:
In `Matrix (Fin d) (Fin d) (ZMod (∏ k, m k))`, the orthogonal CRT Peirce idempotents
`crtPeirceIdemp m` induce central orthogonal matrix projectors `E j` summing to `1` such that
matrix multiplication, commutator `[A, B]`, and Krein conjugation `J * A * J` split cleanly
across the `L` residue channels `Matrix (Fin d) (Fin d) (ZMod (m j))` via `crtMatrixProdEquiv`. -/
theorem ozaki2_crt_matrix_commutator_peirce_split {d L : ℕ} (m : Fin L → ℕ)
    (hm_pos : ∀ j, 0 < m j)
    (hm_cop : Pairwise (fun i j => Nat.Coprime (m i) (m j)))
    (A B J : Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k))) :
    let e := (crtPeircePartition m hm_pos hm_cop).proj
    let E : Fin L → Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k)) :=
      fun j => e j • (1 : Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k)))
    let Φ := crtMatrixProdEquiv (n := d) m hm_pos hm_cop
    (∀ j, E j * E j = E j) ∧
      (∀ i j, i ≠ j → E i * E j = 0) ∧
      (∑ j : Fin L, E j = 1) ∧
      (∑ j : Fin L, E j * ((E j * A) * (E j * B))) = A * B ∧
      (∑ j : Fin L, E j * (E j * A * (E j * B) - E j * B * (E j * A))) = A * B - B * A ∧
      (∀ j, Φ (A * B) j = Φ A j * Φ B j) ∧
      (∀ j, Φ (A * B - B * A) j = Φ A j * Φ B j - Φ B j * Φ A j) ∧
      (∀ j, Φ (J * A * J) j = Φ J j * Φ A j * Φ J j) := by
  intro e E Φ
  have hE_orth : ∀ i j : Fin L, E i * E j = if i = j then E i else 0 := by
    intro i j
    dsimp [E, e]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    by_cases hij : i = j
    · subst hij
      simp [(crtPeircePartition m hm_pos hm_cop).idem i]
    · simp [hij, (crtPeircePartition m hm_pos hm_cop).orthog hij]
  have hE_idem : ∀ j, E j * E j = E j := fun j => by simpa using hE_orth j j
  have hE_ne : ∀ i j, i ≠ j → E i * E j = 0 := fun i j hij => by simpa [hij] using hE_orth i j
  have hE_sum : ∑ j : Fin L, E j = 1 := by
    dsimp [E, e]
    rw [← Finset.sum_smul, (crtPeircePartition m hm_pos hm_cop).complete, one_smul]
  have hE_comm : ∀ j : Fin L, ∀ Z : Matrix (Fin d) (Fin d) (ZMod (∏ k : Fin L, m k)),
      E j * Z = Z * E j := by
    intro j Z
    dsimp [E]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have hAB_par : (∑ j : Fin L, E j * ((E j * A) * (E j * B))) = A * B :=
    crt_peirce_parallel_gemm E A B hE_sum hE_orth hE_comm
  have hBA_par : (∑ j : Fin L, E j * ((E j * B) * (E j * A))) = B * A :=
    crt_peirce_parallel_gemm E B A hE_sum hE_orth hE_comm
  have hcomm_par :
      (∑ j : Fin L, E j * (E j * A * (E j * B) - E j * B * (E j * A))) = A * B - B * A := by
    calc (∑ j : Fin L, E j * (E j * A * (E j * B) - E j * B * (E j * A)))
        = (∑ j : Fin L, (E j * ((E j * A) * (E j * B)) - E j * ((E j * B) * (E j * A)))) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.mul_sub, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = (∑ j : Fin L, E j * ((E j * A) * (E j * B))) -
            (∑ j : Fin L, E j * ((E j * B) * (E j * A))) := by
            rw [Finset.sum_sub_distrib]
      _ = A * B - B * A := by rw [hAB_par, hBA_par]
  refine ⟨hE_idem, hE_ne, hE_sum, hAB_par, hcomm_par, ?_, ?_, ?_⟩
  · intro j
    rw [map_mul]
    rfl
  · intro j
    rw [map_sub, map_mul, map_mul]
    rfl
  · intro j
    rw [map_mul, map_mul]
    rfl

/-- **Ozaki-II Garner Matrix Product Exact Recovery**:
Per-modulus residue matrix products `resProd m` congruent entrywise to `A * B` modulo every
`m ∈ ms` recover `(A * B) i j` identically over `ℤ` via `symmetricCenter` and `garnerReconstruct`. -/
theorem ozaki2_garner_matrix_mul_recovery {d : ℕ}
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A B : Matrix (Fin d) (Fin d) ℤ) (resProd : ℕ → Matrix (Fin d) (Fin d) ℤ)
    (hbound : ∀ i j, 2 * |(A * B) i j| < (ms.prod : ℤ))
    (hres : ∀ m ∈ ms, ∀ i j, resProd m i j ≡ (A * B) i j [ZMOD (m : ℤ)]) :
    ∀ i j,
      symmetricCenter ms.prod
        (garnerReconstruct ms (ms.map fun m => resProd m i j % (m : ℤ))) = (A * B) i j := by
  intro i j
  exact ozaki_ii_garner_exact_recovery_of_residue_congruence ms hpos hpair ((A * B) i j)
    (hbound i j) (fun m => resProd m i j) (fun m hm => hres m hm i j)

/-- **Ozaki-II Garner Matrix Commutator Exact Recovery**:
Per-modulus residue commutators `resComm m` congruent entrywise to `A * B - B * A` modulo every
`m ∈ ms` recover `(A * B - B * A) i j` identically over `ℤ`. -/
theorem ozaki2_garner_matrix_comm_recovery {d : ℕ}
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A B : Matrix (Fin d) (Fin d) ℤ) (resComm : ℕ → Matrix (Fin d) (Fin d) ℤ)
    (hbound : ∀ i j, 2 * |(A * B - B * A) i j| < (ms.prod : ℤ))
    (hres : ∀ m ∈ ms, ∀ i j, resComm m i j ≡ (A * B - B * A) i j [ZMOD (m : ℤ)]) :
    ∀ i j,
      symmetricCenter ms.prod
        (garnerReconstruct ms (ms.map fun m => resComm m i j % (m : ℤ))) =
          (A * B - B * A) i j := by
  intro i j
  exact ozaki_ii_garner_exact_recovery_of_residue_congruence ms hpos hpair ((A * B - B * A) i j)
    (hbound i j) (fun m => resComm m i j) (fun m hm => hres m hm i j)

/-- Instantiation of matrix product & commutator Garner CRT recovery for `gb10Moduli15`
whenever `|(A * B) i j| ≤ 2¹¹³` and `|(A * B - B * A) i j| ≤ 2¹¹³`. -/
theorem ozaki2_garner_gb10Moduli15_matrix_recovery {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℤ)
    (resProd resComm : ℕ → Matrix (Fin d) (Fin d) ℤ)
    (hboundProd : ∀ i j, |(A * B) i j| ≤ 2 ^ 113)
    (hboundComm : ∀ i j, |(A * B - B * A) i j| ≤ 2 ^ 113)
    (hresProd : ∀ m ∈ gb10Moduli15, ∀ i j, resProd m i j ≡ (A * B) i j [ZMOD (m : ℤ)])
    (hresComm : ∀ m ∈ gb10Moduli15, ∀ i j, resComm m i j ≡ (A * B - B * A) i j [ZMOD (m : ℤ)]) :
    (∀ i j,
      symmetricCenter gb10Moduli15.prod
        (garnerReconstruct gb10Moduli15
          (gb10Moduli15.map fun m => resProd m i j % (m : ℤ))) = (A * B) i j) ∧
    (∀ i j,
      symmetricCenter gb10Moduli15.prod
        (garnerReconstruct gb10Moduli15
          (gb10Moduli15.map fun m => resComm m i j % (m : ℤ))) = (A * B - B * A) i j) := by
  have hbP : ∀ i j, 2 * |(A * B) i j| < (gb10Moduli15.prod : ℤ) := by
    intro i j
    have h1 := hboundProd i j
    have h2 : 2 * |(A * B) i j| ≤ (2 ^ 114 : ℤ) := by
      have hpow : (2 : ℤ) * 2 ^ 113 = 2 ^ 114 := by norm_num
      linarith
    exact lt_of_le_of_lt h2 gb10Moduli15_prod_gt_two_pow_114
  have hbC : ∀ i j, 2 * |(A * B - B * A) i j| < (gb10Moduli15.prod : ℤ) := by
    intro i j
    have h1 := hboundComm i j
    have h2 : 2 * |(A * B - B * A) i j| ≤ (2 ^ 114 : ℤ) := by
      have hpow : (2 : ℤ) * 2 ^ 113 = 2 ^ 114 := by norm_num
      linarith
    exact lt_of_le_of_lt h2 gb10Moduli15_prod_gt_two_pow_114
  exact ⟨ozaki2_garner_matrix_mul_recovery gb10Moduli15 gb10Moduli15_pos
      gb10Moduli15_pairwise_coprime A B resProd hbP hresProd,
    ozaki2_garner_matrix_comm_recovery gb10Moduli15 gb10Moduli15_pos
      gb10Moduli15_pairwise_coprime A B resComm hbC hresComm⟩

/-- Instantiation of matrix product & commutator Garner CRT recovery for `gb10Moduli16`
whenever `|(A * B) i j| ≤ 2¹¹⁷` and `|(A * B - B * A) i j| ≤ 2¹¹⁷`. -/
theorem ozaki2_garner_gb10Moduli16_matrix_recovery {d : ℕ}
    (A B : Matrix (Fin d) (Fin d) ℤ)
    (resProd resComm : ℕ → Matrix (Fin d) (Fin d) ℤ)
    (hboundProd : ∀ i j, |(A * B) i j| ≤ 2 ^ 117)
    (hboundComm : ∀ i j, |(A * B - B * A) i j| ≤ 2 ^ 117)
    (hresProd : ∀ m ∈ gb10Moduli16, ∀ i j, resProd m i j ≡ (A * B) i j [ZMOD (m : ℤ)])
    (hresComm : ∀ m ∈ gb10Moduli16, ∀ i j, resComm m i j ≡ (A * B - B * A) i j [ZMOD (m : ℤ)]) :
    (∀ i j,
      symmetricCenter gb10Moduli16.prod
        (garnerReconstruct gb10Moduli16
          (gb10Moduli16.map fun m => resProd m i j % (m : ℤ))) = (A * B) i j) ∧
    (∀ i j,
      symmetricCenter gb10Moduli16.prod
        (garnerReconstruct gb10Moduli16
          (gb10Moduli16.map fun m => resComm m i j % (m : ℤ))) = (A * B - B * A) i j) := by
  have hbP : ∀ i j, 2 * |(A * B) i j| < (gb10Moduli16.prod : ℤ) := by
    intro i j
    have h1 := hboundProd i j
    have h2 : 2 * |(A * B) i j| ≤ (2 ^ 125 : ℤ) := by
      have hpow : (2 : ℤ) * 2 ^ 117 = 2 ^ 118 := by norm_num
      have hle : (2 ^ 118 : ℤ) ≤ 2 ^ 125 := by norm_num
      linarith
    exact lt_of_le_of_lt h2 gb10Moduli16_prod_gt_two_pow_125
  have hbC : ∀ i j, 2 * |(A * B - B * A) i j| < (gb10Moduli16.prod : ℤ) := by
    intro i j
    have h1 := hboundComm i j
    have h2 : 2 * |(A * B - B * A) i j| ≤ (2 ^ 125 : ℤ) := by
      have hpow : (2 : ℤ) * 2 ^ 117 = 2 ^ 118 := by norm_num
      have hle : (2 ^ 118 : ℤ) ≤ 2 ^ 125 := by norm_num
      linarith
    exact lt_of_le_of_lt h2 gb10Moduli16_prod_gt_two_pow_125
  exact ⟨ozaki2_garner_matrix_mul_recovery gb10Moduli16 gb10Moduli16_pos
      gb10Moduli16_pairwise_coprime A B resProd hbP hresProd,
    ozaki2_garner_matrix_comm_recovery gb10Moduli16 gb10Moduli16_pos
      gb10Moduli16_pairwise_coprime A B resComm hbC hresComm⟩

/-- **Ozaki-I Cantor Cylinder Matrix Entry Slice Exactness**:
Lifts `ozaki1_cantor_cylinder_dot_synthesis` to every `(i, j)` contraction of `M × K` by `K × N`
matrices of depth-`S` radix-`2^b` Cantor cylinder evaluations. -/
theorem ozaki1_cantor_matrix_entry_slice_exact (M K N S b r p_acc : ℕ)
    (hK : K ≤ 2 ^ r) (hw : 2 * b + r ≤ p_acc)
    (X : Fin M → Fin K → CantorSpace (2 ^ b))
    (Y : Fin K → Fin N → CantorSpace (2 ^ b)) :
    let A_mat : Matrix (Fin M) (Fin K) ℝ := fun i k => radixCylinderEval b S (X i k)
    let B_mat : Matrix (Fin K) (Fin N) ℝ := fun k j => radixCylinderEval b S (Y k j)
    (∀ i : Fin M, ∀ j : Fin N,
      let a : Fin S → Fin K → ℤ := fun p k => ((cantorPrefix (2 ^ b) S (X i k) p).val : ℤ)
      let bs : Fin S → Fin K → ℤ := fun q k => ((cantorPrefix (2 ^ b) S (Y k j) q).val : ℤ)
      (A_mat * B_mat) i j =
          ∑ p : Fin S, ∑ q : Fin S,
            (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
              ((∑ k : Fin K, a p k * bs q k : ℤ) : ℝ) ∧
        (∀ p q : Fin S, |∑ k : Fin K, a p k * bs q k| ≤ (2 : ℤ) ^ p_acc) ∧
        |∑ p : Fin S, ∑ q : Fin S,
          if S ≤ p.val + q.val then
            (2 : ℝ) ^ (-((b * (p.val + q.val) : ℕ) : ℤ)) *
              ((∑ k : Fin K, a p k * bs q k : ℤ) : ℝ)
          else 0| ≤
          (S : ℝ) ^ 2 * ((K : ℝ) * ((2 : ℤ) ^ b : ℝ) ^ 2 * (2 : ℝ) ^ (-((b * S : ℕ) : ℤ)))) ∧
      (Finset.univ.filter fun pq : Fin S × Fin S => pq.1.val + pq.2.val < S).card * 2 =
        S * (S + 1) := by
  intro A_mat B_mat
  refine ⟨fun i j => ?_, ozaki1_triangular_pair_count S⟩
  have hsyn := ozaki1_cantor_cylinder_dot_synthesis K S b r p_acc hK hw (X i) (fun k => Y k j)
  refine ⟨?_, hsyn.2.1, hsyn.2.2.2⟩
  rw [Matrix.mul_apply]
  exact hsyn.1

end OzakiCantorCRTLayer2

section SO2MTDRHBPropagatorLayer3

/-- Linear doubled-real Bogoliubov involution `Σ_eff := diag(Σ_x, -Σ_x)` on `ℝ^{4M × 4M}`
arising from `Σ_x R_ℂ Σ_x = I - conj(R_ℂ)` under `Φ(Re Z, Im Z) = [[Re Z, -Im Z], [Im Z, Re Z]]`
and complex conjugation `η_conj = diag(1, -1)`. -/
def sigmaEff (M : ℕ) :
    Matrix ((Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M)) ((Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M)) ℝ :=
  Matrix.fromBlocks (sigmaX M) 0 0 (-sigmaX M)

@[simp]
theorem sigmaEff_sq (M : ℕ) : sigmaEff M * sigmaEff M = 1 := by
  simp [sigmaEff, Matrix.fromBlocks_multiply, sigmaX_sq, Matrix.fromBlocks_one]

@[simp]
theorem sigmaEff_transpose (M : ℕ) : (sigmaEff M)ᵀ = sigmaEff M := by
  simp [sigmaEff, Matrix.fromBlocks_transpose, sigmaX_transpose]

/-- A real `2N × 2N` block matrix `R_r` commutes with `J_doubled` iff it lies in the
doubled-real image `fromBlocks R_re (-R_im) R_im R_re`. -/
theorem doubledReal_comm_J_doubled_iff {N : Type*} [Fintype N] [DecidableEq N]
    (R11 R12 R21 R22 : Matrix N N ℝ) :
    Matrix.fromBlocks R11 R12 R21 R22 *
        (Matrix.fromBlocks 0 (-1 : Matrix N N ℝ) 1 0) =
      (Matrix.fromBlocks 0 (-1 : Matrix N N ℝ) 1 0) *
        Matrix.fromBlocks R11 R12 R21 R22 ↔
      R22 = R11 ∧ R12 = -R21 := by
  simp only [Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul,
    zero_add, add_zero]
  rw [Matrix.fromBlocks_inj]
  constructor
  · rintro ⟨h1, _, h3, _⟩
    exact ⟨h3, h1⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, rfl, rfl⟩

/-- **Doubled-Real Complex Bogoliubov Symmetry Equivalence**:
Under `Φ(Re Z, Im Z) = [[Re Z, -Im Z], [Im Z, Re Z]]`, complex Bogoliubov complementarity
`Σ_x R_ℂ Σ_x = I - conj(R_ℂ)` is equivalent to `sigmaEff M * Φ(R_re, R_im) * sigmaEff M = 1 - Φ(R_re, R_im)`,
and `Σ_x H_ℂ Σ_x = -conj(H_ℂ)` is equivalent to `sigmaEff M * Φ(H_re, H_im) * sigmaEff M = -Φ(H_re, H_im)`. -/
theorem doubledReal_complex_bogoliubov_iff_sigmaEff (M : ℕ)
    (R_re R_im H_re H_im : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) :
    (sigmaEff M * Matrix.fromBlocks R_re (-R_im) R_im R_re * sigmaEff M =
        1 - Matrix.fromBlocks R_re (-R_im) R_im R_re ↔
      sigmaX M * R_re * sigmaX M = 1 - R_re ∧ sigmaX M * R_im * sigmaX M = R_im) ∧
    (sigmaEff M * Matrix.fromBlocks H_re (-H_im) H_im H_re * sigmaEff M =
        -Matrix.fromBlocks H_re (-H_im) H_im H_re ↔
      sigmaX M * H_re * sigmaX M = -H_re ∧ sigmaX M * H_im * sigmaX M = H_im) := by
  have hconjR :
      sigmaEff M * Matrix.fromBlocks R_re (-R_im) R_im R_re * sigmaEff M =
        Matrix.fromBlocks (sigmaX M * R_re * sigmaX M) (sigmaX M * R_im * sigmaX M)
          (-(sigmaX M * R_im * sigmaX M)) (sigmaX M * R_re * sigmaX M) := by
    simp [sigmaEff, Matrix.fromBlocks_multiply]
  have hconjH :
      sigmaEff M * Matrix.fromBlocks H_re (-H_im) H_im H_re * sigmaEff M =
        Matrix.fromBlocks (sigmaX M * H_re * sigmaX M) (sigmaX M * H_im * sigmaX M)
          (-(sigmaX M * H_im * sigmaX M)) (sigmaX M * H_re * sigmaX M) := by
    simp [sigmaEff, Matrix.fromBlocks_multiply]
  have hrhsR :
      (1 : Matrix ((Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M))
          ((Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M)) ℝ) -
        Matrix.fromBlocks R_re (-R_im) R_im R_re =
        Matrix.fromBlocks (1 - R_re) R_im (-R_im) (1 - R_re) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
  have hrhsH :
      -Matrix.fromBlocks H_re (-H_im) H_im H_re =
        Matrix.fromBlocks (-H_re) H_im (-H_im) (-H_re) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  constructor
  · rw [hconjR, hrhsR, Matrix.fromBlocks_inj]
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by rw [h2], h1⟩
  · rw [hconjH, hrhsH, Matrix.fromBlocks_inj]
    constructor
    · rintro ⟨h1, h2, _, _⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, h2, by rw [h2], h1⟩

/-- Any involutive symmetry `SigmaOp` (`SigmaOp * SigmaOp = 1`) satisfying
`SigmaOp * R * SigmaOp = 1 - R`, `SigmaOp * H * SigmaOp = -H`, and
`SigmaOp * J = J * SigmaOp ∨ SigmaOp * J = -J * SigmaOp` commutes with `omegaComm J (comm R H)`. -/
theorem omegaComm_comm_involution {ι : Type*} [Fintype ι] [DecidableEq ι]
    {SigmaOp J R H : Matrix ι ι ℝ}
    (hSigmaSq : SigmaOp * SigmaOp = 1)
    (hSigmaR : SigmaOp * R * SigmaOp = 1 - R) (hSigmaH : SigmaOp * H * SigmaOp = -H)
    (hSigmaJ : SigmaOp * J = J * SigmaOp ∨ SigmaOp * J = -J * SigmaOp) :
    SigmaOp * omegaComm J (comm R H) = omegaComm J (comm R H) * SigmaOp := by
  have hSigma_comm_eff : SigmaOp * comm R H * SigmaOp = comm R H := by
    have h1 : SigmaOp * (R * H) * SigmaOp = (SigmaOp * R * SigmaOp) * (SigmaOp * H * SigmaOp) := by
      calc SigmaOp * (R * H) * SigmaOp
          = SigmaOp * R * (SigmaOp * SigmaOp) * H * SigmaOp := by
              rw [hSigmaSq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (SigmaOp * R * SigmaOp) * (SigmaOp * H * SigmaOp) := by simp only [Matrix.mul_assoc]
    have h2 : SigmaOp * (H * R) * SigmaOp = (SigmaOp * H * SigmaOp) * (SigmaOp * R * SigmaOp) := by
      calc SigmaOp * (H * R) * SigmaOp
          = SigmaOp * H * (SigmaOp * SigmaOp) * R * SigmaOp := by
              rw [hSigmaSq, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (SigmaOp * H * SigmaOp) * (SigmaOp * R * SigmaOp) := by simp only [Matrix.mul_assoc]
    calc SigmaOp * comm R H * SigmaOp
        = SigmaOp * (R * H) * SigmaOp - SigmaOp * (H * R) * SigmaOp := by
            simp only [OperatorAlgebra.SymmetryAdaptedCayleyMetriplectic.comm,
              Matrix.mul_sub, Matrix.sub_mul]
      _ = (1 - R) * (-H) - (-H) * (1 - R) := by rw [h1, h2, hSigmaR, hSigmaH]
      _ = R * H - H * R := by
            simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.sub_mul, Matrix.mul_sub,
              Matrix.one_mul, Matrix.mul_one]
            abel
      _ = comm R H := rfl
  have hSigmaΩeff : SigmaOp * comm R H = comm R H * SigmaOp := by
    calc SigmaOp * comm R H = (SigmaOp * comm R H * SigmaOp) * SigmaOp := by
          simp only [Matrix.mul_assoc, hSigmaSq, Matrix.mul_one]
      _ = comm R H * SigmaOp := by rw [hSigma_comm_eff]
  have hSigmaJΩJ : SigmaOp * (J * comm R H * J) = (J * comm R H * J) * SigmaOp := by
    rcases hSigmaJ with hplus | hminus
    · calc SigmaOp * (J * comm R H * J)
          = (SigmaOp * J) * comm R H * J := by simp only [Matrix.mul_assoc]
        _ = J * (SigmaOp * comm R H) * J := by rw [hplus]; simp only [Matrix.mul_assoc]
        _ = J * comm R H * (SigmaOp * J) := by rw [hSigmaΩeff]; simp only [Matrix.mul_assoc]
        _ = (J * comm R H * J) * SigmaOp := by rw [hplus]; simp only [Matrix.mul_assoc]
    · calc SigmaOp * (J * comm R H * J)
          = (SigmaOp * J) * comm R H * J := by simp only [Matrix.mul_assoc]
        _ = (-J * SigmaOp) * comm R H * J := by rw [hminus]
        _ = -(J * (SigmaOp * comm R H) * J) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -(J * (comm R H * SigmaOp) * J) := by rw [hSigmaΩeff]
        _ = -(J * comm R H * (SigmaOp * J)) := by simp only [Matrix.mul_assoc]
        _ = -(J * comm R H * (-J * SigmaOp)) := by rw [hminus]
        _ = (J * comm R H * J) * SigmaOp := by
            simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, Matrix.mul_assoc]
  unfold omegaComm
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hSigmaΩeff, hSigmaJΩJ]

/-- **`SO(2M)` TD-RHB Particle-Hole Commutation with `Ω_comm`**:
For `IsHfbProjector R`, `IsHfbHamiltonian H`, split Krein symmetry `J` (`J² = 1`, `Jᵀ = J`),
and `Σₓ J = ± J Σₓ`, `omegaComm J (comm R H)` commutes with `J` and `sigmaX n`, and is both
skew-symmetric (`Ω_commᵀ = -Ω_comm`) and Krein-skew (`Ω_comm^♯ = -Ω_comm`). -/
theorem tdrhb_so2m_omegaComm_comm_sigmaX {n : ℕ}
    {J R H : NambuMat n} (hJsq : J * J = 1) (hJsym : Jᵀ = J)
    (hR : IsHfbProjector R) (hH : IsHfbHamiltonian H)
    (hR_ksym : kreinAdjoint J R = R) (hH_ksym : kreinAdjoint J H = H)
    (hσJ : sigmaX n * J = J * sigmaX n ∨ sigmaX n * J = -J * sigmaX n) :
    let Ω_comm := omegaComm J (comm R H)
    Ω_comm * J = J * Ω_comm ∧
      sigmaX n * Ω_comm = Ω_comm * sigmaX n ∧
      Ω_commᵀ = -Ω_comm ∧
      kreinAdjoint J Ω_comm = -Ω_comm := by
  intro Ω_comm
  have hJstar : star J = J := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hJsym]
  have hR_ksym' : kreinAdjoint J R = R := hR_ksym
  have hΩeff : kreinAdjoint J (comm R H) = -comm R H :=
    krein_boost_comm_is_skew hJsq hR_ksym' hH_ksym
  have hskew := omegaComm_krein_and_star_skew hJsq hJstar hΩeff
  have hΩ_T : Ω_commᵀ = -Ω_comm := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using hskew.2
  exact ⟨omegaComm_comm_J hJsq (comm R H),
    omegaComm_comm_involution (sigmaX_sq n) hR.ph_compl hH.ph_odd hσJ,
    hΩ_T, hskew.1⟩

/-- Helper: orthogonal `C` commuting with symmetric involution `SigmaOp` and `J` preserves
idempotency, symmetry, `SigmaOp`-complementarity, `[R, J] = 0`, and Krein symmetry under `C R Cᵀ`. -/
theorem matrix_skew_orthogonal_conj_preserves {ι : Type*} [Fintype ι] [DecidableEq ι]
    {SigmaOp J C R : Matrix ι ι ℝ}
    (hJsq : J * J = 1) (hJsym : Jᵀ = J) (hSigmaSym : SigmaOpᵀ = SigmaOp)
    (hCu1 : C * Cᵀ = 1) (hCu2 : Cᵀ * C = 1)
    (hJC : J * C = C * J) (hSigmaC : SigmaOp * C = C * SigmaOp)
    (hR_idem : R * R = R) (hR_sym : Rᵀ = R)
    (hSigmaR : SigmaOp * R * SigmaOp = 1 - R) (hRJ : R * J = J * R) :
    let R' := C * R * Cᵀ
    R' * R' = R' ∧ R'ᵀ = R' ∧ SigmaOp * R' * SigmaOp = 1 - R' ∧
      J * R' = R' * J ∧ kreinAdjoint J R' = R' := by
  intro R'
  have hCstar : star C = Cᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hRstar : star R = R := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hR_sym]
  have hJCstar : J * star C = star C * J := by
    have ht := congrArg Matrix.transpose hJC
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJsym] at ht
    simpa [hCstar] using ht.symm
  have hSigmaCstar : Cᵀ * SigmaOp = SigmaOp * Cᵀ := by
    have ht := congrArg Matrix.transpose hSigmaC
    simpa [Matrix.transpose_mul, hSigmaSym] using ht
  have hR'_idem : R' * R' = R' := by
    simpa [R', hCstar] using tdrhb_cayley_preserves_idem C R (by simpa [hCstar] using hCu2) hR_idem
  have hR'_sym : R'ᵀ = R' := by
    simpa [R', hCstar, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using tdrhb_cayley_preserves_hermitian C R hRstar
  have hR'_Sigma : SigmaOp * R' * SigmaOp = 1 - R' := by
    calc SigmaOp * (C * R * Cᵀ) * SigmaOp
        = (SigmaOp * C) * R * (Cᵀ * SigmaOp) := by simp only [Matrix.mul_assoc]
      _ = (C * SigmaOp) * R * (SigmaOp * Cᵀ) := by rw [hSigmaC, hSigmaCstar]
      _ = C * (SigmaOp * R * SigmaOp) * Cᵀ := by simp only [Matrix.mul_assoc]
      _ = C * (1 - R) * Cᵀ := by rw [hSigmaR]
      _ = C * Cᵀ - C * R * Cᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]
      _ = 1 - R' := by rw [hCu1]
  have hR'_J : J * R' = R' * J := by
    simpa [R', hCstar] using
      (tdrhb_cayley_preserves_krein_comm C R J hRJ hJC.symm hJCstar.symm).symm
  have hR'_ksym : kreinAdjoint J R' = R' := by
    unfold kreinAdjoint
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hR'_sym, hR'_J]
    calc R' * J * J = R' * (J * J) := by simp only [Matrix.mul_assoc]
      _ = R' := by rw [hJsq, Matrix.mul_one]
  exact ⟨hR'_idem, hR'_sym, hR'_Sigma, hR'_J, hR'_ksym⟩

/-- **End-to-End `SO(2M)` TD-RHB Split-Krein Cayley & `[2/2]` Padé-Cayley Bridge**:
Unifies `SymmetryAdaptedCayleyMetriplectic`, `DualFAMContourCayleyBridge`,
`SuperMetriplecticGrassmannian`, and `HfbOrthogonalGrassmannian` for BOTH `cayleyRotor` and
`pade22Cayley` driven by `Ω_comm = omegaComm J (comm R H)`, proving:
- orthogonality (`C * Cᵀ = 1`, `Cᵀ * C = 1`) and Krein-unitarity (`C^♯ * C = 1`),
- commutation with both `J` and `sigmaX n`,
- full `IsHfbProjector` preservation (`R'² = R'`, `R'ᵀ = R'`, `Σₓ R' Σₓ = 1 - R'`),
- Krein-symmetry & Dirac-sea commutation (`[J, R'] = 0`, `R'^♯ = R'`),
- cyclic-trace Frobenius energy descent `Tr(H [Ω_comm, R]) = -frobInner Ω_comm Ω_comm ≤ 0`. -/
theorem tdrhb_so2m_splitKrein_cayley_and_pade22_bridge {n : ℕ}
    {J R H invC invP : NambuMat n} (τ : ℝ)
    (hJsq : J * J = 1) (hJsym : Jᵀ = J)
    (hR : IsHfbProjector R) (hH : IsHfbHamiltonian H)
    (hR_ksym : kreinAdjoint J R = R) (hH_ksym : kreinAdjoint J H = H)
    (hRJ : R * J = J * R)
    (hσJ : sigmaX n * J = J * sigmaX n ∨ sigmaX n * J = -J * sigmaX n)
    (hCL : invC * (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) = 1)
    (hCR : (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) * invC = 1)
    (hPL : invP * (1 + (τ / 2 : ℝ) • omegaComm J (comm R H) +
      (1 / 3 : ℝ) • (((τ / 2 : ℝ) • omegaComm J (comm R H)) *
        ((τ / 2 : ℝ) • omegaComm J (comm R H)))) = 1)
    (hPR : (1 + (τ / 2 : ℝ) • omegaComm J (comm R H) +
      (1 / 3 : ℝ) • (((τ / 2 : ℝ) • omegaComm J (comm R H)) *
        ((τ / 2 : ℝ) • omegaComm J (comm R H)))) * invP = 1) :
    let Ω_comm := omegaComm J (comm R H)
    let C_cay := cayleyRotor τ Ω_comm invC
    let C_pad := pade22Cayley ((τ / 2 : ℝ) • Ω_comm) invP
    let R_cay := C_cay * R * C_cayᵀ
    let R_pad := C_pad * R * C_padᵀ
    (C_cay * C_cayᵀ = 1 ∧ C_cayᵀ * C_cay = 1 ∧ kreinAdjoint J C_cay * C_cay = 1 ∧
      J * C_cay = C_cay * J ∧ sigmaX n * C_cay = C_cay * sigmaX n ∧
      IsHfbProjector R_cay ∧ J * R_cay = R_cay * J ∧ kreinAdjoint J R_cay = R_cay) ∧
    (C_pad * C_padᵀ = 1 ∧ C_padᵀ * C_pad = 1 ∧ kreinAdjoint J C_pad * C_pad = 1 ∧
      J * C_pad = C_pad * J ∧ sigmaX n * C_pad = C_pad * sigmaX n ∧
      IsHfbProjector R_pad ∧ J * R_pad = R_pad * J ∧ kreinAdjoint J R_pad = R_pad) ∧
    ((H * comm Ω_comm R).trace = -frobInner Ω_comm Ω_comm ∧
      (H * comm Ω_comm R).trace ≤ 0) := by
  intro Ω_comm C_cay C_pad R_cay R_pad
  have hΩ := tdrhb_so2m_omegaComm_comm_sigmaX hJsq hJsym hR hH hR_ksym hH_ksym hσJ
  have hJstar : star J = J := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hJsym]
  have hΩ_star : star Ω_comm = -Ω_comm := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hΩ.2.2.1]
  have ha_star : star ((τ / 2 : ℝ) • Ω_comm) = -((τ / 2 : ℝ) • Ω_comm) := by
    rw [star_smul, star_trivial, hΩ_star, smul_neg]
  have ha_ksym : kreinAdjoint J ((τ / 2 : ℝ) • Ω_comm) = -((τ / 2 : ℝ) • Ω_comm) := by
    rw [kreinAdjoint_smul, hΩ.2.2.2, smul_neg]
  have ha_J : J * ((τ / 2 : ℝ) • Ω_comm) = ((τ / 2 : ℝ) • Ω_comm) * J := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hΩ.1]
  have ha_σ : sigmaX n * ((τ / 2 : ℝ) • Ω_comm) = ((τ / 2 : ℝ) • Ω_comm) * sigmaX n := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hΩ.2.1]
  have hCay_u : C_cay * C_cayᵀ = 1 ∧ C_cayᵀ * C_cay = 1 := by
    dsimp [C_cay, cayleyRotor]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      cayleyTransform_unitary ha_star hCL hCR
  have hCay_ku : kreinAdjoint J C_cay * C_cay = 1 :=
    (cayleyRotor_krein_unitary τ hJsq hΩ.2.2.2 hCL hCR).2
  have hCay_J : J * C_cay = C_cay * J := cayleyTransform_comm_symmetry ha_J hCL hCR
  have hCay_σ : sigmaX n * C_cay = C_cay * sigmaX n :=
    cayleyTransform_comm_symmetry ha_σ hCL hCR
  have hCay_pres := matrix_skew_orthogonal_conj_preserves hJsq hJsym (sigmaX_transpose n)
    hCay_u.1 hCay_u.2 hCay_J hCay_σ hR.idem hR.symm hR.ph_compl hRJ
  have hPad_u : C_pad * C_padᵀ = 1 ∧ C_padᵀ * C_pad = 1 := by
    simpa [C_pad, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      pade22Cayley_star_unitary ha_star hPL hPR
  have hPad_ku : kreinAdjoint J C_pad * C_pad = 1 :=
    (pade22Cayley_krein_unitary hJsq ha_ksym hPL hPR).2
  have hPad_J : J * C_pad = C_pad * J := pade22Cayley_comm_symmetry ha_J hPL hPR
  have hPad_σ : sigmaX n * C_pad = C_pad * sigmaX n := pade22Cayley_comm_symmetry ha_σ hPL hPR
  have hPad_pres := matrix_skew_orthogonal_conj_preserves hJsq hJsym (sigmaX_transpose n)
    hPad_u.1 hPad_u.2 hPad_J hPad_σ hR.idem hR.symm hR.ph_compl hRJ
  refine ⟨⟨hCay_u.1, hCay_u.2, hCay_ku, hCay_J, hCay_σ,
      ⟨hCay_pres.1, hCay_pres.2.1, hCay_pres.2.2.1⟩, hCay_pres.2.2.2.1, hCay_pres.2.2.2.2⟩,
    ⟨hPad_u.1, hPad_u.2, hPad_ku, hPad_J, hPad_σ,
      ⟨hPad_pres.1, hPad_pres.2.1, hPad_pres.2.2.1⟩, hPad_pres.2.2.2.1, hPad_pres.2.2.2.2⟩,
    nambu_omegaComm_trace_eq_neg_frobInner hJsq hJsym hR_ksym hH_ksym⟩

/-- **Doubled-Real `ℝ^{4M × 4M}` `sigmaEff` `SO(2M)` TD-RHB Bridge**:
Preserves `sigmaEff M * R' * sigmaEff M = 1 - R'`, `R'² = R'`, `R'ᵀ = R'`, `[J, R'] = 0`,
and `R'^♯ = R'` under both `cayleyRotor` and `pade22Cayley` driven by `Ω_comm`, with
monotonic energy trace `Tr(H [Ω_comm, R]) = -Tr(Ω_commᵀ Ω_comm) ≤ 0`. -/
theorem tdrhb_doubledReal_sigmaEff_cayley_and_pade22_bridge (M : ℕ)
    {J R H invC invP :
      Matrix ((Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M)) ((Fin M ⊕ Fin M) ⊕ (Fin M ⊕ Fin M)) ℝ}
    (τ : ℝ)
    (hJsq : J * J = 1) (hJsym : Jᵀ = J)
    (hR_idem : R * R = R) (hR_sym : Rᵀ = R) (hR_bog : sigmaEff M * R * sigmaEff M = 1 - R)
    (hH_odd : sigmaEff M * H * sigmaEff M = -H)
    (hR_ksym : kreinAdjoint J R = R) (hH_ksym : kreinAdjoint J H = H)
    (hRJ : R * J = J * R)
    (hσJ : sigmaEff M * J = J * sigmaEff M ∨ sigmaEff M * J = -J * sigmaEff M)
    (hCL : invC * (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) = 1)
    (hCR : (1 + (τ / 2 : ℝ) • omegaComm J (comm R H)) * invC = 1)
    (hPL : invP * (1 + (τ / 2 : ℝ) • omegaComm J (comm R H) +
      (1 / 3 : ℝ) • (((τ / 2 : ℝ) • omegaComm J (comm R H)) *
        ((τ / 2 : ℝ) • omegaComm J (comm R H)))) = 1)
    (hPR : (1 + (τ / 2 : ℝ) • omegaComm J (comm R H) +
      (1 / 3 : ℝ) • (((τ / 2 : ℝ) • omegaComm J (comm R H)) *
        ((τ / 2 : ℝ) • omegaComm J (comm R H)))) * invP = 1) :
    let Ω_comm := omegaComm J (comm R H)
    let C_cay := cayleyRotor τ Ω_comm invC
    let C_pad := pade22Cayley ((τ / 2 : ℝ) • Ω_comm) invP
    let R_cay := C_cay * R * C_cayᵀ
    let R_pad := C_pad * R * C_padᵀ
    (C_cay * C_cayᵀ = 1 ∧ C_cayᵀ * C_cay = 1 ∧ kreinAdjoint J C_cay * C_cay = 1 ∧
      J * C_cay = C_cay * J ∧ sigmaEff M * C_cay = C_cay * sigmaEff M ∧
      R_cay * R_cay = R_cay ∧ R_cayᵀ = R_cay ∧ sigmaEff M * R_cay * sigmaEff M = 1 - R_cay ∧
      J * R_cay = R_cay * J ∧ kreinAdjoint J R_cay = R_cay) ∧
    (C_pad * C_padᵀ = 1 ∧ C_padᵀ * C_pad = 1 ∧ kreinAdjoint J C_pad * C_pad = 1 ∧
      J * C_pad = C_pad * J ∧ sigmaEff M * C_pad = C_pad * sigmaEff M ∧
      R_pad * R_pad = R_pad ∧ R_padᵀ = R_pad ∧ sigmaEff M * R_pad * sigmaEff M = 1 - R_pad ∧
      J * R_pad = R_pad * J ∧ kreinAdjoint J R_pad = R_pad) ∧
    ((H * comm Ω_comm R).trace = -(Ω_commᵀ * Ω_comm).trace ∧
      (H * comm Ω_comm R).trace ≤ 0) := by
  intro Ω_comm C_cay C_pad R_cay R_pad
  have hJstar : star J = J := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hJsym]
  have hΩeff : kreinAdjoint J (comm R H) = -comm R H :=
    krein_boost_comm_is_skew hJsq hR_ksym hH_ksym
  have hΩ_skew := omegaComm_krein_and_star_skew hJsq hJstar hΩeff
  have hΩ_J : Ω_comm * J = J * Ω_comm := omegaComm_comm_J hJsq (comm R H)
  have hΩ_σ : sigmaEff M * Ω_comm = Ω_comm * sigmaEff M :=
    omegaComm_comm_involution (sigmaEff_sq M) hR_bog hH_odd hσJ
  have hΩ_star : star Ω_comm = -Ω_comm := hΩ_skew.2
  have ha_star : star ((τ / 2 : ℝ) • Ω_comm) = -((τ / 2 : ℝ) • Ω_comm) := by
    rw [star_smul, star_trivial, hΩ_star, smul_neg]
  have ha_ksym : kreinAdjoint J ((τ / 2 : ℝ) • Ω_comm) = -((τ / 2 : ℝ) • Ω_comm) := by
    rw [kreinAdjoint_smul, hΩ_skew.1, smul_neg]
  have ha_J : J * ((τ / 2 : ℝ) • Ω_comm) = ((τ / 2 : ℝ) • Ω_comm) * J := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hΩ_J]
  have ha_σ : sigmaEff M * ((τ / 2 : ℝ) • Ω_comm) = ((τ / 2 : ℝ) • Ω_comm) * sigmaEff M := by
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, hΩ_σ]
  have hCay_u : C_cay * C_cayᵀ = 1 ∧ C_cayᵀ * C_cay = 1 := by
    dsimp [C_cay, cayleyRotor]
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      cayleyTransform_unitary ha_star hCL hCR
  have hCay_ku : kreinAdjoint J C_cay * C_cay = 1 :=
    (cayleyRotor_krein_unitary τ hJsq hΩ_skew.1 hCL hCR).2
  have hCay_J : J * C_cay = C_cay * J := cayleyTransform_comm_symmetry ha_J hCL hCR
  have hCay_σ : sigmaEff M * C_cay = C_cay * sigmaEff M :=
    cayleyTransform_comm_symmetry ha_σ hCL hCR
  have hCay_pres := matrix_skew_orthogonal_conj_preserves hJsq hJsym (sigmaEff_transpose M)
    hCay_u.1 hCay_u.2 hCay_J hCay_σ hR_idem hR_sym hR_bog hRJ
  have hPad_u : C_pad * C_padᵀ = 1 ∧ C_padᵀ * C_pad = 1 := by
    simpa [C_pad, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      pade22Cayley_star_unitary ha_star hPL hPR
  have hPad_ku : kreinAdjoint J C_pad * C_pad = 1 :=
    (pade22Cayley_krein_unitary hJsq ha_ksym hPL hPR).2
  have hPad_J : J * C_pad = C_pad * J := pade22Cayley_comm_symmetry ha_J hPL hPR
  have hPad_σ : sigmaEff M * C_pad = C_pad * sigmaEff M :=
    pade22Cayley_comm_symmetry ha_σ hPL hPR
  have hPad_pres := matrix_skew_orthogonal_conj_preserves hJsq hJsym (sigmaEff_transpose M)
    hPad_u.1 hPad_u.2 hPad_J hPad_σ hR_idem hR_sym hR_bog hRJ
  have htr := matrix_omegaComm_trace_eq_neg_frobSq hJsq hJsym hR_ksym hH_ksym
  refine ⟨⟨hCay_u.1, hCay_u.2, hCay_ku, hCay_J, hCay_σ, hCay_pres.1, hCay_pres.2.1,
      hCay_pres.2.2.1, hCay_pres.2.2.2.1, hCay_pres.2.2.2.2⟩,
    ⟨hPad_u.1, hPad_u.2, hPad_ku, hPad_J, hPad_σ, hPad_pres.1, hPad_pres.2.1,
      hPad_pres.2.2.1, hPad_pres.2.2.2.1, hPad_pres.2.2.2.2⟩,
    ⟨htr.1, htr.2.2⟩⟩

end SO2MTDRHBPropagatorLayer3

end InfoGeometry.Nuclear.TDRHBSplitKreinOzakiBridge
