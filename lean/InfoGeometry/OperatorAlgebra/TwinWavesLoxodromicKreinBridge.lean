/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.OperatorAlgebra.HalmosTwoProjectionBruhatHorizon
import InfoGeometry.OperatorAlgebra.RelativisticPeirceCausalConeKeldysh
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Basic.Real.Star
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twin-Waves Krein Inseparability, Observer Symmetry `J`, and Loxodromic Mode Decomposition

Connects `HalmosTwoProjectionBruhatHorizon` (doubled-real chiral twins `Υ_χ = (2A - 1)² = 1 - 4 B^* B`)
and `RelativisticPeirceCausalConeKeldysh` (`cartanMat` in `SL(2, ℂ)`) to the exact Twin-Waves and
Loxodromic operator formalisms (zero `sorry`, `admit`, or custom axioms):

1. **Twin-Waves Krein Isotropy & Observer Fundamental Symmetry `J`**:
   - When `η` (`η² = 1`, `η^* = η`) swaps two orthogonal chiral sheets (`η P_L η = P_R`,
     `P_L + P_R = 1`), both individual sheets are strictly Krein-null (`P_L^* η P_L = 0`,
     `P_R^* η P_R = 0`): the entire invariant norm `η = P_L^* η P_R + P_R^* η P_L` lives strictly
     in cross-twin interference (`twin_waves_commutant`).
   - Choosing the observer fundamental symmetry `J = η` turns `η` into the positive-definite
     Hilbert probability metric `G = η * J = 1`.
2. **Universal Loxodromic Decomposition (`loxodromic_decomposition`)**:
   - Unique orthogonal splitting `L = hypPart L + ellPart L` into hyperbolic/dissipative
     self-adjoint part (`star H = H`) and elliptic/precessional skew-adjoint part (`star Ω = -Ω`),
     with exact trace orthogonality `τ (hypPart L * ellPart L) = 0`.
   - Hamiltonian commutators `[R, H]` are purely elliptic (`skew-adjoint`), while Bures–Jordan
     double commutators `[R, [R, G]]` are purely hyperbolic (`self-adjoint`).
3. **`SL(2, ℂ)` Loxodromic Cartan Torus (`cartanMat r u`)**:
   - Exact group law and commuting hyperbolic boost × elliptic rotation factorization
     `cartanMat r u = cartanMat r 1 * cartanMat 1 u`.
-/

namespace InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicKreinBridge

open HalmosTwoProjectionBruhatHorizon
open RelativisticPeirceCausalConeKeldysh

/-! ## Part 1: Twin-Waves Krein Isotropy & Observer Fundamental Symmetry `J` -/

section TwinWavesKrein

variable {A : Type*} [Ring A] [StarRing A]

/-- **Left Chiral Sheet Nullity**: When `η` swaps left and right orthogonal sheets (`η P_L η = P_R`),
the individual left-sheet Krein inner product `P_L^* η P_L` vanishes identically. -/
theorem chiral_left_krein_isotropic {η P_L P_R : A}
    (hη : η * η = 1) (hP_L_star : star P_L = P_L)
    (hswap : η * P_L * η = P_R) (horthLR : P_L * P_R = 0) :
    star P_L * η * P_L = 0 := by
  have hηP : η * P_L = P_R * η := by
    calc
      η * P_L = (η * P_L) * (η * η) := by rw [hη, mul_one]
      _ = (η * P_L * η) * η := by rw [← mul_assoc]
      _ = P_R * η := by rw [hswap]
  calc
    star P_L * η * P_L = P_L * (η * P_L) := by rw [hP_L_star, mul_assoc]
    _ = P_L * (P_R * η) := by rw [hηP]
    _ = (P_L * P_R) * η := by rw [← mul_assoc]
    _ = 0 := by rw [horthLR, zero_mul]

/-- **Right Chiral Sheet Nullity**: The individual right-sheet Krein inner product
`P_R^* η P_R` likewise vanishes identically. -/
theorem chiral_right_krein_isotropic {η P_L P_R : A}
    (hη : η * η = 1) (hP_R_star : star P_R = P_R)
    (hswap : η * P_L * η = P_R) (horthRL : P_R * P_L = 0) :
    star P_R * η * P_R = 0 := by
  have hηP : η * P_R = P_L * η := by
    calc
      η * P_R = η * (η * P_L * η) := by rw [hswap]
      _ = (η * η) * P_L * η := by noncomm_ring
      _ = P_L * η := by rw [hη, one_mul]
  calc
    star P_R * η * P_R = P_R * (η * P_R) := by rw [hP_R_star, mul_assoc]
    _ = P_R * (P_L * η) := by rw [hηP]
    _ = (P_R * P_L) * η := by rw [← mul_assoc]
    _ = 0 := by rw [horthRL, zero_mul]

/-- **Twin-Waves Pure Cross-Sheet Norm (`η = P_L^* η P_R + P_R^* η P_L`)**:
All non-vanishing Krein norm (mass/invariant scalar product) lives strictly in the
interference pairing between left and right chiral sheets. -/
theorem krein_norm_purely_cross_twin {η P_L P_R : A}
    (hη : η * η = 1) (hP_L_star : star P_L = P_L) (hP_R_star : star P_R = P_R)
    (hswap : η * P_L * η = P_R) (horthLR : P_L * P_R = 0) (horthRL : P_R * P_L = 0)
    (hcomp : P_L + P_R = 1) :
    η = star P_L * η * P_R + star P_R * η * P_L := by
  have hL : star P_L * η * P_L = 0 := chiral_left_krein_isotropic hη hP_L_star hswap horthLR
  have hR : star P_R * η * P_R = 0 := chiral_right_krein_isotropic hη hP_R_star hswap horthRL
  calc
    η = (P_L + P_R) * η * (P_L + P_R) := by rw [hcomp, one_mul, mul_one]
    _ = star P_L * η * P_L + star P_L * η * P_R + star P_R * η * P_L + star P_R * η * P_R := by
          rw [hP_L_star, hP_R_star]
          noncomm_ring
    _ = star P_L * η * P_R + star P_R * η * P_L := by rw [hL, hR, zero_add, add_zero]

/-- **Observer Fundamental Symmetry `J = η` (`G = η J = 1`)**:
Choosing an observer rest frame `J = η` promotes the indefinite Krein metric `η`
to the positive-definite Hilbert probability metric `G = 1`. -/
theorem observer_hilbert_metric_from_fundamental_symmetry {η J : A}
    (hJ : J = η) (hη : η * η = 1) :
    η * J = 1 := by
  rw [hJ, hη]

/-- Re-export of the doubled-real twin-waves Kato commutant formula `Υ_χ = 1 - 4 B^* B`
from `HalmosTwoProjectionBruhatHorizon`. -/
theorem twin_waves_upsilon_from_cross_block (A_op B_op : A)
    (hAB : A_op * A_op - B_op * B_op = A_op) (hB_star : star B_op = -B_op) :
    (2 * A_op - 1) * (2 * A_op - 1) = 1 - 4 * (star B_op * B_op) :=
  doubledReal_chiralUpsilon_eq_one_sub_four_starB_B hAB hB_star

end TwinWavesKrein

/-! ## Part 2: Universal Loxodromic Decomposition (`Elliptic ⊕ Hyperbolic`) -/

section LoxodromicDecomposition

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

/-- Self-adjoint (hyperbolic / boost / Bures–Jordan dissipative) part `H = (1/2)(L + L^*)`. -/
noncomputable def hypPart (L : A) : A := (1 / 2 : ℝ) • (L + star L)

/-- Skew-adjoint (elliptic / conservative Hamiltonian precession) part `Ω = (1/2)(L - L^*)`. -/
noncomputable def ellPart (L : A) : A := (1 / 2 : ℝ) • (L - star L)

private lemma half_smul_add_half_smul (x y : A) :
    (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x := by
  rw [← smul_add, add_add_sub_cancel, ← two_smul ℝ x, smul_smul]
  norm_num

/-- **Loxodromic Decomposition (`L = H_hyp + Ω_ell`)**: Every generator splits into
the sum of its hyperbolic (self-adjoint) and elliptic (skew-adjoint) parts. -/
theorem loxodromic_decomp (L : A) : hypPart L + ellPart L = L :=
  half_smul_add_half_smul L (star L)

theorem hypPart_selfAdjoint (L : A) : star (hypPart L) = hypPart L := by
  dsimp only [hypPart]
  rw [star_smul, star_add, star_star, star_trivial, add_comm]

theorem ellPart_skewAdjoint (L : A) : star (ellPart L) = -ellPart L := by
  dsimp only [ellPart]
  rw [star_smul, star_sub, star_star, star_trivial, ← neg_sub, smul_neg]

/-- **Uniqueness of the Loxodromic Splitting**:
If `L = H + Ω` with `H^* = H` and `Ω^* = -Ω`, then `H = hypPart L` and `Ω = ellPart L`. -/
theorem loxodromic_decomp_unique {L H Ω : A} (hsum : H + Ω = L)
    (hH : star H = H) (hΩ : star Ω = -Ω) :
    H = hypPart L ∧ Ω = ellPart L := by
  have hstar : H - Ω = star L := by
    calc
      H - Ω = star H + star Ω := by rw [hH, hΩ, ← sub_eq_add_neg]
      _ = star (H + Ω) := (star_add H Ω).symm
      _ = star L := by rw [hsum]
  constructor
  · dsimp only [hypPart]
    rw [← hstar, ← hsum]
    have h2 : (H + Ω) + (H - Ω) = (2 : ℝ) • H := by
      rw [two_smul]
      abel
    rw [h2, smul_smul]
    norm_num
  · dsimp only [ellPart]
    rw [← hstar, ← hsum]
    have h2 : (H + Ω) - (H - Ω) = (2 : ℝ) • Ω := by
      rw [two_smul]
      abel
    rw [h2, smul_smul]
    norm_num

/-- **Orthogonality of Elliptic Precession and Hyperbolic Relaxation**:
Under any cyclic `star`-preserving real trace `τ`, `τ(hypPart L * ellPart L) = 0`. -/
theorem trace_hyp_ell_orthogonal (τ : A →+ ℝ)
    (htrace : ∀ a b : A, τ (a * b) = τ (b * a)) (hstar : ∀ a : A, τ (star a) = τ a)
    (L : A) :
    τ (hypPart L * ellPart L) = 0 := by
  have hH : star (hypPart L) = hypPart L := hypPart_selfAdjoint L
  have hE : star (ellPart L) = -ellPart L := ellPart_skewAdjoint L
  have hneg : τ (hypPart L * ellPart L) = -τ (hypPart L * ellPart L) := by
    calc
      τ (hypPart L * ellPart L)
          = τ (star (hypPart L * ellPart L)) := (hstar _).symm
      _ = τ (star (ellPart L) * star (hypPart L)) := by rw [star_mul]
      _ = τ ((-ellPart L) * hypPart L) := by rw [hE, hH]
      _ = -τ (ellPart L * hypPart L) := by rw [neg_mul, map_neg]
      _ = -τ (hypPart L * ellPart L) := by rw [htrace (ellPart L) (hypPart L)]
  linarith

/-- Hamiltonian commutator `[R, H]` is purely elliptic (skew-adjoint). -/
theorem comm_selfAdjoint_skewAdjoint {R H : A} (hR : star R = R) (hH : star H = H) :
    star (R * H - H * R) = -(R * H - H * R) := by
  simp only [star_sub, star_mul, hR, hH]
  noncomm_ring

/-- Bures–Jordan double commutator `[R, [R, G]]` is purely hyperbolic (self-adjoint). -/
theorem double_comm_selfAdjoint {R G : A} (hR : star R = R) (hG : star G = G) :
    star (R * (R * G - G * R) - (R * G - G * R) * R) =
      R * (R * G - G * R) - (R * G - G * R) * R := by
  simp only [star_sub, star_mul, hR, hG]
  noncomm_ring

end LoxodromicDecomposition

/-! ## Part 3: `SL(2, ℂ)` Loxodromic Cartan Torus (`cartanMat r u`) -/

section SL2CLoxodromicTorus

/-- Exact abelian group multiplication on the `SL(2, ℂ)` loxodromic Cartan torus
`diag(r u, r⁻¹ star u)` (combining hyperbolic rapidity boost `r` and elliptic spin rotation `u`). -/
theorem cartanMat_loxodromic_mul (r₁ r₂ : ℝ) (u₁ u₂ : ℂ) :
    cartanMat r₁ u₁ * cartanMat r₂ u₂ = cartanMat (r₁ * r₂) (u₁ * u₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cartanMat, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

theorem cartanMat_one : cartanMat 1 1 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [cartanMat]

/-- Every loxodromic Cartan transformation factors as a pure hyperbolic boost
`cartanMat r 1` times a commuting pure elliptic rotation `cartanMat 1 u`. -/
theorem cartanMat_hyp_ell_factor (r : ℝ) (u : ℂ) :
    cartanMat r u = cartanMat r 1 * cartanMat 1 u := by
  rw [cartanMat_loxodromic_mul, mul_one, one_mul]

theorem cartanMat_hyp_comm_ell (r : ℝ) (u : ℂ) :
    cartanMat r 1 * cartanMat 1 u = cartanMat 1 u * cartanMat r 1 := by
  rw [cartanMat_loxodromic_mul, cartanMat_loxodromic_mul, mul_one, one_mul, mul_one, one_mul]

end SL2CLoxodromicTorus

end InfoGeometry.OperatorAlgebra.TwinWavesLoxodromicKreinBridge
