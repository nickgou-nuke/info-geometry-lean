/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
import InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
import InfoGeometry.Canonical.EntropicPDHGLambertWBridge
import InfoGeometry.Canonical.NullConeP0HorizonIntertwiningBridge
import InfoGeometry.Recovered.MajoranaKMSState
set_option autoImplicit false

open Matrix
open InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow
open InfoGeometry.Canonical.MajoranaHorizonFiniteProjector
open InfoGeometry.Canonical.EntropicPDHGLambertWBridge
open InfoGeometry.MajoranaKMSState

noncomputable section

namespace InfoGeometry.Canonical.ModularErlangenTriple

/-- The modular operator generator: the longitudinal Rindler boost. -/
def modularGenerator : Matrix (Fin 4) (Fin 4) ℝ := K3

/-- The modular conjugation carrier: the Majorana change-of-basis that
    carries the Cuntz projector to the horizon screen projector. -/
def modularConjugation := majoranaToHorizonBasis

/-- (1) Centralizer screen: the range of P_0 is exactly the kernel of Δ.
    On the concrete Fin 4 carrier, P0 v = v iff K3 v = 0. -/
theorem centralizer_screen_iff_modular_fixed {v : Fin 4 → ℝ} :
    v ∈ LinearMap.range (Matrix.toLin' P0) ↔ modularGenerator.mulVec v = 0 :=
  NullConeP0HorizonIntertwiningBridge.horizon_screen_range_iff_boost_kernel v

/-- (2) Majorana conjugation carries the finite Cuntz projector to the horizon
    screen projector: M → P0 via the explicit basis equivalence. -/
theorem majorana_conjugation_horizon_screen :
    modularConjugation * finiteProjector * horizonToMajoranaBasis = P0 :=
  finiteProjector_conjugates_to_horizonP0

/-- (3) The normalized trace 1/2 is invariant under Majorana conjugation:
    the finite Cuntz projector and the horizon projector both read 1/2
    normalized trace in M₄(ℝ). -/
theorem conjugation_preserves_normalized_trace :
    Matrix.trace finiteProjector / 4 = Matrix.trace P0 / 4 :=
  normalizedTrace_finiteProjector_eq_horizonP0

/-- (4) Entropic PDHG proximal objective as Umegaki / von Neumann entropy proxy:
    The scalar objective decomposes into a quadratic fidelity term and the
    classical von Neumann entropy term ν log ν / β, which in the diagonal/
    commutative sector is exactly the negative Umegaki relative entropy
    against the reference state ω (here taken as the uniform normalized state). -/
def vonNeumannNegentropy (ν : ℝ) : ℝ :=
  ν * Real.log ν

theorem entropicProxObj_decomp (τ β d ν : ℝ) :
    entropicProxObj τ β d ν =
    (ν - d) ^ 2 / (2 * τ) + vonNeumannNegentropy ν / β :=
  rfl

/-- In the Majorana basis the Rindler boost generator `K₃` is the diagonal
Hamiltonian `diag(1, -1, 0, 0)`. -/
theorem majoranaBasis_K3_diagonal :
    majoranaToHorizonBasis * K3 * horizonToMajoranaBasis =
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis, K3, P1, P2,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- In the Majorana basis the horizon screen spin `J₃` becomes a rotation in the
`(2,3)` screen plane. -/
theorem majoranaBasis_J3_rotation :
    majoranaToHorizonBasis * J3 * horizonToMajoranaBasis =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis, J3, P0,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The outgoing null projector `P₁` is diagonalized to `diag(1,0,0,0)`. -/
theorem majoranaBasis_P1_diagonal :
    majoranaToHorizonBasis * P1 * horizonToMajoranaBasis =
      !![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis, P1, P2, P0,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The ingoing null projector `P₂` is diagonalized to `diag(0,1,0,0)`. -/
theorem majoranaBasis_P2_diagonal :
    majoranaToHorizonBasis * P2 * horizonToMajoranaBasis =
      !![0, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis, P1, P2, P0,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The horizon screen `P₀` is diagonalized to `diag(0,0,1,1)`. -/
theorem majoranaBasis_P0_diagonal :
    majoranaToHorizonBasis * P0 * horizonToMajoranaBasis =
      !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [majoranaToHorizonBasis, horizonToMajoranaBasis, P1, P2, P0,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- The pure modular boost `loxodromicFlow s κ 0` becomes the diagonal dilation
`diag(e^{κs}, e^{-κs}, 1, 1)` in the Majorana basis: the Tomita modular operator
scales the two null rays and fixes the horizon screen pointwise. -/
theorem majoranaBasis_modularFlow_diagonal (s κ : ℝ) :
    majoranaToHorizonBasis * loxodromicFlow s κ 0 * horizonToMajoranaBasis =
      !![Real.exp (κ * s), 0, 0, 0; 0, Real.exp (-κ * s), 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  simp only [loxodromicFlow, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero]
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
  rw [majoranaBasis_P1_diagonal, majoranaBasis_P2_diagonal, majoranaBasis_P0_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> ring

end InfoGeometry.Canonical.ModularErlangenTriple

end