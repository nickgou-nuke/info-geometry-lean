/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.ErlangenLogPotentialOrder01
import InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
import InfoGeometry.PureMath.HessianCurvatureJordan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operator-Logarithm Erlangen Curvature Synthesis (Orders 0–3)

Unified synthesis module bridging:
* `InfoGeometry.PureMath.ErlangenLogPotentialOrder01` (Order 0/1: logarithmic determinant
  potential `Ψ(X) = -ln det X = Tr(-Log X)`, Weyl 1-cocycle `c(g) = -2 ln |det g|`,
  and quasi-invariance under `GL(n, ℝ)` congruence),
* `InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2` (Order 2: Dikin/Koszul Hessian
  metric `g_X(V, W) = Tr(X⁻¹ V X⁻¹ W)` and exact `GL(n, ℝ)` congruence invariance),
* `InfoGeometry.PureMath.HessianCurvatureJordan` (Order 3: Amari difference tensor
  `T_X(U, V) = -(U X⁻¹ V + V X⁻¹ U)`, Shima–Koszul Levi–Civita curvature
  `R_X(U, V)W = -(1/4) [[U, V]_{X⁻¹}, W]_{X⁻¹}`, Cartan Lie triple identity,
  first Bianchi identity, and non-positive sectional curvature on `SPD n`).

## Epistemic Quarantine (Bucket 1 / 2 vs. Bucket 3)

* **Bucket 1 (Unconditional Algebraic & Finite-Matrix Identities):**
  Multiplicative-to-additive Weyl cocycle law (`weylLogCocycle_mul`), commutator-to-Cartan
  triple identity (`amariT_comm_eq_lie_triple`), curvature-to-triple identification
  (`shimaCurvature_eq_cartan_triple`), first Bianchi identity (`shimaCurvature_bianchi`),
  and explicit non-commutativity / negative-curvature `2 × 2` and `(n + 2) × (n + 2)` witnesses.
* **Bucket 2 (Finite-Dimensional `SPD n` / `SymmMat n` / `GL(n, ℝ)` Results):**
  Quasi-invariance of `logDetPotential` (`logDetPotential_quasi_invariant`), congruence
  invariance of `dikinMetric` (`dikinMetric_congruence_invariant`), and non-positivity of
  sectional curvature (`shimaCurvature_sectional_nonpos`) over finite `Fin n` real matrices.
* **Bucket 3 (Open / Excluded from Scope):**
  No infinite-dimensional Banach/C*-algebraic manifold structure, no global Cartan–Hadamard
  geodesic completeness or exponential-map injectivity theorem, and no infinite-dimensional
  KMS/BKM manifold curvature theorem is claimed or formalized here.
-/

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators InfoGeometryJordan

open InfoGeometry.Jordan
open InfoGeometry.Architecture.MatrixSymmetricCone
open InfoGeometry.PureMath.SymmetricConeCayleyLegendre
open InfoGeometry.PureMath.ErlangenLogPotentialOrder01
open InfoGeometry.PureMath.ErlangenMetricAndKahlersOrder2
open InfoGeometry.PureMath.HessianCurvatureJordan

namespace InfoGeometry.Synthesis.OperatorLogErlangenCurvature

section Order0QuasiInvariance

variable {n : ℕ}

/-- Scalar logarithmic determinant potential `logDetPotential X = -Real.log (det X.mat)`
on `SPD n`, equal to `Tr(-CFC.log X.mat)` (`trace_hat_phi_eq_neg_log_det`).
- Bucket 2: finite-dimensional `SPD n` potential (`Order 0`). -/
def logDetPotential (X : SPD n) : ℝ :=
  negLogDetReal X

/-- Trace-log identity: `logDetPotential X = Matrix.trace (hatPhi X)`. -/
theorem logDetPotential_eq_trace_hatPhi (X : SPD n) :
    logDetPotential X = Matrix.trace (hatPhi X) :=
  (trace_hat_phi_eq_neg_log_det X).symm

/-- Additive Weyl logarithmic 1-cocycle `c(g) = -2 ln |det g|` on `GL (Fin n) ℝ`,
extracted from `ErlangenLogPotentialOrder01.detCocycle`.
- Bucket 1/2: finite-dimensional `GL (Fin n) ℝ` group 1-cocycle. -/
def weylLogCocycle (g : GL (Fin n) ℝ) : ℝ :=
  Multiplicative.toAdd (detCocycle n g)

@[simp]
lemma weylLogCocycle_def (g : GL (Fin n) ℝ) :
    weylLogCocycle g = -2 * Real.log |g.val.det| := rfl

/-- Cocycle multiplicativity-to-additivity law:
`weylLogCocycle (g * h) = weylLogCocycle g + weylLogCocycle h`.
- Bucket 1: unconditional group cocycle identity on `GL (Fin n) ℝ`. -/
theorem weylLogCocycle_mul (g h : GL (Fin n) ℝ) :
    weylLogCocycle (g * h) = weylLogCocycle g + weylLogCocycle h :=
  det_cocycle_mul_apply g h

/-- Order-0 quasi-invariance of `logDetPotential` under `GL (Fin n) ℝ` congruence:
`logDetPotential (g • X) = logDetPotential X + weylLogCocycle g`.
- Bucket 2: finite-dimensional `SPD n` congruence law. -/
theorem logDetPotential_quasi_invariant (g : GL (Fin n) ℝ) (X : SPD n) :
    logDetPotential (g • X) = logDetPotential X + weylLogCocycle g :=
  neg_log_det_real_congr_cocycle g X

end Order0QuasiInvariance

section Order2DikinMetric

variable {n : ℕ}

/-- Dikin / Koszul Hessian metric `g_X(V, W) = Tr(X⁻¹ V X⁻¹ W)` on `SPD n`,
bridging to `ErlangenMetricAndKahlersOrder2.dikinMetric`.
- Bucket 2: finite-dimensional `SPD n` Riemannian metric (`Order 2`). -/
def dikinMetric (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  PureMath.ErlangenMetricAndKahlersOrder2.dikinMetric X V W

lemma dikinMetric_eq_coneHessianMetric (X : SPD n) (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric X V W = coneHessianMetric 1 X V W :=
  dikin_metric_eq_cone_hessian_metric X V W

/-- Exact `GL (Fin n) ℝ` congruence invariance of the Dikin / Koszul metric:
`dikinMetric (g • X) (congruenceAction g.val V) (congruenceAction g.val W) = dikinMetric X V W`.
- Bucket 2: finite-dimensional `SPD n` metric isometry. -/
theorem dikinMetric_congruence_invariant (g : GL (Fin n) ℝ) (X : SPD n)
    (V W : Matrix (Fin n) (Fin n) ℝ) :
    dikinMetric (g • X) (congruenceAction g.val V) (congruenceAction g.val W) =
      dikinMetric X V W :=
  PureMath.ErlangenMetricAndKahlersOrder2.dikin_metric_gl_congr_invariant g X V W

end Order2DikinMetric

section Order3ShimaKoszulCurvature

variable {n : ℕ}

/-- Amari `(1, 2)` difference tensor `T_X(U, V) = -(U X⁻¹ V + V X⁻¹ U)` on `SymmMat n`,
bridging to `HessianCurvatureJordan.tTensor`.
- Bucket 1/2: finite-dimensional `SymmMat n` / `SPD n` algebraic tensor (`Order 3`). -/
def amariT (X : SPD n) (U V : SymmMat n) : SymmMat n :=
  tTensor (spdInvSymm X) U V

/-- Shima–Koszul Levi–Civita Riemann curvature tensor `R_X(U, V)W = -(1/4) [[U, V]_{X⁻¹}, W]_{X⁻¹}`
on `SymmMat n`, bridging to `HessianCurvatureJordan.riemannCurvature`.
- Bucket 1/2: finite-dimensional `SPD n` curvature tensor (`Order 3`). -/
def shimaCurvature (X : SPD n) (U V W : SymmMat n) : SymmMat n :=
  riemannCurvature X U V W

/-- Commutator of Amari difference operators equals the Cartan Lie triple product:
`T_X(U, T_X(V, W)) - T_X(V, T_X(U, W)) = [[U, V]_{X⁻¹}, W]_{X⁻¹}`.
- Bucket 1: unconditional algebraic identity on `SymmMat n`. -/
theorem amariT_comm_eq_lie_triple (X : SPD n) (U V W : SymmMat n) :
    amariT X U (amariT X V W) - amariT X V (amariT X U W) =
      cartanTriple (spdInvSymm X) U V W :=
  end_comm_t_tensor_eq_cartan_triple (spdInvSymm X) U V W

/-- Identification of the Shima–Koszul Levi–Civita curvature with the scaled Cartan Lie
triple product: `R_X(U, V)W = -(1/4) • [[U, V]_{X⁻¹}, W]_{X⁻¹}`.
- Bucket 1/2: `SPD n` Levi–Civita curvature identity via Fréchet derivative of inversion. -/
theorem shimaCurvature_eq_cartan_triple (X : SPD n) (U V W : SymmMat n) :
    shimaCurvature X U V W = (-1 / 4 : ℝ) • cartanTriple (spdInvSymm X) U V W :=
  riemann_curvature_eq_cartan_triple X U V W

/-- First Bianchi identity for `shimaCurvature`:
`R_X(U, V)W + R_X(V, W)U + R_X(W, U)V = 0`.
- Bucket 1: unconditional algebraic consequence of the Lie triple Jacobi identity. -/
theorem shimaCurvature_bianchi (X : SPD n) (U V W : SymmMat n) :
    shimaCurvature X U V W + shimaCurvature X V W U + shimaCurvature X W U V = 0 :=
  first_bianchi_identity X U V W

/-- Non-positive sectional curvature across all `X : SPD n` and `U, V : SymmMat n`:
`g_X(R_X(U, V)V, U) ≤ 0`.
- Bucket 2: finite-dimensional `SPD n` sectional curvature bound (no infinite-dim claim). -/
theorem shimaCurvature_sectional_nonpos (X : SPD n) (U V : SymmMat n) :
    dikinMetric X (shimaCurvature X U V V).1 U.1 ≤ 0 := by
  rw [dikinMetric_eq_coneHessianMetric, shimaCurvature]
  exact sectional_curvature_spd_nonpos X U V

/-- Explicit `2 × 2` non-commuting symmetric witness with strictly negative sectional curvature:
`U = diag(1, -1)`, `V = [[0, 1], [1, 0]]`, `U V ≠ V U`, and `g_I(R_I(U, V)V, U) = -2 < 0`.
- Bucket 1: explicit finite `2 × 2` matrix witness. -/
theorem shimaCurvature_strict_neg_witness_mat2 :
    ∃ U V : SymmMat 2,
      U.1 * V.1 ≠ V.1 * U.1 ∧
      dikinMetric (SPD.identity 2) (shimaCurvature (SPD.identity 2) U V V).1 U.1 = -2 ∧
      dikinMetric (SPD.identity 2) (shimaCurvature (SPD.identity 2) U V V).1 U.1 < 0 := by
  obtain ⟨U, V, hne, heq, hlt⟩ := sectional_curvature_strict_neg_witness_mat2
  refine ⟨U, V, hne, ?_, ?_⟩
  · rw [dikinMetric_eq_coneHessianMetric, shimaCurvature]
    exact heq
  · rw [dikinMetric_eq_coneHessianMetric, shimaCurvature]
    exact hlt

end Order3ShimaKoszulCurvature

section TrapT16NoncommutativityWitnesses

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`.
- Bucket 1: explicit finite witness ruling out commutative surrogates. -/
theorem mat2_real_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  PureMath.ErlangenLogPotentialOrder01.mat2_real_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ`
for every `n : ℕ`.
- Bucket 1: explicit finite witness for all dimensions `n + 2 ≥ 2`. -/
theorem mat_n_plus_two_real_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ, A * B ≠ B * A :=
  PureMath.ErlangenLogPotentialOrder01.mat_n_plus_two_real_noncomm_witness n

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℂ`.
- Bucket 1: explicit finite complex matrix witness. -/
theorem mat2_complex_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  PureMath.ErlangenMetricAndKahlersOrder2.mat2_complex_noncomm_witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ`
for every `n : ℕ`.
- Bucket 1: explicit finite complex matrix witness for all dimensions `n + 2 ≥ 2`. -/
theorem mat_n_plus_two_complex_noncomm_witness (n : ℕ) :
    ∃ A B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ, A * B ≠ B * A :=
  PureMath.ErlangenMetricAndKahlersOrder2.mat_n_plus_two_complex_noncomm_witness n

end TrapT16NoncommutativityWitnesses

section AxiomAudit

#print axioms logDetPotential
#print axioms logDetPotential_eq_trace_hatPhi
#print axioms weylLogCocycle
#print axioms weylLogCocycle_mul
#print axioms logDetPotential_quasi_invariant
#print axioms dikinMetric
#print axioms dikinMetric_congruence_invariant
#print axioms amariT
#print axioms shimaCurvature
#print axioms amariT_comm_eq_lie_triple
#print axioms shimaCurvature_eq_cartan_triple
#print axioms shimaCurvature_bianchi
#print axioms shimaCurvature_sectional_nonpos
#print axioms shimaCurvature_strict_neg_witness_mat2
#print axioms mat2_real_noncomm_witness
#print axioms mat_n_plus_two_real_noncomm_witness
#print axioms mat2_complex_noncomm_witness
#print axioms mat_n_plus_two_complex_noncomm_witness

end AxiomAudit

end InfoGeometry.Synthesis.OperatorLogErlangenCurvature

end
