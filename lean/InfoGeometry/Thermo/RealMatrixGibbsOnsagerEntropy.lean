/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Thermo.RealMatrixGibbsOnsager
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Actual Gibbs entropy production for the real commutator Onsager law

The scalar functional is the existing CFC entropy, and its derivative is
proved from the existing normalized-exponential curve calculus. The only
trajectory assumption is the actual density ODE with the constructed
Onsager mobility. Existence of such a trajectory is not asserted here.

With surprisal `h = -log rho`, the heat direction is `+O(h)`: entropy
increases and negative entropy decreases. No derivative or dissipation law
is stored as a field or assumed as a premise.
-/

noncomputable section

namespace InfoGeometry.Thermo.RealMatrixGibbs

open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

local notation "Mat" => Matrix n n ℝ

/-- The actual Gibbs surprisal is self-adjoint on the self-adjoint exponent
locus, by its established CFC log-partition identity. -/
theorem surprisal_isSelfAdjoint [Nonempty n]
    (K : Mat) (hK : IsSelfAdjoint K) : IsSelfAdjoint (surprisal K) := by
  rw [surprisal_eq_massieu_smul_one_sub K hK]
  exact ((IsSelfAdjoint.all (massieu K)).smul
    (IsSelfAdjoint.one Mat)).sub hK

/-- Differentiating an actual normalized Gibbs density gives a trace-zero
tangent. No trace conservation equation is supplied separately. -/
theorem trace_density_curve_derivative_eq_zero [Nonempty n]
    (K : ℝ → Mat) (R : Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hR : HasDerivAt (fun s => density (K s)) R t) :
    Matrix.trace R = 0 := by
  have htrace : HasDerivAt (fun s => Matrix.trace (density (K s)))
      (Matrix.trace R) t := by
    simpa only [Function.comp_def, traceCLM_apply] using
      traceCLM.hasFDerivAt.comp_hasDerivAt t hR
  have heq : (fun s => Matrix.trace (density (K s))) = fun _ : ℝ => 1 := by
    funext s
    exact trace_density (K s) (partition_pos (K s) (hself s)).ne'
  rw [heq] at htrace
  exact htrace.unique (hasDerivAt_const t (1 : ℝ))

/-- The central Massieu term disappears against every trace-zero density
tangent; the remaining pairing is with the actual surprisal. -/
theorem trace_mul_surprisal_of_trace_eq_zero [Nonempty n]
    (K R : Mat) (hK : IsSelfAdjoint K) (hR : Matrix.trace R = 0) :
    Matrix.trace (R * surprisal K) = -Matrix.trace (R * K) := by
  rw [surprisal_eq_massieu_smul_one_sub K hK, mul_sub,
    Matrix.mul_smul, mul_one, Matrix.trace_sub, Matrix.trace_smul, hR]
  simp

/-- The first variation of the actual CFC entropy along a Gibbs curve is
the trace pairing of its density tangent with its surprisal. -/
theorem hasDerivAt_entropy_curve_surprisal [Nonempty n]
    (K : ℝ → Mat) (A R : Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s)) R t) :
    HasDerivAt (fun s => entropy (K s))
      (Matrix.trace (surprisal (K t) * R)) t := by
  rw [Matrix.trace_mul_comm (surprisal (K t)) R,
    trace_mul_surprisal_of_trace_eq_zero (K t) R (hself t)
      (trace_density_curve_derivative_eq_zero K R t hself hR)]
  exact hasDerivAt_entropy_curve K A R t hself hK hR

variable {α : Type*} [Fintype α]

/-- An actual solution of the constructed density Onsager law has the
computed nonnegative entropy-production pairing. -/
theorem hasDerivAt_entropy_gibbsOnsager [Nonempty n]
    (K : ℝ → Mat) (A : Mat) (L : α → Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsOnsager (K t) L (surprisal (K t))) t) :
    HasDerivAt (fun s => entropy (K s))
      (Matrix.trace (surprisal (K t) *
        gibbsOnsager (K t) L (surprisal (K t)))) t :=
  hasDerivAt_entropy_curve_surprisal K A _ t hself hK hR

/-- Entropy production is nonnegative along an actual Onsager density
trajectory. The self-adjoint force is constructed from the Gibbs exponent. -/
theorem deriv_entropy_gibbsOnsager_nonneg [Nonempty n]
    (K : ℝ → Mat) (A : Mat) (L : α → Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsOnsager (K t) L (surprisal (K t))) t) :
    0 ≤ deriv (fun s => entropy (K s)) t := by
  rw [(hasDerivAt_entropy_gibbsOnsager K A L t hself hK hR).deriv]
  exact trace_mul_gibbsOnsager_nonneg (K t) L (surprisal (K t))
    (hself t) (surprisal_isSelfAdjoint (K t) (hself t))

/-- The same heat direction decreases negative entropy. This fixes the
sign when the thermodynamic force is called surprisal. -/
theorem deriv_negEntropy_gibbsOnsager_nonpos [Nonempty n]
    (K : ℝ → Mat) (A : Mat) (L : α → Mat) (t : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : HasDerivAt K A t)
    (hR : HasDerivAt (fun s => density (K s))
      (gibbsOnsager (K t) L (surprisal (K t))) t) :
    deriv (fun s => -entropy (K s)) t ≤ 0 := by
  change deriv (-(fun s : ℝ => entropy (K s))) t ≤ 0
  rw [(hasDerivAt_entropy_gibbsOnsager K A L t hself hK hR).neg.deriv]
  exact neg_nonpos.mpr (trace_mul_gibbsOnsager_nonneg (K t) L
    (surprisal (K t)) (hself t) (surprisal_isSelfAdjoint (K t) (hself t)))

/-- The actual entropy is nondecreasing on every closed interval on which
the given Gibbs curve solves the constructed density Onsager ODE. -/
theorem monotoneOn_entropy_gibbsOnsager [Nonempty n]
    (K A : ℝ → Mat) (L : α → Mat) (a b : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : ∀ t ∈ Set.Icc a b, HasDerivAt K (A t) t)
    (hR : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => density (K s))
      (gibbsOnsager (K t) L (surprisal (K t))) t) :
    MonotoneOn (fun s => entropy (K s)) (Set.Icc a b) := by
  have hS (t : ℝ) (ht : t ∈ Set.Icc a b) :=
    hasDerivAt_entropy_gibbsOnsager K (A t) L t hself (hK t ht) (hR t ht)
  apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
  · intro t ht
    exact (hS t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hS t (interior_subset ht)).differentiableAt.differentiableWithinAt
  · intro t ht
    exact deriv_entropy_gibbsOnsager_nonneg K (A t) L t hself
      (hK t (interior_subset ht)) (hR t (interior_subset ht))

/-- A returning Gibbs density under the Onsager law has constant entropy
on the intervening interval. This does not assert that the density is stationary. -/
theorem entropy_constant_of_density_return [Nonempty n]
    (K A : ℝ → Mat) (L : α → Mat) (a b : ℝ)
    (hself : ∀ s, IsSelfAdjoint (K s))
    (hK : ∀ t ∈ Set.Icc a b, HasDerivAt K (A t) t)
    (hR : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => density (K s))
      (gibbsOnsager (K t) L (surprisal (K t))) t)
    (hreturn : density (K a) = density (K b)) :
    ∀ t ∈ Set.Icc a b, entropy (K t) = entropy (K a) := by
  have hmono := monotoneOn_entropy_gibbsOnsager K A L a b hself hK hR
  have hend : entropy (K b) = entropy (K a) := by
    unfold entropy
    rw [hreturn]
  intro t ht
  have hab : a ≤ b := ht.1.trans ht.2
  exact le_antisymm
    ((hmono ht ⟨hab, le_rfl⟩ ht.2).trans_eq hend)
    (hmono ⟨le_rfl, hab⟩ ht ht.1)

end InfoGeometry.Thermo.RealMatrixGibbs
