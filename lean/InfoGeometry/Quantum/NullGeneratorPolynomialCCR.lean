/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Geometry.RealMinkowskiCausalOrder
import InfoGeometry.Twistor.RealTwistorPolynomialCCR

set_option autoImplicit false

/-!
# Polynomial CCR along a future-null generator

The carrier is the real polynomial module used by `RealPolynomialCCR`. A
future-null vector `k` has positive time component, so pairing it with the
Euclidean-normalized time covector gives one. The existing polynomial
quantizer then gives an exact scalar CCR for the corresponding position and
derivative operators. Positive rescaling acts contragrediently on the
normalized dual. Spatial position operators preserve the kernel of the
time-supported constraint on the polynomial module.
-/

noncomputable section

namespace InfoGeometry.Quantum.NullGeneratorPolynomialCCR

open InfoGeometry.Geometry.RealMinkowskiCausalOrder
open InfoGeometry.Canonical.RealPauliPfaffianKernel
open InfoGeometry.Twistor.RealPolynomialCCR

/-- The time covector normalized to pair to one with `k`. -/
def normalizedTimeDual (k : Coordinates (Fin 4)) : Coordinates (Fin 4) :=
  fun i => if i = 0 then (k 0)⁻¹ else 0

/-- The normalized time covector pairs to one with every future-null vector. -/
theorem contraction_normalizedTimeDual (k : Coordinates (Fin 4))
    (hk : FutureNull k) :
    contraction k (normalizedTimeDual k) = 1 := by
  classical
  simp [contraction, normalizedTimeDual, ne_of_gt hk.1]

/-- Positive rescaling of a null generator acts contragrediently on its
normalized time dual. -/
theorem normalizedTimeDual_smul (k : Coordinates (Fin 4))
    (c : ℝ) :
    normalizedTimeDual (c • k) = c⁻¹ • normalizedTimeDual k := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [normalizedTimeDual, Pi.smul_apply, smul_eq_mul, mul_inv_rev]
    ring
  · simp [normalizedTimeDual, Pi.smul_apply, hi]

/-- Positive rescaling preserves the future-null carrier. -/
theorem futureNull_smul (k : Coordinates (Fin 4)) (hk : FutureNull k)
    (c : ℝ) (hc : 0 < c) : FutureNull (c • k) := by
  constructor
  · simpa using mul_pos hc hk.1
  ·
    have hscale : intervalSq ((c • k) 0) ((c • k) 1) ((c • k) 2) ((c • k) 3) =
        c ^ 2 * intervalSq (k 0) (k 1) (k 2) (k 3) := by
      simp [intervalSq, Pi.smul_apply]
      ring
    rw [hscale, hk.2, mul_zero]

/-- The position multiplication and conjugate directional derivative attached
    to a future-null generator satisfy the exact scalar CCR on the real
    polynomial module. -/
theorem futureNull_generator_CCR (k : Coordinates (Fin 4))
    (hk : FutureNull k) (hbar : ℝ) :
    quantize hbar (k, 0) * quantize hbar (0, normalizedTimeDual k) -
      quantize hbar (0, normalizedTimeDual k) * quantize hbar (k, 0) =
        hbar • (1 : Operator (Fin 4)) := by
  have hpair : omega (k, 0) (0, normalizedTimeDual k) = 1 := by
    unfold omega
    rw [contraction_normalizedTimeDual k hk]
    simp [contraction]
  simpa [hpair] using
    (quantize_commutator hbar (k, 0) (0, normalizedTimeDual k))

/-- The null-generator CCR is independent of the positive normalization chosen
    for a representative of the same future null ray. -/
theorem futureNull_generator_CCR_rescaling (k : Coordinates (Fin 4))
    (hk : FutureNull k) (c hbar : ℝ) (hc : 0 < c) :
    quantize hbar (c • k, 0) *
        quantize hbar (0, normalizedTimeDual (c • k)) -
      quantize hbar (0, normalizedTimeDual (c • k)) *
        quantize hbar (c • k, 0) = hbar • (1 : Operator (Fin 4)) := by
  have hpair : omega (c • k, 0) (0, normalizedTimeDual (c • k)) = 1 := by
    unfold omega
    rw [contraction_normalizedTimeDual (c • k) (futureNull_smul k hk c hc)]
    simp [contraction]
  simpa [hpair] using
    (quantize_commutator hbar (c • k, 0) (0, normalizedTimeDual (c • k)))

/-- A position operator with zero time component commutes with the
    time-supported normalized derivative constraint. -/
theorem spatialPosition_commutes_with_generator_constraint
    (k q : Coordinates (Fin 4)) (hq : q 0 = 0) (hbar : ℝ) :
    quantize hbar (0, normalizedTimeDual k) * quantize hbar (q, 0) -
      quantize hbar (q, 0) * quantize hbar (0, normalizedTimeDual k) = 0 := by
  rw [quantize_commutator]
  have hpair : omega (0, normalizedTimeDual k) (q, 0) = 0 := by
    simp [omega, contraction, normalizedTimeDual, hq]
  simp [hpair]

/-- Zero-time-component spatial positions preserve the kernel of the chosen
    time-supported derivative constraint on the polynomial module. -/
theorem spatialPosition_preserves_generator_constraint_kernel
    (k q : Coordinates (Fin 4)) (hq : q 0 = 0) (hbar : ℝ) :
    LinearMap.ker (quantize hbar (0, normalizedTimeDual k)) ≤
      Submodule.comap (quantize hbar (q, 0))
        (LinearMap.ker (quantize hbar (0, normalizedTimeDual k))) := by
  let constraint : Operator (Fin 4) := quantize hbar (0, normalizedTimeDual k)
  let observable : Operator (Fin 4) := quantize hbar (q, 0)
  have hcomm := spatialPosition_commutes_with_generator_constraint k q hq hbar
  have hmul : constraint * observable = observable * constraint := by
    dsimp [constraint, observable]
    exact sub_eq_zero.mp hcomm
  have hcomp : constraint.comp observable = observable.comp constraint := by
    apply LinearMap.ext
    intro p
    have hp := congrArg (fun T : Operator (Fin 4) => T p) hmul
    simpa [Module.End.mul_apply, LinearMap.comp_apply] using hp
  intro p hp
  change constraint (observable p) = 0
  have hp' : constraint p = 0 := hp
  rw [← LinearMap.comp_apply, hcomp, LinearMap.comp_apply, hp']
  simp

end InfoGeometry.Quantum.NullGeneratorPolynomialCCR
