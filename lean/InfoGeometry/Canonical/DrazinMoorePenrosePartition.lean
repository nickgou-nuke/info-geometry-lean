/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.DrazinRegularization
import InfoGeometry.Singular.MoorePenroseSectors
import Mathlib.LinearAlgebra.Matrix.Trace

set_option autoImplicit false

/-!
# Drazin and Moore-Penrose partition interface

The spectral and metric partitions have different hypotheses. This module
joins their existing owners without identifying oblique and orthogonal
projectors. Selectively adapted from upstream/feat/drazin-mp-sector-partitions;
the existing DrazinRegularization owner retains reciprocal MP transport.
Contract: the two ordered products satisfy only the outer-inverse equation
under the native Drazin and MP witnesses; no new inverse predicate is defined.
Scalar transport is constant global homogeneity, not a local
Weyl connection. DMP products are not inverses on the nilpotent summand.
-/

namespace InfoGeometry.Canonical.DrazinMoorePenrosePartition

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Singular.MoorePenrose
open InfoGeometry.Singular.MoorePenroseSectors

variable {R : Type*} [Ring R] {a d m : R} {k : ℕ}

/-- The ordered Drazin--Moore--Penrose product. -/
def dmpInverse (a d m : R) : R := d * a * m

/-- The dual ordered product. -/
def dualDmpInverse (a d m : R) : R := m * a * d

theorem dmp_eq_projection_mul (h : IsDrazinInverse a d k) :
    dmpInverse a d m = Drazin.IsDrazinInverse.projection a d * m := by
  unfold dmpInverse Drazin.IsDrazinInverse.projection
  rw [h.comm]

/-- The DMP product satisfies an outer-inverse equation; it is not asserted
here to be the Moore-Penrose or Drazin inverse. -/
theorem dmp_outer_inverse [StarRing R] (hd : IsDrazinInverse a d k)
    (hm : IsMoorePenroseInverse a m) :
    dmpInverse a d m * a * dmpInverse a d m = dmpInverse a d m := by
  unfold dmpInverse
  calc
    (d * a * m) * a * (d * a * m) = d * (a * m * a) * d * a * m := by
      simp only [mul_assoc]
    _ = d * a * m := by rw [hm.aba_eq_a, hd.idempotent]

theorem dualDmp_outer_inverse [StarRing R] (hd : IsDrazinInverse a d k)
    (hm : IsMoorePenroseInverse a m) :
    dualDmpInverse a d m * a * dualDmpInverse a d m = dualDmpInverse a d m := by
  unfold dualDmpInverse
  calc
    (m * a * d) * a * (m * a * d) = m * a * d * (a * m * a) * d := by
      simp only [mul_assoc]
    _ = m * a * (d * a * d) := by rw [hm.aba_eq_a]; simp only [mul_assoc]
    _ = m * a * d := by rw [hd.idempotent]

theorem dualDmp_eq_mul_projection :
    dualDmpInverse a d m = m * Drazin.IsDrazinInverse.projection a d := by
  unfold dualDmpInverse Drazin.IsDrazinInverse.projection
  rw [mul_assoc]

/-- `dmpInverse` recovers the Drazin core projector on the left (`a^{D,+} a = P_core`). -/
theorem dmp_mul_a_eq_projection [StarRing R] (hd : IsDrazinInverse a d k)
    (hm : IsMoorePenroseInverse a m) :
    dmpInverse a d m * a = Drazin.IsDrazinInverse.projection a d := by
  unfold dmpInverse Drazin.IsDrazinInverse.projection
  calc (d * a * m) * a = d * (a * m * a) := by simp only [mul_assoc]
    _ = d * a := by rw [hm.aba_eq_a]
    _ = a * d := hd.comm.symm

/-- `dualDmpInverse` recovers the Drazin core projector on the right (`a a^{+,D} = P_core`). -/
theorem a_mul_dualDmp_eq_projection [StarRing R]
    (hm : IsMoorePenroseInverse a m) :
    a * dualDmpInverse a d m = Drazin.IsDrazinInverse.projection a d := by
  unfold dualDmpInverse Drazin.IsDrazinInverse.projection
  calc a * (m * a * d) = (a * m * a) * d := by simp only [mul_assoc]
    _ = a * d := by rw [hm.aba_eq_a]

/-- `complementaryProjection` annihilates `dmpInverse` on the left. -/
theorem complementaryProjection_mul_dmp (hd : IsDrazinInverse a d k) :
    Drazin.IsDrazinInverse.complementaryProjection a d * dmpInverse a d m = 0 := by
  rw [dmp_eq_projection_mul hd, ← mul_assoc,
      Drazin.IsDrazinInverse.complementaryProjection_mul_projection hd, zero_mul]

/-- `complementaryProjection` annihilates `dualDmpInverse` on the right. -/
theorem dualDmp_mul_complementaryProjection (hd : IsDrazinInverse a d k) :
    dualDmpInverse a d m * Drazin.IsDrazinInverse.complementaryProjection a d = 0 := by
  rw [dualDmp_eq_mul_projection, mul_assoc,
      Drazin.IsDrazinInverse.projection_mul_complementaryProjection hd, mul_zero]

/-- `dmpInverse` annihilates the nilpotent/radical part `a * Q_rad`. -/
theorem dmp_annihilates_radical_part [StarRing R] (hd : IsDrazinInverse a d k)
    (hm : IsMoorePenroseInverse a m) :
    dmpInverse a d m * (a * Drazin.IsDrazinInverse.complementaryProjection a d) = 0 := by
  rw [← mul_assoc, dmp_mul_a_eq_projection hd hm,
      Drazin.IsDrazinInverse.projection_mul_complementaryProjection hd]

/-- When `d = m` (e.g., EP/symmetric/skew-symmetric case), both DMP products collapse to `m`. -/
theorem dmp_eq_self_of_eq (hd : IsDrazinInverse a m k) :
    dmpInverse a m m = m ∧ dualDmpInverse a m m = m :=
  ⟨hd.idempotent, hd.idempotent⟩

/-- Zero trace is the cyclic trace identity, with no chain complex assumed. -/
theorem trace_commutator {ι : Type*} [Fintype ι]
    (x y : Matrix ι ι ℝ) : Matrix.trace (x * y - y * x) = 0 := by
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

section Scaling
variable [Algebra ℝ R]

theorem mp_smul [StarRing R] (hm : IsMoorePenroseInverse a m) {c : ℝ} (hc : c ≠ 0) :
    IsMoorePenroseInverse (c • a) (c⁻¹ • m) :=
  hm.rescale hc

/-- All four support-sector operators are scale-invariant even before
commutation is supplied to make them projections. -/
theorem sector_scale_invariance (a m : R) {c : ℝ} (hc : c ≠ 0) (i : Bool × Bool) :
    sector ((c • a) * (c⁻¹ • m)) ((c⁻¹ • m) * (c • a)) i =
      sector (a * m) (m * a) i := by
  simp [smul_smul, hc]

/-- Reciprocal scaling gives degree minus one; no inverse witness is needed. -/
theorem dmp_smul (a d m : R) {c : ℝ} (hc : c ≠ 0) :
    dmpInverse (c • a) (c⁻¹ • d) (c⁻¹ • m) = c⁻¹ • dmpInverse a d m := by
  unfold dmpInverse
  simp [smul_smul, hc]

end Scaling
end InfoGeometry.Canonical.DrazinMoorePenrosePartition
