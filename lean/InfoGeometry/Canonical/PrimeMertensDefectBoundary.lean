/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.PrimeLeeYangLargeDeviation

/-!
# InfoGeometry.Canonical.PrimeMertensDefectBoundary

Mertens/random-walk defect boundary for the prime Lee--Yang program.

This module records the theorem-safe interface between a Möbius/Mertens
magnetization estimate and the defect-free Lee--Yang limit packet.

Scope: this module proves elementary inductive Mertens sum bounds, normalized
defect vanishing equivalences, and conditional LDP-to-RH-scale implications from
the explicit defect-boundary witness packets.
-/

noncomputable section

namespace InfoGeometry.Canonical.PrimeMertensDefectBoundary

open scoped BigOperators

open InfoGeometry.Canonical.CayleyCriticalLineCircleBridge
open InfoGeometry.Canonical.PrimeLeeYangLargeDeviation

/--
Data packet for the Mertens/random-walk boundary.

`mobiusMagnetization` is the macroscopic signed arithmetic readout, such as a
Mertens-type partial sum.  `randomWalkScale` is the comparison scale, such as a
square-root scale with logarithmic correction.  `defectExponent` records which
exponents are interpreted as macroscopic random-field defects.

All asymptotic estimates must be proved in concrete downstream models; this
packet stores only the readout data.
-/
abbrev MertensDefectBoundary : Type :=
  (ℕ → ℝ) × ((ℕ → ℝ) × (ℝ → Prop))

namespace MertensDefectBoundary

variable (M : MertensDefectBoundary)

def mobiusMagnetization : ℕ → ℝ :=
  M.1

def randomWalkScale : ℕ → ℝ :=
  M.2.1

def defectExponent : ℝ → Prop :=
  M.2.2

end MertensDefectBoundary

/-! ## RH-scale Mertens/LDP boundary socket -/

/--
Möbius/Mertens data.

`μ` is intentionally supplied as data rather than tied to a particular
number-theory implementation.  This keeps the defect-boundary socket independent
of arithmetic infrastructure choices.
-/
structure MobiusMertensData where
  μ : ℕ → ℤ
  M : ℕ → ℤ
  M_eq_sum :
    ∀ N : ℕ, M N = (Finset.Icc 1 N).sum (fun n => μ n)

namespace MobiusMertensData

/-- Real absolute value of the Mertens readout. -/
def absMertens (D : MobiusMertensData) (N : ℕ) : ℝ :=
  |((D.M N) : ℝ)|

/-- Square-root normalized Mertens defect. -/
def normalizedDefect (D : MobiusMertensData) (N : ℕ) : ℝ :=
  D.absMertens N / Real.sqrt ((N : ℝ))


theorem mertens_zero (D : MobiusMertensData) :
    D.M 0 = 0 := by
  rw [D.M_eq_sum]
  simp


theorem absMertens_eq_zero_iff (D : MobiusMertensData) (N : ℕ) :
    D.absMertens N = 0 ↔ D.M N = 0 := by
  unfold absMertens
  rw [abs_eq_zero, Int.cast_eq_zero]


theorem absMertens_nonneg (D : MobiusMertensData) (N : ℕ) :
    0 ≤ D.absMertens N := by
  exact abs_nonneg _


theorem normalizedDefect_nonneg (D : MobiusMertensData) (N : ℕ) :
    0 ≤ D.normalizedDefect N := by
  unfold normalizedDefect absMertens
  exact div_nonneg (absMertens_nonneg D N) (Real.sqrt_nonneg _)


theorem normalizedDefect_eq_zero_of_mertens_eq_zero
    (D : MobiusMertensData) {N : ℕ} (hM : D.M N = 0) :
    D.normalizedDefect N = 0 := by
  simp [normalizedDefect, absMertens, hM]


theorem normalizedDefect_eq_zero_iff
    (D : MobiusMertensData) {N : ℕ} (hN : 0 < N) :
    D.normalizedDefect N = 0 ↔ D.M N = 0 := by
  unfold normalizedDefect absMertens
  have hsqrt : Real.sqrt (N : ℝ) ≠ 0 := by
    exact ne_of_gt (Real.sqrt_pos.2 (by exact_mod_cast hN))
  rw [div_eq_zero_iff]
  simp [hsqrt, abs_eq_zero, Int.cast_eq_zero]

/-- One-step Mertens recurrence: `M(N + 1) = M(N) + μ(N + 1)`. -/
theorem mertens_succ (D : MobiusMertensData) (N : ℕ) :
    D.M (N + 1) = D.M N + D.μ (N + 1) := by
  rw [D.M_eq_sum (N + 1), D.M_eq_sum N, Finset.sum_Icc_succ_top (by omega : 1 ≤ N + 1)]

/-- Triangle-inequality bound on consecutive Mertens absolute values. -/
theorem absMertens_succ_le (D : MobiusMertensData) (N : ℕ) :
    D.absMertens (N + 1) ≤ D.absMertens N + |((D.μ (N + 1) : ℤ) : ℝ)| := by
  unfold absMertens
  rw [D.mertens_succ N, Int.cast_add]
  exact abs_add_le _ _

/-- Trivial linear upper bound: if `|μ(n)| ≤ 1` for all `n ≥ 1`, then `|M(N)| ≤ N`. -/
theorem absMertens_le_nat_of_unit_bound (D : MobiusMertensData)
    (hunit : ∀ n : ℕ, 1 ≤ n → |((D.μ n : ℤ) : ℝ)| ≤ 1) (N : ℕ) :
    D.absMertens N ≤ (N : ℝ) := by
  induction N with
  | zero =>
      simp [absMertens, D.mertens_zero]
  | succ k ih =>
      have hk := D.absMertens_succ_le k
      have hμ := hunit (k + 1) (by omega)
      push_cast
      linarith

end MobiusMertensData

/--
RH-scale Mertens boundary:

`∀ ε > 0, eventually |M(N)| ≤ Cε N^(1/2 + ε)`.

This is the theorem-safe RH-scale target, not the classical Mertens conjecture.
-/
def RHScaleBoundary (D : MobiusMertensData) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∃ N0 : ℕ,
        ∀ N : ℕ, N0 ≤ N → 1 ≤ N →
          D.absMertens N ≤
            C * Real.rpow ((N : ℝ)) ((1 / 2 : ℝ) + ε)

/--
Finite or asymptotic entropy-defect readout for the Mertens lane.

The fields are numerical readouts only; their analytic meaning is supplied by
the witness fields in `MertensLDPBoundary`.
-/
structure MertensDefectReadout (D : MobiusMertensData) where
  entropyBarrier : ℝ
  defectCost : ℝ
  freeEnergyGap : ℝ

/-!
The macroscopic defect is compared to its supplied large-deviation speed by
the native normalized readout below.  No positivity or asymptotic conclusion
is inferred until a concrete model supplies the corresponding hypotheses.
-/
def normalizedDefectRatio
    (speed defectObservable : ℕ → ℝ) (N : ℕ) : ℝ :=
  defectObservable N / speed N

/--
Conditional large-deviation boundary for the Mertens defect.

`entropyDominatesDefect` is the formal socket for an LDP estimate saying that
the entropy barrier beats the parity-defect cost.  The analytic implication from
that statement to the RH-scale Mertens boundary remains explicit data.
-/
structure MertensLDPBoundary (D : MobiusMertensData) where
  readout : MertensDefectReadout D
  speed : ℕ → ℝ
  rate : ℝ → ℝ
  defectObservable : ℕ → ℝ
  /-- The entropy barrier dominates the supplied defect cost. -/
  entropyDominatesDefect :
    readout.defectCost ≤ readout.entropyBarrier
  /-- The defect is submacroscopic relative to the supplied speed. -/
  noMacroscopicDefect :
    Filter.Tendsto
      (normalizedDefectRatio speed defectObservable)
      Filter.atTop (nhds 0)
  ldp_to_noMacroscopicDefect :
    (readout.defectCost ≤ readout.entropyBarrier) →
      Filter.Tendsto
        (normalizedDefectRatio speed defectObservable)
        Filter.atTop (nhds 0)
  noMacroscopicDefect_to_RHScale :
    Filter.Tendsto
        (normalizedDefectRatio speed defectObservable)
        Filter.atTop (nhds 0) →
      RHScaleBoundary D

namespace MertensLDPBoundary

/-- Extract the RH-scale Mertens boundary from an LDP certificate. -/
theorem RHScaleBoundary_of_entropyDominance
    {D : MobiusMertensData}
    (B : MertensLDPBoundary D)
    (h : B.readout.defectCost ≤ B.readout.entropyBarrier) :
    RHScaleBoundary D :=
  B.noMacroscopicDefect_to_RHScale
    (B.ldp_to_noMacroscopicDefect h)

end MertensLDPBoundary

/--
Packaged Mertens boundary theorem surface.

Later bridge files can consume this packet without asserting RH or a global
Mertens theorem.
-/
structure MertensBoundaryPacket where
  mertensData : MobiusMertensData
  boundary : RHScaleBoundary mertensData

/-- Build a boundary packet from an LDP witness. -/
def MertensBoundaryPacket.ofLDP
    (D : MobiusMertensData)
    (B : MertensLDPBoundary D)
    (h : B.readout.defectCost ≤ B.readout.entropyBarrier) :
    MertensBoundaryPacket where
  mertensData := D
  boundary := MertensLDPBoundary.RHScaleBoundary_of_entropyDominance B h

/--
Analytic bridge data needed to turn a Mertens boundary packet into a
defect-free Lee--Yang limit packet.

This keeps the finite Lee--Yang approximation, large-deviation socket, `xi`
limit, and stability persistence separate from the Mertens/random-walk
boundary itself.
-/
structure MertensToDefectFreeBridge
    (CompletedXiReadout : Type) where
  approximation :
    LeeYangPrimeApproximation CompletedXiReadout
  largeDeviation :
    PrimeChainLargeDeviationWitness


namespace MertensToDefectFreeBridge

variable {CompletedXiReadout : Type}
variable (B : MertensToDefectFreeBridge CompletedXiReadout)

end MertensToDefectFreeBridge

end InfoGeometry.Canonical.PrimeMertensDefectBoundary
