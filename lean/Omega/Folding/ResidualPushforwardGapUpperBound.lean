/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Tactic
import Omega.Folding.FoldCriticalResonanceConstantExpRate
import Omega.Folding.FoldPairedStepDirichletCharacterIdentity
import Omega.Folding.ResidualPushforwardKernelByFiberProbability

namespace Omega.Folding

/-- Concrete package for the residual-pushforward spectral-gap upper bound. The recorded gap is
identified with the paired-step Rayleigh infimum `kernel.spectralGap`, bounded above by a supplied
nonconstant character mode `freq` whose Dirichlet/variance Rayleigh quotient does not exceed the
two resolution-scaled Fibonacci resonance deviations. -/
structure ResidualPushforwardGapUpperBoundData where
  kernel : PairedStepKernelData
  resonance : FoldCriticalResonanceConstantExpRateData
  resolution : ℝ
  gap : ℝ
  kappaPhi : ℝ
  expError : ℝ
  freq : ℝ
  hresolution : 0 < resolution
  hgap : gap = kernel.spectralGap
  hmean : kernel.meanSq freq < 1
  hrayleigh :
    kernel.characterDirichletEnergy freq / kernel.centeredCharacterVariance freq ≤
      kappaPhi / resolution + expError / resolution
  hkappaPhi :
    kappaPhi = |foldCriticalResonanceAmplitudeFm resonance.m - resonance.Cphi|
  hexpError :
    expError = |foldCriticalResonanceAmplitudeFmSucc resonance.m - resonance.Cphi|

/-- Paper label: `cor:fold-residual-pushforward-gap-upper-bound`.
Combines `PairedStepKernelData.spectralGap_le_rayleighQuotient` at `D.freq` with the supplied
Rayleigh-quotient bound against the resolution-normalized Fibonacci resonance deviations. -/
theorem paper_fold_residual_pushforward_gap_upper_bound
    (D : ResidualPushforwardGapUpperBoundData) :
    D.gap ≤ D.kappaPhi / D.resolution + D.expError / D.resolution := by
  calc
    D.gap = D.kernel.spectralGap := D.hgap
    _ ≤ D.kernel.characterDirichletEnergy D.freq /
          D.kernel.centeredCharacterVariance D.freq :=
        D.kernel.spectralGap_le_rayleighQuotient D.hmean
    _ ≤ D.kappaPhi / D.resolution + D.expError / D.resolution := D.hrayleigh

end Omega.Folding
