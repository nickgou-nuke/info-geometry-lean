import Mathlib
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.CayleyBoundaryTopological
import InfoGeometry.Topology.CayleyModularBoundary

namespace InfoGeometry.Canonical

open InfoGeometry.Topology

/-! Continuity statements for the Cayley chart and its pole-restricted boost. -/

theorem continuous_diskBoostParameter :
    Continuous diskBoostParameter := by
  unfold diskBoostParameter
  apply Continuous.div
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).add continuous_const
  · intro s
    exact diskBoostParameter_den_ne_zero s

theorem continuous_cayleyBoundary :
    Continuous cayleyBoundary := by
  unfold cayleyBoundary
  apply Continuous.div
  · exact Complex.continuous_ofReal.sub continuous_const
  · exact Complex.continuous_ofReal.add continuous_const
  · intro x
    exact cayleyBoundary_den_ne_zero x

theorem continuousOn_diskBoundaryBoost (s : ℝ) :
    ContinuousOn (diskBoundaryBoost s) (diskBoundaryBoostDomain s) := by
  have h1 : ContinuousOn (fun z : ℂ => z + (diskBoostParameter s : ℂ))
      (diskBoundaryBoostDomain s) :=
    continuousOn_id.add continuousOn_const
  have h2 : ContinuousOn (fun z : ℂ => (diskBoostParameter s : ℂ) * z + 1)
      (diskBoundaryBoostDomain s) :=
    (continuousOn_const.mul continuousOn_id).add continuousOn_const
  exact h1.div h2 (fun _ hz => hz)

theorem continuousWithinAt_diskBoundaryBoost_cayley_image
    (s : ℝ) (x : ℝ)
    (hden : (diskBoostParameter s : ℂ) * cayleyBoundary x + 1 ≠ 0) :
    ContinuousWithinAt (diskBoundaryBoost s) (diskBoundaryBoostDomain s)
      (cayleyBoundary x) :=
  continuousOn_diskBoundaryBoost s (cayleyBoundary x)
    (cayleyBoundary_image_mem_diskBoundaryBoostDomain s x hden)

end InfoGeometry.Canonical
