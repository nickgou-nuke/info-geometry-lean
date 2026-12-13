import InfoGeometry.Canonical.HestenesLoxodromicRotor
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.HestenesPhaseBoostRotorsTopological
import InfoGeometry.Canonical.RealComplexRotorTopological

namespace InfoGeometry.Canonical

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

theorem continuous_realLoxodromicAction
    (K I : V →ₗ[ℝ] V)
    (hK_cont : Continuous K) (hI_cont : Continuous I) :
    Continuous (fun p : ℝ × ℝ × V =>
      realLoxodromicAction K I p.1 p.2.1 p.2.2) := by
  unfold realLoxodromicAction
  have hRotor : Continuous (fun p : ℝ × ℝ × V => realRotorAction I p.2.1 p.2.2) := by
    change Continuous ((fun q : ℝ × V => realRotorAction I q.1 q.2) ∘
      (fun p : ℝ × ℝ × V => (p.2.1, p.2.2)))
    exact (continuous_realRotorAction I hI_cont).comp
      (continuous_snd.fst.prodMk continuous_snd.snd)
  change Continuous ((fun q : ℝ × V => realBoostAction K q.1 q.2) ∘
    (fun p : ℝ × ℝ × V => (p.1, realRotorAction I p.2.1 p.2.2)))
  exact (continuous_realBoostAction K hK_cont).comp
    (continuous_fst.prodMk hRotor)

end

end InfoGeometry.Canonical
