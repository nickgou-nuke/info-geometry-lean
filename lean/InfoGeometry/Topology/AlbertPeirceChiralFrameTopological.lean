import InfoGeometry.Canonical.AlbertPeirceChiralFrameEmbedding
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Canonical.RealSplitAlbertTopologicalReadout
import Mathlib.Topology.Instances.Matrix

namespace InfoGeometry.Topology

open InfoGeometry.Algebra
open InfoGeometry.Canonical

/-! Topological transport for the already-defined real Peirce embeddings.
Only continuity is added here; the Peirce eigenvalue theorems remain owned by
the canonical algebraic file. -/

theorem continuous_embedRealSplit :
    Continuous embedRealSplit := by
  apply continuous_induced_rng.mpr
  have h00 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) :=
    (continuous_apply 0).comp (continuous_apply 0)
  have h11 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 1) :=
    (continuous_apply 1).comp (continuous_apply 1)
  have h01 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) :=
    (continuous_apply 1).comp (continuous_apply 0)
  have h10 : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 1 0) :=
    (continuous_apply 0).comp (continuous_apply 1)
  exact h00.prodMk (h11.prodMk (h01.prodMk (continuous_const.prodMk
    (continuous_const.prodMk (h10.prodMk (continuous_const.prodMk continuous_const))))))

attribute [fun_prop] continuous_embedRealSplit

theorem continuous_peirce23_chiralFrame_embedding :
    Continuous peirce23_chiralFrame_embedding := by
  apply continuous_induced_rng.mpr
  exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_embedRealSplit.prodMk (continuous_const.prodMk continuous_const))))

theorem continuous_peirce31_chiralFrame_embedding :
    Continuous peirce31_chiralFrame_embedding := by
  apply continuous_induced_rng.mpr
  exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk (continuous_embedRealSplit.prodMk continuous_const))))

theorem continuous_peirce12_chiralFrame_embedding :
    Continuous peirce12_chiralFrame_embedding := by
  apply continuous_induced_rng.mpr
  exact continuous_const.prodMk (continuous_const.prodMk (continuous_const.prodMk
    (continuous_const.prodMk (continuous_const.prodMk continuous_embedRealSplit))))

end InfoGeometry.Topology
