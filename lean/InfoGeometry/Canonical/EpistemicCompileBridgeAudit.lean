/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Combinatorics.LorentzianLeechII125
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Canonical.CayleyDilatationConjugation
import InfoGeometry.Geometry.SiegelSplitCliffordBridge
import InfoGeometry.Quantum.FockProjectiveSupertrace

/-!
# Audit Certificate for Epistemic-Compile Bridge Modules

Imports all five new algebraic and geometric bridge modules
(`LorentzianLeechII125`, `CayleyPenroseCompactification`, `CayleyDilatationConjugation`,
`SiegelSplitCliffordBridge`, and `FockProjectiveSupertrace`), supplies smoke-check
witness compositions, and verifies via `#print axioms` that every key theorem depends
solely on the standard foundational axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoGeometry.Canonical.EpistemicCompileBridgeAudit

set_option autoImplicit false

open InfoGeometry.Combinatorics.LorentzianLeechII125
open InfoGeometry.Twistor.CayleyPenroseCompactification
open InfoGeometry.Canonical.CayleyDilatationConjugation
open InfoGeometry.Geometry.SiegelSplitCliffordBridge
open InfoGeometry.Quantum.FockProjectiveSupertrace

/-- Smoke check: Eichler transvection fixes `weylNull` and preserves squared norm `≥ 4` on nonzero Leech lift. -/
example (x : InfoGeometry.Combinatorics.LeechLattice.numeratorAddSubgroup)
    (hx : x ≠ 0) :
    lorentzNormSq (eichlerShift x (x, 0, 0)) ≥ 4 := by
  let v : weylPerp := ⟨(x, 0, 0), (mem_weylPerp_iff (x, 0, 0)).mpr rfl⟩
  have h1 := lorentzNormSq_eichlerShift x v.1
  have hv : v ∉ weylLine := hx
  have h2 := lorentzNormSq_ge_four_on_weylPerp hv
  linarith

/-- Smoke check: Cayley unitary conjugation carries `expBoost θ` into `cosh θ • 1 + i sinh θ • compactU1Gen`. -/
example (θ : ℝ) :
    cayleyUnitary * expBoost θ * Matrix.conjTranspose cayleyUnitary =
      (Real.cosh θ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Complex.I * (Real.sinh θ : ℂ)) • compactU1Gen :=
  cayley_conj_expBoost θ

/-- Smoke check: `Cl(1,1)` null generators obey the exact CAR anticommutation identity `e₊ e₋ + e₋ e₊ = 2 • 1`. -/
example : cl11NullPlus * cl11NullMinus + cl11NullMinus * cl11NullPlus = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  cl11_car_relation

/-- Smoke check: Fock supertrace ratio at `n` modes equals `∏ i, (-tanh (z i / 2))`. -/
example (n : ℕ) (z : Fin n → ℝ) :
    fockSupertraceZ z / fockPartitionZ z = ∏ i : Fin n, (-Real.tanh (z i / 2)) :=
  fockSupertraceZ_div_partitionZ n z

-- Axiom audits: Lorentzian Leech II_{1,25}
#print axioms lorentzInner_symm
#print axioms lorentzInner_add_left
#print axioms lorentzNormSq_even
#print axioms lorentzNormSq_weylNull
#print axioms lorentzInner_weylNull_weylDual
#print axioms mem_weylPerp_iff
#print axioms nullReductionEquiv
#print axioms lorentzInner_on_weylPerp
#print axioms lorentzNormSq_ge_four_on_weylPerp
#print axioms eichlerShift_weylNull
#print axioms lorentzNormSq_eichlerShift

-- Axiom audits: Twistor Cayley-Penrose compactification
#print axioms hermitian_add_I_det_ne_zero
#print axioms cayleyPenrose_mem_unitaryGroup
#print axioms one_sub_cayleyPenrose_det_ne_zero
#print axioms invCayleyPenrose_cayleyPenrose
#print axioms invCayleyPenrose_isHermitian
#print axioms cayleyPenrose_invCayleyPenrose
#print axioms unitaryCover_ker
#print axioms unitaryCover_surjective

-- Axiom audits: Explicit Cayley dilatation conjugation
#print axioms dilatationGen_sq
#print axioms compactU1Gen_sq
#print axioms cayleyUnitary_conjTranspose_mul
#print axioms cayleyUnitary_mul_conjTranspose
#print axioms cayley_conj_dilatation
#print axioms cayley_inv_conj_compactU1
#print axioms cartanTheta_involutive
#print axioms cartanTheta_dilatationGen
#print axioms cartanTheta_compactU1Gen
#print axioms expBoost_add
#print axioms expPhase_add
#print axioms expPhase_periodic
#print axioms cayley_conj_expBoost

-- Axiom audits: Siegel split Clifford bridge
#print axioms siegelMat_transpose
#print axioms siegelGraph_isotropic
#print axioms siegelGraph_finrank
#print axioms siegelGraph_im_hermitian_pos
#print axioms cl11NullPlus_sq
#print axioms cl11NullMinus_sq
#print axioms cl11_car_relation
#print axioms cl11Chirality_sq
#print axioms cl11ProjPlus_sq
#print axioms cl11ProjMinus_sq
#print axioms cl11Proj_orthogonal
#print axioms cl11Proj_complete

-- Axiom audits: Fock projective supertrace
#print axioms unnormFockVec_pos
#print axioms fockProjectiveRay_scale
#print axioms fockSupertraceZ_eq_prod
#print axioms fockPartitionZ_eq_prod
#print axioms fockPartitionZ_pos
#print axioms fockSupertraceZ_div_partitionZ

end InfoGeometry.Canonical.EpistemicCompileBridgeAudit
