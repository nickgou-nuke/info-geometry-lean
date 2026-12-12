/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization
import InfoGeometry.Geometry.ModuliM04BranchedCover
import InfoGeometry.GrandUnification.RiemannThetaHalfCharBridge
import InfoGeometry.Quantum.FockKMSModularBridge
import InfoGeometry.Combinatorics.LorentzianLeechCl11Dynamics

/-!
# Audit Certificate for Deep Epistemic-Compile Mathematical Closures

Imports all five newly implemented closure modules
(`BohrSommerfeldHolonomyQuantization`, `ModuliM04BranchedCover`,
`RiemannThetaHalfCharBridge`, `FockKMSModularBridge`, and `LorentzianLeechCl11Dynamics`),
verifies cross-module witness examples, and runs `#print axioms` across their key public
declarations to certify dependence solely on standard foundational axioms
(`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace InfoGeometry.Canonical.EpistemicCompileDeepClosureAudit

open InfoGeometry.Canonical.BohrSommerfeldHolonomyQuantization
open InfoGeometry.Geometry.ModuliM04BranchedCover
open InfoGeometry.GrandUnification
open InfoGeometry.GrandUnification.RiemannThetaSiegel
open InfoGeometry.GrandUnification.RiemannThetaHalfCharBridge
open InfoGeometry.Quantum.FockKMSModularBridge
open InfoGeometry.Combinatorics.LorentzianLeechII125
open InfoGeometry.Combinatorics.LorentzianLeechCl11Dynamics

set_option autoImplicit false

/-- Smoke check: spin-1/2 radius `r = 1/2` satisfies exact Bohr–Sommerfeld integrality on `so(3)*`. -/
example : bohrSommerfeldHolonomy (kksSphereArea (1 / 2 : ℝ)) = 1 :=
  (kks_bohrSommerfeld_halfInteger_spin (1 / 2 : ℝ)).mpr ⟨1, by norm_num⟩

/-- Smoke check: `jInvariant` is preserved by the order-3 anharmonic cycle on `M_{0,4}`. -/
example (z : InfoGeometry.Geometry.AnharmonicPunctures.Punctured) :
    jInvariant (cycle3 z) = jInvariant z :=
  jInvariant_cycle3 z

/-- Smoke check: odd half-integer Riemann theta constants vanish identically over any real Siegel point. -/
example {g : ℕ} (c : HalfChar g) (hc : Odd (charParityExp c))
    (Ω : InfoGeometry.Geometry.Cartan.RealSiegelSpace g) :
    riemannTheta (halfCharVec c.1) (halfCharVec c.2) 0 (realSiegelToUpperHalf Ω) = 0 :=
  riemannTheta_odd_halfChar_zero c hc (realSiegelToUpperHalf Ω)

/-- Smoke check: finite Fock Gibbs states satisfy the exact KMS boundary condition at `t = iβ`. -/
example {n : ℕ} (E : Fin n → ℝ) (β : ℝ)
    (A B : Matrix (InfoGeometry.Quantum.FockProjectiveSupertrace.FockBasis n)
      (InfoGeometry.Quantum.FockProjectiveSupertrace.FockBasis n) ℂ) :
    gibbsState E β (A * modularFlow E (Complex.I * (β : ℂ)) B) = gibbsState E β (B * A) :=
  gibbsState_kms E β A B

/-- Smoke check: `Cl(1,1)` null raising maps `hyperbolicProj weylDual` to `hyperbolicProj weylNull`. -/
example :
    InfoGeometry.Geometry.SiegelSplitCliffordBridge.cl11NullPlus.mulVec (hyperbolicProj weylDual) =
      hyperbolicProj weylNull :=
  cl11NullPlus_weylDual

-- Axiom audits: BohrSommerfeldHolonomyQuantization
#print axioms expPhase_apply_zero_zero
#print axioms expPhase_apply_one_zero
#print axioms expPhase_eq_one_iff
#print axioms bohrSommerfeld_quantized_iff
#print axioms so3Bracket_skew
#print axioms so3Bracket_add_left
#print axioms so3Bracket_add_right
#print axioms so3Bracket_smul_left
#print axioms so3Bracket_smul_right
#print axioms so3Bracket_self
#print axioms so3Bracket_jacobi
#print axioms so3KKS_eq_kksForm
#print axioms so3KKS_skew
#print axioms so3KKS_jacobi
#print axioms kks_bohrSommerfeld_halfInteger_spin

-- Axiom audits: ModuliM04BranchedCover
#print axioms punctured_sub_one_ne_zero
#print axioms cycle3_cube
#print axioms jInvariant_exchange
#print axioms jInvariant_inversion
#print axioms jInvariant_cycle3
#print axioms coverFiber_ne_zero
#print axioms coverProj_deckAction
#print axioms deckAction_one
#print axioms deckAction_mul
#print axioms deckAction_free_on_fiber
#print axioms deckAction_transitive_on_fiber

-- Axiom audits: RiemannThetaHalfCharBridge
#print axioms realSiegelEquivUpperHalf
#print axioms realSiegelToUpperHalf_val
#print axioms riemannTheta_halfChar_neg
#print axioms riemannTheta_odd_halfChar_zero

-- Axiom audits: FockKMSModularBridge
#print axioms unnormFockVec_neg_beta
#print axioms modularFlow_zero
#print axioms modularFlow_add
#print axioms modularFlow_one
#print axioms modularFlow_mul
#print axioms gibbsDiag_trace
#print axioms gibbsState_one
#print axioms gibbsState_kms
#print axioms gibbsState_fermionParity
#print axioms gibbsState_modeNumber

-- Axiom audits: LorentzianLeechCl11Dynamics
#print axioms eichlerShift_zero
#print axioms eichlerShift_add
#print axioms eichlerShift_add_vec
#print axioms lorentzInner_eichlerShift
#print axioms eichlerPerm_add
#print axioms weylSwap_involutive
#print axioms weylSwap_weylNull
#print axioms weylSwap_weylDual
#print axioms lorentzInner_weylSwap
#print axioms lorentzNormSq_weylSwap
#print axioms cl11Chirality_weylNull
#print axioms cl11Chirality_weylDual
#print axioms cl11NullPlus_weylDual
#print axioms cl11NullMinus_weylNull
#print axioms cl11ProjPlus_weylNull
#print axioms cl11ProjMinus_weylDual

end InfoGeometry.Canonical.EpistemicCompileDeepClosureAudit
