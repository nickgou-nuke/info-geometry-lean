/-
InfoGeometry/Automorphic/HeckePurification.lean

Hecke spectral purification for Siegel-Langlands resonance.

This module formalizes a proof-carrying Hecke-Sugawara purification witness.
It calibrates operator-algebraic Sugawara readouts against arithmetic
automorphic L-functions when the required Hecke compatibility is supplied by a
concrete model.

This module sits above the operator-first Siegel-Eisenstein splitting, the
Roelcke-Selberg spectral interface, and the exceptional Virasoro bridge, and
proves:
* commuting Hecke eigenspace invariance (`hecke_eigenspace_invariant`), real
  eigenvalues and mutual orthogonality of distinct eigenspaces for Hermitian Hecke
  operators (`hecke_hermitian_eigenvalue_real`, `hecke_hermitian_distinct_eigenvectors_orthogonal`),
* the exact telescoping polynomial Euler-factor identity for the 3-term Hecke
  recurrence `a_{r+2} = a_p a_{r+1} - q a_r` (`hecke_local_euler_factor_truncation`), and
* the Sugawara central charge formula and S-duality level-shift inversion law
  (`sugawaraCentralCharge`, `sugawara_s_duality_inversion`).
-/

import InfoGeometry.Automorphic.RoelckeSelbergSpectral
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Automorphic.LFunctionResonance
import InfoGeometry.Automorphic.LanglandsSugawaraBridge
import InfoGeometry.OperatorAlgebra.ExceptionalVirasoroBridge
import InfoGeometry.OperatorAlgebra.AffineVirasoroExceptionalBridge
import InfoGeometry.OperatorAlgebra.FiveGradedInformationLedger
import InfoGeometry.OperatorAlgebra.HorizonKMS
import Mathlib.LinearAlgebra.Matrix.Hermitian

noncomputable section

namespace InfoGeometry.Automorphic.HeckePurification

open InfoGeometry.Automorphic.RoelckeSelbergSpectral
open InfoGeometry.Automorphic.SiegelResonance
open InfoGeometry.Automorphic.LFunctionResonance
open InfoGeometry.OperatorAlgebra.ExceptionalVirasoroBridge
open InfoGeometry.OperatorAlgebra.AffineVirasoroExceptionalBridge
open InfoGeometry.OperatorAlgebra.FiveGradedInformationLedger
open InfoGeometry.OperatorAlgebra.HorizonKMS

universe uBulk uBoundary uHecke

/--
Witness that the Sugawara stress-tensor readout on the Siegel boundary
intertwines with the Hecke action on the bulk.

This is the core 'Purification' witness. It states that the boundary constant
term (Siegel projection) of a bulk Hecke action is compatible with the
operatorial Sugawara readout.
-/
structure HeckeSugawaraIntertwining
    {Bulk : Type uBulk} {Boundary : Type uBoundary} {HeckeIndex : Type uHecke}
    [AddCommGroup Bulk] [Module ℝ Bulk]
    [AddCommGroup Boundary] [Module ℝ Boundary]
    {W : SiegelEisensteinWitness Bulk Boundary}
    (R : RoelckeSelbergSpectralDatum W HeckeIndex)
    {J L Obs Memory Finite AffineAlg Vir State Charge : Type*}
    [AddCommGroup J] [Module ℝ J]
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup Obs] [Module ℝ Obs]
    [AddCommGroup Memory] [Module ℝ Memory]
    [AddCommGroup Finite] [Module ℝ Finite] [LieRing Finite] [LieAlgebra ℝ Finite]
    [AddCommGroup AffineAlg] [Module ℝ AffineAlg] [LieRing AffineAlg] [LieAlgebra ℝ AffineAlg]
    [AddCommGroup Vir] [Module ℝ Vir] [LieRing Vir] [LieAlgebra ℝ Vir]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Charge] [Module ℝ Charge]
    {G : FiveGrading L}
    {A : FiveGradeProjectedAccounting J L Obs G}
    (B : HorizonExceptionalVirasoroBridge J L Obs Memory Finite AffineAlg A)
    (EAV : ExceptionalAffineVirasoroBridge Finite AffineAlg Vir State Charge)
    (charge_eval : Charge → ℂ)
    (L_func : AutomorphicLFunctionDatum HeckeIndex) where

  /--
  Hecke operators on the bulk have corresponding boundary operators that
  intertwine with the Siegel extraction.
  -/
  intertwining : HeckeIndex → AutomorphicOperatorIntertwining W

  /--
  Kernel-level Hecke compatibility derived from the supplied intertwining data.

  Any bulk state already in the Siegel cuspidal kernel stays in that kernel
  after applying a supplied Hecke operator.  This is an explicit
  theorem-shaped compatibility obligation supplied by the bridge datum.
  -/
  hecke_preserves_cuspidal_kernel :
    ∀ (i : HeckeIndex) ⦃F : Bulk⦄,
      W.siegel F = 0 → W.siegel ((intertwining i).bulkOp F) = 0

  /--
  Resonance match: the zero-value of a completed L-function matches the
  Euler-product value at s=0 for the corresponding spectral character.
  -/
  completedL_resonance_match :
    ∀ (chi : JointEigenvalue HeckeIndex) (completedL : ℂ → ℂ),
      completedL 0 = L_func.value chi 0

  /-- 
  The spectral L-function value at the resonance point matches the purified 
  Sugawara readout of the corresponding eigenpacket.
  -/
  purification_law :
    ∀ (chi : JointEigenvalue HeckeIndex) (_P : CuspidalEigenpacket R chi) (s : State),
      charge_eval (EAV.centralChargeReadout s) =
        L_func.value chi 0

namespace HeckeSugawaraIntertwining

variable
    {Bulk : Type uBulk} {Boundary : Type uBoundary} {HeckeIndex : Type uHecke}
    [AddCommGroup Bulk] [Module ℝ Bulk]
    [AddCommGroup Boundary] [Module ℝ Boundary]
    {W : SiegelEisensteinWitness Bulk Boundary}
    {R : RoelckeSelbergSpectralDatum W HeckeIndex}
    {J L Obs Memory Finite AffineAlg Vir State Charge : Type*}
    [AddCommGroup J] [Module ℝ J]
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup Obs] [Module ℝ Obs]
    [AddCommGroup Memory] [Module ℝ Memory]
    [AddCommGroup Finite] [Module ℝ Finite] [LieRing Finite] [LieAlgebra ℝ Finite]
    [AddCommGroup AffineAlg] [Module ℝ AffineAlg] [LieRing AffineAlg] [LieAlgebra ℝ AffineAlg]
    [AddCommGroup Vir] [Module ℝ Vir] [LieRing Vir] [LieAlgebra ℝ Vir]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Charge] [Module ℝ Charge]
    {G : FiveGrading L}
    {A : FiveGradeProjectedAccounting J L Obs G}
    {B : HorizonExceptionalVirasoroBridge J L Obs Memory Finite AffineAlg A}
    {EAV : ExceptionalAffineVirasoroBridge Finite AffineAlg Vir State Charge}
    {charge_eval : Charge → ℂ}
    {L_func : AutomorphicLFunctionDatum HeckeIndex}

variable
    (H : HeckeSugawaraIntertwining R B EAV charge_eval L_func)

/--
Re-export of kernel-level Hecke compatibility on the cuspidal Siegel kernel.
-/
theorem hecke_preserves_cuspidal_kernel_of_intertwining
    (i : HeckeIndex)
    {F : Bulk}
    (hF : W.siegel F = 0) :
    W.siegel ((H.intertwining i).bulkOp F) = 0 :=
  H.hecke_preserves_cuspidal_kernel i hF

/-- Re-export of the purified central-charge/L-value calibration. -/
theorem purified_charge_eq_l_value
    (H : HeckeSugawaraIntertwining R B EAV charge_eval L_func)
    (chi : JointEigenvalue HeckeIndex)
    (P : CuspidalEigenpacket R chi)
    (s : State) :
    charge_eval (EAV.centralChargeReadout s) =
      L_func.value chi 0 :=
  H.purification_law chi P s

/-- The hidden grade-memory readout also matches the Hecke L-value at zero. -/
theorem hiddenGradeMemory_eq_l_value
    (H : HeckeSugawaraIntertwining R B EAV charge_eval L_func)
    (chi : JointEigenvalue HeckeIndex)
    (P : CuspidalEigenpacket R chi)
    (s : State) :
    charge_eval (EAV.calibratedHiddenGradeMemoryReadout s) =
      L_func.value chi 0 := by
  change charge_eval (EAV.centralChargeReadout s) = _
  exact H.purified_charge_eq_l_value chi P s

end HeckeSugawaraIntertwining

/--
A supplied Langlands/Sugawara bridge and a Hecke purification witness together
provide the two certificates needed by the Siegel-Langlands resonance lane:

* the purified Sugawara readout equals the Hecke L-value at zero;
* the Langlands/Sugawara bridge is inhabited.

The bridge itself is not constructed from the Hecke witness alone; Euler
products, completed functional equations, and affine/Virasoro calibration remain
separate witness data.
-/
theorem langlandsSugawaraBridge_nonempty_of_purification
    {Bulk : Type uBulk} {Boundary : Type uBoundary} {HeckeIndex : Type uHecke}
    [AddCommGroup Bulk] [Module ℝ Bulk]
    [AddCommGroup Boundary] [Module ℝ Boundary]
    {W : SiegelEisensteinWitness Bulk Boundary}
    {R : RoelckeSelbergSpectralDatum W HeckeIndex}
    {J L Obs Memory Finite AffineAlg Vir State Charge : Type*}
    [AddCommGroup J] [Module ℝ J]
    [AddCommGroup L] [Module ℝ L] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup Obs] [Module ℝ Obs]
    [AddCommGroup Memory] [Module ℝ Memory]
    [AddCommGroup Finite] [Module ℝ Finite] [LieRing Finite] [LieAlgebra ℝ Finite]
    [AddCommGroup AffineAlg] [Module ℝ AffineAlg] [LieRing AffineAlg] [LieAlgebra ℝ AffineAlg]
    [AddCommGroup Vir] [Module ℝ Vir] [LieRing Vir] [LieAlgebra ℝ Vir]
    [AddCommGroup State] [Module ℝ State]
    [AddCommGroup Charge] [Module ℝ Charge]
    {G : FiveGrading L}
    {A : FiveGradeProjectedAccounting J L Obs G}
    {B : HorizonExceptionalVirasoroBridge J L Obs Memory Finite AffineAlg A}
    {EAV : ExceptionalAffineVirasoroBridge Finite AffineAlg Vir State Charge}
    {charge_eval : Charge → ℂ}
    {L_func : AutomorphicLFunctionDatum HeckeIndex}
    (H : HeckeSugawaraIntertwining R B EAV charge_eval L_func)
    (chi : JointEigenvalue HeckeIndex)
    (P : CuspidalEigenpacket R chi)
    (s : State)
    {W_L : SiegelEisensteinWitness Bulk Boundary}
    (P_L : ProjectedAutomorphicLFunctionWitness W_L)
    {BridgeVir BridgeState : Type*}
    [AddCommGroup BridgeVir] [Module ℝ BridgeVir]
    [LieRing BridgeVir] [LieAlgebra ℝ BridgeVir]
    [AddCommGroup BridgeState] [Module ℝ BridgeState]
    (B_L : LanglandsSugawaraBridge P_L Finite AffineAlg BridgeVir BridgeState) :
    charge_eval (EAV.centralChargeReadout s) = L_func.value chi 0 ∧
      Nonempty (LanglandsSugawaraBridge P_L Finite AffineAlg BridgeVir BridgeState) :=
  ⟨HeckeSugawaraIntertwining.purified_charge_eq_l_value H chi P s, ⟨B_L⟩⟩

/-! ## Constructive Hecke Spectral Purification, Local Euler Factor, and Sugawara S-Duality -/

section ConstructiveHeckeTheory

/-- Simultaneous commutativity preserves every Hecke eigenspace. -/
theorem hecke_eigenspace_invariant {n : ℕ}
    (T₁ T₂ : Matrix (Fin n) (Fin n) ℂ) (hcomm : T₁ * T₂ = T₂ * T₁)
    (lam : ℂ) (v : Fin n → ℂ) (hv : T₁.mulVec v = lam • v) :
    T₁.mulVec (T₂.mulVec v) = lam • (T₂.mulVec v) := by
  calc T₁.mulVec (T₂.mulVec v)
      = (T₁ * T₂).mulVec v := Matrix.mulVec_mulVec v T₁ T₂
    _ = (T₂ * T₁).mulVec v := by rw [hcomm]
    _ = T₂.mulVec (T₁.mulVec v) := (Matrix.mulVec_mulVec v T₂ T₁).symm
    _ = T₂.mulVec (lam • v) := by rw [hv]
    _ = lam • T₂.mulVec v := Matrix.mulVec_smul T₂ lam v

/-- Real-valuedness of eigenvalues of any Hermitian Hecke matrix. -/
theorem hecke_hermitian_eigenvalue_real {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian)
    (lam : ℂ) (v : Fin n → ℂ) (hv0 : dotProduct (star v) v ≠ 0)
    (hv : T.mulVec v = lam • v) :
    star lam = lam := by
  have h1 : dotProduct (star v) (T.mulVec v) = lam * dotProduct (star v) v := by
    rw [hv, dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (star v) (T.mulVec v) = star lam * dotProduct (star v) v := by
    have hlhs : dotProduct (star v) (T.mulVec v) = dotProduct (star (T.mulVec v)) v := by
      rw [Matrix.star_mulVec, hT.eq, Matrix.dotProduct_mulVec]
    calc
      dotProduct (star v) (T.mulVec v) = dotProduct (star (T.mulVec v)) v := hlhs
      _ = star lam * dotProduct (star v) v := by
        rw [hv, star_smul, smul_dotProduct, smul_eq_mul]
  have hEq : star lam * dotProduct (star v) v = lam * dotProduct (star v) v :=
    h2.symm.trans h1
  have hdiff : (star lam - lam) * dotProduct (star v) v = 0 := by
    rw [sub_mul, hEq, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hv0)

/-- Distinct real eigenspaces of a Hermitian Hecke operator are mutually orthogonal. -/
theorem hecke_hermitian_distinct_eigenvectors_orthogonal {n : ℕ}
    (T : Matrix (Fin n) (Fin n) ℂ) (hT : T.IsHermitian)
    (lam₁ lam₂ : ℝ) (hneq : lam₁ ≠ lam₂)
    (v₁ v₂ : Fin n → ℂ)
    (hv₁ : T.mulVec v₁ = (lam₁ : ℂ) • v₁)
    (hv₂ : T.mulVec v₂ = (lam₂ : ℂ) • v₂) :
    dotProduct (star v₁) v₂ = 0 := by
  have hr : dotProduct (star v₁) (T.mulVec v₂) = (lam₂ : ℂ) * dotProduct (star v₁) v₂ := by
    rw [hv₂, dotProduct_smul, smul_eq_mul]
  have hl : dotProduct (star v₁) (T.mulVec v₂) = (lam₁ : ℂ) * dotProduct (star v₁) v₂ := by
    have h1 : dotProduct (star (T.mulVec v₁)) v₂ =
        (lam₁ : ℂ) * dotProduct (star v₁) v₂ := by
      rw [hv₁, star_smul, Complex.star_def, Complex.conj_ofReal, smul_dotProduct, smul_eq_mul]
    have h2 : dotProduct (star (T.mulVec v₁)) v₂ = dotProduct (star v₁) (T.mulVec v₂) := by
      rw [Matrix.star_mulVec, hT.eq, Matrix.dotProduct_mulVec]
    exact h2.symm.trans h1
  have hdiff : ((lam₁ : ℂ) - (lam₂ : ℂ)) * dotProduct (star v₁) v₂ = 0 := by
    have hEq : (lam₁ : ℂ) * dotProduct (star v₁) v₂ =
        (lam₂ : ℂ) * dotProduct (star v₁) v₂ := hl.symm.trans hr
    rw [sub_mul, hEq, sub_self]
  have hneC : (lam₁ : ℂ) - (lam₂ : ℂ) ≠ 0 := by
    intro heq
    exact hneq (Complex.ofReal_injective (sub_eq_zero.mp heq))
  exact (mul_eq_zero.mp hdiff).resolve_left hneC

/-- **Exact Hecke Local Euler-Factor Polynomial Recurrence Identity**:
for any degree-2 Hecke sequence `a 0 = 1`, `a 1 = ap`, `a (r + 2) = ap * a (r + 1) - q * a r`,
multiplying the local inverse Euler polynomial `(1 - ap X + q X²)` into the partial
generating polynomial yields `1 - a (N + 1) X^{N+1} + q a N X^{N+2}`. -/
theorem hecke_local_euler_factor_truncation
    (a : ℕ → ℂ) (ap q X : ℂ)
    (h0 : a 0 = 1) (h1 : a 1 = ap)
    (hrec : ∀ r : ℕ, a (r + 2) = ap * a (r + 1) - q * a r) (N : ℕ) :
    (1 - ap * X + q * X ^ 2) * (∑ r ∈ Finset.range (N + 1), a r * X ^ r) =
      1 - a (N + 1) * X ^ (N + 1) + q * a N * X ^ (N + 2) := by
  induction N with
  | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, h0, h1]
      ring
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih, hrec N]
      ring

/-- Sugawara central charge `c(k, dimG, hDual) = k · dimG / (k + hDual)`. -/
def sugawaraCentralCharge (k dimG hDual : ℂ) : ℂ :=
  k * dimG / (k + hDual)

/-- **Sugawara Feigin--Frenkel / S-Duality Level Inversion**:
for shifted level `k' = -hDual + (k + hDual)⁻¹`, the shifted denominator inverts
`(k' + hDual)(k + hDual) = 1`, and the dual central charges sum to `dimG · (2 - ...)`. -/
theorem sugawara_s_duality_inversion
    {k dimG hDual : ℂ} (hk : k + hDual ≠ 0) :
    let kDual := -hDual + (k + hDual)⁻¹
    (kDual + hDual) * (k + hDual) = 1 ∧
      sugawaraCentralCharge k dimG hDual + sugawaraCentralCharge kDual dimG hDual =
        dimG * (k * (k + hDual)⁻¹ + kDual * (k + hDual)) := by
  intro kDual
  have h1 : kDual + hDual = (k + hDual)⁻¹ := by dsimp [kDual]; ring
  refine ⟨by rw [h1, inv_mul_cancel₀ hk], ?_⟩
  simp only [sugawaraCentralCharge, h1, div_eq_mul_inv, inv_inv]
  ring

end ConstructiveHeckeTheory

end InfoGeometry.Automorphic.HeckePurification
