/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
import InfoGeometry.Thermo.RealPhaseSouriauMetriplectic

/-! # Souriau potential, para-QGT, KKS form, and flow compatibility

This file constructs two compatibility maps from existing owners.

* On the real Gibbs observable carrier, the existing Onsager form and
  Souriau--KKS form are pulled back from an explicit product-module
  `ParaKahlerDatum`. The existing density-flow readout, and its derivative
  along a supplied density solution, are identified with those components.
* The Gibbs Massieu derivative and surprisal identities are exposed on that
  same state. The Massieu potential determines the expectation covector and
  the surprisal force used by the dissipative flow.

This is an algebraic construction on a product module, not a principal-bundle
solder form or a construction of a homogeneous space `G/H`. It does not assert
nondegeneracy, a smooth orbit manifold, equality of the Onsager mobility with
the Massieu/BKM Hessian, an identification with a log-Berezinian potential, or
convergence of a trajectory. The separate BKM Hessian and finite-catalogue
Massieu/Fisher results remain in their respective owners; no map identifying
those carriers with a full RHB Fock-space trace is assumed here.
-/

noncomputable section

namespace InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility

open InfoGeometry.Canonical.ParaKahlerMaurerCartanQGT
open InfoGeometry.OperatorAlgebra.RealPhaseObservableBracket
open InfoGeometry.OperatorAlgebra.RealPhaseInnerDerivation
open InfoGeometry.Thermo.RealMatrixGibbs

/-! ## An algebraic para-Kähler double of compatible bilinear forms -/

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The para-complex involution on the product double. -/
def doubleInvolution : V × V →ₗ[ℝ] V × V where
  toFun u := (u.1, -u.2)
  map_add' u v := by
    ext <;> simp [add_comm]
  map_smul' c u := by
    ext <;> simp

@[simp] theorem doubleInvolution_apply (u : V × V) :
    doubleInvolution u = (u.1, -u.2) := rfl

/-- The symmetric bilinear form built from a symmetric form `g` and a
skew form `ω`, using their sum in the two cross slots. -/
def doubleMetric (g ω : LinearMap.BilinForm ℝ V) :
    LinearMap.BilinForm ℝ (V × V) :=
  let B : LinearMap.BilinForm ℝ V := g + ω
  LinearMap.mk₂ ℝ
    (fun u v => B u.1 v.2 + B v.1 u.2)
    (by intro u v w; simp [map_add]; abel)
    (by intro c u v; simp [map_smul, mul_add])
    (by intro u v w; simp [map_add]; abel)
    (by intro c u v; simp [map_smul, mul_add])

/-- An explicit linear map into the product double. The factor `1/2`
normalizes the cross terms so pullback recovers the original forms. This map
is not a principal-bundle solder form. -/
def solder : V →ₗ[ℝ] V × V where
  toFun x := (x, (1 / 2 : ℝ) • x)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp [smul_smul, mul_comm]

private theorem half_mul_add_self (x : ℝ) :
    (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x = x := by
  calc
    (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * x =
        ((1 / 2 : ℝ) + (1 / 2 : ℝ)) * x := by rw [← add_mul]
    _ = x := by norm_num

private theorem half_symmetric_skew (a b : ℝ) :
    (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b +
      (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (-b) = a := by
  simp only [mul_neg]
  calc
    (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b +
        (1 / 2 : ℝ) * a + -((1 / 2 : ℝ) * b) =
      ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * a) +
        ((1 / 2 : ℝ) * b - (1 / 2 : ℝ) * b) := by abel
    _ = a := by rw [half_mul_add_self]; simp

private theorem half_skew_component (a b : ℝ) :
    ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) -
      ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * (-b)) = b := by
  simp only [mul_neg]
  calc
    ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) -
        ((1 / 2 : ℝ) * a + -((1 / 2 : ℝ) * b)) =
      ((1 / 2 : ℝ) * a - (1 / 2 : ℝ) * a) +
        ((1 / 2 : ℝ) * b + (1 / 2 : ℝ) * b) := by abel
    _ = b := by rw [half_mul_add_self]; simp

private theorem half_sum_sum (a b : ℝ) :
    (1 / 2 : ℝ) * (a + b) + (1 / 2 : ℝ) * (a + (-b)) = a := by
  simpa only [mul_add, mul_neg, add_assoc] using half_symmetric_skew a b

private theorem half_difference_sum (a b : ℝ) :
    (1 / 2 : ℝ) * (a + b) - (1 / 2 : ℝ) * (a + (-b)) = b := by
  simpa only [mul_add, mul_neg, add_assoc] using half_skew_component a b

/-- The algebraic product double is an instance of the repository's
`ParaKahlerDatum`. Symmetry of `g` is needed for the pullback identity, not
for symmetry of the product bilinear form. -/
def paraKahlerDouble (g ω : LinearMap.BilinForm ℝ V) :
    ParaKahlerDatum ℝ (V × V) where
  metric := doubleMetric g ω
  para := {
    K := doubleInvolution
    K_sq := by
      apply LinearMap.ext
      intro u
      apply Prod.ext
      · rfl
      · simp [doubleInvolution]
  }
  metric_symm := by
    intro u v
    simp [doubleMetric, LinearMap.mk₂_apply, LinearMap.add_apply]
    ring
  metric_anti_compat := by
    intro u v
    simp [doubleMetric, LinearMap.mk₂_apply, LinearMap.add_apply,
      doubleInvolution, map_neg]
    ring

/-- Pulling the doubled metric back along `solder` recovers `g`. -/
theorem solder_metric (g ω : LinearMap.BilinForm ℝ V)
    (hg : ∀ x y, g x y = g y x) (hω : ∀ x y, ω x y = -ω y x)
    (x y : V) :
    doubleMetric g ω (solder x) (solder y) = g x y := by
  change (g + ω) x ((1 / 2 : ℝ) • y) +
    (g + ω) y ((1 / 2 : ℝ) • x) = g x y
  simp only [LinearMap.add_apply, map_smul, smul_eq_mul]
  rw [hg y x, hω y x]
  exact half_sum_sum (g x y) (ω x y)

/-- Pulling back the Para-Berry form recovers the original skew form. -/
theorem solder_twoForm (g ω : LinearMap.BilinForm ℝ V)
    (hg : ∀ x y, g x y = g y x) (hω : ∀ x y, ω x y = -ω y x)
    (x y : V) :
    (paraKahlerDouble g ω).paraBerryTwoForm (solder x) (solder y) =
      ω x y := by
  change doubleMetric g ω (doubleInvolution (solder x)) (solder y) = ω x y
  change (g + ω) x ((1 / 2 : ℝ) • y) +
    (g + ω) y (-((1 / 2 : ℝ) • x)) = ω x y
  simp only [LinearMap.add_apply, map_smul, map_neg, smul_eq_mul]
  rw [hg y x, hω y x]
  exact half_difference_sum (g x y) (ω x y)

/-- The pulled-back Para-QGT has exactly the supplied symmetric and skew
components. -/
theorem solder_paraQGT (g ω : LinearMap.BilinForm ℝ V)
    (hg : ∀ x y, g x y = g y x) (hω : ∀ x y, ω x y = -ω y x)
    (x y : V) :
    (paraQGT (paraKahlerDouble g ω) (solder x) (solder y)).re = g x y ∧
      (paraQGT (paraKahlerDouble g ω) (solder x) (solder y)).ep = ω x y := by
  exact ⟨solder_metric g ω hg hω x y, solder_twoForm g ω hg hω x y⟩

/-! ## Linear-bilinear packaging of the actual Gibbs forms -/

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {α : Type*} [Fintype α]

local notation "Mat" => Matrix n n ℝ

private theorem gibbsSouriauForm_add_left
    (K J : Mat) (hJ : star J = -J) (A B C : observables J) :
    gibbsSouriauForm K J hJ (A + B) C =
      gibbsSouriauForm K J hJ A C + gibbsSouriauForm K J hJ B C := by
  letI : LieRing (observables J) := observableLieRing J hJ
  change SouriauKKS.kksForm (gibbsObservableState K J) (A + B) C = _
  exact SouriauKKS.kksForm_add_left (gibbsObservableState K J) A B C

private theorem gibbsSouriauForm_smul_left
    (K J : Mat) (hJ : star J = -J) (r : ℝ) (A B : observables J) :
    gibbsSouriauForm K J hJ (r • A) B =
      r * gibbsSouriauForm K J hJ A B := by
  letI : LieRing (observables J) := observableLieRing J hJ
  letI : LieAlgebra ℝ (observables J) := observableLieAlgebra J hJ
  change SouriauKKS.kksForm (gibbsObservableState K J) (r • A) B = _
  exact SouriauKKS.kksForm_smul_left (gibbsObservableState K J) r A B

private theorem gibbsSouriauForm_add_right
    (K J : Mat) (hJ : star J = -J) (A B C : observables J) :
    gibbsSouriauForm K J hJ A (B + C) =
      gibbsSouriauForm K J hJ A B + gibbsSouriauForm K J hJ A C := by
  letI : LieRing (observables J) := observableLieRing J hJ
  change SouriauKKS.kksForm (gibbsObservableState K J) A (B + C) = _
  exact SouriauKKS.kksForm_add_right (gibbsObservableState K J) A B C

private theorem gibbsSouriauForm_smul_right
    (K J : Mat) (hJ : star J = -J) (r : ℝ) (A B : observables J) :
    gibbsSouriauForm K J hJ A (r • B) =
      r * gibbsSouriauForm K J hJ A B := by
  letI : LieRing (observables J) := observableLieRing J hJ
  letI : LieAlgebra ℝ (observables J) := observableLieAlgebra J hJ
  change SouriauKKS.kksForm (gibbsObservableState K J) A (r • B) = _
  exact SouriauKKS.kksForm_smul_right (gibbsObservableState K J) r A B

/-- The existing matrix Gibbs Souriau form, packaged as a bilinear form on
the native phase-observable carrier. -/
def gibbsSouriauBilin (K J : Mat) (hJ : star J = -J) :
    LinearMap.BilinForm ℝ (observables J) :=
  LinearMap.mk₂ ℝ (gibbsSouriauForm K J hJ)
    (gibbsSouriauForm_add_left K J hJ)
    (gibbsSouriauForm_smul_left K J hJ)
    (gibbsSouriauForm_add_right K J hJ)
    (gibbsSouriauForm_smul_right K J hJ)

@[simp] theorem gibbsSouriauBilin_apply
    (K J : Mat) (hJ : star J = -J) (A B : observables J) :
    gibbsSouriauBilin K J hJ A B = gibbsSouriauForm K J hJ A B := rfl

/-- The actual Gibbs Onsager form, packaged as a bilinear form on phase
observables. -/
def gibbsOnsagerBilin (K J : Mat) (L : α → Mat) :
    LinearMap.BilinForm ℝ (observables J) :=
  LinearMap.mk₂ ℝ (gibbsOnsagerForm K J L)
    (by
      intro A B C
      change Matrix.trace (((A : Mat) + (B : Mat)) * gibbsOnsager K L (C : Mat)) =
        Matrix.trace ((A : Mat) * gibbsOnsager K L (C : Mat)) +
          Matrix.trace ((B : Mat) * gibbsOnsager K L (C : Mat))
      rw [add_mul, Matrix.trace_add])
    (by
      intro r A B
      change Matrix.trace ((r • (A : Mat)) * gibbsOnsager K L (B : Mat)) =
        r * Matrix.trace ((A : Mat) * gibbsOnsager K L (B : Mat))
      rw [smul_mul_assoc, Matrix.trace_smul]
      rfl)
    (by
      intro A B C
      change Matrix.trace ((A : Mat) * gibbsOnsager K L ((B : Mat) + (C : Mat))) =
        Matrix.trace ((A : Mat) * gibbsOnsager K L (B : Mat)) +
          Matrix.trace ((A : Mat) * gibbsOnsager K L (C : Mat))
      rw [map_add, mul_add, Matrix.trace_add])
    (by
      intro r A B
      change Matrix.trace ((A : Mat) * gibbsOnsager K L (r • (B : Mat))) =
        r * Matrix.trace ((A : Mat) * gibbsOnsager K L (B : Mat))
      rw [map_smul, Matrix.mul_smul, Matrix.trace_smul]
      rfl)

@[simp] theorem gibbsOnsagerBilin_apply
    (K J : Mat) (L : α → Mat) (A B : observables J) :
    gibbsOnsagerBilin K J L A B = gibbsOnsagerForm K J L A B := rfl

/-! ## The constructed para-QGT and its flow readout -/

/-- The para-Kähler double whose symmetric component is the repository's
Gibbs Onsager form and whose skew component is its Souriau--KKS form. -/
def gibbsFlowParaKahler (K J : Mat) (hJ : star J = -J)
    (L : α → Mat) :
    ParaKahlerDatum ℝ (observables J × observables J) :=
  paraKahlerDouble (gibbsOnsagerBilin K J L) (gibbsSouriauBilin K J hJ)

/-- The explicit product-module pullback of the para-metric is exactly the
existing real Gibbs Onsager form on phase observables. -/
theorem gibbsFlow_metric_pullback
    (K J : Mat) (hJ : star J = -J) (L : α → Mat)
    (hK : IsSelfAdjoint K) (A B : observables J) :
    (gibbsFlowParaKahler K J hJ L).metric (solder A) (solder B) =
      gibbsOnsagerForm K J L A B := by
  unfold gibbsFlowParaKahler
  exact solder_metric (gibbsOnsagerBilin K J L) (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A B

/-- The explicit product-module pullback of the para-Berry 2-form is exactly
the existing Gibbs Souriau--KKS form on phase observables. -/
theorem gibbsFlow_kks_pullback
    (K J : Mat) (hJ : star J = -J) (L : α → Mat)
    (hK : IsSelfAdjoint K) (A B : observables J) :
    (gibbsFlowParaKahler K J hJ L).paraBerryTwoForm (solder A) (solder B) =
      gibbsSouriauForm K J hJ A B := by
  unfold gibbsFlowParaKahler
  exact solder_twoForm (gibbsOnsagerBilin K J L) (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A B

/-- The observable expectation of the existing density field is precisely the
sum of the Para-QGT skew component for the Hamiltonian and symmetric component
for the surprisal force. -/
theorem gibbsFlow_readout_eq_paraQGT
    [Nonempty n]
    (K J : Mat) (hJ : star J = -J) (L : α → Mat)
    (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (H A : observables J) :
    Matrix.trace ((A : Mat) *
      gibbsMetriplecticField K (generator J (H : Mat)) L) =
      (paraQGT (gibbsFlowParaKahler K J hJ L)
          (solder A) (solder H)).ep +
        (paraQGT (gibbsFlowParaKahler K J hJ L)
          (solder A)
          (solder (surprisalObservable K J hK hJK))).re := by
  rw [gibbsSouriauMetriplectic_readout K J hJ L hK hJK H A]
  unfold gibbsFlowParaKahler
  have hQH := solder_paraQGT (gibbsOnsagerBilin K J L)
    (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A H
  have hQS := solder_paraQGT (gibbsOnsagerBilin K J L)
    (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A
    (surprisalObservable K J hK hJK)
  rw [hQH.2, hQS.1]
  simp only [gibbsSouriauBilin_apply, gibbsOnsagerBilin_apply]

/-- The bracket sum itself is the Para-QGT readout, before identifying it
with the trace pairing against the density vector field. -/
theorem gibbsFlow_forms_eq_paraQGT
    [Nonempty n]
    (K J : Mat) (hJ : star J = -J) (L : α → Mat)
    (hK : IsSelfAdjoint K) (hJK : Commute J K)
    (H A : observables J) :
    gibbsSouriauForm K J hJ A H +
      gibbsOnsagerForm K J L A (surprisalObservable K J hK hJK) =
      (paraQGT (gibbsFlowParaKahler K J hJ L)
          (solder A) (solder H)).ep +
        (paraQGT (gibbsFlowParaKahler K J hJ L)
          (solder A)
          (solder (surprisalObservable K J hK hJK))).re := by
  have hQH := solder_paraQGT (gibbsOnsagerBilin K J L)
    (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A H
  have hQS := solder_paraQGT (gibbsOnsagerBilin K J L)
    (gibbsSouriauBilin K J hJ)
    (gibbsOnsagerForm_symm K J L hK)
    (gibbsSouriauForm_skew K J hJ) A
    (surprisalObservable K J hK hJK)
  unfold gibbsFlowParaKahler
  rw [hQH.2, hQS.1]
  simp only [gibbsSouriauBilin_apply, gibbsOnsagerBilin_apply]

/-- Along a density curve satisfying the existing metriplectic equation, the
expectation derivative is the same soldered Para-QGT readout. -/
theorem hasDerivAt_expectation_eq_paraQGT
    [Nonempty n]
    (K : ℝ → Mat) (J : Mat) (hJ : star J = -J) (L : α → Mat)
    (H A : observables J) (t : ℝ)
    (hK : IsSelfAdjoint (K t)) (hJK : Commute J (K t))
    (hR : HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.density (K s))
      (gibbsMetriplecticField (K t) (generator J (H : Mat)) L) t) :
    HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.expectation (K s) (A : Mat))
      ((paraQGT (gibbsFlowParaKahler (K t) J hJ L)
          (solder A) (solder H)).ep +
        (paraQGT (gibbsFlowParaKahler (K t) J hJ L)
          (solder A)
          (solder (surprisalObservable (K t) J hK hJK))).re) t := by
  exact (hasDerivAt_expectation_souriauMetriplectic K J hJ L H A t hK hJK hR)
    |>.congr_deriv (gibbsFlow_forms_eq_paraQGT
      (K t) J hJ L hK hJK H A)

/-! ## The Massieu potential supplies the force and the Gibbs covector -/

/-- On any differentiable matrix-exponent curve, the Massieu derivative is
the existing Gibbs expectation covector. -/
theorem massieu_first_variation
    (K : ℝ → Mat) (A : Mat) (t : ℝ)
    (hK : HasDerivAt K A t)
    (hZ : InfoGeometry.Thermo.RealMatrixGibbs.partition (K t) ≠ 0) :
    HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.massieu (K s))
      (InfoGeometry.Thermo.RealMatrixGibbs.expectation (K t) A) t :=
  hasDerivAt_massieu_curve K A t hK hZ

/-- On the native Gibbs observable carrier, the Massieu differential is the
Souriau moment covector whose coadjoint value defines the KKS form. -/
theorem massieu_derivative_eq_souriau_moment
    (K : ℝ → Mat) (J : Mat) (A : observables J) (t : ℝ)
    (hK : HasDerivAt K (A : Mat) t)
    (hZ : InfoGeometry.Thermo.RealMatrixGibbs.partition (K t) ≠ 0) :
    HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.massieu (K s))
      (gibbsObservableState (K t) J A) t := by
  change HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.massieu (K s))
    (InfoGeometry.Thermo.RealMatrixGibbs.expectation (K t) (A : Mat)) t
  exact massieu_first_variation K (A : Mat) t hK hZ

/-- The surprisal used as the dissipative force is the Massieu potential's
scalar shift of the Gibbs exponent. -/
theorem surprisal_force_eq_massieu_shift
    [Nonempty n] (K J : Mat) (hK : IsSelfAdjoint K) (hJK : Commute J K) :
    (surprisalObservable K J hK hJK : Mat) =
      InfoGeometry.Thermo.RealMatrixGibbs.massieu K • (1 : Mat) - K := by
  rw [surprisalObservable_val, surprisal_eq_massieu_smul_one_sub K hK]

/-- The massieu derivative and the para-QGT flow readout form a compatible
pair of identities at a Gibbs state. The first is the potential's covector;
the second is the actual KKS-plus-Onsager density evolution. -/
theorem massieu_and_flow_compatibility
    [Nonempty n]
    (K : ℝ → Mat) (J : Mat) (hJ : star J = -J) (L : α → Mat)
    (A : observables J) (hA : HasDerivAt K (A : Mat) 0)
    (hZ : InfoGeometry.Thermo.RealMatrixGibbs.partition (K 0) ≠ 0)
    (hK : IsSelfAdjoint (K 0)) (hJK : Commute J (K 0))
    (H O : observables J)
    (hR : HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.density (K s))
      (gibbsMetriplecticField (K 0) (generator J (H : Mat)) L) 0) :
    HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.massieu (K s))
        (gibbsObservableState (K 0) J A) 0 ∧
      HasDerivAt (fun s => InfoGeometry.Thermo.RealMatrixGibbs.expectation (K s) (O : Mat))
        ((paraQGT (gibbsFlowParaKahler (K 0) J hJ L)
            (solder O) (solder H)).ep +
          (paraQGT (gibbsFlowParaKahler (K 0) J hJ L)
            (solder O)
            (solder (surprisalObservable (K 0) J hK hJK))).re) 0 := by
  exact ⟨massieu_derivative_eq_souriau_moment K J A 0 hA hZ,
    hasDerivAt_expectation_eq_paraQGT K J hJ L H O 0 hK hJK hR⟩

end InfoGeometry.Synthesis.SouriauPotentialMetricKKSFlowCompatibility
