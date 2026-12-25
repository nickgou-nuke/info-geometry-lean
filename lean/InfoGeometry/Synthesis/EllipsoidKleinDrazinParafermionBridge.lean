/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
import InfoGeometry.Canonical.DrazinNilpotentShellResolution
import InfoGeometry.Singular.NilpotentShellAbsorption
import InfoGeometry.Canonical.TwoSheetedNilpotentCondensateVortexMass
import InfoGeometry.Canonical.DrazinChiralLightconeBoundary
import InfoGeometry.Canonical.ConformalProjectiveCondensate
import InfoGeometry.QuantumPhysics.ParafermionicFourVector
import InfoGeometry.Algebra.OperatorCyclotomicParafermions
import InfoGeometry.Synthesis.SingularShellParafermionSynthesis

/-!
# Ellipsoid → Plücker–Klein → Drazin Nilpotent Shell & Parafermion Synthesis

Connects the metric-whitened / triaxial ellipsoid Plücker–Klein embedding
(`EllipsoidKleinPluckerSoldering`) to:
1. Exact index-1 Drazin core/null-state condensate projectors on the ellipsoid
   boundary `xᵀ Q x = R²`, `DrazinNilpotentShellResolution` partition of unity,
   `NilpotentShellAbsorption` real `2 × 2` slice absorption, Penrose incidence
   identification, and `DrazinChiralLightconeBoundary` null cones over
   `Minkowski13` and `V55`.
2. Off-diagonal Peirce nilpotent raising/lowering operators from a unit null
   spinor and its Kramers dual, vortex mass `m² = 4V`, order-6 Bruhat clock,
   and `ConformalProjectiveCondensate` VEV stabilization at scale `VarX = R²`.
3. Split-Zorn twin-state nullity and Andreev anticommutation
   (`ParafermionicFourVector`), Clifford/Dirac nilpotency (`k = 2`), and
   general `k`-braided parafermionic 4-vector powers
   (`InfoGeometry.Synthesis.SingularShellParafermionSynthesis`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge

open scoped Matrix ComplexConjugate
open InfoGeometry.Nuclear.EllipsoidKleinPluckerSoldering
open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.Cl55MinkowskiCelestialSlice
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.DrazinNilpotentShell
open InfoGeometry.Canonical.MoorePenrose
open CanonicalTwoSheetedInductiveColimit
open InfoGeometry.Canonical.TwoSheetedNilpotentCondensateVortexMass
open InfoGeometry.Canonical.DrazinChiralLightconeBoundary
open InfoGeometry.Canonical.ConformalProjectiveCondensate
open InfoGeometry.Canonical.UHFBoundaryExactSequence
open InfoGeometry.Canonical.UHFInductiveColimitBoundary
open InfoGeometry.Canonical.SplitOctonionChiralPhaseSpace
open InfoGeometry.QuantumPhysics.ParafermionicFourVector
open InfoGeometry.Algebra
open InfoGeometry.Algebra.ZornMatrix
open InfoGeometry.Algebra.IsotropicCyclotomicGalois
open InfoGeometry.Algebra.OperatorCyclotomicParafermions
open InfoGeometry.OperatorAlgebra.PeirceSpine

/-! ## 1. Core Definitions -/

/-- Exact index-1 Drazin inverse `(4 R²)⁻¹ • solder (R, L x)` on the ellipsoid boundary. -/
def ellipsoidDrazinInv (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((4 * M.R ^ 2)⁻¹ : ℂ) • ellipsoidSolder M.R M.L x

/-- Drazin core spectral projector `(2 R)⁻¹ • solder (R, L x)` onto the regular sector. -/
def ellipsoidCoreProj (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((2 * M.R)⁻¹ : ℂ) • ellipsoidSolder M.R M.L x

/-- Drazin complementary null-shell projector `1 - E_C` isolating `ker X`. -/
def ellipsoidNullShellProj (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  1 - ellipsoidCoreProj M x

/-- Kramers-conjugate dual spinor `π̃ = [π₁*, -π₀*]` orthogonal to `π`. -/
def kramersDualSpinor (π : Spinor2) : Spinor2 :=
  ![star (π 1), -star (π 0)]

/-- Off-diagonal Peirce raising operator `π̃ πᴴ = vecMulVec (kramersDualSpinor π) (star π)`. -/
def ellipsoidPeirceRaise (π : Spinor2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.vecMulVec (kramersDualSpinor π) (star π)

/-- Whitened `(1, 3)` Minkowski 4-vector `(R, (L x)₀, (L x)₁, (L x)₂)`. -/
def ellipsoidFourVector (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    InfoGeometry.QuantumPhysics.ParafermionicFourVector.FourVector :=
  ⟨M.R, (M.L *ᵥ x) 0, (M.L *ᵥ x) 1, (M.L *ᵥ x) 2⟩

/-! ## 2. Drazin Index-1 Core & Null-State Condensate on the Ellipsoid Boundary -/

theorem ellipsoid_solder_sq_on_shell
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2) :
    (ellipsoidSolder M.R M.L x) ^ 2 =
      ((2 * M.R : ℝ) : ℂ) • ellipsoidSolder M.R M.L x := by
  have hnorm : (M.L *ᵥ x) 0 ^ 2 + (M.L *ᵥ x) 1 ^ 2 + (M.L *ᵥ x) 2 ^ 2 = M.R ^ 2 := by
    rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three] at hshell
    simpa only [pow_two] using hshell
  have hnormC :
      ((M.L *ᵥ x) 0 : ℂ) ^ 2 + ((M.L *ᵥ x) 1 : ℂ) ^ 2 + ((M.L *ᵥ x) 2 : ℂ) ^ 2 =
        (M.R : ℂ) ^ 2 := by
    exact_mod_cast hnorm
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  unfold ellipsoidSolder ellipsoidVec4
  rw [pow_two, solder_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination hnormC - ((M.L *ᵥ x) 1 : ℂ) ^ 2 * hI2
  · ring
  · ring
  · linear_combination hnormC - ((M.L *ᵥ x) 1 : ℂ) ^ 2 * hI2

theorem ellipsoid_is_drazin_inverse_index_one
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2) :
    IsDrazinInverse (ellipsoidSolder M.R M.L x) (ellipsoidDrazinInv M x) 1 := by
  let X := ellipsoidSolder M.R M.L x
  let D := ellipsoidDrazinInv M x
  have hX2 : X * X = (2 * (M.R : ℂ)) • X := by
    simpa only [pow_two, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      ellipsoid_solder_sq_on_shell M x hshell
  have hR_ne : (M.R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.hR.ne'
  let c : ℂ := (4 * (M.R : ℂ) ^ 2)⁻¹
  have hD_eq : D = c • X := rfl
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · change X * D = D * X
    rw [hD_eq, Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  · change D * X * D = D
    calc
      D * X * D = (c • X) * X * (c • X) := by rw [hD_eq]
      _ = (c • (X * X)) * (c • X) := by rw [Algebra.smul_mul_assoc]
      _ = ((c * (2 * (M.R : ℂ))) • X) * (c • X) := by rw [hX2, smul_smul]
      _ = (c * (2 * (M.R : ℂ)) * c) • (X * X) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = (c * (2 * (M.R : ℂ)) * c * (2 * (M.R : ℂ))) • X := by
            rw [hX2, smul_smul]
      _ = c • X := by
            congr 1
            dsimp [c]
            field_simp [hR_ne]
            ring
      _ = D := hD_eq.symm
  · change X ^ 2 * D = X ^ 1
    calc
      X ^ 2 * D = (X * X) * (c • X) := by rw [pow_two, hD_eq]
      _ = ((2 * (M.R : ℂ)) • X) * (c • X) := by rw [hX2]
      _ = ((2 * (M.R : ℂ)) * c) • (X * X) := by
            rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      _ = ((2 * (M.R : ℂ)) * c * (2 * (M.R : ℂ))) • X := by
            rw [hX2, smul_smul]
      _ = (1 : ℂ) • X := by
            congr 1
            dsimp [c]
            field_simp [hR_ne]
            ring
      _ = X ^ 1 := by rw [one_smul, pow_one]

theorem ellipsoid_drazin_projectors_and_null_condensate
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2) :
    let X := ellipsoidSolder M.R M.L x
    let D := ellipsoidDrazinInv M x
    let E_C := ellipsoidCoreProj M x
    let E_N := ellipsoidNullShellProj M x
    let M_mp : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun m => if m = 0 then 1 else 0
    IsDrazinInverse.projection X D = E_C ∧
      IsDrazinInverse.complementaryProjection X D = E_N ∧
      star E_N = E_N ∧
      E_N * E_N = E_N ∧
      E_C * E_N = 0 ∧
      E_N * E_C = 0 ∧
      X * E_N = 0 ∧
      E_N * X = 0 ∧
      PowerMPFamily (IsDrazinInverse.fittingNilpotentPart X D) M_mp ∧
      shellProj (0 : Matrix (Fin 2) (Fin 2) ℂ) M_mp 0 = 1 ∧
      drazinShellProj X D M_mp 0 = E_N ∧
      E_C + drazinShellProj X D M_mp 0 = 1 ∧
      drazinShellProj X D M_mp 0 * X = 0 := by
  dsimp only
  let X := ellipsoidSolder M.R M.L x
  let D := ellipsoidDrazinInv M x
  let E_C := ellipsoidCoreProj M x
  let E_N := ellipsoidNullShellProj M x
  let M_mp : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun m => if m = 0 then 1 else 0
  have hD : IsDrazinInverse X D 1 := ellipsoid_is_drazin_inverse_index_one M x hshell
  have hX2 : X * X = (2 * (M.R : ℂ)) • X := by
    simpa only [pow_two, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      ellipsoid_solder_sq_on_shell M x hshell
  have hR_ne : (M.R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.hR.ne'
  have hproj_eq : IsDrazinInverse.projection X D = E_C := by
    change X * (((4 * (M.R : ℂ) ^ 2)⁻¹ : ℂ) • X) = ((2 * (M.R : ℂ))⁻¹ : ℂ) • X
    rw [Algebra.mul_smul_comm, hX2, smul_smul]
    congr 1
    field_simp [hR_ne]
    ring
  have hcomp_eq : IsDrazinInverse.complementaryProjection X D = E_N := by
    rw [IsDrazinInverse.complementaryProjection, hproj_eq]
    rfl
  have hX_star : star X = X := ellipsoid_solder_is_hermitian M x
  have hEC_star : star E_C = E_C := by
    change star (((2 * (M.R : ℂ))⁻¹ : ℂ) • X) = ((2 * (M.R : ℂ))⁻¹ : ℂ) • X
    rw [star_smul, hX_star]
    have hconj : star ((2 * (M.R : ℂ))⁻¹) = (2 * (M.R : ℂ))⁻¹ := by simp
    rw [hconj]
  have hEN_star : star E_N = E_N := by
    dsimp [E_N, ellipsoidNullShellProj]
    rw [star_sub, star_one, hEC_star]
  have hEN_idem : E_N * E_N = E_N := by
    rw [← hcomp_eq]
    exact IsDrazinInverse.complementaryProjection_is_idempotent hD
  have hEC_EN : E_C * E_N = 0 := by
    rw [← hproj_eq, ← hcomp_eq]
    exact IsDrazinInverse.projection_mul_complementaryProjection hD
  have hEN_EC : E_N * E_C = 0 := by
    rw [← hproj_eq, ← hcomp_eq]
    exact IsDrazinInverse.complementaryProjection_mul_projection hD
  have hX_EN : X * E_N = 0 := by
    have hpow := IsDrazinInverse.power_mul_complementaryProjection_eq_zero hD
    rw [pow_one, hcomp_eq] at hpow
    exact hpow
  have hEN_X : E_N * X = 0 := by
    have hpow := IsDrazinInverse.complementaryProjection_mul_power_eq_zero hD
    rw [pow_one, hcomp_eq] at hpow
    exact hpow
  have hfit_zero : IsDrazinInverse.fittingNilpotentPart X D = 0 := by
    unfold IsDrazinInverse.fittingNilpotentPart
    rw [hcomp_eq, hX_EN]
  have hMP : PowerMPFamily (IsDrazinInverse.fittingNilpotentPart X D) M_mp := by
    rw [hfit_zero]
    intro m
    cases m with
    | zero =>
        refine IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;> simp [M_mp]
    | succ m =>
        refine IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;> simp [M_mp, zero_pow (Nat.succ_ne_zero m)]
  have hshell0 : shellProj (0 : Matrix (Fin 2) (Fin 2) ℂ) M_mp 0 = 1 := by
    unfold shellProj rangeProj
    simp [M_mp]
  have hdrazinShell0 : drazinShellProj X D M_mp 0 = E_N := by
    unfold drazinShellProj
    rw [hfit_zero, hshell0, mul_one, hcomp_eq]
    exact hEN_idem
  have hmaster := drazin_core_and_nilpotent_shells_partition_of_unity hD hMP
  have hpart : E_C + drazinShellProj X D M_mp 0 = 1 := by
    have hsum := hmaster.1
    rw [Finset.sum_range_one, hproj_eq] at hsum
    exact hsum
  have hkill : drazinShellProj X D M_mp 0 * X = 0 :=
    drazinShellProj_zero_mul_eq_zero hD hMP
  exact ⟨hproj_eq, hcomp_eq, hEN_star, hEN_idem, hEC_EN, hEN_EC, hX_EN, hEN_X,
    hMP, hshell0, hdrazinShell0, hpart, hkill⟩

theorem ellipsoid_real_slice_nilpotent_absorption
    (X : Matrix (Fin 2) (Fin 2) ℝ) (m : ℕ) :
    let N_real : Matrix (Fin 2) (Fin 2) ℝ := !![0, (1 : ℝ); 0, 0]
    let M_real : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun j => if j = 0 then 1 else if j = 1 then N_real.transpose else 0
    N_real ^ 2 = 0 ∧
      InfoGeometry.Singular.NilpotentShellFiltration.PowerMPFamily N_real M_real ∧
      (X * InfoGeometry.Singular.NilpotentShellFiltration.shellProj N_real M_real m *
          N_real ^ m = 0 ↔
        X * InfoGeometry.Singular.NilpotentShellFiltration.shellProj N_real M_real m = 0) ∧
      (N_real ^ m *
          (InfoGeometry.Singular.NilpotentShellFiltration.corangeShell N_real M_real m * X) = 0 ↔
        InfoGeometry.Singular.NilpotentShellFiltration.corangeShell N_real M_real m * X = 0) := by
  dsimp only
  let N_real : Matrix (Fin 2) (Fin 2) ℝ := !![0, (1 : ℝ); 0, 0]
  let M_real : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun j => if j = 0 then 1 else if j = 1 then N_real.transpose else 0
  have hN2 : N_real ^ 2 = 0 := by
    rw [pow_two]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N_real, Matrix.mul_apply, Fin.sum_univ_two]
  have hNpow : ∀ k : ℕ, 2 ≤ k → N_real ^ k = 0 := by
    intro k hk
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hN2, zero_mul]
  have hM1 : M_real 1 = !![0, (0 : ℝ); 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_real, N_real]
  have hMP : InfoGeometry.Singular.NilpotentShellFiltration.PowerMPFamily N_real M_real := by
    intro j
    rcases j with _ | _ | j
    · refine InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;>
        simp [M_real]
    · refine InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;>
        · rw [pow_one, hM1]
          ext a b
          fin_cases a <;> fin_cases b <;>
            simp [N_real, Matrix.mul_apply, Fin.sum_univ_two]
    · have hj : N_real ^ (j + 2) = 0 := hNpow (j + 2) (by omega)
      refine InfoGeometry.Singular.MoorePenrose.IsMoorePenroseInverse.mk ?_ ?_ ?_ ?_ <;>
        simp [M_real, hj]
  refine ⟨hN2, hMP, ?_, ?_⟩
  · exact InfoGeometry.Singular.NilpotentShellFiltration.shellProj_right_absorption_iff hMP X m
  · exact InfoGeometry.Singular.NilpotentShellFiltration.corangeShell_left_absorption_iff hMP X m

theorem ellipsoid_penrose_incidence_iff_drazin_null_shell
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2) (π : Spinor2) :
    (ellipsoidSolder M.R M.L x *ᵥ π = 0 ↔ ellipsoidNullShellProj M x *ᵥ π = π) ∧
      (((0 : Spinor2), π) ∈
          incidencePlane (ellipsoidSolder M.R M.L x) ⊓ incidencePlane 0 ↔
        ellipsoidNullShellProj M x *ᵥ π = π) := by
  have hdrazin := ellipsoid_drazin_projectors_and_null_condensate M x hshell
  have hX_EN :
      ellipsoidSolder M.R M.L x * ellipsoidNullShellProj M x = 0 :=
    hdrazin.2.2.2.2.2.2.1
  have hker_iff :
      ellipsoidSolder M.R M.L x *ᵥ π = 0 ↔ ellipsoidNullShellProj M x *ᵥ π = π := by
    constructor
    · intro hker
      calc
        ellipsoidNullShellProj M x *ᵥ π
            = (1 - ellipsoidCoreProj M x) *ᵥ π := rfl
        _ = π - ((2 * (M.R : ℂ))⁻¹ • ellipsoidSolder M.R M.L x) *ᵥ π := by
              rw [Matrix.sub_mulVec, Matrix.one_mulVec]
              rfl
        _ = π - (2 * (M.R : ℂ))⁻¹ • (ellipsoidSolder M.R M.L x *ᵥ π) := by
              rw [Matrix.smul_mulVec]
        _ = π := by rw [hker, smul_zero, sub_zero]
    · intro hfix
      calc
        ellipsoidSolder M.R M.L x *ᵥ π
            = ellipsoidSolder M.R M.L x *ᵥ (ellipsoidNullShellProj M x *ᵥ π) := by
                rw [hfix]
        _ = (ellipsoidSolder M.R M.L x * ellipsoidNullShellProj M x) *ᵥ π := by
              rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hX_EN, Matrix.zero_mulVec]
  refine ⟨hker_iff, ?_⟩
  rw [← hker_iff]
  constructor
  · rintro ⟨⟨ρ, hρ⟩, _⟩
    have hsnd : ρ = π := congrArg Prod.snd hρ
    have hfst : Complex.I • (ellipsoidSolder M.R M.L x *ᵥ ρ) = 0 := congrArg Prod.fst hρ
    rw [hsnd] at hfst
    exact (smul_eq_zero.mp hfst).resolve_left Complex.I_ne_zero
  · intro hker
    refine ⟨⟨π, ?_⟩, ⟨π, ?_⟩⟩
    · simp [incidenceLinearMap_apply, omegaLinearMap_apply, hker]
    · simp [incidenceLinearMap_apply, omegaLinearMap_apply]

theorem ellipsoid_drazin_chiral_null_cone
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    let Q13 : QuadraticForm ℝ Minkowski13 := Q55.comp minkowskiSlice
    let z : Minkowski13 := ellipsoidMinkowski13 M.R M.L x
    (ellipsoidQuadForm M x = M.R ^ 2 ↔ AlgebraicNullCone Q13 z) ∧
      (ellipsoidQuadForm M x = M.R ^ 2 ↔ MasslessVector Q13 z) ∧
      (ellipsoidQuadForm M x = M.R ^ 2 ↔ AlgebraicNullCone Q55 (minkowskiSlice z)) ∧
      (ellipsoidQuadForm M x = M.R ^ 2 ↔ MasslessVector Q55 (minkowskiSlice z)) ∧
      (ellipsoidQuadForm M x = M.R ^ 2 →
        ellipsoidSolder M.R M.L x ^ 1 *
            IsDrazinInverse.complementaryProjection
              (ellipsoidSolder M.R M.L x) (ellipsoidDrazinInv M x) = 0 ∧
          IsDrazinInverse.complementaryProjection
              (ellipsoidSolder M.R M.L x) (ellipsoidDrazinInv M x) *
            ellipsoidSolder M.R M.L x ^ 1 = 0) := by
  dsimp only
  let Q13 : QuadraticForm ℝ Minkowski13 := Q55.comp minkowskiSlice
  let z : Minkowski13 := ellipsoidMinkowski13 M.R M.L x
  have hQ13 : Q13 z = M.R ^ 2 - ellipsoidQuadForm M x := by
    change Q55 (minkowskiSlice (ellipsoidMinkowski13 M.R M.L x)) = _
    rw [Q55_minkowskiSlice]
    unfold ellipsoidMinkowski13
    rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, pow_two]
  have hz_ne : z ≠ 0 := by
    intro h0
    have ht : z.1 = 0 := congrArg Prod.fst h0
    exact M.hR.ne' ht
  have hmz_ne : minkowskiSlice z ≠ 0 := by
    intro h0
    exact hz_ne (minkowskiSlice_injective (by simpa using h0))
  have hAlg13 : ellipsoidQuadForm M x = M.R ^ 2 ↔ AlgebraicNullCone Q13 z := by
    unfold AlgebraicNullCone
    rw [hQ13, sub_eq_zero, eq_comm]
  have hMass13 : ellipsoidQuadForm M x = M.R ^ 2 ↔ MasslessVector Q13 z := by
    rw [hAlg13]
    exact ⟨fun h => ⟨hz_ne, h⟩, fun h => h.2⟩
  have hAlg55 : ellipsoidQuadForm M x = M.R ^ 2 ↔ AlgebraicNullCone Q55 (minkowskiSlice z) :=
    hAlg13
  have hMass55 : ellipsoidQuadForm M x = M.R ^ 2 ↔ MasslessVector Q55 (minkowskiSlice z) := by
    rw [hAlg55]
    exact ⟨fun h => ⟨hmz_ne, h⟩, fun h => h.2⟩
  refine ⟨hAlg13, hMass13, hAlg55, hMass55, fun hshell => ?_⟩
  exact drazin_power_annihilates_defect_lane (ellipsoid_is_drazin_inverse_index_one M x hshell)

/-! ## 3. Off-Diagonal Peirce Nilpotent Condensate, Vortex Mass `m² = 4V`, & Order-6 Clock -/

private theorem peirce_raise_apply
    (π : Spinor2) (i j : Fin 2) :
    ellipsoidPeirceRaise π i j = kramersDualSpinor π i * star (π j) := rfl

private theorem peirce_raise_anticommutator_eq_one
    (π : Spinor2) (hunit : star π ⬝ᵥ π = 1) :
    let u := ellipsoidPeirceRaise π
    u * uᴴ + uᴴ * u = 1 := by
  dsimp only
  have hnorm : star (π 0) * π 0 + star (π 1) * π 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hunit
  have hnorm_sq : (star (π 0) * π 0 + star (π 1) * π 1) ^ 2 = 1 := by
    rw [hnorm]; norm_num
  have hd0 : kramersDualSpinor π 0 = star (π 1) := rfl
  have hd1 : kramersDualSpinor π 1 = -star (π 0) := rfl
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_two, peirce_raise_apply, hd0, hd1,
      star_mul, star_neg, star_star]
  · simp only [↓reduceIte]; linear_combination hnorm_sq
  · simp only [Fin.reduceEq, ↓reduceIte]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; ring
  · simp only [↓reduceIte]; linear_combination hnorm_sq

private theorem peirce_raise_sq_eq_zero (π : Spinor2) :
    ellipsoidPeirceRaise π * ellipsoidPeirceRaise π = 0 := by
  have hd0 : kramersDualSpinor π 0 = star (π 1) := rfl
  have hd1 : kramersDualSpinor π 1 = -star (π 0) := rfl
  ext i j
  revert i j
  simp only [Fin.forall_fin_two]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    (simp only [Matrix.mul_apply, Matrix.zero_apply, Fin.sum_univ_two,
      peirce_raise_apply, hd0, hd1]; ring)

theorem kramers_dual_rank1_core_null_identity
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2)
    (π : Spinor2) (hker : ellipsoidSolder M.R M.L x *ᵥ π = 0)
    (hunit : star π ⬝ᵥ π = 1) :
    let u := ellipsoidPeirceRaise π
    u * u = 0 ∧
      uᴴ * uᴴ = 0 ∧
      u * uᴴ = ellipsoidCoreProj M x ∧
      uᴴ * u = ellipsoidNullShellProj M x ∧
      InfoGeometry.Algebra.IsotropicCyclotomicGalois.anticommutator u uᴴ = 1 := by
  dsimp only
  let u := ellipsoidPeirceRaise π
  let E_C := ellipsoidCoreProj M x
  let E_N := ellipsoidNullShellProj M x
  let piDual := kramersDualSpinor π
  have hu2 : u * u = 0 := peirce_raise_sq_eq_zero π
  have huH2 : uᴴ * uᴴ = 0 := by
    calc
      uᴴ * uᴴ = (u * u)ᴴ := (Matrix.conjTranspose_mul u u).symm
      _ = 0ᴴ := by rw [hu2]
      _ = 0 := Matrix.conjTranspose_zero
  have hanti : InfoGeometry.Algebra.IsotropicCyclotomicGalois.anticommutator u uᴴ = 1 := by
    unfold InfoGeometry.Algebra.IsotropicCyclotomicGalois.anticommutator
    exact peirce_raise_anticommutator_eq_one π hunit
  have hnorm : star (π 0) * π 0 + star (π 1) * π 1 = 1 := by
    simpa [dotProduct, Fin.sum_univ_two] using hunit
  have hd0 : kramersDualSpinor π 0 = star (π 1) := rfl
  have hd1 : kramersDualSpinor π 1 = -star (π 0) := rfl
  have huH_eq : uᴴ = Matrix.vecMulVec π (star piDual) := by
    ext i j
    revert i j
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [u, piDual, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, peirce_raise_apply, hd0, hd1, star_mul, star_neg, star_star, mul_comm]
  have huuH_eq : u * uᴴ = Matrix.vecMulVec piDual (star piDual) := by
    rw [huH_eq]
    ext i j
    revert i j
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [u, piDual, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
        Pi.star_apply, peirce_raise_apply, hd0, hd1, star_neg, star_star]
    · linear_combination (congrArg (fun z : ℂ => star (π 1) * z * π 1) hnorm)
    · linear_combination (congrArg (fun z : ℂ => -(star (π 1) * z * π 0)) hnorm)
    · linear_combination (congrArg (fun z : ℂ => -(star (π 0) * z * π 1)) hnorm)
    · linear_combination (congrArg (fun z : ℂ => star (π 0) * z * π 0) hnorm)
  have huHu_eq : uᴴ * u = Matrix.vecMulVec π (star π) := by
    rw [huH_eq]
    ext i j
    revert i j
    simp only [Fin.forall_fin_two]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [u, piDual, Matrix.mul_apply, Matrix.vecMulVec_apply, Fin.sum_univ_two,
        Pi.star_apply, peirce_raise_apply, hd0, hd1, star_neg, star_star]
    · linear_combination (congrArg (fun z : ℂ => π 0 * z * star (π 0)) hnorm)
    · linear_combination (congrArg (fun z : ℂ => π 0 * z * star (π 1)) hnorm)
    · linear_combination (congrArg (fun z : ℂ => π 1 * z * star (π 0)) hnorm)
    · linear_combination (congrArg (fun z : ℂ => π 1 * z * star (π 1)) hnorm)
  have hEC_ker : E_C *ᵥ π = 0 := by
    dsimp [E_C, ellipsoidCoreProj]
    rw [Matrix.smul_mulVec, hker, smul_zero]
  have hEC_herm : E_Cᴴ = E_C := by
    have hst := (ellipsoid_drazin_projectors_and_null_condensate M x hshell).2.2.1
    have hEC_eq : E_C = 1 - E_N := by
      dsimp [E_N, ellipsoidNullShellProj]
      abel
    rw [hEC_eq]
    change (1 - E_N)ᴴ = 1 - E_N
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    exact congrArg (1 - ·) hst
  have hEC_mul_uHu : E_C * (uᴴ * u) = 0 := by
    rw [huHu_eq]
    ext i j
    have hi : (E_C *ᵥ π) i = 0 := congrFun hEC_ker i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hi
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.zero_apply, Fin.sum_univ_two]
    linear_combination (star (π j)) * hi
  have hEC_eq_right : E_C = E_C * (u * uᴴ) := by
    calc
      E_C = E_C * 1 := (Matrix.mul_one E_C).symm
      _ = E_C * (u * uᴴ + uᴴ * u) := by rw [← hanti]; rfl
      _ = E_C * (u * uᴴ) + E_C * (uᴴ * u) := by rw [mul_add]
      _ = E_C * (u * uᴴ) := by rw [hEC_mul_uHu, add_zero]
  have hEC_trace : E_C.trace = 1 := by
    dsimp [E_C, ellipsoidCoreProj, ellipsoidSolder, ellipsoidVec4]
    rw [solder_explicit, Matrix.trace_smul, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    have hR_ne : (M.R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.hR.ne'
    field_simp [hR_ne]
    ring
  have hpi_tilde_orth : star π ⬝ᵥ (E_C *ᵥ piDual) = 0 := by
    have h1 : (E_Cᴴ *ᵥ π) = 0 := by rw [hEC_herm]; exact hEC_ker
    have hdot : star (E_Cᴴ *ᵥ π) ⬝ᵥ piDual = 0 := by rw [h1, star_zero, zero_dotProduct]
    have hconj_eq : star (E_Cᴴ *ᵥ π) ⬝ᵥ piDual = star π ⬝ᵥ (E_C *ᵥ piDual) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply,
        Matrix.conjTranspose_apply, star_add, star_mul', star_star]
      ring
    rw [← hconj_eq]
    exact hdot
  have hEC_tilde_self : E_C *ᵥ piDual = (star piDual ⬝ᵥ (E_C *ᵥ piDual)) • piDual := by
    have hid : (u * uᴴ + uᴴ * u) *ᵥ (E_C *ᵥ piDual) = E_C *ᵥ piDual := by
      change InfoGeometry.Algebra.IsotropicCyclotomicGalois.anticommutator u uᴴ *ᵥ
        (E_C *ᵥ piDual) = E_C *ᵥ piDual
      rw [hanti, Matrix.one_mulVec]
    rw [Matrix.add_mulVec, huuH_eq, huHu_eq] at hid
    have hpart1 :
        Matrix.vecMulVec piDual (star piDual) *ᵥ (E_C *ᵥ piDual) =
          (star piDual ⬝ᵥ (E_C *ᵥ piDual)) • piDual := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      ring
    have hpart2 :
        Matrix.vecMulVec π (star π) *ᵥ (E_C *ᵥ piDual) =
          (star π ⬝ᵥ (E_C *ᵥ piDual)) • π := by
      ext i
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_two,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hpart1, hpart2, hpi_tilde_orth, zero_smul, add_zero] at hid
    exact hid.symm
  have hcoeff_one : star piDual ⬝ᵥ (E_C *ᵥ piDual) = 1 := by
    have htr : (E_C * (u * uᴴ)).trace = star piDual ⬝ᵥ (E_C *ᵥ piDual) := by
      rw [huuH_eq]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.star_apply]
      ring
    rw [← hEC_eq_right, hEC_trace] at htr
    exact htr.symm
  have hEC_tilde_fix : E_C *ᵥ piDual = piDual := by
    rw [hEC_tilde_self, hcoeff_one, one_smul]
  have huuH_eq_EC : u * uᴴ = E_C := by
    rw [hEC_eq_right, huuH_eq]
    ext i j
    have hi : (E_C *ᵥ piDual) i = piDual i := congrFun hEC_tilde_fix i
    have hmul :
        (E_C * Matrix.vecMulVec piDual (star piDual)) i j =
          (E_C *ᵥ piDual) i * star (piDual j) := by
      simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      ring
    rw [hmul, hi]
    rfl
  have huHu_eq_EN : uᴴ * u = E_N := by
    have hsum : u * uᴴ + uᴴ * u = 1 := hanti
    rw [huuH_eq_EC] at hsum
    calc
      uᴴ * u = 1 - E_C := eq_sub_of_add_eq' hsum
      _ = E_N := rfl
  exact ⟨hu2, huH2, huuH_eq_EC, huHu_eq_EN, hanti⟩

theorem ellipsoid_boundary_vortex_mass_and_cyclotomic_clock
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2)
    (π : Spinor2) (hker : ellipsoidSolder M.R M.L x *ᵥ π = 0)
    (hunit : star π ⬝ᵥ π = 1) :
    let P := ellipsoidCoreProj M x
    let u := ellipsoidPeirceRaise π
    let v := (ellipsoidPeirceRaise π)ᴴ
    let hu2 : u * u = 0 := (kramers_dual_rank1_core_null_identity M x hshell π hker hunit).1
    let hv2 : v * v = 0 := (kramers_dual_rank1_core_null_identity M x hshell π hker hunit).2.1
    P * P = P ∧
      opVortexMassSq P u v = (4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      opHiggsMassOperator P u v (opAxial P u v) = -((4 : ℤ) • opAxial P u v) ∧
      opCyclotomicPhi12 (opAxial P u v) = (3 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (bruhatUnit u v hu2 hv2) ^ 6 = 1 ∧
      cyclo6 (bruhat u v) = 0 := by
  dsimp only
  let P := ellipsoidCoreProj M x
  let u := ellipsoidPeirceRaise π
  let v := uᴴ
  have hkram := kramers_dual_rank1_core_null_identity M x hshell π hker hunit
  have hu2 : u * u = 0 := hkram.1
  have hv2 : v * v = 0 := hkram.2.1
  have huv : u * v = P := hkram.2.2.1
  have hvu : v * u = ellipsoidNullShellProj M x := hkram.2.2.2.1
  have hanti : InfoGeometry.Algebra.IsotropicCyclotomicGalois.anticommutator u v = 1 :=
    hkram.2.2.2.2
  have hdrazin := ellipsoid_drazin_projectors_and_null_condensate M x hshell
  have hP : P * P = P := by
    change ellipsoidCoreProj M x * ellipsoidCoreProj M x = ellipsoidCoreProj M x
    rw [← hdrazin.1]
    exact IsDrazinInverse.projection_is_idempotent (ellipsoid_is_drazin_inverse_index_one M x hshell)
  have h1P : 1 - P = v * u := by
    rw [hvu]
    rfl
  have hconePlus : conePlus P u = u := by
    have huv_sum : u * v = 1 - v * u := eq_sub_of_add_eq hanti
    unfold conePlus
    rw [h1P, ← huv, huv_sum]
    calc
      (1 - v * u) * u * (v * u) = (u - v * (u * u)) * (v * u) := by noncomm_ring
      _ = u * (v * u) := by rw [hu2, mul_zero, sub_zero]
      _ = u * (1 - u * v) := by rw [← h1P, huv]
      _ = u - (u * u) * v := by noncomm_ring
      _ = u := by rw [hu2, zero_mul, sub_zero]
  have hconeMinus : coneMinus P v = v := by
    have huv_sum : u * v = 1 - v * u := eq_sub_of_add_eq hanti
    unfold coneMinus
    rw [h1P, ← huv]
    calc
      (v * u) * v * (u * v) = (v * u) * (v * (1 - v * u)) := by rw [huv_sum]; simp only [mul_assoc]
      _ = (v * u) * (v - (v * v) * u) := by noncomm_ring
      _ = (v * u) * v := by rw [hv2, zero_mul, sub_zero]
      _ = (1 - u * v) * v := by rw [← h1P, huv]
      _ = v - u * (v * v) := by noncomm_ring
      _ = v := by rw [hv2, mul_zero, sub_zero]
  have hgenV : genV P u v = 1 := by
    change InfoGeometry.OperatorAlgebra.PeirceSpine.anticomm (conePlus P u) (coneMinus P v) = 1
    rw [hconePlus, hconeMinus]
    exact hanti
  have hVortex : opVortexMassSq P u v = (4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    change (4 : ℤ) • genV P u v = _
    rw [hgenV]
  have hLift := mexican_hat_ihhs_coupling_to_mass_lift hP u v 0 0 1
  have hHiggs : opHiggsMassOperator P u v (opAxial P u v) = -((4 : ℤ) • opAxial P u v) := by
    rw [hLift.2.2.1, hVortex, smul_mul_assoc, one_mul]
  have hPhi12 : opCyclotomicPhi12 (opAxial P u v) = (3 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [cyclotomic_phi12_on_axial hP u v]
    change genV P u v ^ 2 + genV P u v + 1 = 3
    rw [hgenV]
    norm_num
  have hBruhat := bruhatUnit_sixth_power_on_shell u v hu2 hv2 hanti
  exact ⟨hP, hVortex, hHiggs, hPhi12, hBruhat.1, hBruhat.2⟩

theorem ellipsoid_conformal_projective_condensate_vev
    (M : DikinMetricWhitening) (f : CantorBoundary → ℂ) :
    ∃ vac : ProjectiveCondensate ℝ,
      vac.VarX = M.R ^ 2 ∧
      vac.I_F = 4 * vac.VarP ∧
      (∃ v : ℝ, v > 0 ∧ (1 / 8 : ℝ) * vac.I_F = v) ∧
      UHF_boundary_op (UHF_boundary_op f) = 0 := by
  have hR2_pos : 0 < M.R ^ 2 := sq_pos_of_pos M.hR
  let u0 : InfoGeometry.Canonical.VelocityField ℝ := 0
  have hdiv : InfoGeometry.Canonical.IsDivergenceFree u0 := by
    unfold InfoGeometry.Canonical.IsDivergenceFree
    simp [u0]
  let vac : ProjectiveCondensate ℝ :=
    { fluid := ⟨u0, M.R ^ 2, 0, hR2_pos⟩
      h_div := hdiv
      VarX := M.R ^ 2
      VarX_pos := hR2_pos
      VarP := (4 * M.R ^ 2)⁻¹
      I_F := (M.R ^ 2)⁻¹
      I_F_pos := inv_pos.mpr hR2_pos
      cramer_rao_saturation := mul_inv_cancel₀ hR2_pos.ne'
      heisenberg_saturation := by
        have hR : M.R ≠ 0 := M.hR.ne'
        field_simp [hR] }
  refine ⟨vac, rfl, condensate_fisher_stabilization vac,
    condensate_acquires_VEV vac, nilpotent_radical_generator f⟩

/-! ## 4. Parafermionic 4-Vectors (Split-Zorn & Braided `Z_k` Parafermions) -/

theorem ellipsoid_split_zorn_twin_state_null_iff
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    let p := ellipsoidFourVector M x
    zornNorm (FourVector.twinStateZorn p p) = M.R ^ 2 - ellipsoidQuadForm M x ∧
      (ellipsoidQuadForm M x = M.R ^ 2 ↔ FourVector.IsNull p) ∧
      (FourVector.IsNull p ↔ zornNorm (FourVector.twinStateZorn p p) = 0) := by
  dsimp only
  let p := ellipsoidFourVector M x
  have hnorm : zornNorm (FourVector.twinStateZorn p p) = M.R ^ 2 - ellipsoidQuadForm M x := by
    rw [FourVector.twinStateZorn_diagonal_norm, FourVector.minkowskiNorm]
    dsimp [p, ellipsoidFourVector]
    rw [ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
    ring
  refine ⟨hnorm, ?_, (FourVector.twinStateZorn_isNull_iff p).symm⟩
  rw [← FourVector.twinStateZorn_isNull_iff p, hnorm, sub_eq_zero, eq_comm]

theorem ellipsoid_split_zorn_andreev_anticomm
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ) :
    let u := M.L *ᵥ x
    upperZorn u * lowerZorn u + lowerZorn u * upperZorn u =
        ellipsoidQuadForm M x • (InfoGeometry.Algebra.ZornMatrix.I : Carrier) ∧
      upperZorn u * upperZorn u = 0 ∧
      lowerZorn u * lowerZorn u = 0 ∧
      (ellipsoidQuadForm M x = M.R ^ 2 →
        upperZorn u * lowerZorn u + lowerZorn u * upperZorn u =
          M.R ^ 2 • (InfoGeometry.Algebra.ZornMatrix.I : Carrier)) := by
  dsimp only
  let u := M.L *ᵥ x
  have hpair : chiralPairing u u = ellipsoidQuadForm M x := by
    rw [chiralPairing_formula, ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct,
      Fin.sum_univ_three]
  have hanti :
      upperZorn u * lowerZorn u + lowerZorn u * upperZorn u =
        ellipsoidQuadForm M x • (InfoGeometry.Algebra.ZornMatrix.I : Carrier) := by
    rw [FourVector.andreev_reflection_upper_lower, FourVector.andreev_reflection_lower_upper,
      hpair]
    apply InfoGeometry.Algebra.ZornMatrix.ext
    · simp [E11, E22, InfoGeometry.Algebra.ZornMatrix.I]
    · funext i
      fin_cases i <;> simp [E11, E22, InfoGeometry.Algebra.ZornMatrix.I,
        InfoGeometry.Algebra.Vec3.add, InfoGeometry.Algebra.Vec3.smul]
    · funext i
      fin_cases i <;> simp [E11, E22, InfoGeometry.Algebra.ZornMatrix.I,
        InfoGeometry.Algebra.Vec3.add, InfoGeometry.Algebra.Vec3.smul]
    · simp [E11, E22, InfoGeometry.Algebra.ZornMatrix.I]
  refine ⟨hanti, FourVector.upperZorn_sq u, FourVector.lowerZorn_sq u, fun hshell => ?_⟩
  rw [hanti, hshell]

theorem ellipsoid_parafermion_four_vector_dirac_nilpotent
    {A : Type*} [Ring A] [Algebra ℝ A]
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (γ : Fin 4 → A)
    (hγ : ∀ μ ν : Fin 4, μ < ν → γ ν * γ μ = (-1 : ℝ) • (γ μ * γ ν))
    (hγ0 : γ 0 ^ 2 = 1)
    (hγ1 : γ 1 ^ 2 = -1)
    (hγ2 : γ 2 ^ 2 = -1)
    (hγ3 : γ 3 ^ 2 = -1) :
    (M.R • γ 0 + (M.L *ᵥ x) 0 • γ 1 + (M.L *ᵥ x) 1 • γ 2 + (M.L *ᵥ x) 2 • γ 3) ^ 2 =
        (M.R ^ 2 - ellipsoidQuadForm M x) • (1 : A) ∧
      (ellipsoidQuadForm M x = M.R ^ 2 →
        (M.R • γ 0 + (M.L *ᵥ x) 0 • γ 1 + (M.L *ᵥ x) 1 • γ 2 + (M.L *ᵥ x) 2 • γ 3) ^ 2 = 0) := by
  have hζ : IsPrimitiveRoot (-1 : ℝ) 2 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by norm_num, fun l hl => ?_⟩
    rcases Nat.even_or_odd l with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k, by ring⟩
    · exfalso
      have hneg : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
      rw [hneg] at hl
      norm_num at hl
  let η : Fin 4 → ℝ := ![1, -1, -1, -1]
  have hpow : ∀ μ : Fin 4, γ μ ^ 2 = η μ • (1 : A) := by
    intro μ
    fin_cases μ
    · simp [η, hγ0]
    · simp [η, hγ1]
    · simp [η, hγ2]
    · simp [η, hγ3]
  let x4 : Fin 4 → ℝ := ![M.R, (M.L *ᵥ x) 0, (M.L *ᵥ x) 1, (M.L *ᵥ x) 2]
  have hpf := InfoGeometry.Synthesis.SingularShellParafermionSynthesis.parafermion_four_vector_pow
    hζ (by norm_num : 1 ≤ 2) γ hγ η hpow x4
  have hLHS :
      (∑ μ : Fin 4, x4 μ • γ μ) =
        M.R • γ 0 + (M.L *ᵥ x) 0 • γ 1 + (M.L *ᵥ x) 1 • γ 2 + (M.L *ᵥ x) 2 • γ 3 := by
    rw [Fin.sum_univ_four]
    simp [x4, add_assoc]
  have hRHS :
      (∑ μ : Fin 4, η μ * (x4 μ) ^ 2) = M.R ^ 2 - ellipsoidQuadForm M x := by
    rw [Fin.sum_univ_four, ellipsoid_quad_form_eq_whitened_norm_sq, dotProduct, Fin.sum_univ_three]
    simp only [η, x4, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
    ring
  rw [hLHS, hRHS] at hpf
  refine ⟨hpf, fun hshell => ?_⟩
  rw [hpf, hshell, sub_self, zero_smul]

theorem ellipsoid_parafermion_four_vector_general_k
    {R A : Type*} [CommRing R] [IsDomain R] [Algebra ℝ R] [Ring A] [Algebra R A]
    {ζ : R} {k : ℕ} (hζ : IsPrimitiveRoot ζ k) (hk : 1 ≤ k)
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (γ : Fin 4 → A)
    (hγ : ∀ μ ν : Fin 4, μ < ν → γ ν * γ μ = ζ • (γ μ * γ ν))
    (η : Fin 4 → R) (hpow : ∀ μ : Fin 4, (γ μ) ^ k = (η μ) • (1 : A)) :
    let x4 : Fin 4 → R :=
      ![algebraMap ℝ R M.R, algebraMap ℝ R ((M.L *ᵥ x) 0),
        algebraMap ℝ R ((M.L *ᵥ x) 1), algebraMap ℝ R ((M.L *ᵥ x) 2)]
    (∑ μ : Fin 4, x4 μ • γ μ) ^ k = (∑ μ : Fin 4, η μ * (x4 μ) ^ k) • (1 : A) := by
  dsimp only
  exact InfoGeometry.Synthesis.SingularShellParafermionSynthesis.parafermion_four_vector_pow
    hζ hk γ hγ η hpow _

/-! ## 5. Master Unification Theorem -/

theorem ellipsoid_klein_twistor_drazin_parafermion_master
    (M : DikinMetricWhitening) (x : Fin 3 → ℝ)
    (hshell : ellipsoidQuadForm M x = M.R ^ 2)
    (π : Spinor2) (hker : ellipsoidSolder M.R M.L x *ᵥ π = 0)
    (hunit : star π ⬝ᵥ π = 1) :
    let X := ellipsoidSolder M.R M.L x
    let D := ellipsoidDrazinInv M x
    let P := ellipsoidCoreProj M x
    let E_N := ellipsoidNullShellProj M x
    let u := ellipsoidPeirceRaise π
    let v := uᴴ
    let p := ellipsoidFourVector M x
    kleinQ (ellipsoidPlucker M.R M.L x) = 0 ∧
      (ellipsoidPlucker M.R M.L x).p01 = 0 ∧
      incidencePlane X ⊓ incidencePlane 0 ≠ ⊥ ∧
      IsDrazinInverse X D 1 ∧
      E_N * E_N = E_N ∧
      X * E_N = 0 ∧
      (((0 : Spinor2), π) ∈ incidencePlane X ⊓ incidencePlane 0 ↔ E_N *ᵥ π = π) ∧
      opVortexMassSq P u v = (4 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (bruhatUnit u v
          (kramers_dual_rank1_core_null_identity M x hshell π hker hunit).1
          (kramers_dual_rank1_core_null_identity M x hshell π hker hunit).2.1) ^ 6 = 1 ∧
      zornNorm (FourVector.twinStateZorn p p) = 0 ∧
      FourVector.IsNull p := by
  dsimp only
  have hklein := ellipsoid_plucker_on_klein M x
  have hp01 := (ellipsoid_shell_iff_klein_p01_zero M x).mp hshell
  have hinc := (ellipsoid_shell_iff_incidence_origin M x).mp hshell
  have hD := ellipsoid_is_drazin_inverse_index_one M x hshell
  have hdrazin := ellipsoid_drazin_projectors_and_null_condensate M x hshell
  have hpen := (ellipsoid_penrose_incidence_iff_drazin_null_shell M x hshell π).2
  have hvortex := ellipsoid_boundary_vortex_mass_and_cyclotomic_clock M x hshell π hker hunit
  have hzorn := ellipsoid_split_zorn_twin_state_null_iff M x
  have hnull : FourVector.IsNull (ellipsoidFourVector M x) := hzorn.2.1.mp hshell
  have hznorm :
      zornNorm (FourVector.twinStateZorn (ellipsoidFourVector M x) (ellipsoidFourVector M x)) = 0 :=
    hzorn.2.2.mp hnull
  exact ⟨hklein, hp01, hinc, hD, hdrazin.2.2.2.1, hdrazin.2.2.2.2.2.2.1,
    hpen, hvortex.2.1, hvortex.2.2.2.2.1, hznorm, hnull⟩

/-! ## 6. Trap T16 Matrix Non-Commutativity Witnesses -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2c_drazin_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  mat2c_noncomm_witness

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2r_drazin_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  InfoGeometry.Synthesis.SingularShellParafermionSynthesis.mat2_real_noncomm_witness

/-- Closed T16 non-commutativity witness for `Matrix (Fin 3) (Fin 3) ℝ`. -/
theorem mat3r_drazin_noncomm_witness :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℝ, A * B ≠ B * A :=
  mat3r_noncomm_witness

end InfoGeometry.Synthesis.EllipsoidKleinDrazinParafermionBridge
