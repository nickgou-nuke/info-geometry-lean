/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Categorical.ChiralBraidDouble
import InfoGeometry.Categorical.FibonacciBraidedCategory
import InfoGeometry.Canonical.RelativeDeterminantScatteringSocket
import InfoGeometry.OperatorAlgebra.PeirceSpine.Tetraktys
import InfoGeometry.OperatorAlgebra.PeirceSpine.GravitoElectromagneticBridge

/-!
# Upstream Sync Bridge for `AnalyticOntologyTaxonomyPhylogenesisPosetAudit`

Provides the `src/`-present categorical, scattering-determinant, GEM, and Peirce-seam
theorems in their original namespaces without modifying heavily-imported built upstream files.
-/

namespace InfoGeometry.Categorical.ChiralBraidDouble

open CategoryTheory
open CategoryTheory.MonoidalCategory

section Braided

variable {C : Type*} [Category C] [MonoidalCategory C] [BraidedCategory C]

def doubleBraidingMonodromy (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  positiveCrossing X Y ≫ positiveCrossing Y X

def doubleBraidingMonodromyInv (X Y : C) : X ⊗ Y ⟶ X ⊗ Y :=
  negativeCrossing Y X ≫ negativeCrossing X Y

@[simp] theorem doubleBraidingMonodromy_comp_inv (X Y : C) :
    doubleBraidingMonodromy X Y ≫ doubleBraidingMonodromyInv X Y = 𝟙 (X ⊗ Y) := by
  dsimp [doubleBraidingMonodromy, doubleBraidingMonodromyInv]
  rw [Category.assoc, ← Category.assoc (positiveCrossing Y X),
    positiveCrossing_comp_negativeCrossing Y X, Category.id_comp,
    positiveCrossing_comp_negativeCrossing X Y]

@[simp] theorem doubleBraidingMonodromyInv_comp (X Y : C) :
    doubleBraidingMonodromyInv X Y ≫ doubleBraidingMonodromy X Y = 𝟙 (X ⊗ Y) := by
  dsimp [doubleBraidingMonodromy, doubleBraidingMonodromyInv]
  rw [Category.assoc, ← Category.assoc (negativeCrossing X Y),
    negativeCrossing_comp_positiveCrossing X Y, Category.id_comp,
    negativeCrossing_comp_positiveCrossing Y X]

theorem doubleBraidingMonodromy_naturality
    {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ X₂) (g : Y₁ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ doubleBraidingMonodromy X₂ Y₂ =
      doubleBraidingMonodromy X₁ Y₁ ≫ (f ⊗ₘ g) := by
  dsimp [doubleBraidingMonodromy, positiveCrossing]
  rw [← Category.assoc, BraidedCategory.braiding_naturality,
    Category.assoc, BraidedCategory.braiding_naturality, Category.assoc]

@[simp] theorem doubleBraidingMonodromy_eq_id_of_symmetric
    {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D] (X Y : D) :
    doubleBraidingMonodromy X Y = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry X Y

def IsBalancedTwist (twist : ∀ X : C, X ≅ X) : Prop :=
  (∀ {X Y : C} (f : X ⟶ Y), f ≫ (twist Y).hom = (twist X).hom ≫ f) ∧
  (twist (𝟙_ C)).hom = 𝟙 (𝟙_ C) ∧
  (∀ (X Y : C),
    (twist (X ⊗ Y)).hom =
      ((twist X).hom ⊗ₘ (twist Y).hom) ≫ doubleBraidingMonodromy X Y)

namespace BalancedCategory

theorem inv_tensor_twist_comp_twist_eq_doubleBraidingMonodromy
    {twist : ∀ X : C, X ≅ X} (hBal : IsBalancedTwist twist) (X Y : C) :
    ((twist X).inv ⊗ₘ (twist Y).inv) ≫ (twist (X ⊗ Y)).hom =
      doubleBraidingMonodromy X Y := by
  simp [hBal.2.2 X Y]

theorem isBalancedTwist_refl_of_symmetric
    {D : Type*} [Category D] [MonoidalCategory D] [SymmetricCategory D] :
    IsBalancedTwist (fun X : D => Iso.refl X) := by
  refine ⟨fun f => by simp, rfl, fun X Y => ?_⟩
  simp [doubleBraidingMonodromy_eq_id_of_symmetric]

end BalancedCategory

end Braided

end InfoGeometry.Categorical.ChiralBraidDouble

namespace InfoGeometry.Categorical.FibonacciBraidedCategory

open InfoGeometry.Categorical.FibonacciHomSpace

noncomputable def fibRibbonTwist (θ_tau : ℂˣ) (X : FibCat) : FibHom X X where
  unit_comp := 1
  tau_comp := (θ_tau : ℂ) • 1

noncomputable def fibRibbonTwistInv (θ_tau : ℂˣ) (X : FibCat) : FibHom X X where
  unit_comp := 1
  tau_comp := ((θ_tau⁻¹ : ℂˣ) : ℂ) • 1

@[simp] theorem fibRibbonTwist_comp_inv (θ_tau : ℂˣ) (X : FibCat) :
    FibHom.comp (fibRibbonTwist θ_tau X) (fibRibbonTwistInv θ_tau X) = FibHom.id X := by
  ext : 1
  · simp [fibRibbonTwist, fibRibbonTwistInv, FibHom.comp, FibHom.id]
  · simp [fibRibbonTwist, fibRibbonTwistInv, FibHom.comp, FibHom.id, smul_smul]

@[simp] theorem fibRibbonTwistInv_comp (θ_tau : ℂˣ) (X : FibCat) :
    FibHom.comp (fibRibbonTwistInv θ_tau X) (fibRibbonTwist θ_tau X) = FibHom.id X := by
  ext : 1
  · simp [fibRibbonTwist, fibRibbonTwistInv, FibHom.comp, FibHom.id]
  · simp [fibRibbonTwist, fibRibbonTwistInv, FibHom.comp, FibHom.id, smul_smul]

theorem fibRibbonTwist_naturality (θ_tau : ℂˣ) {X Y : FibCat} (f : FibHom X Y) :
    FibHom.comp f (fibRibbonTwist θ_tau Y) =
      FibHom.comp (fibRibbonTwist θ_tau X) f := by
  ext : 1
  · simp [fibRibbonTwist, FibHom.comp]
  · simp [fibRibbonTwist, FibHom.comp, Matrix.mul_smul, Matrix.smul_mul]

theorem fibRibbonTwist_unit (θ_tau : ℂˣ) :
    fibRibbonTwist θ_tau fibTensorUnit = FibHom.id fibTensorUnit := by
  ext i j
  · rfl
  · exact Fin.elim0 (Fin.cast fibTensorUnit_apply_tau i)

end InfoGeometry.Categorical.FibonacciBraidedCategory

namespace InfoGeometry.Canonical.RelativeDeterminantScatteringSocket

section FiniteMatrixRelativeDeterminant

variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixCayleyScattering (H : Matrix n n ℂ) (R : ℂ → Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  finiteCayleyMatrix H R z

theorem birman_krein_cayley_scattering_det_identity
    (H : Matrix n n ℂ) (R : ℂ → Matrix n n ℂ) (z : ℂ)
    (hR_left : R z * (H - z • (1 : Matrix n n ℂ)) = 1) :
    Matrix.det (matrixCayleyScattering H R z) *
      Matrix.det (H - z • (1 : Matrix n n ℂ)) =
      Matrix.det (H + z • (1 : Matrix n n ℂ)) :=
  finite_cayley_matrix_determinant_factorization H R z hR_left

end FiniteMatrixRelativeDeterminant

end InfoGeometry.Canonical.RelativeDeterminantScatteringSocket

namespace InfoGeometry.OperatorAlgebra.PeirceSpine

section AuditSyncPeirce

variable {B : Type*} [Ring B]

theorem gemDressedTorsion_eq {P : B} (hP : P * P = P) (A C : B) :
    comm (P + genSig P A C) (genPhi P A C) = (1 + (2 : ℤ) • genV P A C) * genJ P A C := by
  have h : comm (P + genSig P A C) (genPhi P A C) =
      genJ P A C + (2 : ℤ) • (genV P A C * genJ P A C) := by
    peirce_nf hP
  rw [h, two_zsmul, two_zsmul]
  noncomm_ring

theorem gemMachPrinciple {P : B} (hP : P * P = P) (A C X : B)
    (hV : genV P A C = 0) :
    comm (genSig P A C) X = 0 := by
  have hSigV : genSig P A C = invS P * genV P A C := by peirce_nf hP
  rw [hSigV, hV, mul_zero]
  unfold comm
  noncomm_ring

private theorem orthogonal_idempotent_difference_is_tripotent_local
    {Pplus Pminus : B}
    (hplus : Pplus * Pplus = Pplus)
    (hminus : Pminus * Pminus = Pminus)
    (horth₁ : Pplus * Pminus = 0)
    (horth₂ : Pminus * Pplus = 0) :
    (Pplus - Pminus) * (Pplus - Pminus) * (Pplus - Pminus) =
      Pplus - Pminus := by
  have hSq : (Pplus - Pminus) * (Pplus - Pminus) = Pplus + Pminus := by
    calc
      (Pplus - Pminus) * (Pplus - Pminus) =
          Pplus * Pplus - Pplus * Pminus - Pminus * Pplus + Pminus * Pminus := by
        noncomm_ring
      _ = Pplus + Pminus := by
        rw [hplus, horth₁, horth₂, hminus]
        noncomm_ring
  calc
    (Pplus - Pminus) * (Pplus - Pminus) * (Pplus - Pminus) =
        (Pplus + Pminus) * (Pplus - Pminus) := by rw [hSq]
    _ = Pplus * Pplus - Pplus * Pminus + Pminus * Pplus - Pminus * Pminus := by
      noncomm_ring
    _ = Pplus - Pminus := by
      rw [hplus, horth₁, horth₂, hminus]
      noncomm_ring

private theorem difference_commutator_sandwich_local
    {Pplus Pminus : B}
    (hplus : Pplus * Pplus = Pplus)
    (hminus : Pminus * Pminus = Pminus)
    (horth₁ : Pplus * Pminus = 0)
    (horth₂ : Pminus * Pplus = 0)
    (X : B) :
    (Pplus - Pminus) *
        comm (Pplus - Pminus) X * (Pplus - Pminus) =
      -(Pplus * X * Pminus - Pminus * X * Pplus) -
        (Pplus * X * Pminus - Pminus * X * Pplus) := by
  have hSq : (Pplus - Pminus) * (Pplus - Pminus) = Pplus + Pminus := by
    calc
      (Pplus - Pminus) * (Pplus - Pminus) =
          Pplus * Pplus - Pplus * Pminus - Pminus * Pplus + Pminus * Pminus := by
        noncomm_ring
      _ = Pplus + Pminus := by
        rw [hplus, horth₁, horth₂, hminus]
        noncomm_ring
  calc
    (Pplus - Pminus) * comm (Pplus - Pminus) X * (Pplus - Pminus) =
        ((Pplus - Pminus) * (Pplus - Pminus)) * X * (Pplus - Pminus) -
          (Pplus - Pminus) * X * ((Pplus - Pminus) * (Pplus - Pminus)) := by
      dsimp [comm]
      noncomm_ring
    _ = (Pplus + Pminus) * X * (Pplus - Pminus) -
          (Pplus - Pminus) * X * (Pplus + Pminus) := by
      rw [hSq]
    _ = -(Pplus * X * Pminus - Pminus * X * Pplus) -
          (Pplus * X * Pminus - Pminus * X * Pplus) := by
      noncomm_ring

private theorem tripotent_comm_cubic_defect_local {H : B} (hH : H * (H * H) = H) (X : B) :
    comm H (comm H (comm H X)) - comm H X =
      -((3 : ℤ) • (H * comm H X * H)) := by
  have hH' : H * H * H = H := by rw [mul_assoc, hH]
  dsimp only [comm]
  calc
    H * (H * (H * X - X * H) - (H * X - X * H) * H) -
        (H * (H * X - X * H) - (H * X - X * H) * H) * H - (H * X - X * H) =
      (H * H * H) * X - X * (H * H * H) - (H * X - X * H) -
        (3 : ℤ) • (H * (H * X - X * H) * H) := by noncomm_ring
    _ = H * X - X * H - (H * X - X * H) -
        (3 : ℤ) • (H * (H * X - X * H) * H) := by rw [hH']
    _ = -((3 : ℤ) • (H * (H * X - X * H) * H)) := by noncomm_ring

private theorem tripotent_comm_sq_sandwich_local {H : B} (hH : H * (H * H) = H) (X : B) :
    comm H (comm H (H * comm H X * H)) =
      (4 : ℤ) • (H * comm H X * H) := by
  have hH' : H * H * H = H := by rw [mul_assoc, hH]
  dsimp only [comm]
  calc
    H * (H * (H * (H * X - X * H) * H) - (H * (H * X - X * H) * H) * H) -
        (H * (H * (H * X - X * H) * H) - (H * (H * X - X * H) * H) * H) * H =
      (H * H * H) * (H * X - X * H) * H + H * (H * X - X * H) * (H * H * H) -
        (2 : ℤ) • ((H * H * H) * X * H * H - H * H * X * (H * H * H)) := by noncomm_ring
    _ = H * (H * X - X * H) * H + H * (H * X - X * H) * H -
        (2 : ℤ) • (H * X * H * H - H * H * X * H) := by rw [hH']
    _ = (4 : ℤ) • (H * (H * X - X * H) * H) := by noncomm_ring

theorem seam_M3_three_idempotent_tripotent_charge_and_contact_shell
    {Pplus Pzero Pminus : B}
    (hplus : Pplus * Pplus = Pplus)
    (hminus : Pminus * Pminus = Pminus)
    (horth_pm : Pplus * Pminus = 0)
    (horth_mp : Pminus * Pplus = 0)
    (horth_pz : Pplus * Pzero = 0)
    (horth_zm : Pzero * Pminus = 0)
    (horth_mz : Pminus * Pzero = 0)
    (hsum : Pplus + Pzero + Pminus = 1) (X : B) :
    let H := Pplus - Pminus
    let W := H * comm H X * H
    H * H = Pplus + Pminus ∧
    H * H = 1 - Pzero ∧
    H * (H * H) = H ∧
    W = -((2 : ℤ) • (Pplus * X * Pminus - Pminus * X * Pplus)) ∧
    comm H (comm H W) = (4 : ℤ) • W ∧
    comm H (comm H (comm H X)) - comm H X =
      (6 : ℤ) • (Pplus * X * Pminus - Pminus * X * Pplus) ∧
    comm H (comm H (comm H (Pplus * X * Pzero))) - comm H (Pplus * X * Pzero) = 0 ∧
    comm H (comm H (comm H (Pzero * X * Pminus))) - comm H (Pzero * X * Pminus) = 0 := by
  intro H W
  have hSq : H * H = Pplus + Pminus := by
    dsimp only [H]
    calc
      (Pplus - Pminus) * (Pplus - Pminus) =
          Pplus * Pplus - Pplus * Pminus - Pminus * Pplus + Pminus * Pminus := by
        noncomm_ring
      _ = Pplus + Pminus := by
        rw [hplus, horth_pm, horth_mp, hminus]
        noncomm_ring
  have hSqSub : H * H = 1 - Pzero := by
    rw [hSq, ← hsum]
    abel
  have hH3 : H * (H * H) = H := by
    rw [← mul_assoc]
    exact orthogonal_idempotent_difference_is_tripotent_local hplus hminus horth_pm horth_mp
  have hW_General : ∀ Y : B,
      H * comm H Y * H = -((2 : ℤ) • (Pplus * Y * Pminus - Pminus * Y * Pplus)) := by
    intro Y
    have hSand := difference_commutator_sandwich_local hplus hminus horth_pm horth_mp Y
    have h2 : ∀ Z : B, -Z - Z = -((2 : ℤ) • Z) := fun _ => by abel
    dsimp only [H]
    rw [hSand, h2]
  have hW : W = -((2 : ℤ) • (Pplus * X * Pminus - Pminus * X * Pplus)) :=
    hW_General X
  have hCubic_General : ∀ Y : B,
      comm H (comm H (comm H Y)) - comm H Y =
        (6 : ℤ) • (Pplus * Y * Pminus - Pminus * Y * Pplus) := by
    intro Y
    rw [tripotent_comm_cubic_defect_local hH3 Y, hW_General Y]
    abel
  refine ⟨hSq, hSqSub, hH3, hW,
          tripotent_comm_sq_sandwich_local hH3 X,
          hCubic_General X, ?_, ?_⟩
  · rw [hCubic_General (Pplus * X * Pzero)]
    have h1 : Pplus * (Pplus * X * Pzero) * Pminus = 0 := by
      calc Pplus * (Pplus * X * Pzero) * Pminus = Pplus * Pplus * X * (Pzero * Pminus) := by noncomm_ring
        _ = Pplus * Pplus * X * 0 := by rw [horth_zm]
        _ = 0 := by noncomm_ring
    have h2 : Pminus * (Pplus * X * Pzero) * Pplus = 0 := by
      calc Pminus * (Pplus * X * Pzero) * Pplus =
          (Pminus * Pplus) * X * Pzero * Pplus := by noncomm_ring
        _ = 0 := by rw [horth_mp]; noncomm_ring
    rw [h1, h2, sub_self, smul_zero]
  · rw [hCubic_General (Pzero * X * Pminus)]
    have h1 : Pplus * (Pzero * X * Pminus) * Pminus = 0 := by
      calc Pplus * (Pzero * X * Pminus) * Pminus =
          (Pplus * Pzero) * X * Pminus * Pminus := by noncomm_ring
        _ = 0 := by rw [horth_pz]; noncomm_ring
    have h2 : Pminus * (Pzero * X * Pminus) * Pplus = 0 := by
      calc
        Pminus * (Pzero * X * Pminus) * Pplus =
            (Pminus * Pzero) * X * (Pminus * Pplus) := by noncomm_ring
        _ = 0 := by rw [horth_mz, horth_mp]; simp
    rw [h1, h2, sub_self, smul_zero]

theorem seam_M4_homogeneous_bruhat_to_projective_circle_reduction
    {P : B} (hP : P * P = P) (A C U : B) (u v : ℤ) :
    let P_hat := P + genPhi P A C - genSig P A C - genV P A C * conePlus P A
    let Pi_uv := (u ^ 2) • P + (u * v) • genPhi P U U + (v ^ 2) • (1 - P)
    P * P_hat * P = P * (1 - genV P A C) ∧
    P * P_hat * (1 - P) = (1 - genV P A C) * conePlus P A ∧
    (1 - P) * P_hat * P = coneMinus P C ∧
    (1 - P) * P_hat * (1 - P) = (1 - P) * genV P A C ∧
    P * (1 - genV P A C) + (1 - genV P A C) * conePlus P A +
      coneMinus P C + (1 - P) * genV P A C = P_hat ∧
    (1 - genV P A C = (u ^ 2) • (1 : B) →
      genV P A C = (v ^ 2) • (1 : B) →
      (u ^ 2) • conePlus P A = (u * v) • conePlus P U →
      coneMinus P C = (u * v) • coneMinus P U →
      P_hat = Pi_uv) := by
  intro P_hat Pi_uv
  have hSum :
      P * (1 - genV P A C) + (1 - genV P A C) * conePlus P A +
        coneMinus P C + (1 - P) * genV P A C = P_hat := by
    dsimp only [P_hat]
    peirce_nf hP
  refine ⟨by dsimp only [P_hat]; peirce_nf hP,
          by dsimp only [P_hat]; peirce_nf hP,
          by dsimp only [P_hat]; peirce_nf hP,
          by dsimp only [P_hat]; peirce_nf hP,
          hSum, ?_⟩
  intro hU hV hCornerPlus hCornerMinus
  rw [← hSum, hU, hV]
  have h1 : P * ((u ^ 2) • (1 : B)) = (u ^ 2) • P := by
    rw [mul_smul_comm, mul_one]
  have h2 : ((u ^ 2) • (1 : B)) * conePlus P A = (u * v) • conePlus P U := by
    rw [smul_mul_assoc, one_mul, hCornerPlus]
  have h3 : (1 - P) * ((v ^ 2) • (1 : B)) = (v ^ 2) • (1 - P) := by
    rw [mul_smul_comm, mul_one]
  rw [h1, h2, hCornerMinus, h3]
  dsimp only [Pi_uv, genPhi]
  rw [smul_add]
  abel

end AuditSyncPeirce

end InfoGeometry.OperatorAlgebra.PeirceSpine
