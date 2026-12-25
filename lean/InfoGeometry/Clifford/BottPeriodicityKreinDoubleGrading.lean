/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Grading
import Mathlib.LinearAlgebra.CliffordAlgebra.Equivs
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.MatrixAlgebra
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import InfoGeometry.Algebra.BrauerWallPeriodicity
import InfoGeometry.Clifford.Cl55TensorPinRealization
import InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge

/-!
# Bott/Clifford Periodicity `Cl(p,q) ⊗ Cl(1,1) ≃ Cl(p+1,q+1)` and `4N × 4N` Real Krein Double Grading

1. **Bott / Clifford Periodicity with Explicit `ℤ₂`-Grading Element `Γ = e₊ e₋`**:
   - Bridges `BrauerWallPeriodicity.clPQ_succ_succ_equiv_mat2` and `clPQ_add_equiv` to construct the
     explicit untwisted algebra isomorphism `ClPQ p q ⊗[ℝ] ClPQ 1 1 ≃ₐ[ℝ] ClPQ (p + 1) (q + 1)`
     via `v ↦ Γ * ι (embed v)` with `Γ = e₊ * e₋` (`Γ^2 = 1`, anticommuting with `e₊, e₋`),
     and proves Bott 8-periodicity `ClPQ (p + 4) (q + 4) ≃ₐ[ℝ] M₁₆(ClPQ p q)`,
     `ClPQ p (q + 8) ≃ₐ[ℝ] M₁₆(ClPQ p q)`, and `ClPQ (p + 8) q ≃ₐ[ℝ] M₁₆(ClPQ p q)`, plus
     `ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ`.
2. **`4N × 4N` Real Krein Double-Graded Space `(Fin 2 × Fin 2) × Fin N → ℝ`**:
   - Realizes two doublings (`N → 2N → 4N`) with commuting `ℤ₂ × ℤ₂` gradings (`Σ_K = σ₃ ⊗ I_{2N}`
     and `τ₃ = I₂ ⊗ σ₃ ⊗ I_N`), anticommuting complex/Nambu operators (`J`, `τ₁`) and Krein
     sheet swap (`K_swap`), 4 orthogonal/Krein-self-adjoint Peirce projectors `P_{s,a}` of rank `N`,
     and exact `(2N, 2N)` split signature balance.
3. **Bridge to `Krein/SplitOctonionDoubleKreinSheetBridge.lean` (`N = 3`)**:
   - Embeds `H3 = DoubledSpace E3` into `KreinDoubleSpace 3`, intertwining `modular_j`,
     `spectral_epsilon`, `concreteCARCreation`/`concreteCARAnnihilation`, `doubledToSplitOctonion`,
     `sheetPlus`, and `sheetMinus`.
-/

set_option autoImplicit false
noncomputable section

namespace InfoGeometry.Clifford.BottPeriodicityKreinDoubleGrading

open scoped Matrix TensorProduct InnerProductSpace
open InfoGeometry.Algebra.Z2GradedKoszulTensor
open InfoGeometry.Algebra.BrauerWallPeriodicity
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Clifford.Cl55TensorPinRealization
open InfoGeometry.Krein
open InfoGeometry.Krein.SplitQuadratic
open InfoGeometry.Krein.SplitQuadraticSheets
open InfoGeometry.Krein.MajoranaSheetConnectors
open InfoGeometry.Krein.SplitOctonionDoubleKreinSheetBridge
open InfoGeometry.Canonical.BogoliubovFockSuper
open InfoGeometry.Canonical.SuperchargeCARCCRBridge
open InfoGeometry.Superalgebra.MajoranaSplitOctonions

local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
local instance : Invertible (4 : ℝ) := invertibleOfNonzero (by norm_num)

/-! ## Section 1: Explicit `Γ = e₊ e₋` and `ClPQ p q ⊗[ℝ] ClPQ 1 1 ≃ₐ[ℝ] ClPQ (p + 1) (q + 1)` -/

/-- Canonical `(1,1)` positive-signature generator `e₊` inside `ClPQ (p + 1) (q + 1)`. -/
def ePlus (p q : ℕ) : ClPQ (p + 1) (q + 1) :=
  CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (Pi.single 0 (1 : ℝ), (0 : Fin (q + 1) → ℝ))

/-- Canonical `(1,1)` negative-signature generator `e₋` inside `ClPQ (p + 1) (q + 1)`. -/
def eMinus (p q : ℕ) : ClPQ (p + 1) (q + 1) :=
  CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) ((0 : Fin (p + 1) → ℝ), Pi.single 0 (1 : ℝ))

/-- Explicit `ℤ₂`-grading element `Γ = e₊ * e₋` inside `ClPQ (p + 1) (q + 1)`. -/
def gamma11 (p q : ℕ) : ClPQ (p + 1) (q + 1) :=
  ePlus p q * eMinus p q

/-- Embedding of the `(p, q)` vector space into `(p + 1, q + 1)` skipping slot `0`. -/
def embedPQVec (p q : ℕ) :
    ((Fin p → ℝ) × (Fin q → ℝ)) →ₗ[ℝ] ((Fin (p + 1) → ℝ) × (Fin (q + 1) → ℝ)) where
  toFun v := (Fin.cons 0 v.1, Fin.cons 0 v.2)
  map_add' _ _ := by
    ext i <;> refine Fin.cases ?_ (fun _ => rfl) i <;> simp
  map_smul' _ _ := by
    ext i <;> refine Fin.cases ?_ (fun _ => rfl) i <;> simp

private theorem realQuad_ePlus (p q : ℕ) :
    realQuad (p + 1) (q + 1) (Pi.single 0 (1 : ℝ), (0 : Fin (q + 1) → ℝ)) = 1 := by
  simp [realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]

private theorem realQuad_eMinus (p q : ℕ) :
    realQuad (p + 1) (q + 1) ((0 : Fin (p + 1) → ℝ), Pi.single 0 (1 : ℝ)) = -1 := by
  simp [realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]

theorem ePlus_sq (p q : ℕ) : ePlus p q * ePlus p q = 1 := by
  dsimp [ePlus]
  rw [CliffordAlgebra.ι_sq_scalar, realQuad_ePlus, map_one]

theorem eMinus_sq (p q : ℕ) : eMinus p q * eMinus p q = -1 := by
  dsimp [eMinus]
  rw [CliffordAlgebra.ι_sq_scalar, realQuad_eMinus, map_neg, map_one]

theorem ePlus_eMinus_anticomm (p q : ℕ) :
    ePlus p q * eMinus p q + eMinus p q * ePlus p q = 0 := by
  have hp : QuadraticMap.polar (realQuad (p + 1) (q + 1))
      (Pi.single 0 (1 : ℝ), (0 : Fin (q + 1) → ℝ))
      ((0 : Fin (p + 1) → ℝ), Pi.single 0 (1 : ℝ)) = 0 := by
    simp [QuadraticMap.polar, realQuad, posQuad, QuadraticMap.sq_apply, Pi.single_apply]
  dsimp [ePlus, eMinus]
  rw [CliffordAlgebra.ι_mul_ι_add_swap, hp, map_zero]

theorem gamma11_sq (p q : ℕ) : gamma11 p q * gamma11 p q = 1 := by
  dsimp [gamma11]
  have hba : eMinus p q * ePlus p q = -(ePlus p q * eMinus p q) :=
    eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm p q)
  calc
    (ePlus p q * eMinus p q) * (ePlus p q * eMinus p q)
        = ePlus p q * (eMinus p q * ePlus p q) * eMinus p q := by noncomm_ring
    _ = ePlus p q * (-(ePlus p q * eMinus p q)) * eMinus p q := by rw [hba]
    _ = -((ePlus p q * ePlus p q) * (eMinus p q * eMinus p q)) := by noncomm_ring
    _ = -(1 * (-1)) := by rw [ePlus_sq, eMinus_sq]
    _ = 1 := by noncomm_ring

theorem gamma11_anticomm_ePlus (p q : ℕ) :
    gamma11 p q * ePlus p q = -(ePlus p q * gamma11 p q) := by
  dsimp [gamma11]
  have hba : eMinus p q * ePlus p q = -(ePlus p q * eMinus p q) :=
    eq_neg_of_add_eq_zero_right (ePlus_eMinus_anticomm p q)
  calc
    (ePlus p q * eMinus p q) * ePlus p q
        = ePlus p q * (eMinus p q * ePlus p q) := by noncomm_ring
    _ = ePlus p q * (-(ePlus p q * eMinus p q)) := by rw [hba]
    _ = -(ePlus p q * (ePlus p q * eMinus p q)) := by noncomm_ring

theorem gamma11_anticomm_eMinus (p q : ℕ) :
    gamma11 p q * eMinus p q = -(eMinus p q * gamma11 p q) := by
  dsimp [gamma11]
  have hab : ePlus p q * eMinus p q = -(eMinus p q * ePlus p q) :=
    eq_neg_of_add_eq_zero_left (ePlus_eMinus_anticomm p q)
  calc
    (ePlus p q * eMinus p q) * eMinus p q
        = ePlus p q * (eMinus p q * eMinus p q) := by noncomm_ring
    _ = ePlus p q * (-1) := by rw [eMinus_sq]
    _ = -ePlus p q := by noncomm_ring
    _ = -(((-1 : ClPQ (p + 1) (q + 1)) * ePlus p q) * (-1)) := by noncomm_ring
    _ = -((eMinus p q * eMinus p q) * ePlus p q * (-1)) := by rw [eMinus_sq]
    _ = -(eMinus p q * (eMinus p q * ePlus p q) * (-1)) := by noncomm_ring
    _ = -(eMinus p q * (-(ePlus p q * eMinus p q)) * (-1)) := by
        rw [← neg_eq_iff_eq_neg.mp hab.symm]
    _ = -(eMinus p q * (ePlus p q * eMinus p q)) := by noncomm_ring

theorem gamma11_mem_even (p q : ℕ) :
    gamma11 p q ∈ CliffordAlgebra.evenOdd (realQuad (p + 1) (q + 1)) 0 := by
  dsimp [gamma11, ePlus, eMinus]
  rw [show (0 : ZMod 2) = 1 + 1 by decide]
  exact SetLike.GradedMul.mul_mem
    (CliffordAlgebra.ι_mem_evenOdd_one _ _)
    (CliffordAlgebra.ι_mem_evenOdd_one _ _)

private theorem realQuad_embedPQVec (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    realQuad (p + 1) (q + 1) (embedPQVec p q v) = realQuad p q v := by
  simp [embedPQVec, realQuad, posQuad, Fin.sum_univ_succ, QuadraticMap.sq_apply]

private theorem realQuad_polar_embedPQVec_ePlus (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    QuadraticMap.polar (realQuad (p + 1) (q + 1))
      (embedPQVec p q v) (Pi.single 0 (1 : ℝ), (0 : Fin (q + 1) → ℝ)) = 0 := by
  simp [QuadraticMap.polar, embedPQVec, realQuad, posQuad, Fin.sum_univ_succ,
    QuadraticMap.sq_apply, Pi.single_apply]

private theorem realQuad_polar_embedPQVec_eMinus (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    QuadraticMap.polar (realQuad (p + 1) (q + 1))
      (embedPQVec p q v) ((0 : Fin (p + 1) → ℝ), Pi.single 0 (1 : ℝ)) = 0 := by
  simp [QuadraticMap.polar, embedPQVec, realQuad, posQuad, Fin.sum_univ_succ,
    QuadraticMap.sq_apply, Pi.single_apply]

private theorem embedPQVec_ortho_ePlus (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * ePlus p q +
      ePlus p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) = 0 := by
  dsimp [ePlus]
  rw [CliffordAlgebra.ι_mul_ι_add_swap, realQuad_polar_embedPQVec_ePlus, map_zero]

private theorem embedPQVec_ortho_eMinus (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * eMinus p q +
      eMinus p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) = 0 := by
  dsimp [eMinus]
  rw [CliffordAlgebra.ι_mul_ι_add_swap, realQuad_polar_embedPQVec_eMinus, map_zero]

theorem gamma11_comm_embedPQVec (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) =
      CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * gamma11 p q := by
  let iv := CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v)
  have h1 : eMinus p q * iv = -(iv * eMinus p q) :=
    eq_neg_of_add_eq_zero_right (embedPQVec_ortho_eMinus p q v)
  have h2 : ePlus p q * iv = -(iv * ePlus p q) :=
    eq_neg_of_add_eq_zero_right (embedPQVec_ortho_ePlus p q v)
  change (ePlus p q * eMinus p q) * iv = iv * (ePlus p q * eMinus p q)
  calc
    (ePlus p q * eMinus p q) * iv = ePlus p q * (eMinus p q * iv) := by noncomm_ring
    _ = ePlus p q * (-(iv * eMinus p q)) := by rw [h1]
    _ = -((ePlus p q * iv) * eMinus p q) := by noncomm_ring
    _ = -((-(iv * ePlus p q)) * eMinus p q) := by rw [h2]
    _ = iv * (ePlus p q * eMinus p q) := by noncomm_ring

/-- Twisted embedding `ClPQ p q →ₐ[ℝ] ClPQ (p + 1) (q + 1)` sending `ι v` to `Γ * ι (embedPQVec v)`.
Multiplying by `Γ = e₊ e₋` makes this subalgebra commute with `Cl(1,1) = ⟨e₊, e₋⟩`. -/
def clPQ_twistEmbed (p q : ℕ) : ClPQ p q →ₐ[ℝ] ClPQ (p + 1) (q + 1) :=
  CliffordAlgebra.lift (realQuad p q)
    ⟨(Algebra.lmul ℝ (ClPQ (p + 1) (q + 1)) (gamma11 p q)).comp
        ((CliffordAlgebra.ι (realQuad (p + 1) (q + 1))).comp (embedPQVec p q)),
      fun v => by
        change (gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v)) *
            (gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v)) =
          algebraMap ℝ _ (realQuad p q v)
        rw [mul_assoc, ← mul_assoc (CliffordAlgebra.ι _ _) (gamma11 p q) _,
          ← gamma11_comm_embedPQVec p q v, mul_assoc (gamma11 p q), ← mul_assoc (gamma11 p q),
          gamma11_sq, one_mul, CliffordAlgebra.ι_sq_scalar, realQuad_embedPQVec]⟩

@[simp] theorem clPQ_twistEmbed_ι (p q : ℕ) (v : (Fin p → ℝ) × (Fin q → ℝ)) :
    clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) =
      gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) :=
  CliffordAlgebra.lift_ι_apply _ _ v

/-- Embedding of `ClPQ 1 1` into `ClPQ (p + 1) (q + 1)` on the slot-`0` generators `e₊, e₋`. -/
def cl11_embed (p q : ℕ) : ClPQ 1 1 →ₐ[ℝ] ClPQ (p + 1) (q + 1) :=
  cliffordPQLift
    (fun _ => ePlus p q)
    (fun _ => eMinus p q)
    (fun _ => ePlus_sq p q)
    (fun _ => eMinus_sq p q)
    (fun i₁ i₂ h => absurd (Subsingleton.elim i₁ i₂) h)
    (fun j₁ j₂ h => absurd (Subsingleton.elim j₁ j₂) h)
    (fun _ _ => ePlus_eMinus_anticomm p q)

@[simp] theorem cl11_embed_ePlus (p q : ℕ) :
    cl11_embed p q (CliffordAlgebra.ι (realQuad 1 1) (Pi.single 0 1, 0)) = ePlus p q := by
  simp [cl11_embed, cliffordPQLift, CliffordAlgebra.lift_ι_apply]

@[simp] theorem cl11_embed_eMinus (p q : ℕ) :
    cl11_embed p q (CliffordAlgebra.ι (realQuad 1 1) (0, Pi.single 0 1)) = eMinus p q := by
  simp [cl11_embed, cliffordPQLift, CliffordAlgebra.lift_ι_apply]

theorem clPQ_twistEmbed_comm_cl11_embed (p q : ℕ) (x : ClPQ p q) (y : ClPQ 1 1) :
    clPQ_twistEmbed p q x * cl11_embed p q y = cl11_embed p q y * clPQ_twistEmbed p q x := by
  have hy_gen : ∀ v : (Fin p → ℝ) × (Fin q → ℝ),
      clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) * cl11_embed p q y =
        cl11_embed p q y * clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) := by
    intro v
    induction y using CliffordAlgebra.induction with
    | algebraMap r =>
      simp only [AlgHom.commutes]
      exact (Algebra.commutes r _).symm
    | ι w =>
      have hw : w = w.1 0 • (Pi.single 0 (1 : ℝ), (0 : Fin 1 → ℝ)) +
          w.2 0 • ((0 : Fin 1 → ℝ), Pi.single 0 (1 : ℝ)) := by
        ext i <;> fin_cases i <;> simp
      rw [hw, LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul,
        map_add, map_smul, map_smul, cl11_embed_ePlus, cl11_embed_eMinus]
      have hcommP : clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) * ePlus p q =
          ePlus p q * clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) := by
        rw [clPQ_twistEmbed_ι]
        have hep : CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * ePlus p q =
            -(ePlus p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v)) :=
          eq_neg_of_add_eq_zero_left (embedPQVec_ortho_ePlus p q v)
        calc
          gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * ePlus p q
              = gamma11 p q * (CliffordAlgebra.ι _ (embedPQVec p q v) * ePlus p q) := by noncomm_ring
          _ = gamma11 p q * (-(ePlus p q * CliffordAlgebra.ι _ (embedPQVec p q v))) := by rw [hep]
          _ = -((gamma11 p q * ePlus p q) * CliffordAlgebra.ι _ (embedPQVec p q v)) := by noncomm_ring
          _ = -((-(ePlus p q * gamma11 p q)) * CliffordAlgebra.ι _ (embedPQVec p q v)) := by
              rw [gamma11_anticomm_ePlus]
          _ = ePlus p q * (gamma11 p q * CliffordAlgebra.ι _ (embedPQVec p q v)) := by noncomm_ring
      have hcommM : clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) * eMinus p q =
          eMinus p q * clPQ_twistEmbed p q (CliffordAlgebra.ι (realQuad p q) v) := by
        rw [clPQ_twistEmbed_ι]
        have hem : CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * eMinus p q =
            -(eMinus p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v)) :=
          eq_neg_of_add_eq_zero_left (embedPQVec_ortho_eMinus p q v)
        calc
          gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1)) (embedPQVec p q v) * eMinus p q
              = gamma11 p q * (CliffordAlgebra.ι _ (embedPQVec p q v) * eMinus p q) := by noncomm_ring
          _ = gamma11 p q * (-(eMinus p q * CliffordAlgebra.ι _ (embedPQVec p q v))) := by rw [hem]
          _ = -((gamma11 p q * eMinus p q) * CliffordAlgebra.ι _ (embedPQVec p q v)) := by noncomm_ring
          _ = -((-(eMinus p q * gamma11 p q)) * CliffordAlgebra.ι _ (embedPQVec p q v)) := by
              rw [gamma11_anticomm_eMinus]
          _ = eMinus p q * (gamma11 p q * CliffordAlgebra.ι _ (embedPQVec p q v)) := by noncomm_ring
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
        hcommP, hcommM]
    | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]
    | mul a b ha hb =>
      rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  induction x using CliffordAlgebra.induction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact Algebra.commutes r _
  | ι v => exact hy_gen v
  | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- Algebra homomorphism `ClPQ p q ⊗[ℝ] ClPQ 1 1 →ₐ[ℝ] ClPQ (p + 1) (q + 1)` built from the
`Γ = e₊ e₋`-twisted embedding and `Cl(1,1)` slot-0 embedding. -/
def clPQTensorCl11Hom (p q : ℕ) :
    ClPQ p q ⊗[ℝ] ClPQ 1 1 →ₐ[ℝ] ClPQ (p + 1) (q + 1) :=
  Algebra.TensorProduct.lift (clPQ_twistEmbed p q) (cl11_embed p q)
    (fun x y => clPQ_twistEmbed_comm_cl11_embed p q x y)

@[simp] theorem clPQTensorCl11Hom_tmul (p q : ℕ) (x : ClPQ p q) (y : ClPQ 1 1) :
    clPQTensorCl11Hom p q (x ⊗ₜ[ℝ] y) = clPQ_twistEmbed p q x * cl11_embed p q y := by
  dsimp [clPQTensorCl11Hom]
  exact Algebra.TensorProduct.lift_tmul _ _ _ x y

theorem clPQTensorCl11Hom_surjective (p q : ℕ) :
    Function.Surjective (clPQTensorCl11Hom p q) := by
  intro z
  induction z using CliffordAlgebra.induction with
  | algebraMap r =>
    exact ⟨algebraMap ℝ _ r, AlgHom.commutes _ r⟩
  | ι w =>
    have hw : w = w.1 0 • (Pi.single 0 (1 : ℝ), (0 : Fin (q + 1) → ℝ)) +
        w.2 0 • ((0 : Fin (p + 1) → ℝ), Pi.single 0 (1 : ℝ)) +
        embedPQVec p q (Fin.tail w.1, Fin.tail w.2) := by
      ext i
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [embedPQVec]
        · simp [embedPQVec, Fin.tail]
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp [embedPQVec]
        · simp [embedPQVec, Fin.tail]
    have hP : ePlus p q ∈ (clPQTensorCl11Hom p q).range :=
      ⟨1 ⊗ₜ[ℝ] CliffordAlgebra.ι (realQuad 1 1) (Pi.single 0 1, 0), by simp⟩
    have hM : eMinus p q ∈ (clPQTensorCl11Hom p q).range :=
      ⟨1 ⊗ₜ[ℝ] CliffordAlgebra.ι (realQuad 1 1) (0, Pi.single 0 1), by simp⟩
    have hΓ : gamma11 p q ∈ (clPQTensorCl11Hom p q).range := by
      dsimp [gamma11]
      exact Subalgebra.mul_mem _ hP hM
    have hTail : CliffordAlgebra.ι (realQuad (p + 1) (q + 1))
        (embedPQVec p q (Fin.tail w.1, Fin.tail w.2)) ∈
        (clPQTensorCl11Hom p q).range := by
      have htwist : gamma11 p q * CliffordAlgebra.ι (realQuad (p + 1) (q + 1))
          (embedPQVec p q (Fin.tail w.1, Fin.tail w.2)) ∈
          (clPQTensorCl11Hom p q).range :=
        ⟨CliffordAlgebra.ι (realQuad p q) (Fin.tail w.1, Fin.tail w.2) ⊗ₜ[ℝ] 1, by simp⟩
      have hmul := Subalgebra.mul_mem _ hΓ htwist
      rw [← mul_assoc, gamma11_sq, one_mul] at hmul
      exact hmul
    rw [hw, map_add, map_add, map_smul, map_smul]
    change w.1 0 • ePlus p q + w.2 0 • eMinus p q +
        CliffordAlgebra.ι (realQuad (p + 1) (q + 1))
          (embedPQVec p q (Fin.tail w.1, Fin.tail w.2)) ∈
      (clPQTensorCl11Hom p q).range
    exact Subalgebra.add_mem _
      (Subalgebra.add_mem _
        (Subalgebra.smul_mem _ hP _)
        (Subalgebra.smul_mem _ hM _))
      hTail
  | add a b ha hb =>
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, rfl⟩
    exact ⟨x + y, map_add _ _ _⟩
  | mul a b ha hb =>
    rcases ha with ⟨x, rfl⟩
    rcases hb with ⟨y, rfl⟩
    exact ⟨x * y, map_mul _ _ _⟩

/-- Explicit untwisted algebra equivalence `ClPQ p q ⊗[ℝ] ClPQ 1 1 ≃ₐ[ℝ] ClPQ (p + 1) (q + 1)`
built from `Γ = e₊ e₋` and proved bijective via `clPQ_finrank`. -/
def clPQTensorCl11Equiv (p q : ℕ) :
    ClPQ p q ⊗[ℝ] ClPQ 1 1 ≃ₐ[ℝ] ClPQ (p + 1) (q + 1) := by
  haveI : FiniteDimensional ℝ (ClPQ p q) := (clPQ_finrank p q).1
  haveI : FiniteDimensional ℝ (ClPQ 1 1) := (clPQ_finrank 1 1).1
  haveI : FiniteDimensional ℝ (ClPQ (p + 1) (q + 1)) := (clPQ_finrank (p + 1) (q + 1)).1
  have hfin : Module.finrank ℝ (ClPQ p q ⊗[ℝ] ClPQ 1 1) =
      Module.finrank ℝ (ClPQ (p + 1) (q + 1)) := by
    rw [Module.finrank_tensorProduct, (clPQ_finrank p q).2, (clPQ_finrank 1 1).2,
      (clPQ_finrank (p + 1) (q + 1)).2]
    ring
  have hsurj := clPQTensorCl11Hom_surjective p q
  have hinj : Function.Injective (clPQTensorCl11Hom p q) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (clPQTensorCl11Hom p q).toLinearMap) hfin).mpr hsurj
  exact AlgEquiv.ofBijective (clPQTensorCl11Hom p q) ⟨hinj, hsurj⟩

@[simp] theorem clPQTensorCl11Equiv_tmul (p q : ℕ) (x : ClPQ p q) (y : ClPQ 1 1) :
    clPQTensorCl11Equiv p q (x ⊗ₜ[ℝ] y) = clPQ_twistEmbed p q x * cl11_embed p q y := by
  exact clPQTensorCl11Hom_tmul p q x y

/-- Bridge to `BrauerWallPeriodicity.clPQ_succ_succ_equiv_mat2` and `clPQ11EquivMat2`:
`ClPQ p q ⊗[ℝ] ClPQ 1 1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (ClPQ p q)`. -/
def clPQTensorCl11EquivMat2 (p q : ℕ) :
    ClPQ p q ⊗[ℝ] ClPQ 1 1 ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (ClPQ p q) :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : ClPQ p q ≃ₐ[ℝ] ClPQ p q) clPQ11EquivMat2).trans
    (matrixEquivTensor (Fin 2) ℝ (ClPQ p q)).symm

/-- Consistency diagram bridging `clPQTensorCl11Equiv`, `clPQTensorCl11EquivMat2`,
and `BrauerWallPeriodicity.clPQ_succ_succ_equiv_mat2`. -/
def clPQ_succ_succ_equiv_self_tensor (p q : ℕ) :
    ClPQ (p + 1) (q + 1) ≃ₐ[ℝ] ClPQ p q ⊗[ℝ] ClPQ 1 1 :=
  (clPQ_succ_succ_equiv_mat2 p q).trans (clPQTensorCl11EquivMat2 p q).symm

/-- Bridge to `BrauerWallPeriodicity.clPQ_add_equiv`: both graded Koszul tensor
and untwisted tensor classify `ClPQ (p + 1) (q + 1)`. -/
def clPQ_add11_koszul_to_untwisted (p q : ℕ) :
    (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (realQuad 1 1)) ≃ₐ[ℝ]
      (ClPQ p q ⊗[ℝ] ClPQ 1 1) :=
  (clPQ_add_equiv p 1 q 1).symm.trans (clPQTensorCl11Equiv p q).symm

/-! ## Section 2: Bott 8-Periodicity (`M₁₆(ClPQ p q)`) and `Cl(5,5) ≃ₐ[ℝ] M₃₂(ℝ)` -/

/-- Helper equivalence reindexing `Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) A)` to
`Matrix (Fin (2 * n)) (Fin (2 * n)) A`. -/
private def mat2MatEquiv {A : Type*} [Ring A] [Algebra ℝ A] (n : ℕ) :
    Matrix (Fin 2) (Fin 2) (Matrix (Fin n) (Fin n) A) ≃ₐ[ℝ]
      Matrix (Fin (2 * n)) (Fin (2 * n)) A :=
  (Matrix.compAlgEquiv (Fin 2) (Fin n) A ℝ).trans
    (Matrix.reindexAlgEquiv ℝ A finProdFinEquiv)

/-- Iterated `(1,1)` Bott step: `ClPQ (p + 4) (q + 4) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q)`. -/
def clPQ_add_44_equiv_mat16 (p q : ℕ) :
    ClPQ (p + 4) (q + 4) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q) :=
  let s1 : ClPQ (p + 4) (q + 4) ≃ₐ[ℝ] Matrix (Fin 2) (Fin 2) (ClPQ (p + 3) (q + 3)) :=
    clPQ_succ_succ_equiv_mat2 (p + 3) (q + 3)
  let s2 : Matrix (Fin 2) (Fin 2) (ClPQ (p + 3) (q + 3)) ≃ₐ[ℝ]
      Matrix (Fin 4) (Fin 4) (ClPQ (p + 2) (q + 2)) :=
    (clPQ_succ_succ_equiv_mat2 (p + 2) (q + 2)).mapMatrix.trans (mat2MatEquiv 2)
  let s3 : Matrix (Fin 4) (Fin 4) (ClPQ (p + 2) (q + 2)) ≃ₐ[ℝ]
      Matrix (Fin 8) (Fin 8) (ClPQ (p + 1) (q + 1)) :=
    (clPQ_succ_succ_equiv_mat2 (p + 1) (q + 1)).mapMatrix.trans
      ((Matrix.compAlgEquiv (Fin 4) (Fin 2) _ ℝ).trans
        (Matrix.reindexAlgEquiv ℝ _ finProdFinEquiv))
  let s4 : Matrix (Fin 8) (Fin 8) (ClPQ (p + 1) (q + 1)) ≃ₐ[ℝ]
      Matrix (Fin 16) (Fin 16) (ClPQ p q) :=
    (clPQ_succ_succ_equiv_mat2 p q).mapMatrix.trans
      ((Matrix.compAlgEquiv (Fin 8) (Fin 2) _ ℝ).trans
        (Matrix.reindexAlgEquiv ℝ _ finProdFinEquiv))
  s1.trans (s2.trans (s3.trans s4))

private theorem koszulTensor_superMat88_equiv_matrix (p q : ℕ) :
    Nonempty ((CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] (superMatAlg 8 8).grading) ≃ₐ[ℝ]
      Matrix (Fin 16) (Fin 16) (ClPQ p q)) := by
  have hfinPQ : FiniteDimensional ℝ (ClPQ p q) := (clPQ_finrank p q).1
  let 𝒜 := CliffordAlgebra.evenOdd (realQuad p q)
  let gL : ClPQ p q →ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q) :=
    { toFun := fun x => Matrix.diagonal (fun i => if i.val < 8 then x else parityAut 𝒜 x)
      map_one' := by
        ext i j
        by_cases h : i = j
        · subst h; simp
        · simp [h]
      map_mul' := fun _ _ => by
        rw [Matrix.diagonal_mul_diagonal]
        ext i j
        by_cases h : i = j
        · subst h; simp; split_ifs <;> simp
        · simp [h]
      map_zero' := by
        ext i j
        by_cases h : i = j <;> simp [h]
      map_add' := fun _ _ => by
        ext i j
        by_cases h : i = j
        · subst h; simp; split_ifs <;> simp
        · simp [h]
      commutes' := fun _ => by
        ext i j
        by_cases h : i = j
        · subst h; simp [Algebra.algebraMap_eq_smul_one]
        · simp [Algebra.algebraMap_eq_smul_one, h] }
  let gR : Matrix (Fin 16) (Fin 16) ℝ →ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q) :=
    (Algebra.ofId ℝ (ClPQ p q)).mapMatrix
  let G := GradedTensorProduct.lift 𝒜 (involutionGrading (conjByParityMN 8 8)) gL gR
    fun {i j} a b => by
      have hi : i = 0 ∨ i = 1 := by fin_cases i <;> [left; right] <;> rfl
      have hj : j = 0 ∨ j = 1 := by fin_cases j <;> [left; right] <;> rfl
      rcases hi with rfl | rfl
      · have ha : parityAut 𝒜 (a : ClPQ p q) = (a : ClPQ p q) := parityAut_even _ a.2
        rw [mul_zero, uzpow_zero, one_smul]
        ext u v
        simp only [gL, gR, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.mul_apply, Matrix.diagonal_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
          Algebra.ofId_apply]
        rw [Finset.sum_eq_single u (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ u) h)]
        rw [Finset.sum_eq_single v (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ v) h)]
        simp [ha, Algebra.commutes]
      · have ha : parityAut 𝒜 (a : ClPQ p q) = -(a : ClPQ p q) := parityAut_odd _ a.2
        have hG : ∀ M : Matrix (Fin 16) (Fin 16) ℝ,
            gL a.1 * gR M = Matrix.of (fun u v => (if u.val < 8 then (1 : ℝ) else -1) •
              ((a : ClPQ p q) * algebraMap ℝ (ClPQ p q) (M u v))) ∧
            gR M * gL a.1 = Matrix.of (fun u v => (if v.val < 8 then (1 : ℝ) else -1) •
              ((a : ClPQ p q) * algebraMap ℝ (ClPQ p q) (M u v))) := fun M => by
          constructor <;> ext u v <;>
            simp only [gL, gR, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
              Matrix.mul_apply, Matrix.diagonal_apply, AlgHom.mapMatrix_apply, Matrix.map_apply,
              Algebra.ofId_apply, Matrix.of_apply]
          · rw [Finset.sum_eq_single u (fun k _ hk => by simp [hk.symm])
              (fun h => absurd (Finset.mem_univ u) h)]
            simp only [↓reduceIte, ha]
            split_ifs <;> simp
          · rw [Finset.sum_eq_single v (fun k _ hk => by simp [hk])
              (fun h => absurd (Finset.mem_univ v) h)]
            simp only [↓reduceIte, ha]
            split_ifs <;> simp [Algebra.commutes]
        rcases hj with rfl | rfl
        · rw [zero_mul, uzpow_zero, one_smul, (hG b.1).1, (hG b.1).2]
          ext u v
          have hb : parityMatrixMN 8 8 * b.1 * parityMatrixMN 8 8 = b.1 := b.2
          have huv := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M u v) hb
          simp only [parityMatrixMN, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
            one_mul, neg_mul, mul_ite, mul_one, mul_neg] at huv
          by_cases hu : u.val < 8 <;> by_cases hv : v.val < 8 <;> simp [hu, hv] at huv ⊢ <;>
            have hb0 : b.1 u v = 0 := (by linarith) <;> simp [hb0]
        · rw [one_mul, uzpow_one, Units.neg_smul, one_smul, (hG b.1).1, (hG b.1).2]
          ext u v
          have hb : parityMatrixMN 8 8 * b.1 * parityMatrixMN 8 8 = -b.1 := b.2
          have huv := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M u v) hb
          simp only [parityMatrixMN, Matrix.mul_apply, Matrix.diagonal_apply, ite_mul,
            one_mul, neg_mul, mul_ite, mul_one, mul_neg, Matrix.neg_apply] at huv
          by_cases hu : u.val < 8 <;> by_cases hv : v.val < 8 <;> simp [hu, hv] at huv ⊢ <;>
            have hb0 : b.1 u v = 0 := (by linarith) <;> simp [hb0]
  have hsurj : Function.Surjective G := fun M => by
    have hM : M = ∑ u, ∑ v, Matrix.single u v (M u v) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a
          (fun u _ hu => Finset.sum_eq_zero fun v _ => by simp [hu])
          (fun h => absurd (Finset.mem_univ a) h),
        Finset.sum_eq_single b
          (fun v _ hv => by simp [hv])
          (fun h => absurd (Finset.mem_univ b) h)]
      simp
    have hs : ∀ u v (x : ClPQ p q), Matrix.single u v x ∈ Set.range G := fun u v x => by
      by_cases hu : u.val < 8
      · refine ⟨x ᵍ⊗ₜ[ℝ] Matrix.single u v 1, ?_⟩
        dsimp only [G]
        rw [GradedTensorProduct.lift_tmul]
        ext a b
        rw [Matrix.mul_apply, Finset.sum_eq_single u
          (fun k _ hk => by simp [gR, hk.symm])
          (fun h => absurd (Finset.mem_univ u) h)]
        by_cases ha : a = u <;> by_cases hb : b = v <;>
          simp [gL, gR, Matrix.single_apply, hu, ha, hb, Algebra.algebraMap_eq_smul_one]
        all_goals exact fun he => absurd he.symm ha
      · refine ⟨parityAut 𝒜 x ᵍ⊗ₜ[ℝ] Matrix.single u v 1, ?_⟩
        dsimp only [G]
        rw [GradedTensorProduct.lift_tmul]
        ext a b
        rw [Matrix.mul_apply, Finset.sum_eq_single u
          (fun k _ hk => by simp [gR, hk.symm])
          (fun h => absurd (Finset.mem_univ u) h)]
        by_cases ha : a = u <;> by_cases hb : b = v <;>
          simp [gL, gR, Matrix.single_apply, hu, ha, hb, parityAut_involutive 𝒜 x,
            Algebra.algebraMap_eq_smul_one]
        all_goals exact fun he => absurd he.symm ha
    choose z hz using fun u v => hs u v (M u v)
    exact ⟨∑ u, ∑ v, z u v, by simp only [map_sum, hz]; exact hM.symm⟩
  have hfin : Module.finrank ℝ (𝒜 ᵍ⊗[ℝ] involutionGrading (conjByParityMN 8 8)) =
      Module.finrank ℝ (Matrix (Fin 16) (Fin 16) (ClPQ p q)) := by
    rw [(GradedTensorProduct.of ℝ 𝒜 (involutionGrading (conjByParityMN 8 8))).symm.finrank_eq,
      Module.finrank_tensorProduct]
    change Module.finrank ℝ (ClPQ p q) * Module.finrank ℝ (Matrix (Fin (8 + 8)) (Fin (8 + 8)) ℝ) = _
    simp only [Module.finrank_matrix, Fintype.card_fin, Module.finrank_self, mul_one]
    ring
  have : FiniteDimensional ℝ (𝒜 ᵍ⊗[ℝ] involutionGrading (conjByParityMN 8 8)) :=
    (GradedTensorProduct.of ℝ 𝒜 (involutionGrading (conjByParityMN 8 8))).finiteDimensional
  exact ⟨AlgEquiv.ofBijective G
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := G.toLinearMap) hfin).mpr hsurj,
      hsurj⟩⟩

private def realQuadZeroRightIso (p q : ℕ) :
    (realQuad p q).IsometryEquiv (realQuad p (q + 0)) where
  toFun v := (v.1, fun i => v.2 (finCongr rfl i))
  invFun v := (v.1, fun i => v.2 (finCongr rfl i))
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_app' _ := rfl

/-- Bott 8-periodicity (negative signature): `ClPQ p (q + 8) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q)`. -/
def clPQ_add_08_equiv_mat16 (p q : ℕ) :
    ClPQ p (q + 8) ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q) :=
  let e1 : ClPQ p (q + 8) ≃ₐ[ℝ]
      (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (realQuad 0 8)) :=
    clPQ_add_equiv p 0 q 8
  let e2 : (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (realQuad 0 8)) ≃ₐ[ℝ]
      (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] (superMatAlg 8 8).grading) :=
    gradedTensorCongr AlgEquiv.refl cl08GradedEquivMat88.1
      (fun _ _ h => h) cl08GradedEquivMat88.2.1
      (fun _ _ h => h) cl08GradedEquivMat88.2.2
  e1.trans (e2.trans (Classical.choice (koszulTensor_superMat88_equiv_matrix p q)))

/-- Bott 8-periodicity (positive signature): `ClPQ (p + 8) q ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q)`. -/
def clPQ_add_80_equiv_mat16 (p q : ℕ) :
    ClPQ (p + 8) q ≃ₐ[ℝ] Matrix (Fin 16) (Fin 16) (ClPQ p q) :=
  let e0 : ClPQ (p + 8) q ≃ₐ[ℝ] ClPQ (p + 8) (q + 0) :=
    CliffordAlgebra.equivOfIsometry (realQuadZeroRightIso (p + 8) q)
  let e1 : ClPQ (p + 8) (q + 0) ≃ₐ[ℝ]
      (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (realQuad 8 0)) :=
    clPQ_add_equiv p 8 q 0
  let e2 : (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] CliffordAlgebra.evenOdd (realQuad 8 0)) ≃ₐ[ℝ]
      (CliffordAlgebra.evenOdd (realQuad p q) ᵍ⊗[ℝ] (superMatAlg 8 8).grading) :=
    gradedTensorCongr AlgEquiv.refl cl80GradedEquivMat88.1
      (fun _ _ h => h) cl80GradedEquivMat88.2.1
      (fun _ _ h => h) cl80GradedEquivMat88.2.2
  e0.trans (e1.trans (e2.trans (Classical.choice (koszulTensor_superMat88_equiv_matrix p q))))

private def realQuad55IsoQ55 : (realQuad 5 5).IsometryEquiv Q55 where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_app' v := by
    simp [realQuad, posQuad, Q55_apply, QuadraticMap.sq_apply, pow_two]
    ring

/-- Isomorphism `ClPQ 5 5 ≃ₐ[ℝ] Cl55`. -/
def clPQ55EquivCl55 : ClPQ 5 5 ≃ₐ[ℝ] Cl55 :=
  CliffordAlgebra.equivOfIsometry realQuad55IsoQ55

/-- Real `32 × 32` matrix realization `ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ` via
`Cl55TensorPinRealization.cl55PlusToMat32`. -/
def clPQ55EquivMat32 : ClPQ 5 5 ≃ₐ[ℝ] Matrix (Fin 32) (Fin 32) ℝ :=
  clPQ55EquivCl55.trans
    (cl55PlusToMat32.trans
      ((InfoGeometry.Clifford.TowerMatrix.matEquivFinPowTwo 5).trans
        (Matrix.reindexAlgEquiv ℝ ℝ (finCongr (by norm_num : 2 ^ 5 = 32)))))

/-- T16 non-commutativity witness inside `ClPQ (p + 1) (q + 1)` and `ClPQ p q ⊗[ℝ] ClPQ 1 1`. -/
theorem clPQ_succ_succ_noncomm_witness (p q : ℕ) :
    ePlus p q * eMinus p q ≠ eMinus p q * ePlus p q := by
  intro h
  have h0 : (2 : ℝ) • gamma11 p q = 0 := by
    rw [two_smul]
    calc
      gamma11 p q + gamma11 p q = ePlus p q * eMinus p q + ePlus p q * eMinus p q := rfl
      _ = ePlus p q * eMinus p q + eMinus p q * ePlus p q := by rw [h]
      _ = 0 := ePlus_eMinus_anticomm p q
  have h1 : gamma11 p q = 0 := (smul_eq_zero.mp h0).resolve_left two_ne_zero
  have hsq := gamma11_sq p q
  rw [h1, mul_zero] at hsq
  have h01 : (0 : ClPQ (p + 1) (q + 1)) = 1 := hsq
  have halg := congrArg (fun x => clPQTensorCl11Equiv p q |>.symm x) h01
  simp at halg

/-- T16 non-commutativity witness in `ClPQ 1 1` (zero-binder closed witness). -/
theorem clPQ11_exists_noncomm :
    ∃ A B : ClPQ 1 1, A * B ≠ B * A :=
  ⟨ePlus 0 0, eMinus 0 0, clPQ_succ_succ_noncomm_witness 0 0⟩

/-- T16 non-commutativity witness in `Matrix (Fin 16) (Fin 16) (ClPQ p q)`. -/
theorem mat16_clPQ_exists_noncomm (p q : ℕ) :
    ∃ A B : Matrix (Fin 16) (Fin 16) (ClPQ p q), A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 16) (Fin 16) (ClPQ p q) => M 0 0) h
    simp [Matrix.mul_apply, Matrix.single_apply] at h00⟩

/-- T16 non-commutativity witness in `Matrix (Fin 16) (Fin 16) (ClPQ 0 0)`. -/
theorem mat16_cl00_exists_noncomm :
    ∃ A B : Matrix (Fin 16) (Fin 16) (ClPQ 0 0), A * B ≠ B * A :=
  mat16_clPQ_exists_noncomm 0 0

/-- T16 non-commutativity witness in `Matrix (Fin 16) (Fin 16) ℝ`. -/
theorem mat16_real_exists_noncomm :
    ∃ A B : Matrix (Fin 16) (Fin 16) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 16) (Fin 16) ℝ => M 0 0) h
    simp [Matrix.mul_apply, Matrix.single_apply] at h00⟩

/-- T16 non-commutativity witness in `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32_exists_noncomm :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨Matrix.single 0 1 1, Matrix.single 1 0 1, by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 32) (Fin 32) ℝ => M 0 0) h
    simp [Matrix.mul_apply, Matrix.single_apply] at h00⟩

/-! ## Section 3: `4N × 4N` Real Krein Double-Graded Space `(Fin 2 × Fin 2) × Fin N → ℝ` -/

/-- Index type for `4N` real Krein double-graded space:
first `Fin 2` = Krein chiral sheet (`0` positive, `1` negative),
second `Fin 2` = complex/Nambu doubling (`0`, `1`),
`Fin N` = spatial/mode index. -/
abbrev KreinDoubleIdx (N : ℕ) := (Fin 2 × Fin 2) × Fin N

/-- `4N`-dimensional real Krein double-graded vector space. -/
abbrev KreinDoubleSpace (N : ℕ) := KreinDoubleIdx N → ℝ

/-- `4N × 4N` real matrix algebra over the double-graded index `(Fin 2 × Fin 2) × Fin N`. -/
abbrev KreinDoubleMat (N : ℕ) := Matrix (KreinDoubleIdx N) (KreinDoubleIdx N) ℝ

/-- Index equivalence `(Fin 2 × Fin 2) × Fin N ≃ Fin (4 * N)`. -/
def kreinDoubleFinEquiv (N : ℕ) : KreinDoubleIdx N ≃ Fin (4 * N) :=
  ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin N))).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- Matrix algebra isomorphism `KreinDoubleMat N ≃ₐ[ℝ] Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ`. -/
def kreinDoubleMatEquivFin (N : ℕ) :
    KreinDoubleMat N ≃ₐ[ℝ] Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ :=
  Matrix.reindexAlgEquiv ℝ ℝ (kreinDoubleFinEquiv N)

/-- Sign factor `(+1)` for index `0` and `(-1)` for index `1`. -/
def fin2Sign (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -1

@[simp] theorem fin2Sign_zero : fin2Sign 0 = 1 := rfl
@[simp] theorem fin2Sign_one : fin2Sign 1 = -1 := rfl

theorem fin2Sign_sq (i : Fin 2) : fin2Sign i * fin2Sign i = 1 := by
  fin_cases i <;> norm_num [fin2Sign]

/-- Krein fundamental chiral symmetry `Σ_K = σ₃ ⊗ I₂ ⊗ I_N` (`Σ_K^2 = +I`). -/
def sigmaK (N : ℕ) : KreinDoubleMat N :=
  Matrix.diagonal fun p => fin2Sign p.1.1

/-- Complex / Nambu grading involution `τ₃ = I₂ ⊗ σ₃ ⊗ I_N` (`τ₃^2 = +I`). -/
def tau3 (N : ℕ) : KreinDoubleMat N :=
  Matrix.diagonal fun p => fin2Sign p.1.2

/-- Complex structure `J = I₂ ⊗ (iσ₂) ⊗ I_N` (`J^2 = -I`, anticommuting with `τ₃`). -/
def nambuJ (N : ℕ) : KreinDoubleMat N :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.2 = q.2 then
      (if p.1.2 = 0 ∧ q.1.2 = 1 then -1 else if p.1.2 = 1 ∧ q.1.2 = 0 then 1 else 0)
    else 0

/-- Nambu sheet flip `τ₁ = I₂ ⊗ σ₁ ⊗ I_N` (`τ₁^2 = +I`, anticommuting with `τ₃`). -/
def nambuTau1 (N : ℕ) : KreinDoubleMat N :=
  Matrix.of fun p q =>
    if p.1.1 = q.1.1 ∧ p.2 = q.2 ∧ p.1.2 ≠ q.1.2 then 1 else 0

/-- Krein modular sheet swap `K_swap = σ₁ ⊗ I₂ ⊗ I_N` (`K_swap^2 = +I`, anticommuting with `Σ_K`). -/
def kreinSwap (N : ℕ) : KreinDoubleMat N :=
  Matrix.of fun p q =>
    if p.1.1 ≠ q.1.1 ∧ p.1.2 = q.1.2 ∧ p.2 = q.2 then 1 else 0

theorem sigmaK_sq (N : ℕ) : sigmaK N * sigmaK N = 1 := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [sigmaK, fin2Sign_sq]
  · simp [sigmaK, h]

theorem sigmaK_transpose (N : ℕ) : (sigmaK N)ᵀ = sigmaK N := by
  simp [sigmaK]

theorem tau3_sq (N : ℕ) : tau3 N * tau3 N = 1 := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [tau3, fin2Sign_sq]
  · simp [tau3, h]

theorem tau3_transpose (N : ℕ) : (tau3 N)ᵀ = tau3 N := by
  simp [tau3]

theorem sigmaK_comm_tau3 (N : ℕ) : sigmaK N * tau3 N = tau3 N * sigmaK N := by
  ext p q
  simp only [sigmaK, tau3, Matrix.diagonal_mul_diagonal]
  by_cases h : p = q
  · subst h; simp [mul_comm]
  · simp [h]

theorem nambuJ_sq (N : ℕ) : nambuJ N * nambuJ N = -1 := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  simp only [Matrix.mul_apply, nambuJ, Matrix.of_apply, Matrix.neg_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases hs : sp = sq
  · subst hs
    by_cases hi : ip = iq
    · subst hi
      rw [Finset.sum_eq_single sp
        (fun s _ hs => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hs])
        (fun h => absurd (Finset.mem_univ sp) h)]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single ip
        (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi])
        (fun h => absurd (Finset.mem_univ ip) h)]
      rw [Fin.sum_univ_two]
      fin_cases ap <;> fin_cases aq <;> norm_num
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro s _
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro i _
        by_cases h1 : ip = i
        · subst h1; simp [hi]
        · simp [h1]
  · rw [Finset.sum_eq_zero]
    · simp [hs]
    · intro s _
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro i _
      by_cases h1 : sp = s
      · subst h1; simp [hs]
      · simp [h1]

theorem nambuJ_transpose (N : ℕ) : (nambuJ N)ᵀ = -nambuJ N := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  simp only [Matrix.transpose_apply, Matrix.neg_apply, nambuJ, Matrix.of_apply]
  by_cases h : sp = sq ∧ ip = iq
  · rcases h with ⟨rfl, rfl⟩
    fin_cases ap <;> fin_cases aq <;> norm_num
  · have h' : ¬ (sq = sp ∧ iq = ip) := fun ⟨hs, hi⟩ => h ⟨hs.symm, hi.symm⟩
    simp [h, h']

theorem nambuJ_anticomm_tau3 (N : ℕ) : nambuJ N * tau3 N + tau3 N * nambuJ N = 0 := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  rw [Matrix.add_apply, Matrix.zero_apply]
  dsimp [nambuJ, tau3]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  by_cases h : sp = sq ∧ ip = iq
  · rcases h with ⟨rfl, rfl⟩
    fin_cases ap <;> fin_cases aq <;> norm_num [fin2Sign]
  · simp [h]

theorem nambuJ_comm_sigmaK (N : ℕ) : nambuJ N * sigmaK N = sigmaK N * nambuJ N := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  dsimp [nambuJ, sigmaK]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  by_cases h : sp = sq ∧ ip = iq
  · rcases h with ⟨rfl, rfl⟩
    simp [mul_comm]
  · simp [h]

theorem nambuTau1_sq (N : ℕ) : nambuTau1 N * nambuTau1 N = 1 := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  simp only [Matrix.mul_apply, nambuTau1, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases hs : sp = sq
  · subst hs
    by_cases hi : ip = iq
    · subst hi
      rw [Finset.sum_eq_single sp
        (fun s _ hs => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hs])
        (fun h => absurd (Finset.mem_univ sp) h)]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single ip
        (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi])
        (fun h => absurd (Finset.mem_univ ip) h)]
      rw [Fin.sum_univ_two]
      fin_cases ap <;> fin_cases aq <;> norm_num
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro s _
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro i _
        by_cases h1 : ip = i
        · subst h1; simp [hi]
        · simp [h1]
  · rw [Finset.sum_eq_zero]
    · simp [hs]
    · intro s _
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro i _
      by_cases h1 : sp = s
      · subst h1; simp [hs]
      · simp [h1]

theorem nambuTau1_anticomm_tau3 (N : ℕ) :
    nambuTau1 N * tau3 N + tau3 N * nambuTau1 N = 0 := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  rw [Matrix.add_apply, Matrix.zero_apply]
  dsimp [nambuTau1, tau3]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  by_cases h : sp = sq ∧ ip = iq ∧ ap ≠ aq
  · rcases h with ⟨rfl, rfl, hap⟩
    fin_cases ap <;> fin_cases aq <;> simp [fin2Sign]
  · simp [h]

theorem nambuTau1_mul_tau3 (N : ℕ) : nambuTau1 N * tau3 N = nambuJ N := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  dsimp [tau3, nambuTau1, nambuJ]
  rw [Matrix.mul_diagonal]
  simp only [Matrix.of_apply]
  by_cases h : sp = sq ∧ ip = iq
  · rcases h with ⟨rfl, rfl⟩
    fin_cases ap <;> fin_cases aq <;> simp [fin2Sign]
  · have h' : ¬ (sp = sq ∧ ip = iq ∧ ap ≠ aq) := fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩
    simp [h, h']

theorem kreinSwap_sq (N : ℕ) : kreinSwap N * kreinSwap N = 1 := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  simp only [Matrix.mul_apply, kreinSwap, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  by_cases ha : ap = aq
  · subst ha
    by_cases hi : ip = iq
    · subst hi
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single ap
        (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [ha])
        (fun h => absurd (Finset.mem_univ ap) h)]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single ip
        (fun i _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi])
        (fun h => absurd (Finset.mem_univ ip) h)]
      rw [Fin.sum_univ_two]
      fin_cases sp <;> fin_cases sq <;> norm_num
    · rw [Finset.sum_eq_zero]
      · simp [hi]
      · intro s _
        apply Finset.sum_eq_zero
        intro a _
        apply Finset.sum_eq_zero
        intro i _
        by_cases h1 : ip = i
        · subst h1; simp [hi]
        · simp [h1]
  · rw [Finset.sum_eq_zero]
    · simp [ha]
    · intro s _
      apply Finset.sum_eq_zero
      intro a _
      apply Finset.sum_eq_zero
      intro i _
      by_cases h1 : ap = a
      · subst h1; simp [ha]
      · simp [h1]

theorem kreinSwap_anticomm_sigmaK (N : ℕ) :
    kreinSwap N * sigmaK N + sigmaK N * kreinSwap N = 0 := by
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  rw [Matrix.add_apply, Matrix.zero_apply]
  dsimp [sigmaK, kreinSwap]
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.of_apply]
  by_cases h : sp ≠ sq ∧ ap = aq ∧ ip = iq
  · rcases h with ⟨hsp, hap, hiq⟩
    fin_cases sp <;> fin_cases sq <;> simp [hap, hiq, fin2Sign]
  · simp [h]

private theorem real_add_self_ne_zero_of_one {a : ℝ} (ha : a = 1) (hs : a + a = 0) : False := by
  rw [ha] at hs
  norm_num at hs

private theorem real_add_self_ne_zero_of_neg_one {a : ℝ} (ha : a = -1) (hs : a + a = 0) : False := by
  rw [ha] at hs
  norm_num at hs

/-- T16 non-commutativity witnesses on `4N × 4N` real Krein double-graded matrices. -/
theorem kreinDoubleMat_noncomm_witnesses (N : ℕ) (hN : 0 < N) :
    sigmaK N * kreinSwap N ≠ kreinSwap N * sigmaK N ∧
      tau3 N * nambuJ N ≠ nambuJ N * tau3 N := by
  let i0 : Fin N := ⟨0, hN⟩
  refine ⟨?_, ?_⟩
  · intro h
    have h01 := congrArg (fun M : KreinDoubleMat N => M ((0, 0), i0) ((1, 0), i0)) h
    have hsum := congrArg (fun M : KreinDoubleMat N => M ((0, 0), i0) ((1, 0), i0))
      (kreinSwap_anticomm_sigmaK N)
    simp only [Matrix.add_apply, Matrix.zero_apply] at hsum
    have hval : (sigmaK N * kreinSwap N) ((0, 0), i0) ((1, 0), i0) = 1 := by
      dsimp [sigmaK, kreinSwap]
      rw [Matrix.diagonal_mul]
      simp [fin2Sign]
    rw [← h01] at hsum
    exact real_add_self_ne_zero_of_one hval hsum
  · intro h
    have h01 := congrArg (fun M : KreinDoubleMat N => M ((0, 0), i0) ((0, 1), i0)) h
    have hsum := congrArg (fun M : KreinDoubleMat N => M ((0, 0), i0) ((0, 1), i0))
      (nambuJ_anticomm_tau3 N)
    simp only [Matrix.add_apply, Matrix.zero_apply] at hsum
    have hval : (tau3 N * nambuJ N) ((0, 0), i0) ((0, 1), i0) = -1 := by
      dsimp [tau3, nambuJ]
      rw [Matrix.diagonal_mul]
      simp [fin2Sign]
    rw [← h01] at hsum
    exact real_add_self_ne_zero_of_neg_one hval hsum

/-- T16 closed non-commutativity witness on `KreinDoubleMat 1`. -/
theorem kreinDoubleMat1_exists_noncomm :
    ∃ A B : KreinDoubleMat 1, A * B ≠ B * A :=
  ⟨sigmaK 1, kreinSwap 1, (kreinDoubleMat_noncomm_witnesses 1 Nat.one_pos).1⟩

/-- Four chiral/Krein Peirce projectors `P_{s,a} = 1/4 (1 + ε_s Σ_K) (1 + ε_a τ₃)`. -/
def peirceProj (N : ℕ) (s a : Fin 2) : KreinDoubleMat N :=
  (⅟(4 : ℝ)) • ((1 + fin2Sign s • sigmaK N) * (1 + fin2Sign a • tau3 N))

theorem peirceProj_eq_diagonal (N : ℕ) (s a : Fin 2) :
    peirceProj N s a =
      Matrix.diagonal (fun p : KreinDoubleIdx N => if p.1.1 = s ∧ p.1.2 = a then 1 else 0) := by
  dsimp [peirceProj, sigmaK, tau3]
  have h1 : (1 : KreinDoubleMat N) + fin2Sign s • Matrix.diagonal (fun p : KreinDoubleIdx N => fin2Sign p.1.1) =
      Matrix.diagonal (fun p => 1 + fin2Sign s * fin2Sign p.1.1) := by
    ext p q
    by_cases h : p = q <;> simp [h]
  have h2 : (1 : KreinDoubleMat N) + fin2Sign a • Matrix.diagonal (fun p : KreinDoubleIdx N => fin2Sign p.1.2) =
      Matrix.diagonal (fun p => 1 + fin2Sign a * fin2Sign p.1.2) := by
    ext p q
    by_cases h : p = q <;> simp [h]
  rw [h1, h2, Matrix.diagonal_mul_diagonal]
  ext ⟨⟨sp, ap⟩, ip⟩ ⟨⟨sq, aq⟩, iq⟩
  by_cases hpq : ((sp, ap), ip) = ((sq, aq), iq)
  · rw [hpq]
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, ↓reduceIte, smul_eq_mul]
    fin_cases s <;> fin_cases a <;> fin_cases sq <;> fin_cases aq <;> norm_num [fin2Sign]
  · simp [hpq]

theorem peirceProj_apply (N : ℕ) (s a : Fin 2) (p q : KreinDoubleIdx N) :
    peirceProj N s a p q = if p = q ∧ p.1.1 = s ∧ p.1.2 = a then 1 else 0 := by
  rw [peirceProj_eq_diagonal]
  by_cases hpq : p = q
  · rw [hpq]; simp
  · simp [hpq]

theorem peirceProj_mul (N : ℕ) (s a s' a' : Fin 2) :
    peirceProj N s a * peirceProj N s' a' =
      if s = s' ∧ a = a' then peirceProj N s a else 0 := by
  rw [peirceProj_eq_diagonal, peirceProj_eq_diagonal, Matrix.diagonal_mul_diagonal]
  by_cases h : s = s' ∧ a = a'
  · rcases h with ⟨rfl, rfl⟩
    simp only [and_self, ↓reduceIte]
    congr 1; funext p; split_ifs <;> norm_num
  · simp only [h, ↓reduceIte]
    rw [← Matrix.diagonal_zero]
    congr 1
    funext ⟨⟨sp, ap⟩, ip⟩
    fin_cases s <;> fin_cases a <;> fin_cases s' <;> fin_cases a' <;>
      fin_cases sp <;> fin_cases ap <;>
      first | exact absurd ⟨rfl, rfl⟩ h | norm_num

theorem peirceProj_idem (N : ℕ) (s a : Fin 2) :
    peirceProj N s a * peirceProj N s a = peirceProj N s a := by
  simp [peirceProj_mul]

theorem peirceProj_sum_eq_one (N : ℕ) :
    peirceProj N 0 0 + peirceProj N 0 1 + peirceProj N 1 0 + peirceProj N 1 1 = 1 := by
  ext p q
  simp only [Matrix.add_apply, peirceProj_apply, Matrix.one_apply]
  by_cases hpq : p = q
  · subst hpq
    rcases p with ⟨⟨sp, ap⟩, ip⟩
    fin_cases sp <;> fin_cases ap <;> norm_num
  · simp [hpq]

theorem peirceProj_trace (N : ℕ) (s a : Fin 2) :
    Matrix.trace (peirceProj N s a) = (N : ℝ) := by
  rw [peirceProj_eq_diagonal, Matrix.trace_diagonal]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s
    (fun s' _ hs' => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [hs'])
    (fun h => absurd (Finset.mem_univ s) h)]
  rw [Finset.sum_eq_single a
    (fun a' _ ha' => Finset.sum_eq_zero fun _ _ => by simp [ha'])
    (fun h => absurd (Finset.mem_univ a) h)]
  simp

theorem peirceProj_krein_selfAdjoint (N : ℕ) (s a : Fin 2) :
    sigmaK N * (peirceProj N s a)ᵀ * sigmaK N = peirceProj N s a := by
  rw [peirceProj_eq_diagonal]
  dsimp [sigmaK]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1
  funext ⟨⟨sp, ap⟩, ip⟩
  rw [mul_assoc, mul_comm (if sp = s ∧ ap = a then (1 : ℝ) else 0), ← mul_assoc,
    fin2Sign_sq, one_mul]

/-- Indefinite Krein bilinear form of signature `(2N, 2N)` on `KreinDoubleSpace N`. -/
def kreinForm (N : ℕ) (u v : KreinDoubleSpace N) : ℝ :=
  ∑ p : KreinDoubleIdx N, fin2Sign p.1.1 * (u p * v p)

/-- Associated Krein quadratic form of signature `(2N, 2N)`. -/
def kreinQuad (N : ℕ) : QuadraticForm ℝ (KreinDoubleSpace N) :=
  QuadraticMap.weightedSumSquares ℝ (fun p : KreinDoubleIdx N => fin2Sign p.1.1)

@[simp] theorem kreinQuad_apply (N : ℕ) (u : KreinDoubleSpace N) :
    kreinQuad N u = ∑ p : KreinDoubleIdx N, fin2Sign p.1.1 * (u p * u p) := by
  simp [kreinQuad, QuadraticMap.weightedSumSquares_apply, smul_eq_mul, mul_comm, mul_assoc]

private def kreinSplitEquiv (N : ℕ) :
    KreinDoubleIdx N ≃ (Fin (2 * N) ⊕ Fin (2 * N)) :=
  let eProd : Fin 2 × (Fin 2 × Fin N) ≃ (Fin 2 × Fin N) ⊕ (Fin 2 × Fin N) :=
    { toFun := fun ⟨s, a, i⟩ => if s = 0 then Sum.inl (a, i) else Sum.inr (a, i)
      invFun := fun
        | Sum.inl (a, i) => (0, a, i)
        | Sum.inr (a, i) => (1, a, i)
      left_inv := fun ⟨s, a, i⟩ => by fin_cases s <;> rfl
      right_inv := fun x => by cases x <;> rfl }
  (Equiv.prodAssoc (Fin 2) (Fin 2) (Fin N)).trans
    (eProd.trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv))

/-- Exact `(2N, 2N)` split signature balance: `kreinQuad N` is isometric to `realQuad (2 * N) (2 * N)`. -/
def kreinQuad_isometry_realQuad (N : ℕ) :
    (kreinQuad N).IsometryEquiv (realQuad (2 * N) (2 * N)) where
  toFun u :=
    (fun j => u ((kreinSplitEquiv N).symm (Sum.inl j)),
     fun j => u ((kreinSplitEquiv N).symm (Sum.inr j)))
  invFun w p :=
    match kreinSplitEquiv N p with
    | Sum.inl j => w.1 j
    | Sum.inr j => w.2 j
  left_inv u := by
    ext p
    have hp : (kreinSplitEquiv N).symm (kreinSplitEquiv N p) = p := Equiv.symm_apply_apply _ _
    cases h : kreinSplitEquiv N p with
    | inl j => rw [h] at hp; simp [h, hp]
    | inr j => rw [h] at hp; simp [h, hp]
  right_inv w := by
    ext j <;> simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_app' u := by
    rw [kreinQuad_apply, realQuad, QuadraticMap.prod_apply, neg_apply]
    simp only [posQuad, QuadraticMap.pi_apply, QuadraticMap.sq_apply]
    have hsum :
        (∑ x : Fin (2 * N) ⊕ Fin (2 * N),
          match x with
          | Sum.inl j => u ((kreinSplitEquiv N).symm (Sum.inl j)) *
              u ((kreinSplitEquiv N).symm (Sum.inl j))
          | Sum.inr j => -(u ((kreinSplitEquiv N).symm (Sum.inr j)) *
              u ((kreinSplitEquiv N).symm (Sum.inr j)))) =
        ∑ p : KreinDoubleIdx N, fin2Sign p.1.1 * (u p * u p) := by
      rw [← Equiv.sum_comp (kreinSplitEquiv N)]
      refine Finset.sum_congr rfl fun ⟨⟨s, a⟩, i⟩ _ => ?_
      fin_cases s <;> simp [kreinSplitEquiv, fin2Sign]
    rw [← hsum, Fintype.sum_sum_type, Finset.sum_neg_distrib]

theorem kreinQuad_plusSheet_nonneg (N : ℕ) (u : KreinDoubleSpace N)
    (hu : ∀ a i, u ((1, a), i) = 0) : 0 ≤ kreinQuad N u := by
  rw [kreinQuad_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h1 : (∑ a : Fin 2, ∑ i : Fin N, fin2Sign 1 * (u ((1, a), i) * u ((1, a), i))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro i _
    simp [hu a i]
  rw [h1, add_zero]
  apply Finset.sum_nonneg
  intro a _
  apply Finset.sum_nonneg
  intro i _
  simp [fin2Sign, mul_self_nonneg]

theorem kreinQuad_minusSheet_nonpos (N : ℕ) (u : KreinDoubleSpace N)
    (hu : ∀ a i, u ((0, a), i) = 0) : kreinQuad N u ≤ 0 := by
  rw [kreinQuad_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 : (∑ a : Fin 2, ∑ i : Fin N, fin2Sign 0 * (u ((0, a), i) * u ((0, a), i))) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro i _
    simp [hu a i]
  rw [h0, zero_add]
  apply Finset.sum_nonpos
  intro a _
  apply Finset.sum_nonpos
  intro i _
  simp only [fin2Sign_one, neg_mul, one_mul, Left.neg_nonpos_iff]
  exact mul_self_nonneg _

/-- Packaged `4N × 4N` real Krein double-graded datum (with constructive `Inhabited` witness). -/
structure KreinDoubleGradedDatum (N : ℕ) where
  sigmaKOp : KreinDoubleMat N
  tau3Op : KreinDoubleMat N
  nambuJOp : KreinDoubleMat N
  kreinSwapOp : KreinDoubleMat N
  sigmaK_sq : sigmaKOp * sigmaKOp = 1
  tau3_sq : tau3Op * tau3Op = 1
  nambuJ_sq : nambuJOp * nambuJOp = -1
  kreinSwap_sq : kreinSwapOp * kreinSwapOp = 1
  comm_gradings : sigmaKOp * tau3Op = tau3Op * sigmaKOp

/-- Constructive canonical witness for `KreinDoubleGradedDatum N`. -/
def canonicalKreinDoubleGradedDatum (N : ℕ) : KreinDoubleGradedDatum N where
  sigmaKOp := sigmaK N
  tau3Op := tau3 N
  nambuJOp := nambuJ N
  kreinSwapOp := kreinSwap N
  sigmaK_sq := sigmaK_sq N
  tau3_sq := tau3_sq N
  nambuJ_sq := nambuJ_sq N
  kreinSwap_sq := kreinSwap_sq N
  comm_gradings := sigmaK_comm_tau3 N

instance (N : ℕ) : Inhabited (KreinDoubleGradedDatum N) :=
  ⟨canonicalKreinDoubleGradedDatum N⟩

/-! ## Section 4: Explicit Bridge to `Krein/SplitOctonionDoubleKreinSheetBridge.lean` (`N = 3`) -/

/-- Embed `H3 = DoubledSpace E3` (`2 * 3` dimensions) into the `a = 0` sector of
`KreinDoubleSpace 3` (`4 * 3` dimensions). -/
def doubledToKreinDouble3 : H3 →ₗ[ℝ] KreinDoubleSpace 3 where
  toFun z p :=
    match p.1 with
    | (0, 0) => WithLp.fst z p.2
    | (1, 0) => WithLp.snd z p.2
    | _ => 0
  map_add' x y := by
    ext ⟨⟨s, a⟩, i⟩
    fin_cases s <;> fin_cases a <;> simp
  map_smul' r x := by
    ext ⟨⟨s, a⟩, i⟩
    fin_cases s <;> fin_cases a <;> simp

/-- Project the `a = 0` sector of `KreinDoubleSpace 3` back to `H3 = DoubledSpace E3`. -/
def kreinDouble3ToDoubled : KreinDoubleSpace 3 →ₗ[ℝ] H3 where
  toFun u := to_doubled (WithLp.toLp 2 fun i => u ((0, 0), i))
    (WithLp.toLp 2 fun i => u ((1, 0), i))
  map_add' _ _ := by apply DoubledSpace.ext <;> ext <;> rfl
  map_smul' _ _ := by apply DoubledSpace.ext <;> ext <;> rfl

theorem kreinDouble3ToDoubled_comp_doubledToKreinDouble3 (z : H3) :
    kreinDouble3ToDoubled (doubledToKreinDouble3 z) = z := by
  apply DoubledSpace.ext <;> ext i <;> simp [kreinDouble3ToDoubled, doubledToKreinDouble3, to_doubled]

/-- `kreinSwap 3` on `KreinDoubleSpace 3` intertwines `modular_j` on `H3`. -/
theorem kreinDouble3_modularSwap (z : H3) :
    (kreinSwap 3).mulVec (doubledToKreinDouble3 z) =
      doubledToKreinDouble3 (modular_j (E := E3) z) := by
  ext ⟨⟨s, a⟩, i⟩
  rw [Matrix.mulVec, dotProduct]
  simp only [kreinSwap, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Finset.sum_eq_single i
    (fun j _ hj => Finset.sum_eq_zero fun _ _ => by simp [hj.symm])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases s <;> fin_cases a <;> simp [doubledToKreinDouble3, modular_j]

/-- `sigmaK 3` on `KreinDoubleSpace 3` intertwines `spectral_epsilon` on `H3`. -/
theorem kreinDouble3_sigmaK (z : H3) :
    (sigmaK 3).mulVec (doubledToKreinDouble3 z) =
      doubledToKreinDouble3 (spectral_epsilon (E := E3) z) := by
  ext ⟨⟨s, a⟩, i⟩
  dsimp [sigmaK]
  rw [Matrix.mulVec_diagonal]
  fin_cases s <;> fin_cases a <;> simp [doubledToKreinDouble3, fin2Sign]

/-- On `doubledToKreinDouble3 z`, `kreinQuad 3` equals `‖WithLp.fst z‖^2 - ‖WithLp.snd z‖^2`. -/
theorem kreinDouble3_kreinQuad (z : H3) :
    kreinQuad 3 (doubledToKreinDouble3 z) = ‖WithLp.fst z‖ ^ 2 - ‖WithLp.snd z‖ ^ 2 := by
  rw [kreinQuad_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [fin2Sign_zero, fin2Sign_one, one_mul, neg_mul, doubledToKreinDouble3]
  have hf : ‖WithLp.fst z‖ ^ 2 = ∑ i : Fin 3, WithLp.fst z i * WithLp.fst z i := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, pow_two]
  have hs : ‖WithLp.snd z‖ ^ 2 = ∑ i : Fin 3, WithLp.snd z i * WithLp.snd z i := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Real.norm_eq_abs, pow_two]
  rw [hf, hs]
  simp [Finset.sum_const_zero]
  ring

/-- Coordinate bridge from `KreinDoubleSpace 3` to `SplitOctonion ℝ` via `doubledToSplitOctonion`. -/
def kreinDouble3ToSplitOctonion (u : KreinDoubleSpace 3) : SplitOctonion ℝ :=
  doubledToSplitOctonion (kreinDouble3ToDoubled u)

theorem kreinDouble3ToSplitOctonion_doubled (z : H3) :
    kreinDouble3ToSplitOctonion (doubledToKreinDouble3 z) = doubledToSplitOctonion z := by
  dsimp [kreinDouble3ToSplitOctonion]
  rw [kreinDouble3ToDoubled_comp_doubledToKreinDouble3]

theorem kreinDouble3ToSplitOctonion_creation (z : H3) :
    kreinDouble3ToSplitOctonion (doubledToKreinDouble3 (concreteCARCreation (E := E3) z)) =
      sheetPlus (vec3OfEuclidean (WithLp.snd z)) := by
  rw [kreinDouble3ToSplitOctonion_doubled, creation_encodes_as_positiveSheet]

theorem kreinDouble3ToSplitOctonion_annihilation (z : H3) :
    kreinDouble3ToSplitOctonion (doubledToKreinDouble3 (concreteCARAnnihilation (E := E3) z)) =
      sheetMinus (vec3OfEuclidean (WithLp.fst z)) := by
  rw [kreinDouble3ToSplitOctonion_doubled, annihilation_encodes_as_negativeSheet]

theorem kreinDouble3_peirce_plusSheet (z : H3) :
    kreinDouble3ToSplitOctonion ((peirceProj 3 0 0).mulVec (doubledToKreinDouble3 z)) =
      sheetPlus (vec3OfEuclidean (WithLp.fst z)) := by
  have hmv : (peirceProj 3 0 0).mulVec (doubledToKreinDouble3 z) =
      doubledToKreinDouble3 (plusPoint (E := E3) (WithLp.fst z)) := by
    ext ⟨⟨s, a⟩, i⟩
    rw [peirceProj_eq_diagonal, Matrix.mulVec_diagonal]
    fin_cases s <;> fin_cases a <;> simp [doubledToKreinDouble3, plusPoint]
  rw [hmv, kreinDouble3ToSplitOctonion_doubled]
  rfl

theorem kreinDouble3_peirce_minusSheet (z : H3) :
    kreinDouble3ToSplitOctonion ((peirceProj 3 1 0).mulVec (doubledToKreinDouble3 z)) =
      sheetMinus (vec3OfEuclidean (WithLp.snd z)) := by
  have hmv : (peirceProj 3 1 0).mulVec (doubledToKreinDouble3 z) =
      doubledToKreinDouble3 (minusPoint (E := E3) (WithLp.snd z)) := by
    ext ⟨⟨s, a⟩, i⟩
    rw [peirceProj_eq_diagonal, Matrix.mulVec_diagonal]
    fin_cases s <;> fin_cases a <;> simp [doubledToKreinDouble3, minusPoint]
  rw [hmv, kreinDouble3ToSplitOctonion_doubled]
  rfl

end InfoGeometry.Clifford.BottPeriodicityKreinDoubleGrading
