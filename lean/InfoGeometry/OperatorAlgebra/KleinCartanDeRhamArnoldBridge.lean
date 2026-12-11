/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.Canonical.CurvedZ2GradedDGA
import InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
import InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
import InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge
import InfoGeometry.OperatorAlgebra.AssociativeOperatorZornCartanPeirce
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Felix Klein Isotropy, Grassmann–Krein Projector, Cartan–De Rham `GradedDGA`, & Weyl–Arnold `sdiff(T²)` (F19–F20)

This module formalizes F19–F20 while deduplicating shared primitives against
`SplitAtomDoubling.Basic` (`Block2`), `TomitaMobiusKreinR3Bridge` (`gradeEps`,
`automorphyJ`, `ringMobiusBlock`, `hermKernel`, `star_inv_of_selfAdjoint`,
`hermKernel_diag_selfAdjoint`), `ChiralKreinCayleyDicksonBridge` (`chiralDiag`,
`projPlus`, `projMinus`, `sheetSwap`, `IsUnitaryUnit`, `IsKreinUnit`, `kreinMetric`,
`chiralDiag_mul_inv`, `chiralDiag_inv_mul`), `AssociativeOperatorZornCartanPeirce`
(`ZornBlock`, `grading`, `cartanInvolution`), `OperatorZornMatrix` (`ringEquivMatrix`),
`NoncommCyclotomicGaloisBridge` (`CyclotomicData`, `block2CyclotomicData2`, `invEpsUnit`,
`sheetSwapUnit`, `invEps_sheetSwap_weyl`), and the existing concrete witness in
`OpCDCayleyDicksonCocycle.mat2C_noncomm_witness`:

1. **Klein Isotropy & Grassmann–Krein Projector (F19 repaired)**:
   - Two-sided `klein_isotropy_of_zero_eq_chiralKrein` (for `G : (Block2 A)ˣ` and
     `hΩ : IsSelfAdjoint (Ω : A)`, proving both left and right unitarity/Krein-unitarity)
     and `klein_isotropy_of_zero_units_eq_chiralKrein`.
   - `homCol`, `grassmannProjector`, `grassmannProjector_idem_krein_equivariant`
     (idempotency, Krein self-adjointness, and Möbius equivariance via
     `ringMobiusBlock` and `automorphyJ`).
   - Concrete `z = 0` Peirce bridge: `grassmannProjector (chiralDiag 1 Ω) 0 Ω = projMinus`
     and `sheetSwap * grassmannProjector (chiralDiag 1 Ω) 0 Ω * sheetSwap = projPlus`.
2. **Cartan Symmetric Space & Noncommutative De Rham `GradedDGA` (Node 0 → Node 1 Berry Edge)**:
   - `cartanInv`, `cartan_symmetric_space_brackets`, `ringEquivMatrix_cartanInvolution`
     (bridging `AssociativeOperatorZornCartanPeirce.grading` / `cartanInvolution`), and
     concrete `Mat2C` Cartan split `cartanInv_mat2C_split`.
   - `structure GradedDGA` with `d_one`, `ε_inv_of_even`,
     `d_inv_of_even`, `maurerCartan`, `maurerCartan_eq_zero`, `curvature`,
     `bianchi_identity`, `gaugeTransform`, `curvature_gauge_covariant`,
     `grassmannConn`, `grassmannConn_parallel_curvature_bianchi`, `liftBlock2`,
     `grassmannProjector_berry_parallel_curvature_bianchi`.
3. **Weyl–Arnold `sdiff(T²)` Quantum Torus (F20 repaired)**:
   - `weylMode` (`g^{m₁} h^{m₂}`, giving the quantum-torus bracket up to coboundary phase
     `ζ^{-1/2(m₁ k₂ + k₁ m₂)}`) and Weyl-symmetrized `weylSymMode` (`q^{-(m₁ m₂)} g^{m₁} h^{m₂}`
     with `q² = ζ`, eliminating the coboundary phase for the pure sine-bracket
     `weylSymMode_mul_and_sine_bracket`).
   - Telescoping Lax derivation `ad_pow_eq_sum_telescoping` and
     `arnold_euler_casimir_conservation`.
   - Explicit bridge to `NoncommCyclotomicGaloisBridge.CyclotomicData`
     (`cyclotomic_weylMode_mul_and_sdiff_bracket`, `cyclotomic_weylMode_commute_of_symp_zero`,
     and `block2_invEps_sheetSwap_weylMode`).
   - Coupled `master_klein_cartan_derham_arnold_synthesis`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge

open Matrix Finset
open scoped Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.Physics.OperatorZornMatrix
open InfoGeometry.OperatorAlgebra.AssociativeOperatorZornCartanPeirce
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge
open InfoGeometry.Canonical.NoncommCyclotomicGaloisBridge

/-! ## Node 0 (F19 Repaired): Felix Klein Isotropy & Grassmann–Krein Orthogonal Projector -/

section KleinAndGrassmann

variable {A : Type*} [Ring A] [StarRing A]

/-- Diagonal chiral unit `diag(g, h)` in `(Block2 A)ˣ`. -/
def chiralDiagUnit (g h : Aˣ) : (Block2 A)ˣ where
  val := chiralDiag (g : A) (h : A)
  inv := chiralDiag (↑g⁻¹ : A) (↑h⁻¹ : A)
  val_inv := chiralDiag_mul_inv g h
  inv_val := chiralDiag_inv_mul g h

/-- **Two-Sided Felix Klein Erlangen Isotropy (`G / K`)**:
when `Ω` is self-adjoint (`K_{-Ω} = diag(1, -Ω)` is Hermitian) and `G : (Block2 A)ˣ`
fixes `z = 0` (`G 0 1 = 0`) with invertible `(G 1 1)`, the stabilizer inside
`U(K_{-Ω})` is the two-sided chiral Krein group `U(A) × U(A, Ω)` (`G 0 0* G 0 0 = 1`,
`G 0 0 G 0 0* = 1`, `G 1 1* Ω G 1 1 = Ω`, and `G 1 1 Ω⁻¹ G 1 1* = Ω⁻¹`). -/
theorem klein_isotropy_of_zero_eq_chiralKrein {Ω : Aˣ} (hΩ : IsSelfAdjoint (Ω : A))
    (G : (Block2 A)ˣ) (h11 : IsUnit ((G : Block2 A) 1 1)) :
    ((G : Block2 A)ᴴ * chiralDiag (1 : A) (-(Ω : A)) * (G : Block2 A) =
        chiralDiag (1 : A) (-(Ω : A)) ∧ (G : Block2 A) 0 1 = 0) ↔
    ((G : Block2 A) 0 1 = 0 ∧ (G : Block2 A) 1 0 = 0 ∧
      star ((G : Block2 A) 0 0) * (G : Block2 A) 0 0 = 1 ∧
      (G : Block2 A) 0 0 * star ((G : Block2 A) 0 0) = 1 ∧
      star ((G : Block2 A) 1 1) * (Ω : A) * (G : Block2 A) 1 1 = (Ω : A) ∧
      (G : Block2 A) 1 1 * (↑Ω⁻¹ : A) * star ((G : Block2 A) 1 1) = (↑Ω⁻¹ : A)) := by
  constructor
  · rintro ⟨hG, h01⟩
    have h00 := congrFun (congrFun hG 0) 0
    have h01' := congrFun (congrFun hG 0) 1
    have h11' := congrFun (congrFun hG 1) 1
    simp [chiralDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, h01]
      at h00 h01' h11'
    rcases h11 with ⟨d, hd⟩
    have h10 : (G : Block2 A) 1 0 = 0 := by
      have hcd : star ((G : Block2 A) 1 0) * (Ω : A) * (d : A) = 0 := by
        rw [hd]
        simpa [neg_mul] using congrArg Neg.neg h01'
      have hstar0 : star ((G : Block2 A) 1 0) = 0 := by
        simpa [mul_assoc] using congrArg (fun t => t * (↑d⁻¹ : A) * (↑Ω⁻¹ : A)) hcd
      simpa [star_zero] using congrArg star hstar0
    have hg_left : star ((G : Block2 A) 0 0) * (G : Block2 A) 0 0 = 1 := by
      simpa [h10] using h00
    have hh_left : star ((G : Block2 A) 1 1) * (Ω : A) * (G : Block2 A) 1 1 = (Ω : A) := by
      simpa [neg_mul] using congrArg Neg.neg h11'
    have hGmul : (G : Block2 A) 0 0 * (↑G⁻¹ : Block2 A) 0 0 = 1 := by
      have h := congrFun (congrFun G.val_inv 0) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero,
        Matrix.one_apply_eq] at h
      exact h
    have hinv00 : (↑G⁻¹ : Block2 A) 0 0 = star ((G : Block2 A) 0 0) := by
      calc
        (↑G⁻¹ : Block2 A) 0 0
            = (star ((G : Block2 A) 0 0) * (G : Block2 A) 0 0) *
                (↑G⁻¹ : Block2 A) 0 0 := by rw [hg_left, one_mul]
        _ = star ((G : Block2 A) 0 0) *
              ((G : Block2 A) 0 0 * (↑G⁻¹ : Block2 A) 0 0) := by rw [mul_assoc]
        _ = star ((G : Block2 A) 0 0) := by rw [hGmul, mul_one]
    have hg_right : (G : Block2 A) 0 0 * star ((G : Block2 A) 0 0) = 1 := by
      rw [← hinv00]
      exact hGmul
    have hh_right : (G : Block2 A) 1 1 * (↑Ω⁻¹ : A) * star ((G : Block2 A) 1 1) = (↑Ω⁻¹ : A) := by
      rw [← hd] at hh_left ⊢
      have h_st : star (d : A) * (Ω : A) = (Ω : A) * (↑d⁻¹ : A) := by
        simpa [mul_assoc] using congrArg (· * (↑d⁻¹ : A)) hh_left
      have h_st_self : star (Ω : A) = (Ω : A) := hΩ
      have hmul : (d : A) * (↑Ω⁻¹ : A) * star (d : A) * (Ω : A) = 1 := by
        calc
          (d : A) * (↑Ω⁻¹ : A) * star (d : A) * (Ω : A)
              = (d : A) * (↑Ω⁻¹ : A) * (star (d : A) * (Ω : A)) := by rw [mul_assoc]
          _ = (d : A) * (↑Ω⁻¹ : A) * ((Ω : A) * (↑d⁻¹ : A)) := by rw [h_st]
          _ = (d : A) * ((↑Ω⁻¹ : A) * (Ω : A)) * (↑d⁻¹ : A) := by noncomm_ring
          _ = (d : A) * (↑d⁻¹ : A) := by rw [Units.inv_mul, mul_one]
          _ = 1 := Units.mul_inv d
      have hright := congrArg (· * (↑Ω⁻¹ : A)) hmul
      simpa [h_st_self, mul_assoc] using hright
    exact ⟨h01, h10, hg_left, hg_right, hh_left, hh_right⟩
  · rintro ⟨h01, h10, hg_left, _, hh_left, _⟩
    refine ⟨?_, h01⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [chiralDiag, h01, h10, hg_left, Matrix.mul_apply, Fin.sum_univ_two, hh_left]

/-- Diagonal-unit specialization connecting `klein_isotropy_of_zero_eq_chiralKrein`
directly to `IsUnitaryUnit g ∧ IsKreinUnit (Ω : A) h`. -/
theorem klein_isotropy_of_zero_units_eq_chiralKrein {Ω : Aˣ} (hΩ : IsSelfAdjoint (Ω : A))
    (g h : Aˣ) :
    ((chiralDiag (g : A) (h : A))ᴴ * chiralDiag (1 : A) (-(Ω : A)) *
        chiralDiag (g : A) (h : A) = chiralDiag (1 : A) (-(Ω : A))) ↔
      IsUnitaryUnit g ∧ IsKreinUnit (Ω : A) h := by
  have h11 : IsUnit ((chiralDiagUnit g h : Block2 A) 1 1) := by
    simp [chiralDiagUnit, chiralDiag]
  have h01 : (chiralDiagUnit g h : Block2 A) 0 1 = 0 := by
    simp [chiralDiagUnit, chiralDiag]
  have hklein := klein_isotropy_of_zero_eq_chiralKrein hΩ (chiralDiagUnit g h) h11
  constructor
  · intro hG
    have hres := hklein.mp ⟨hG, h01⟩
    exact ⟨by simpa [chiralDiagUnit, chiralDiag, IsUnitaryUnit] using hres.2.2.1,
      by simpa [chiralDiagUnit, chiralDiag, IsKreinUnit] using hres.2.2.2.2.1⟩
  · rintro ⟨hg, hh⟩
    have h_inv_left : star (g : A) * (g : A) = 1 := hg
    have h_inv_right : (g : A) * star (g : A) = 1 := hg.mul_star
    have h_krein_left : star (h : A) * (Ω : A) * (h : A) = (Ω : A) := hh
    have h_krein_right : (h : A) * (↑Ω⁻¹ : A) * star (h : A) = (↑Ω⁻¹ : A) := by
      have h_st : star (h : A) * (Ω : A) = (Ω : A) * (↑h⁻¹ : A) := by
        simpa [mul_assoc] using congrArg (· * (↑h⁻¹ : A)) h_krein_left
      have hmul : (h : A) * (↑Ω⁻¹ : A) * star (h : A) * (Ω : A) = 1 := by
        calc
          (h : A) * (↑Ω⁻¹ : A) * star (h : A) * (Ω : A)
              = (h : A) * (↑Ω⁻¹ : A) * (star (h : A) * (Ω : A)) := by rw [mul_assoc]
          _ = (h : A) * (↑Ω⁻¹ : A) * ((Ω : A) * (↑h⁻¹ : A)) := by rw [h_st]
          _ = (h : A) * ((↑Ω⁻¹ : A) * (Ω : A)) * (↑h⁻¹ : A) := by noncomm_ring
          _ = 1 := by simp
      simpa [mul_assoc] using congrArg (· * (↑Ω⁻¹ : A)) hmul
    exact (hklein.mpr ⟨h01, by simp [chiralDiagUnit, chiralDiag],
      by simpa [chiralDiagUnit, chiralDiag] using h_inv_left,
      by simpa [chiralDiagUnit, chiralDiag] using h_inv_right,
      by simpa [chiralDiagUnit, chiralDiag] using h_krein_left,
      by simpa [chiralDiagUnit, chiralDiag] using h_krein_right⟩).1

/-- Homogeneous column vector `v_z = !![z; 1]` representing `[z : 1]` in `ℙ¹(A)`. -/
def homCol (z : A) : Matrix (Fin 2) (Fin 1) A := !![z; 1]

/-- Noncommutative Grassmann–Krein orthogonal projector
`Π_J(z) = v_z N_J(z)⁻¹ v_zᴴ J` onto the line spanned by `homCol z`. -/
def grassmannProjector (J : Block2 A) (z : A) (nU : Aˣ) : Block2 A :=
  homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J

private theorem homCol_quad_eq_hermKernel (J : Block2 A) (z : A) :
    (homCol z)ᴴ * J * homCol z = !![hermKernel J z z] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [homCol, hermKernel, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  noncomm_ring

private theorem grassmannProjector_idem {J : Block2 A} (z : A) (nU : Aˣ)
    (hnU : (nU : A) = hermKernel J z z) :
    grassmannProjector J z nU * grassmannProjector J z nU =
      grassmannProjector J z nU := by
  have h1x1_mul : ∀ a b : A,
      (!![a] : Matrix (Fin 1) (Fin 1) A) * !![b] = !![a * b] := by
    intro a b
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply]
  unfold grassmannProjector
  calc
    (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J) *
        (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J)
        = homCol z * !![(↑nU⁻¹ : A)] * ((homCol z)ᴴ * J * homCol z) *
            !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J := by simp [Matrix.mul_assoc]
    _ = homCol z * (!![(↑nU⁻¹ : A)] * !![(nU : A)] * !![(↑nU⁻¹ : A)]) *
          (homCol z)ᴴ * J := by
        rw [homCol_quad_eq_hermKernel, ← hnU]
        simp [Matrix.mul_assoc]
    _ = homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J := by
        rw [h1x1_mul, h1x1_mul, Units.inv_mul, one_mul]

omit [StarRing A] in
private theorem mul_homCol_eq_mobius (G : Block2 A) (z : A) (u : Aˣ)
    (hu : (u : A) = automorphyJ G z) :
    G * homCol z = homCol (ringMobiusBlock G z u) * !![(u : A)] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [homCol, ringMobiusBlock, Matrix.mul_apply, Fin.sum_univ_two, mul_assoc]
  · simp [homCol, automorphyJ, hu, Matrix.mul_apply, Fin.sum_univ_two]

omit [StarRing A] in
private theorem mat1x1_mul (a b : A) : (!![a] : Matrix (Fin 1) (Fin 1) A) * !![b] = !![a * b] := by
  ext i j
  fin_cases i
  fin_cases j
  simp [mul_apply]

private theorem mat1x1_conjTranspose (a : A) :
    (!![a] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![star a] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/-- **F19 Repaired (Grassmann–Plücker–Krein)**:
For any Hermitian `J` and invertible norm `nU = hermKernel J z z`,
`grassmannProjector J z nU` is idempotent, `J`-self-adjoint, and Möbius-equivariant
under `ringMobiusBlock` and `automorphyJ`. -/
theorem grassmannProjector_idem_krein_equivariant {J : Block2 A} (hJ : Jᴴ = J)
    (z : A) (nU : Aˣ) (hnU : (nU : A) = hermKernel J z z) :
    grassmannProjector J z nU * grassmannProjector J z nU = grassmannProjector J z nU ∧
    (grassmannProjector J z nU)ᴴ * J = J * grassmannProjector J z nU ∧
    (∀ (G : (Block2 A)ˣ) (u nU' : Aˣ),
      (G : Block2 A)ᴴ * J * (G : Block2 A) = J →
      (u : A) = automorphyJ (G : Block2 A) z →
      (nU' : A) = hermKernel J (ringMobiusBlock (G : Block2 A) z u)
        (ringMobiusBlock (G : Block2 A) z u) →
      grassmannProjector J (ringMobiusBlock (G : Block2 A) z u) nU' =
        (G : Block2 A) * grassmannProjector J z nU * (↑G⁻¹ : Block2 A)) := by
  have hidem : grassmannProjector J z nU * grassmannProjector J z nU = grassmannProjector J z nU := by
    unfold grassmannProjector
    calc
      (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J) *
          (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J)
          = homCol z * (!![(↑nU⁻¹ : A)] * ((homCol z)ᴴ * J * homCol z) * !![(↑nU⁻¹ : A)]) *
              (homCol z)ᴴ * J := by simp only [Matrix.mul_assoc]
      _ = homCol z * (!![(↑nU⁻¹ : A)] * !![(nU : A)] * !![(↑nU⁻¹ : A)]) * (homCol z)ᴴ * J := by
            rw [homCol_quad_eq_hermKernel, ← hnU]
      _ = homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J := by
            rw [mat1x1_mul, mat1x1_mul, Units.inv_mul, one_mul]
  have hkrein : (grassmannProjector J z nU)ᴴ * J = J * grassmannProjector J z nU := by
    have hnU_sa : IsSelfAdjoint (nU : A) := hnU.symm ▸ hermKernel_diag_selfAdjoint hJ z
    have hinv_sa : star (↑nU⁻¹ : A) = (↑nU⁻¹ : A) := star_inv_of_selfAdjoint hnU_sa
    have h1x1_h : (!![(↑nU⁻¹ : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![(↑nU⁻¹ : A)] := by
      rw [mat1x1_conjTranspose, hinv_sa]
    unfold grassmannProjector
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hJ, h1x1_h,
      Matrix.mul_assoc]
  refine ⟨hidem, hkrein, ?_⟩
  intro G u nU' hG hu hnU'
  set z' : A := ringMobiusBlock (G : Block2 A) z u
  have hJG : J * (↑G⁻¹ : Block2 A) = (G : Block2 A)ᴴ * J := by
    have h := congrArg (· * (↑G⁻¹ : Block2 A)) hG
    simpa [Matrix.mul_assoc] using h.symm
  have hcol : (G : Block2 A) * homCol z = homCol z' * !![(u : A)] :=
    mul_homCol_eq_mobius (G : Block2 A) z u hu
  have h1h : (!![(u : A)] : Matrix (Fin 1) (Fin 1) A)ᴴ = !![star (u : A)] :=
    mat1x1_conjTranspose (u : A)
  have hnorm_rel : star (u : A) * (nU' : A) * (u : A) = (nU : A) := by
    have hmat : !![(nU : A)] = !![star (u : A) * (nU' : A) * (u : A)] := by
      calc
        !![(nU : A)] = (homCol z)ᴴ * J * homCol z := by rw [homCol_quad_eq_hermKernel, hnU]
        _ = (homCol z)ᴴ * ((G : Block2 A)ᴴ * J * (G : Block2 A)) * homCol z := by rw [hG]
        _ = ((G : Block2 A) * homCol z)ᴴ * J * ((G : Block2 A) * homCol z) := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = (homCol z' * !![(u : A)])ᴴ * J * (homCol z' * !![(u : A)]) := by rw [hcol]
        _ = !![(u : A)]ᴴ * ((homCol z')ᴴ * J * homCol z') * !![(u : A)] := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = !![star (u : A)] * !![(nU' : A)] * !![(u : A)] := by
              rw [homCol_quad_eq_hermKernel, ← hnU', h1h]
        _ = !![star (u : A) * (nU' : A) * (u : A)] := by rw [mat1x1_mul, mat1x1_mul]
    simpa using (congrFun (congrFun hmat 0) 0).symm
  have hinv_rel : (u : A) * (↑nU⁻¹ : A) * star (u : A) = (↑nU'⁻¹ : A) := by
    have hprod : (nU' : A) * ((u : A) * (↑nU⁻¹ : A) * star (u : A)) = 1 := by
      have h1 : star (u : A) * ((nU' : A) * ((u : A) * (↑nU⁻¹ : A) * star (u : A))) =
          star (u : A) := by
        calc
          star (u : A) * ((nU' : A) * ((u : A) * (↑nU⁻¹ : A) * star (u : A)))
              = (star (u : A) * (nU' : A) * (u : A)) * (↑nU⁻¹ : A) * star (u : A) := by noncomm_ring
          _ = star (u : A) := by rw [hnorm_rel, Units.mul_inv, one_mul]
      have hmul := congrArg (star (↑u⁻¹ : A) * ·) h1
      have hcancel : star (↑u⁻¹ : A) * star (u : A) = 1 := by
        rw [← star_mul, Units.mul_inv, star_one]
      simpa [← mul_assoc, hcancel] using hmul
    simpa [mul_assoc] using congrArg ((↑nU'⁻¹ : A) * ·) hprod
  unfold grassmannProjector
  calc
    homCol z' * !![(↑nU'⁻¹ : A)] * (homCol z')ᴴ * J
        = homCol z' * (!![(u : A)] * !![(↑nU⁻¹ : A)] * !![(u : A)]ᴴ) * (homCol z')ᴴ * J := by
            rw [h1h, mat1x1_mul, mat1x1_mul, hinv_rel]
    _ = (homCol z' * !![(u : A)]) * !![(↑nU⁻¹ : A)] * (homCol z' * !![(u : A)])ᴴ * J := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = ((G : Block2 A) * homCol z) * !![(↑nU⁻¹ : A)] * ((G : Block2 A) * homCol z)ᴴ * J := by
          rw [← hcol]
    _ = (G : Block2 A) * homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * ((G : Block2 A)ᴴ * J) := by
          simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (G : Block2 A) * (homCol z * !![(↑nU⁻¹ : A)] * (homCol z)ᴴ * J) * (↑G⁻¹ : Block2 A) := by
          rw [← hJG]
          simp [Matrix.mul_assoc]

/-- Concrete `z = 0` bridge: for `J = diag(1, Ω) = kreinMetric Ω`,
the Grassmann–Krein projector at `z = 0` equals the Peirce projection `projMinus`. -/
theorem grassmannProjector_zero_eq_projMinus (Ω : Aˣ) :
    grassmannProjector (chiralDiag (1 : A) (Ω : A)) 0 Ω = projMinus := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [grassmannProjector, homCol, chiralDiag, projMinus, Matrix.mul_apply]
      simp [Fin.sum_univ_two]

/-- Conjugating the `z = 0` Grassmann–Krein projector by `sheetSwap` yields `projPlus`. -/
theorem sheetSwap_grassmannProjector_zero_eq_projPlus (Ω : Aˣ) :
    sheetSwap * grassmannProjector (chiralDiag (1 : A) (Ω : A)) 0 Ω * sheetSwap = projPlus := by
  rw [grassmannProjector_zero_eq_projMinus]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sheetSwap, projMinus, projPlus, Matrix.mul_apply, Fin.sum_univ_two]

theorem grassmannProjector_gradeEps_zero_eq_projMinus :
    grassmannProjector (gradeEps : Block2 A) 0 (-1 : Aˣ) = projMinus := by
  have hdiag : (gradeEps : Block2 A) = chiralDiag (1 : A) ((-1 : Aˣ) : A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gradeEps, twisted, chiralDiag]
  rw [hdiag]
  exact grassmannProjector_zero_eq_projMinus (-1 : Aˣ)

end KleinAndGrassmann

/-! ## Node 1: Élie Cartan Symmetric Space & Noncommutative De Rham `GradedDGA` -/

section CartanAndDeRham

/-- Élie Cartan involutive automorphism `Θ(X) = ε X ε` on `Block2 A` via `gradeEps`. -/
def cartanInv {A : Type*} [Ring A] (X : Block2 A) : Block2 A :=
  gradeEps * X * gradeEps

/-- Cartan symmetric-space Lie-bracket grading `[k, k] ⊆ k`, `[k, p] ⊆ p`, `[p, p] ⊆ k`. -/
theorem cartan_symmetric_space_brackets {A : Type*} [Ring A] (X Y : Block2 A) :
    (cartanInv X = X → cartanInv Y = Y → cartanInv (X * Y - Y * X) = X * Y - Y * X) ∧
    (cartanInv X = X → cartanInv Y = -Y → cartanInv (X * Y - Y * X) = -(X * Y - Y * X)) ∧
    (cartanInv X = -X → cartanInv Y = -Y → cartanInv (X * Y - Y * X) = X * Y - Y * X) := by
  have heps : (gradeEps : Block2 A) * gradeEps = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]
  have hmul : ∀ U V : Block2 A, cartanInv (U * V) = cartanInv U * cartanInv V := by
    intro U V
    unfold cartanInv
    calc
      gradeEps * (U * V) * gradeEps
          = gradeEps * U * 1 * V * gradeEps := by simp [Matrix.mul_assoc]
      _ = gradeEps * U * (gradeEps * gradeEps) * V * gradeEps := by rw [heps]
      _ = (gradeEps * U * gradeEps) * (gradeEps * V * gradeEps) := by simp [Matrix.mul_assoc]
  have hsub : ∀ U V : Block2 A, cartanInv (U - V) = cartanInv U - cartanInv V := by
    intro U V
    unfold cartanInv
    simp [Matrix.mul_sub, Matrix.sub_mul]
  refine ⟨fun hX hY => ?_, fun hX hY => ?_, fun hX hY => ?_⟩
  · rw [hsub, hmul, hmul, hX, hY]
  · rw [hsub, hmul, hmul, hX, hY]
    noncomm_ring
  · rw [hsub, hmul, hmul, hX, hY]
    noncomm_ring

/-- Exact compatibility between `AssociativeOperatorZornCartanPeirce.cartanInvolution`
(via `grading`) on `ZornBlock A` and `cartanInv` on `Block2 A` via `ringEquivMatrix`. -/
theorem ringEquivMatrix_cartanInvolution {A : Type*} [Ring A] [StarRing A] (X : ZornBlock A) :
    ringEquivMatrix (cartanInvolution X) = cartanInv (ringEquivMatrix X) := by
  have hgrad : ringEquivMatrix (AssociativeOperatorZornCartanPeirce.grading : ZornBlock A) =
      gradeEps := by
    rw [ringEquivMatrix_grading]
    rfl
  simp only [cartanInvolution, cartanInv, map_mul, hgrad]

/-- Concrete noncommuting matrix units in `M₂(ℂ)`: `E₀₁ E₁₀ = E₀₀`,
while `E₁₀ E₀₁ = E₁₁`. -/
def mat2CE01 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 0, 0]

def mat2CE10 : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 0; 1, 0]

theorem cartan_mat2C_noncomm_witness :
    mat2CE01 * mat2CE10 ≠ mat2CE10 * mat2CE01 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [mat2CE01, mat2CE10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Concrete `Mat2C` diagonal (`𝔨`) and off-diagonal (`𝔭`) Cartan eigenspace split. -/
theorem cartanInv_mat2C_split (a b c d : ℂ) :
    cartanInv (!![a, 0; 0, d] : Matrix (Fin 2) (Fin 2) ℂ) = !![a, 0; 0, d] ∧
    cartanInv (!![0, b; c, 0] : Matrix (Fin 2) (Fin 2) ℂ) = -!![0, b; c, 0] := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanInv, gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cartanInv, gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two]

/-! The generic differential laws below are passed as theorem parameters rather
than bundled into a bridge-local carrier. This keeps the noncommutative
`ε`-graded Leibniz rule fully general while the gate can reuse Mathlib's
`RingEquiv` and `AddMonoidHom` primitives directly. -/

/-- The parity automorphism of the existing concrete central-skew model. -/
noncomputable def centralSkewMat2Epsilon :
    Matrix (Fin 2) (Fin 2) ℝ ≃+* Matrix (Fin 2) (Fin 2) ℝ :=
  InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity.toRingEquiv

/-- The differential map of the existing concrete central-skew model. -/
noncomputable def centralSkewMat2Differential :
    Matrix (Fin 2) (Fin 2) ℝ →+ Matrix (Fin 2) (Fin 2) ℝ :=
  InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.diff.toAddMonoidHom

theorem centralSkewMat2Epsilon_involutive (x : Matrix (Fin 2) (Fin 2) ℝ) :
    centralSkewMat2Epsilon (centralSkewMat2Epsilon x) = x :=
  InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity_involutive x

theorem centralSkewMat2Differential_sq (x : Matrix (Fin 2) (Fin 2) ℝ) :
    centralSkewMat2Differential (centralSkewMat2Differential x) = 0 := by
  have h := congrArg (fun f : Module.End ℝ (Matrix (Fin 2) (Fin 2) ℝ) => f x)
    InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA_diff_sq
  simpa [centralSkewMat2Differential, pow_two] using h

theorem centralSkewMat2Differential_mul (x y : Matrix (Fin 2) (Fin 2) ℝ) :
    centralSkewMat2Differential (x * y) =
      centralSkewMat2Differential x * y + centralSkewMat2Epsilon x * centralSkewMat2Differential y :=
  InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.diff_mul x y

theorem centralSkewMat2Epsilon_differential (x : Matrix (Fin 2) (Fin 2) ℝ) :
    centralSkewMat2Epsilon (centralSkewMat2Differential x) =
      -(centralSkewMat2Differential (centralSkewMat2Epsilon x)) :=
  InfoGeometry.Canonical.CurvedZ2GradedDGA.centralSkewMat2DGA.parity_diff x

/-- The existing concrete central-skew model, exposed as the two operation
carriers used by the generic bridge. Its algebraic laws remain separate below. -/
noncomputable def centralSkewMat2GradedOps :
    (Matrix (Fin 2) (Fin 2) ℝ ≃+* Matrix (Fin 2) (Fin 2) ℝ) ×
      (Matrix (Fin 2) (Fin 2) ℝ →+ Matrix (Fin 2) (Fin 2) ℝ) :=
  (centralSkewMat2Epsilon, centralSkewMat2Differential)

theorem centralSkewMat2GradedOps_laws :
    (∀ x, centralSkewMat2GradedOps.1 (centralSkewMat2GradedOps.1 x) = x) ∧
    (∀ x, centralSkewMat2GradedOps.2 (centralSkewMat2GradedOps.2 x) = 0) ∧
    (∀ x y, centralSkewMat2GradedOps.2 (x * y) =
      centralSkewMat2GradedOps.2 x * y + centralSkewMat2GradedOps.1 x *
        centralSkewMat2GradedOps.2 y) ∧
    (∀ x, centralSkewMat2GradedOps.1 (centralSkewMat2GradedOps.2 x) =
      -(centralSkewMat2GradedOps.2 (centralSkewMat2GradedOps.1 x))) := by
  exact ⟨centralSkewMat2Epsilon_involutive,
    centralSkewMat2Differential_sq,
    centralSkewMat2Differential_mul,
    centralSkewMat2Epsilon_differential⟩

namespace GradedDGA

variable {R : Type*} [Ring R]
variable (D : (R ≃+* R) × (R →+ R))
def GradedLaws (D : (R ≃+* R) × (R →+ R)) : Prop :=
  (∀ x, D.1 (D.1 x) = x) ∧
  (∀ x, D.2 (D.2 x) = 0) ∧
  (∀ x y, D.2 (x * y) = D.2 x * y + D.1 x * D.2 y) ∧
  (∀ x, D.1 (D.2 x) = -(D.2 (D.1 x)))
variable (hD : GradedLaws D)

/-- The grading and differential are passed as existing operation carriers. -/
def ε (D : (R ≃+* R) × (R →+ R)) : R ≃+* R := D.1

def d (D : (R ≃+* R) × (R →+ R)) : R →+ R := D.2

theorem d_one (laws : (∀ x, D.1 (D.1 x) = x) ∧
    (∀ x, D.2 (D.2 x) = 0) ∧
    (∀ x y, D.2 (x * y) = D.2 x * y + D.1 x * D.2 y) ∧
    (∀ x, D.1 (D.2 x) = -(D.2 (D.1 x)))) : D.2 1 = 0 := by
  have h : D.2 (1 * 1) = D.2 1 * 1 + D.1 1 * D.2 1 := laws.2.2.1 1 1
  simp only [mul_one, map_one, one_mul] at h
  have h' : D.2 1 + D.2 1 = D.2 1 + 0 := by simpa using h.symm
  exact add_left_cancel h'

theorem ε_inv_of_even (g : Rˣ) (hg : D.1 (g : R) = (g : R)) :
    D.1 (↑g⁻¹ : R) = (↑g⁻¹ : R) := by
  have h1 : (g : R) * D.1 (↑g⁻¹ : R) = 1 := by
    calc
      (g : R) * D.1 (↑g⁻¹ : R) = D.1 (g : R) * D.1 (↑g⁻¹ : R) := by rw [hg]
      _ = D.1 ((g : R) * (↑g⁻¹ : R)) := (map_mul D.1 _ _).symm
      _ = 1 := by simp
  simpa [mul_assoc] using congrArg ((↑g⁻¹ : R) * ·) h1

theorem d_inv_of_even (laws : (∀ x, D.1 (D.1 x) = x) ∧
    (∀ x, D.2 (D.2 x) = 0) ∧
    (∀ x y, D.2 (x * y) = D.2 x * y + D.1 x * D.2 y) ∧
    (∀ x, D.1 (D.2 x) = -(D.2 (D.1 x))))
    (g : Rˣ) (hg : D.1 (g : R) = (g : R)) :
    D.2 (↑g⁻¹ : R) = -((↑g⁻¹ : R) * D.2 (g : R) * (↑g⁻¹ : R)) := by
  have hginv := ε_inv_of_even D g hg
  have h0 : D.2 (↑g⁻¹ : R) * (g : R) + (↑g⁻¹ : R) * D.2 (g : R) = 0 := by
    have h := laws.2.2.1 (↑g⁻¹ : R) (g : R)
    rw [Units.inv_mul, d_one D laws, hginv] at h
    exact h.symm
  have h1 : D.2 (↑g⁻¹ : R) * (g : R) = -((↑g⁻¹ : R) * D.2 (g : R)) := eq_neg_of_add_eq_zero_left h0
  simpa [mul_assoc, neg_mul] using congrArg (· * (↑g⁻¹ : R)) h1

/-- Maurer–Cartan flat connection 1-form `θ_g = g⁻¹ dg`. -/
def maurerCartan (g : Rˣ) : R := (↑g⁻¹ : R) * D.2 (g : R)

/-- **Cartan Structural Equation (Maurer–Cartan Zero Curvature)**: `d(θ_g) + θ_g ∧ θ_g = 0`. -/
theorem maurerCartan_eq_zero (laws : GradedLaws D) (g : Rˣ) (hg : D.1 (g : R) = (g : R)) :
    D.2 (maurerCartan D g) + maurerCartan D g * maurerCartan D g = 0 := by
  have hginv := ε_inv_of_even D g hg
  unfold maurerCartan
  rw [laws.2.2.1, d_inv_of_even D laws g hg, laws.2.1, ε_inv_of_even D g hg, mul_zero, add_zero]
  noncomm_ring

/-- Noncommutative Yang–Mills curvature `F(ω) = dω + ω²`. -/
def curvature (ω : R) : R := D.2 ω + ω * ω

/-- **De Rham–Cartan Bianchi Identity**: for odd connection `ω`, `dF + ωF - Fω = 0`. -/
theorem bianchi_identity (laws : GradedLaws D) (ω : R) (hω : D.1 ω = -ω) :
    D.2 (curvature D ω) + ω * curvature D ω - curvature D ω * ω = 0 := by
  unfold curvature
  rw [map_add, laws.2.1, zero_add, laws.2.2.1, hω]
  noncomm_ring

/-- Gauge transformation `ω^g = g⁻¹ ω g + g⁻¹ dg`. -/
def gaugeTransform (g : Rˣ) (ω : R) : R := (↑g⁻¹ : R) * ω * (g : R) + maurerCartan D g

/-- **Cartan–Yang–Mills Gauge Covariance**: `F(ω^g) = g⁻¹ F(ω) g`. -/
theorem curvature_gauge_covariant (laws : GradedLaws D) (g : Rˣ) (hg : D.1 (g : R) = (g : R))
    (ω : R) (hω : D.1 ω = -ω) :
    curvature D (gaugeTransform D g ω) = (↑g⁻¹ : R) * curvature D ω * (g : R) := by
  have hginv := ε_inv_of_even D g hg
  have hd_conj : D.2 ((↑g⁻¹ : R) * ω * (g : R)) =
      -((↑g⁻¹ : R) * D.2 (g : R) * (↑g⁻¹ : R) * ω * (g : R)) +
      (↑g⁻¹ : R) * D.2 ω * (g : R) - (↑g⁻¹ : R) * ω * D.2 (g : R) := by
    rw [mul_assoc, laws.2.2.1, d_inv_of_even D laws g hg, hginv, laws.2.2.1, hω]
    noncomm_ring
  have hmc : D.2 (maurerCartan D g) = -(maurerCartan D g * maurerCartan D g) :=
    eq_neg_of_add_eq_zero_left (maurerCartan_eq_zero D laws g hg)
  unfold curvature gaugeTransform
  rw [map_add, hd_conj, hmc]
  unfold maurerCartan
  calc
    -((↑g⁻¹ : R) * D.2 (g : R) * (↑g⁻¹ : R) * ω * (g : R)) +
        (↑g⁻¹ : R) * D.2 ω * (g : R) - (↑g⁻¹ : R) * ω * D.2 (g : R) +
        -((↑g⁻¹ : R) * D.2 (g : R) * ((↑g⁻¹ : R) * D.2 (g : R))) +
        ((↑g⁻¹ : R) * ω * (g : R) + (↑g⁻¹ : R) * D.2 (g : R)) *
        ((↑g⁻¹ : R) * ω * (g : R) + (↑g⁻¹ : R) * D.2 (g : R))
        = (↑g⁻¹ : R) * D.2 ω * (g : R) +
          (↑g⁻¹ : R) * ω * ((g : R) * (↑g⁻¹ : R)) * ω * (g : R) +
          (↑g⁻¹ : R) * ω * ((g : R) * (↑g⁻¹ : R)) * D.2 (g : R) -
          (↑g⁻¹ : R) * ω * D.2 (g : R) := by noncomm_ring
    _ = (↑g⁻¹ : R) * (D.2 ω + ω * ω) * (g : R) := by
          rw [Units.mul_inv]
          noncomm_ring

/-- Grassmann–Berry connection 1-form `ω_P = P (dP) - (dP) P` of an even projector `P² = P`. -/
def grassmannConn (P : R) : R := P * D.2 P - D.2 P * P

/-- Conjugation by a flat even unit `U : Rˣ` intertwines the differential,
Grassmann connection, and curvature expression. -/
theorem grassmannConn_conj_of_flat_even (laws : GradedLaws D) (U : Rˣ)
    (hU_even : D.1 (U : R) = (U : R)) (hU_flat : D.2 (U : R) = 0) (P : R) :
    let P' : R := (U : R) * P * (↑U⁻¹ : R)
    D.2 P' = (U : R) * D.2 P * (↑U⁻¹ : R) ∧
    grassmannConn D P' = (U : R) * grassmannConn D P * (↑U⁻¹ : R) ∧
    curvature D (grassmannConn D P') =
      (U : R) * curvature D (grassmannConn D P) * (↑U⁻¹ : R) := by
  intro P'
  have hUinv_flat : D.2 (↑U⁻¹ : R) = 0 := by
    rw [d_inv_of_even D laws U hU_even, hU_flat, mul_zero, zero_mul, neg_zero]
  have hd : D.2 P' = (U : R) * D.2 P * (↑U⁻¹ : R) := by
    dsimp only [P']
    rw [laws.2.2.1, hUinv_flat, mul_zero, add_zero, laws.2.2.1, hU_flat, zero_mul,
      zero_add, hU_even]
  have hω : grassmannConn D P' = (U : R) * grassmannConn D P * (↑U⁻¹ : R) := by
    unfold grassmannConn
    rw [hd]
    dsimp only [P']
    calc
      (U : R) * P * (↑U⁻¹ : R) * ((U : R) * D.2 P * (↑U⁻¹ : R)) -
          (U : R) * D.2 P * (↑U⁻¹ : R) * ((U : R) * P * (↑U⁻¹ : R))
          = (U : R) * P * ((↑U⁻¹ : R) * (U : R)) * D.2 P * (↑U⁻¹ : R) -
            (U : R) * D.2 P * ((↑U⁻¹ : R) * (U : R)) * P * (↑U⁻¹ : R) := by
              noncomm_ring
      _ = (U : R) * (P * D.2 P - D.2 P * P) * (↑U⁻¹ : R) := by
            rw [Units.inv_mul]; noncomm_ring
  have hF : curvature D (grassmannConn D P') =
      (U : R) * curvature D (grassmannConn D P) * (↑U⁻¹ : R) := by
    have hdω : D.2 ((U : R) * grassmannConn D P * (↑U⁻¹ : R)) =
        (U : R) * D.2 (grassmannConn D P) * (↑U⁻¹ : R) := by
      rw [laws.2.2.1, hUinv_flat, mul_zero, add_zero, laws.2.2.1, hU_flat, zero_mul,
        zero_add, hU_even]
    unfold curvature
    rw [hω, hdω]
    calc
      (U : R) * D.2 (grassmannConn D P) * (↑U⁻¹ : R) +
          ((U : R) * grassmannConn D P * (↑U⁻¹ : R)) *
            ((U : R) * grassmannConn D P * (↑U⁻¹ : R))
          = (U : R) * D.2 (grassmannConn D P) * (↑U⁻¹ : R) +
            (U : R) * grassmannConn D P * ((↑U⁻¹ : R) * (U : R)) *
              grassmannConn D P * (↑U⁻¹ : R) := by noncomm_ring
      _ = (U : R) * (D.2 (grassmannConn D P) +
            grassmannConn D P * grassmannConn D P) * (↑U⁻¹ : R) := by
            rw [Units.inv_mul]; noncomm_ring
  exact ⟨hd, hω, hF⟩

/-- Any even projector `P` induces an odd Grassmann–Berry connection `ω_P`, makes `P`
parallel (`dP + [ω_P, P] = 0`), has Berry curvature `F(ω_P) = (dP)²`, and satisfies
the Bianchi identity `d((dP)²) + [ω_P, (dP)²] = 0`. -/
theorem grassmannConn_parallel_curvature_bianchi (laws : GradedLaws D)
    (P : R) (hP : P * P = P) (heven : D.1 P = P) :
    D.1 (grassmannConn D P) = -(grassmannConn D P) ∧
    D.2 P + (grassmannConn D P * P - P * grassmannConn D P) = 0 ∧
    curvature D (grassmannConn D P) = D.2 P * D.2 P ∧
    D.2 (D.2 P * D.2 P) + grassmannConn D P * (D.2 P * D.2 P) -
      (D.2 P * D.2 P) * grassmannConn D P = 0 := by
  have hdP : D.2 P = D.2 P * P + P * D.2 P := by
    have h := laws.2.2.1 P P
    rw [hP, heven] at h
    exact h
  have hPdP_P : P * D.2 P * P = 0 := by
    have h : P * D.2 P * P = P * D.2 P * P + P * D.2 P * P := by
      calc
        P * D.2 P * P = P * (D.2 P * P + P * D.2 P) * P := by rw [← hdP]
        _ = P * D.2 P * (P * P) + (P * P) * D.2 P * P := by noncomm_ring
        _ = P * D.2 P * P + P * D.2 P * P := by rw [hP]
    have h' : P * D.2 P * P + P * D.2 P * P = P * D.2 P * P + 0 := by simpa using h.symm
    exact add_left_cancel h'
  have hε_dP : D.1 (D.2 P) = -(D.2 P) := by rw [laws.2.2.2, heven]
  have hodd : D.1 (grassmannConn D P) = -(grassmannConn D P) := by
    unfold grassmannConn
    rw [map_sub, map_mul, map_mul, heven, hε_dP]
    noncomm_ring
  have hdP_sq : D.2 P * D.2 P = P * D.2 P * D.2 P * P + D.2 P * P * D.2 P := by
    calc
      D.2 P * D.2 P = (D.2 P * P + P * D.2 P) * (D.2 P * P + P * D.2 P) := by rw [← hdP]
      _ = D.2 P * (P * D.2 P * P) + D.2 P * (P * P) * D.2 P +
            (P * D.2 P * P) * D.2 P + P * D.2 P * D.2 P * P := by noncomm_ring
      _ = P * D.2 P * D.2 P * P + D.2 P * P * D.2 P := by
            rw [hPdP_P, hP]
            noncomm_ring
  have hpar : D.2 P + (grassmannConn D P * P - P * grassmannConn D P) = 0 := by
    unfold grassmannConn
    calc
      D.2 P + ((P * D.2 P - D.2 P * P) * P - P * (P * D.2 P - D.2 P * P))
          = (D.2 P * P + P * D.2 P) +
            (P * D.2 P * P - D.2 P * (P * P) - (P * P) * D.2 P + P * D.2 P * P) := by
              rw [← hdP]
              noncomm_ring
      _ = 0 := by
            rw [hP, hPdP_P]
            noncomm_ring
  have hcurv : curvature D (grassmannConn D P) = D.2 P * D.2 P := by
    unfold curvature grassmannConn
    rw [map_sub, laws.2.2.1, laws.2.2.1, heven, hε_dP, laws.2.1, mul_zero, zero_mul, add_zero, zero_add]
    calc
      D.2 P * D.2 P - -(D.2 P) * D.2 P + (P * D.2 P - D.2 P * P) * (P * D.2 P - D.2 P * P)
          = D.2 P * D.2 P + D.2 P * D.2 P +
            ((P * D.2 P * P) * D.2 P - P * D.2 P * D.2 P * P -
              D.2 P * (P * P) * D.2 P + D.2 P * (P * D.2 P * P)) := by noncomm_ring
      _ = D.2 P * D.2 P + D.2 P * D.2 P - (P * D.2 P * D.2 P * P + D.2 P * P * D.2 P) := by
            rw [hPdP_P, hP]
            noncomm_ring
      _ = D.2 P * D.2 P := by
            rw [← hdP_sq]
            noncomm_ring
  have hbianchi := bianchi_identity D laws (grassmannConn D P) hodd
  rw [hcurv] at hbianchi
  exact ⟨hodd, hpar, hcurv, hbianchi⟩

/-- Entrywise lift of the explicit parity and differential maps to `Block2 R`. -/
def liftBlock2 (D : (R ≃+* R) × (R →+ R)) :
    (Block2 R ≃+* Block2 R) × (Block2 R →+ Block2 R) :=
  ({ toFun := fun M => M.map D.1
     invFun := fun M => M.map D.1.symm
     left_inv := fun M => by ext i j; simp
     right_inv := fun M => by ext i j; simp
     map_mul' := fun M N => by
       ext i j
       fin_cases i <;> fin_cases j <;>
         simp [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
     map_add' := fun M N => by ext i j; simp },
   { toFun := fun M => M.map D.2
     map_zero' := by ext i j; simp
     map_add' := fun M N => by ext i j; simp })

theorem liftBlock2_laws (hD : (∀ x, D.1 (D.1 x) = x) ∧
    (∀ x, D.2 (D.2 x) = 0) ∧
    (∀ x y, D.2 (x * y) = D.2 x * y + D.1 x * D.2 y) ∧
    (∀ x, D.1 (D.2 x) = -(D.2 (D.1 x)))) :
    (∀ M, (liftBlock2 D).1 ((liftBlock2 D).1 M) = M) ∧
    (∀ M, (liftBlock2 D).2 ((liftBlock2 D).2 M) = 0) ∧
    (∀ M N, (liftBlock2 D).2 (M * N) =
      (liftBlock2 D).2 M * N + (liftBlock2 D).1 M * (liftBlock2 D).2 N) ∧
    (∀ M, (liftBlock2 D).1 ((liftBlock2 D).2 M) =
      -((liftBlock2 D).2 ((liftBlock2 D).1 M))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M; ext i j; simp [liftBlock2, hD.1]
  · intro M; ext i j; simp [liftBlock2, hD.2.1]
  · intro M N; ext i j
    simp only [liftBlock2, AddMonoidHom.coe_mk, ZeroHom.coe_mk, RingEquiv.coe_mk,
      Equiv.coe_fn_mk, Matrix.map_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.add_apply, map_add, hD.2.2.1]
    abel
  · intro M; ext i j; simp [liftBlock2, hD.2.2.2]

end GradedDGA

/-- **Node 0 → Node 1 Berry Edge**: for any `GradedDGA A` and `D.ε`-even `J` and `z`,
the Grassmann–Krein projector `P = grassmannProjector J z nU` is parallel under its Berry
connection `ω_P = P (dP) - (dP) P`, with curvature `(dP)²` obeying the Bianchi identity. -/
theorem grassmannProjector_berry_parallel_curvature_bianchi
    {A : Type*} [Ring A] [StarRing A]
    (D : (A ≃+* A) × (A →+ A))
    (hD : (∀ x, D.1 (D.1 x) = x) ∧
      (∀ x, D.2 (D.2 x) = 0) ∧
      (∀ x y, D.2 (x * y) = D.2 x * y + D.1 x * D.2 y) ∧
      (∀ x, D.1 (D.2 x) = -(D.2 (D.1 x))))
    {J : Block2 A} (hJ_even : (GradedDGA.liftBlock2 D).1 J = J)
    (z : A) (hz : D.1 z = z) (hz_star : D.1 (star z) = star z)
    (nU : Aˣ) (hnU : (nU : A) = hermKernel J z z) :
    let D2 := GradedDGA.liftBlock2 D
    let P : Block2 A := grassmannProjector J z nU
    D2.2 P + (GradedDGA.grassmannConn D2 P * P - P * GradedDGA.grassmannConn D2 P) = 0 ∧
    GradedDGA.curvature D2 (GradedDGA.grassmannConn D2 P) = D2.2 P * D2.2 P ∧
    D2.2 (D2.2 P * D2.2 P) + GradedDGA.grassmannConn D2 P * (D2.2 P * D2.2 P) -
      (D2.2 P * D2.2 P) * GradedDGA.grassmannConn D2 P = 0 := by
  have hJ00 : D.1 (J 0 0) = J 0 0 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even 0) 0
  have hJ01 : D.1 (J 0 1) = J 0 1 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even 0) 1
  have hJ10 : D.1 (J 1 0) = J 1 0 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even 1) 0
  have hJ11 : D.1 (J 1 1) = J 1 1 := by
    simpa [GradedDGA.liftBlock2] using congrFun (congrFun hJ_even 1) 1
  have hnU_even : D.1 (nU : A) = (nU : A) := by
    rw [hnU]
    simp [hermKernel, map_add, map_mul, hz, hz_star, hJ00, hJ01, hJ10, hJ11]
  have hnU_inv_even : D.1 (↑nU⁻¹ : A) = (↑nU⁻¹ : A) :=
    GradedDGA.ε_inv_of_even D nU hnU_even
  have hP_even : (GradedDGA.liftBlock2 D).1 (grassmannProjector J z nU) =
      grassmannProjector J z nU := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [GradedDGA.liftBlock2, grassmannProjector, homCol, RingEquiv.coe_mk,
          Equiv.coe_fn_mk, Matrix.map_apply, Matrix.mul_apply]
        simp [Fin.sum_univ_two, hz, hz_star, hnU_inv_even, hJ00, hJ01, hJ10, hJ11]
  have hP_idem := grassmannProjector_idem z nU hnU
  have hD2 := GradedDGA.liftBlock2_laws D hD
  have hberry := GradedDGA.grassmannConn_parallel_curvature_bianchi
    (GradedDGA.liftBlock2 D) hD2 (grassmannProjector J z nU) hP_idem hP_even
  exact ⟨hberry.2.1, hberry.2.2.1, hberry.2.2.2⟩

end CartanAndDeRham

/-! ## Node 2 (F20 Repaired): Weyl–Heisenberg Quantum Torus (`sdiff(T²)`) & Arnold–Euler Casimirs -/

section WeylArnoldSDiff

variable {A : Type*} [Ring A]

/-- Weyl–Fourier mode `T_{(m₁, m₂)} = g^{m₁} h^{m₂}` on the noncommutative torus `ℤ²`.
(Up to the coboundary phase `ζ^{-1/2(m₁ k₂ + k₁ m₂)}`, this gives the quantum-torus
bracket; the pure sine-bracket corresponds to `weylSymMode` with `q² = ζ`.) -/
def weylMode (g h : Aˣ) (m₁ m₂ : ℤ) : A := ((g ^ m₁ * h ^ m₂ : Aˣ) : A)

/-- **F20 Repaired (Weyl–Moyal Multiplication & Quantum Torus Bracket)**:
`T_{(m₁,m₂)} T_{(k₁,k₂)} = ζ^{-(k₁ m₂)} T_{(m₁+k₁, m₂+k₂)}` and
`[T_{(m₁,m₂)}, T_{(k₁,k₂)}] = (ζ^{-(k₁ m₂)} - ζ^{-(m₁ k₂)}) T_{(m₁+k₁, m₂+k₂)}`. -/
theorem weylMode_mul_and_sdiff_bracket {g h ζ : Aˣ}
    (hζ : ∀ u : Aˣ, ζ * u = u * ζ) (hweyl : g * h = ζ * h * g) (m₁ m₂ k₁ k₂ : ℤ) :
    weylMode g h m₁ m₂ * weylMode g h k₁ k₂ =
      ((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode g h (m₁ + k₁) (m₂ + k₂) ∧
    weylMode g h m₁ m₂ * weylMode g h k₁ k₂ - weylMode g h k₁ k₂ * weylMode g h m₁ m₂ =
      (((ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
        weylMode g h (m₁ + k₁) (m₂ + k₂) := by
  have hζ_zpow : ∀ (r : ℤ) (u : Aˣ), ζ ^ r * u = u * ζ ^ r := by
    intro r u
    induction r using Int.induction_on with
    | zero => simp
    | succ n ih => rw [_root_.zpow_add_one, mul_assoc, hζ u, ← mul_assoc, ih, mul_assoc]
    | pred n ih =>
      have hinv : ζ⁻¹ * u = u * ζ⁻¹ := by
        have := congrArg (fun t => ζ⁻¹ * t * ζ⁻¹) (hζ u)
        simpa [mul_assoc] using this.symm
      rw [_root_.zpow_sub_one, mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
  have h_hg : h * g = ζ⁻¹ * g * h := by
    calc
      h * g = ζ⁻¹ * (ζ * h * g) := by rw [mul_assoc, inv_mul_cancel_left]
      _ = ζ⁻¹ * (g * h) := by rw [← hweyl]
      _ = ζ⁻¹ * g * h := by rw [mul_assoc]
  have h_hginv : h * g⁻¹ = ζ * g⁻¹ * h := by
    calc
      h * g⁻¹ = g⁻¹ * (g * h) * g⁻¹ := by simp
      _ = g⁻¹ * (ζ * h * g) * g⁻¹ := by rw [hweyl]
      _ = (g⁻¹ * ζ) * h := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = ζ * g⁻¹ * h := by rw [← hζ g⁻¹]
  have h_h_gpow : ∀ k : ℤ, h * g ^ k = ζ ^ (-k) * g ^ k * h := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        h * g ^ ((n : ℤ) + 1) = (h * g ^ (n : ℤ)) * g := by rw [_root_.zpow_add_one, mul_assoc]
        _ = (ζ ^ (-(n : ℤ)) * g ^ (n : ℤ)) * (h * g) := by rw [ih, mul_assoc]
        _ = (ζ ^ (-(n : ℤ)) * g ^ (n : ℤ)) * (ζ⁻¹ * g * h) := by rw [h_hg]
        _ = ζ ^ (-((n : ℤ) + 1)) * g ^ ((n : ℤ) + 1) * h := by
              rw [neg_add, _root_.zpow_add, _root_.zpow_neg_one, _root_.zpow_add_one]
              have hinv : g ^ (n : ℤ) * ζ⁻¹ = ζ⁻¹ * g ^ (n : ℤ) := by
                simpa [_root_.zpow_neg_one] using (hζ_zpow (-1) (g ^ (n : ℤ))).symm
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ (n : ℤ)) ζ⁻¹, hinv, mul_assoc]
    | pred n ih =>
      calc
        h * g ^ (-(n : ℤ) - 1) = (h * g ^ (-(n : ℤ))) * g⁻¹ := by
            rw [_root_.zpow_sub_one, mul_assoc]
        _ = (ζ ^ (n : ℤ) * g ^ (-(n : ℤ))) * (h * g⁻¹) := by rw [ih, neg_neg, mul_assoc]
        _ = (ζ ^ (n : ℤ) * g ^ (-(n : ℤ))) * (ζ * g⁻¹ * h) := by rw [h_hginv]
        _ = ζ ^ (-(-(n : ℤ) - 1)) * g ^ (-(n : ℤ) - 1) * h := by
              have hexp : -(-(n : ℤ) - 1) = (n : ℤ) + 1 := by ring
              rw [hexp, _root_.zpow_add_one, _root_.zpow_sub_one]
              have hc : g ^ (-(n : ℤ)) * ζ = ζ * g ^ (-(n : ℤ)) := (hζ _).symm
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ (-(n : ℤ))) ζ, hc, mul_assoc]
  have h_hinv_gpow : ∀ k : ℤ, h⁻¹ * g ^ k = ζ ^ k * g ^ k * h⁻¹ := by
    intro k
    have := congrArg (fun t => h⁻¹ * t * h⁻¹) (h_h_gpow k)
    have h1 : h⁻¹ * (ζ ^ (-k) * g ^ k * h) * h⁻¹ = ζ ^ (-k) * (h⁻¹ * g ^ k) := by
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      rw [← mul_assoc h⁻¹ (ζ ^ (-k)), ← hζ_zpow (-k) h⁻¹, mul_assoc]
    rw [h1, inv_mul_cancel_left] at this
    have h2 := congrArg (ζ ^ k * ·) this.symm
    rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero, one_mul] at h2
    simpa [mul_assoc] using h2
  have h_swap : ∀ (m k : ℤ), h ^ m * g ^ k = ζ ^ (-(k * m)) * g ^ k * h ^ m := by
    intro m k
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        h ^ ((n : ℤ) + 1) * g ^ k = h ^ (n : ℤ) * (h * g ^ k) := by
            rw [_root_.zpow_add_one, mul_assoc]
        _ = h ^ (n : ℤ) * (ζ ^ (-k) * g ^ k * h) := by rw [h_h_gpow k]
        _ = ζ ^ (-k) * (h ^ (n : ℤ) * g ^ k) * h := by
              rw [← mul_assoc, ← mul_assoc (h ^ (n : ℤ)) (ζ ^ (-k)), ← hζ_zpow (-k)]
              simp only [mul_assoc]
        _ = ζ ^ (-k) * (ζ ^ (-(k * (n : ℤ))) * g ^ k * h ^ (n : ℤ)) * h := by rw [ih]
        _ = ζ ^ (-(k * ((n : ℤ) + 1))) * g ^ k * h ^ ((n : ℤ) + 1) := by
              have hexp : -(k * ((n : ℤ) + 1)) = -k + -(k * (n : ℤ)) := by ring
              rw [hexp, _root_.zpow_add, _root_.zpow_add_one]
              simp [mul_assoc]
    | pred n ih =>
      calc
        h ^ (-(n : ℤ) - 1) * g ^ k = h ^ (-(n : ℤ)) * (h⁻¹ * g ^ k) := by
            rw [_root_.zpow_sub_one, mul_assoc]
        _ = h ^ (-(n : ℤ)) * (ζ ^ k * g ^ k * h⁻¹) := by rw [h_hinv_gpow k]
        _ = ζ ^ k * (h ^ (-(n : ℤ)) * g ^ k) * h⁻¹ := by
              rw [← mul_assoc, ← mul_assoc (h ^ (-(n : ℤ))) (ζ ^ k), ← hζ_zpow k]
              simp only [mul_assoc]
        _ = ζ ^ k * (ζ ^ (-(k * -(n : ℤ))) * g ^ k * h ^ (-(n : ℤ))) * h⁻¹ := by rw [ih]
        _ = ζ ^ (-(k * (-(n : ℤ) - 1))) * g ^ k * h ^ (-(n : ℤ) - 1) := by
              have hexp : -(k * (-(n : ℤ) - 1)) = k + -(k * -(n : ℤ)) := by ring
              rw [hexp, _root_.zpow_add, _root_.zpow_sub_one]
              simp [mul_assoc]
  have hmul : ∀ a₁ a₂ b₁ b₂ : ℤ,
      weylMode g h a₁ a₂ * weylMode g h b₁ b₂ =
        ((ζ ^ (-(b₁ * a₂)) : Aˣ) : A) * weylMode g h (a₁ + b₁) (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂
    unfold weylMode
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    calc
      (g ^ a₁ * h ^ a₂) * (g ^ b₁ * h ^ b₂)
          = g ^ a₁ * (h ^ a₂ * g ^ b₁) * h ^ b₂ := by simp [mul_assoc]
      _ = g ^ a₁ * (ζ ^ (-(b₁ * a₂)) * g ^ b₁ * h ^ a₂) * h ^ b₂ := by rw [h_swap a₂ b₁]
      _ = ζ ^ (-(b₁ * a₂)) * (g ^ (a₁ + b₁) * h ^ (a₂ + b₂)) := by
            rw [_root_.zpow_add, _root_.zpow_add]
            simp only [mul_assoc]
            rw [← mul_assoc (g ^ a₁) (ζ ^ (-(b₁ * a₂))), ← hζ_zpow (-(b₁ * a₂)), mul_assoc]
  refine ⟨hmul m₁ m₂ k₁ k₂, ?_⟩
  rw [hmul m₁ m₂ k₁ k₂, hmul k₁ k₂ m₁ m₂, add_comm k₁ m₁, add_comm k₂ m₂, sub_mul]

/-- Collinear torus momenta (`m₁ k₂ = m₂ k₁`, zero symplectic area) commute identically. -/
theorem weylMode_commute_of_symp_zero {g h ζ : Aˣ}
    (hζ : ∀ u : Aˣ, ζ * u = u * ζ) (hweyl : g * h = ζ * h * g) {m₁ m₂ k₁ k₂ : ℤ}
    (hsymp : m₁ * k₂ = m₂ * k₁) :
    weylMode g h m₁ m₂ * weylMode g h k₁ k₂ = weylMode g h k₁ k₂ * weylMode g h m₁ m₂ := by
  apply sub_eq_zero.mp
  rw [(weylMode_mul_and_sdiff_bracket hζ hweyl m₁ m₂ k₁ k₂).2]
  have hEq : k₁ * m₂ = m₁ * k₂ := by rw [mul_comm k₁ m₂, hsymp]
  rw [hEq, sub_self, zero_mul]

/-- Weyl-symmetrized magnetic-translation basis `T^sym_{(m₁, m₂)} = q^{-(m₁ m₂)} g^{m₁} h^{m₂}`
with `q² = ζ`, eliminating the coboundary phase and yielding the exact antisymmetric
Fairlie–Fletcher–Zachos / Arnold `sdiff(T²)` sine-bracket. -/
def weylSymMode (g h q : Aˣ) (m₁ m₂ : ℤ) : A :=
  ((q ^ (-(m₁ * m₂)) * g ^ m₁ * h ^ m₂ : Aˣ) : A)

/-- **F20 Repaired (Pure `sdiff(T²)` Sine-Bracket in Weyl-Symmetrized Basis)**:
`T^sym_m T^sym_k = q^{m × k} T^sym_{m+k}` and
`[T^sym_m, T^sym_k] = (q^{m × k} - q^{-(m × k)}) T^sym_{m+k}`. -/
theorem weylSymMode_mul_and_sine_bracket {g h q : Aˣ}
    (hq : ∀ u : Aˣ, q * u = u * q) (hweyl : g * h = (q * q) * h * g) (m₁ m₂ k₁ k₂ : ℤ) :
    weylSymMode g h q m₁ m₂ * weylSymMode g h q k₁ k₂ =
      ((q ^ (m₁ * k₂ - m₂ * k₁) : Aˣ) : A) * weylSymMode g h q (m₁ + k₁) (m₂ + k₂) ∧
    weylSymMode g h q m₁ m₂ * weylSymMode g h q k₁ k₂ -
        weylSymMode g h q k₁ k₂ * weylSymMode g h q m₁ m₂ =
      (((q ^ (m₁ * k₂ - m₂ * k₁) : Aˣ) : A) - ((q ^ (-(m₁ * k₂ - m₂ * k₁)) : Aˣ) : A)) *
        weylSymMode g h q (m₁ + k₁) (m₂ + k₂) := by
  set ζ : Aˣ := q * q
  have hζ : ∀ u : Aˣ, ζ * u = u * ζ := fun u => by
    simp only [ζ, mul_assoc, hq u]
    rw [← mul_assoc q u, hq u, mul_assoc]
  have hq_zpow : ∀ (r : ℤ) (u : Aˣ), q ^ r * u = u * q ^ r := by
    intro r u
    induction r using Int.induction_on with
    | zero => simp
    | succ n ih => rw [_root_.zpow_add_one, mul_assoc, hq u, ← mul_assoc, ih, mul_assoc]
    | pred n ih =>
      have hinv : q⁻¹ * u = u * q⁻¹ := by
        have := congrArg (fun t => q⁻¹ * t * q⁻¹) (hq u)
        simpa [mul_assoc] using this.symm
      rw [_root_.zpow_sub_one, mul_assoc, hinv, ← mul_assoc, ih, mul_assoc]
  have hζ_zpow : ∀ (r : ℤ) (u : Aˣ), ζ ^ r * u = u * ζ ^ r := by
    intro r u
    have hζq : ζ = q ^ (2 : ℤ) := by
      show q * q = q ^ (2 : ℤ)
      rw [_root_.zpow_two]
    rw [hζq, ← _root_.zpow_mul]
    exact hq_zpow (2 * r) u
  have h_hg : h * g = ζ⁻¹ * g * h := by
    calc
      h * g = ζ⁻¹ * (ζ * h * g) := by rw [mul_assoc, inv_mul_cancel_left]
      _ = ζ⁻¹ * (g * h) := by rw [← hweyl]
      _ = ζ⁻¹ * g * h := by rw [mul_assoc]
  have h_hginv : h * g⁻¹ = ζ * g⁻¹ * h := by
    calc
      h * g⁻¹ = g⁻¹ * (g * h) * g⁻¹ := by simp
      _ = g⁻¹ * (ζ * h * g) * g⁻¹ := by rw [hweyl]
      _ = (g⁻¹ * ζ) * h := by simp only [mul_assoc, mul_inv_cancel, mul_one]
      _ = ζ * g⁻¹ * h := by rw [← hζ g⁻¹]
  have h_h_gpow : ∀ k : ℤ, h * g ^ k = ζ ^ (-k) * g ^ k * h := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        h * g ^ ((n : ℤ) + 1) = (h * g ^ (n : ℤ)) * g := by rw [_root_.zpow_add_one, mul_assoc]
        _ = (ζ ^ (-(n : ℤ)) * g ^ (n : ℤ)) * (h * g) := by rw [ih, mul_assoc]
        _ = (ζ ^ (-(n : ℤ)) * g ^ (n : ℤ)) * (ζ⁻¹ * g * h) := by rw [h_hg]
        _ = ζ ^ (-((n : ℤ) + 1)) * g ^ ((n : ℤ) + 1) * h := by
              rw [neg_add, _root_.zpow_add, _root_.zpow_neg_one, _root_.zpow_add_one]
              have hinv : g ^ (n : ℤ) * ζ⁻¹ = ζ⁻¹ * g ^ (n : ℤ) := by
                simpa [_root_.zpow_neg_one] using (hζ_zpow (-1) (g ^ (n : ℤ))).symm
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ (n : ℤ)) ζ⁻¹, hinv, mul_assoc]
    | pred n ih =>
      calc
        h * g ^ (-(n : ℤ) - 1) = (h * g ^ (-(n : ℤ))) * g⁻¹ := by
            rw [_root_.zpow_sub_one, mul_assoc]
        _ = (ζ ^ (n : ℤ) * g ^ (-(n : ℤ))) * (h * g⁻¹) := by rw [ih, neg_neg, mul_assoc]
        _ = (ζ ^ (n : ℤ) * g ^ (-(n : ℤ))) * (ζ * g⁻¹ * h) := by rw [h_hginv]
        _ = ζ ^ (-(-(n : ℤ) - 1)) * g ^ (-(n : ℤ) - 1) * h := by
              have hexp : -(-(n : ℤ) - 1) = (n : ℤ) + 1 := by ring
              rw [hexp, _root_.zpow_add_one, _root_.zpow_sub_one]
              have hc : g ^ (-(n : ℤ)) * ζ = ζ * g ^ (-(n : ℤ)) := (hζ _).symm
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ (-(n : ℤ))) ζ, hc, mul_assoc]
  have h_hinv_gpow : ∀ k : ℤ, h⁻¹ * g ^ k = ζ ^ k * g ^ k * h⁻¹ := by
    intro k
    have := congrArg (fun t => h⁻¹ * t * h⁻¹) (h_h_gpow k)
    have h1 : h⁻¹ * (ζ ^ (-k) * g ^ k * h) * h⁻¹ = ζ ^ (-k) * (h⁻¹ * g ^ k) := by
      simp only [mul_assoc, mul_inv_cancel, mul_one]
      rw [← mul_assoc h⁻¹ (ζ ^ (-k)), ← hζ_zpow (-k) h⁻¹, mul_assoc]
    rw [h1, inv_mul_cancel_left] at this
    have h2 := congrArg (ζ ^ k * ·) this.symm
    rw [← mul_assoc, ← _root_.zpow_add, add_neg_cancel, _root_.zpow_zero, one_mul] at h2
    simpa [mul_assoc] using h2
  have h_swap : ∀ (m k : ℤ), h ^ m * g ^ k = ζ ^ (-(k * m)) * g ^ k * h ^ m := by
    intro m k
    induction m using Int.induction_on with
    | zero => simp
    | succ n ih =>
      calc
        h ^ ((n : ℤ) + 1) * g ^ k = h ^ (n : ℤ) * (h * g ^ k) := by
            rw [_root_.zpow_add_one, mul_assoc]
        _ = h ^ (n : ℤ) * (ζ ^ (-k) * g ^ k * h) := by rw [h_h_gpow k]
        _ = ζ ^ (-k) * (h ^ (n : ℤ) * g ^ k) * h := by
              rw [← mul_assoc, ← mul_assoc (h ^ (n : ℤ)) (ζ ^ (-k)), ← hζ_zpow (-k)]
              simp only [mul_assoc]
        _ = ζ ^ (-k) * (ζ ^ (-(k * (n : ℤ))) * g ^ k * h ^ (n : ℤ)) * h := by rw [ih]
        _ = ζ ^ (-(k * ((n : ℤ) + 1))) * g ^ k * h ^ ((n : ℤ) + 1) := by
              have hexp : -(k * ((n : ℤ) + 1)) = -k + -(k * (n : ℤ)) := by ring
              rw [hexp, _root_.zpow_add, _root_.zpow_add_one]
              simp [mul_assoc]
    | pred n ih =>
      calc
        h ^ (-(n : ℤ) - 1) * g ^ k = h ^ (-(n : ℤ)) * (h⁻¹ * g ^ k) := by
            rw [_root_.zpow_sub_one, mul_assoc]
        _ = h ^ (-(n : ℤ)) * (ζ ^ k * g ^ k * h⁻¹) := by rw [h_hinv_gpow k]
        _ = ζ ^ k * (h ^ (-(n : ℤ)) * g ^ k) * h⁻¹ := by
              rw [← mul_assoc, ← mul_assoc (h ^ (-(n : ℤ))) (ζ ^ k), ← hζ_zpow k]
              simp only [mul_assoc]
        _ = ζ ^ k * (ζ ^ (-(k * -(n : ℤ))) * g ^ k * h ^ (-(n : ℤ))) * h⁻¹ := by rw [ih]
        _ = ζ ^ (-(k * (-(n : ℤ) - 1))) * g ^ k * h ^ (-(n : ℤ) - 1) := by
              have hexp : -(k * (-(n : ℤ) - 1)) = k + -(k * -(n : ℤ)) := by ring
              rw [hexp, _root_.zpow_add, _root_.zpow_sub_one]
              simp [mul_assoc]
  have hmul : ∀ a₁ a₂ b₁ b₂ : ℤ,
      weylSymMode g h q a₁ a₂ * weylSymMode g h q b₁ b₂ =
        ((q ^ (a₁ * b₂ - a₂ * b₁) : Aˣ) : A) * weylSymMode g h q (a₁ + b₁) (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂
    unfold weylSymMode
    rw [← Units.val_mul, ← Units.val_mul]
    congr 1
    have hζq : ∀ r : ℤ, ζ ^ r = q ^ (2 * r) := fun r => by
      have : ζ = q ^ (2 : ℤ) := by
        show q * q = q ^ (2 : ℤ)
        rw [_root_.zpow_two]
      rw [this, ← _root_.zpow_mul]
    have hexp : -(a₁ * a₂) + -(b₁ * b₂) + 2 * -(b₁ * a₂) =
        (a₁ * b₂ - a₂ * b₁) + -((a₁ + b₁) * (a₂ + b₂)) := by ring
    calc
      (q ^ (-(a₁ * a₂)) * g ^ a₁ * h ^ a₂) * (q ^ (-(b₁ * b₂)) * g ^ b₁ * h ^ b₂)
          = q ^ (-(a₁ * a₂)) * q ^ (-(b₁ * b₂)) * g ^ a₁ * (h ^ a₂ * g ^ b₁) * h ^ b₂ := by
              simp only [mul_assoc]
              rw [← mul_assoc (h ^ a₂) (q ^ (-(b₁ * b₂))), ← hq_zpow (-(b₁ * b₂)),
                mul_assoc (q ^ (-(b₁ * b₂))), ← mul_assoc (g ^ a₁) (q ^ (-(b₁ * b₂))),
                ← hq_zpow (-(b₁ * b₂))]
              simp only [mul_assoc]
      _ = q ^ (-(a₁ * a₂)) * q ^ (-(b₁ * b₂)) * g ^ a₁ *
            (q ^ (2 * -(b₁ * a₂)) * g ^ b₁ * h ^ a₂) * h ^ b₂ := by rw [h_swap a₂ b₁, hζq]
      _ = q ^ (-(a₁ * a₂) + -(b₁ * b₂) + 2 * -(b₁ * a₂)) *
            (g ^ (a₁ + b₁) * h ^ (a₂ + b₂)) := by
              rw [_root_.zpow_add, _root_.zpow_add, _root_.zpow_add, _root_.zpow_add]
              simp only [mul_assoc]
              rw [← mul_assoc (g ^ a₁) (q ^ (2 * -(b₁ * a₂))), ← hq_zpow (2 * -(b₁ * a₂))]
              simp only [mul_assoc]
      _ = q ^ (a₁ * b₂ - a₂ * b₁) * (q ^ (-((a₁ + b₁) * (a₂ + b₂))) * g ^ (a₁ + b₁) * h ^ (a₂ + b₂)) := by
              rw [hexp, _root_.zpow_add]
              simp only [mul_assoc]
  refine ⟨hmul m₁ m₂ k₁ k₂, ?_⟩
  have hanti : k₁ * m₂ - k₂ * m₁ = -(m₁ * k₂ - m₂ * k₁) := by ring
  rw [hmul m₁ m₂ k₁ k₂, hmul k₁ k₂ m₁ m₂, hanti, add_comm k₁ m₁, add_comm k₂ m₂, sub_mul]

/-- Symplectic zero-area commutation (`m₁ k₂ = m₂ k₁`) in the Weyl-symmetrized basis. -/
theorem weylSymMode_commute_of_symp_zero {g h q : Aˣ}
    (hq : ∀ u : Aˣ, q * u = u * q) (hweyl : g * h = (q * q) * h * g) {m₁ m₂ k₁ k₂ : ℤ}
    (hsymp : m₁ * k₂ = m₂ * k₁) :
    weylSymMode g h q m₁ m₂ * weylSymMode g h q k₁ k₂ =
      weylSymMode g h q k₁ k₂ * weylSymMode g h q m₁ m₂ := by
  apply sub_eq_zero.mp
  rw [(weylSymMode_mul_and_sine_bracket hq hweyl m₁ m₂ k₁ k₂).2]
  have hzero : m₁ * k₂ - m₂ * k₁ = 0 := sub_eq_zero.mpr hsymp
  rw [hzero, neg_zero, sub_self, zero_mul]

/-- Genuine telescoping Lax derivation for the coadjoint bracket `[ψ, M^k]`:
`∑_{j=0}^{k-1} M^j [ψ, M] M^{k-1-j} = [ψ, M^k]`. -/
theorem ad_pow_eq_sum_telescoping (ψ M : A) (k : ℕ) :
    ∑ j ∈ Finset.range k, M ^ j * (ψ * M - M * ψ) * M ^ (k - 1 - j) =
      ψ * M ^ k - M ^ k * ψ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range k, M ^ j * (ψ * M - M * ψ) * M ^ (k - j) =
        (∑ j ∈ Finset.range k, M ^ j * (ψ * M - M * ψ) * M ^ (k - 1 - j)) * M := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      have hidx : k - j = (k - 1 - j) + 1 := by omega
      rw [hidx, pow_succ]
      simp only [mul_assoc]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, pow_succ]
    rw [hsplit, ih]
    noncomm_ring

/-- **Arnold–Euler Casimir Conservation**: for any cyclic trace `tr : A →+ B`, the
telescoping coadjoint Lax derivation `∑_{j=0}^{k-1} M^j [ψ, M] M^{k-1-j} = [ψ, M^k]`
has identically vanishing trace. -/
theorem arnold_euler_casimir_conservation {B : Type*} [AddCommGroup B]
    (tr : A →+ B) (htr : ∀ x y : A, tr (x * y) = tr (y * x)) (ψ M : A) (k : ℕ) :
    tr (∑ j ∈ Finset.range k, M ^ j * (ψ * M - M * ψ) * M ^ (k - 1 - j)) = 0 := by
  rw [ad_pow_eq_sum_telescoping, map_sub, htr ψ (M ^ k), sub_self]

/-- **Bridge to `NoncommCyclotomicGaloisBridge.CyclotomicData`**:
any `CyclotomicData A n` Weyl–Heisenberg pair `(g, h)` satisfying `g * h = C.ζ * h * g`
satisfies `weylMode_mul_and_sdiff_bracket` directly via `C.hζ_central`. -/
theorem cyclotomic_weylMode_mul_and_sdiff_bracket {n : ℕ} (C : CyclotomicData A n)
    {g h : Aˣ} (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A))
    (m₁ m₂ k₁ k₂ : ℤ) :
    weylMode g h m₁ m₂ * weylMode g h k₁ k₂ =
      ((C.ζ ^ (-(k₁ * m₂)) : Aˣ) : A) * weylMode g h (m₁ + k₁) (m₂ + k₂) ∧
    weylMode g h m₁ m₂ * weylMode g h k₁ k₂ - weylMode g h k₁ k₂ * weylMode g h m₁ m₂ =
      (((C.ζ ^ (-(k₁ * m₂)) : Aˣ) : A) - ((C.ζ ^ (-(m₁ * k₂)) : Aˣ) : A)) *
        weylMode g h (m₁ + k₁) (m₂ + k₂) := by
  have hζ_u : ∀ u : Aˣ, C.ζ * u = u * C.ζ := fun u => Units.ext (C.hζ_central (u : A))
  have hweyl_u : g * h = C.ζ * h * g := Units.ext (by simpa [Units.val_mul, mul_assoc] using hweyl)
  exact weylMode_mul_and_sdiff_bracket hζ_u hweyl_u m₁ m₂ k₁ k₂

/-- Symplectic zero-area commutation for any `CyclotomicData` Weyl–Heisenberg pair. -/
theorem cyclotomic_weylMode_commute_of_symp_zero {n : ℕ} (C : CyclotomicData A n)
    {g h : Aˣ} (hweyl : (g : A) * (h : A) = (C.ζ : A) * (h : A) * (g : A))
    {m₁ m₂ k₁ k₂ : ℤ} (hsymp : m₁ * k₂ = m₂ * k₁) :
    weylMode g h m₁ m₂ * weylMode g h k₁ k₂ = weylMode g h k₁ k₂ * weylMode g h m₁ m₂ := by
  have hζ_u : ∀ u : Aˣ, C.ζ * u = u * C.ζ := fun u => Units.ext (C.hζ_central (u : A))
  have hweyl_u : g * h = C.ζ * h * g := Units.ext (by simpa [Units.val_mul, mul_assoc] using hweyl)
  exact weylMode_commute_of_symp_zero hζ_u hweyl_u hsymp

/-- Concrete `n = 2` `Block2 A` Weyl-torus instantiation connecting `block2CyclotomicData2`,
`invEpsUnit`, `sheetSwapUnit`, and `invEps_sheetSwap_weyl`. -/
theorem block2_invEps_sheetSwap_weylMode (two : Aˣ) (htwo : (two : A) = 2)
    (m₁ m₂ k₁ k₂ : ℤ) :
    weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit m₁ m₂ *
        weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit k₁ k₂ =
      (((-1 : (Block2 A)ˣ) ^ (-(k₁ * m₂)) : (Block2 A)ˣ) : Block2 A) *
        weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit (m₁ + k₁) (m₂ + k₂) ∧
    weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit m₁ m₂ *
        weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit k₁ k₂ -
      weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit k₁ k₂ *
        weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit m₁ m₂ =
      ((((-1 : (Block2 A)ˣ) ^ (-(k₁ * m₂)) : (Block2 A)ˣ) : Block2 A) -
          (((-1 : (Block2 A)ˣ) ^ (-(m₁ * k₂)) : (Block2 A)ˣ) : Block2 A)) *
        weylMode (invEpsUnit : (Block2 A)ˣ) sheetSwapUnit (m₁ + k₁) (m₂ + k₂) :=
  cyclotomic_weylMode_mul_and_sdiff_bracket (block2CyclotomicData2 two htwo)
    (invEps_sheetSwap_weyl two htwo) m₁ m₂ k₁ k₂

end WeylArnoldSDiff


end InfoGeometry.OperatorAlgebra.KleinCartanDeRhamArnoldBridge

end
