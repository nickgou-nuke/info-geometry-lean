/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Clifford.Cl11TensorTower
import InfoGeometry.Algebra.Z2GradedKoszulTensor
import InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator

/-!
# Two Green colors and the `Cl(1,1)` Koszul product

This owner records the distinction needed when using the local `Cl(1,1)` CAR
atom to model Green's parafermion ansatz.

* Inside each color, the local Witt creation and annihilation matrices satisfy
  the ordinary one-mode CAR.
* The two Green colors are placed in the **ordinary** tensor product.  Their
  cross-color operators commute.  For two colors, the creation sum has nonzero
  square, zero cube, and satisfies the one-mode order-two parafermion triple
  relation.
* In the **graded/Koszul** tensor product, odd elements from distinct factors
  anticommute.  Therefore the sum of two square-zero odd creation operators is
  itself square-zero.  That graded product is the multi-orbital CAR convention,
  not the cross-color multiplication convention in this two-color Green model.

The results below are finite-dimensional algebraic statements.  They do not
identify the Stoilova--Van der Jeugt parity operator with a sum of local color
parities, nor do they establish a general order-`p` Fock representation, a
nuclear seniority identification, or a map to Ozaki CRT residue channels.
-/

namespace InfoGeometry.Algebra.GreenAnsatzCl11ChannelBridge

open Matrix
open scoped Kronecker
open InfoGeometry.Clifford.Cl11TensorTower
open InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator
open InfoGeometry.Algebra.Z2GradedKoszulTensor

/-- Two square-zero elements with vanishing anticommutator have square-zero sum. -/
theorem square_add_eq_zero_of_anticommute {A : Type*} [Ring A] (x y : A)
    (hx : x * x = 0) (hy : y * y = 0) (hxy : x * y + y * x = 0) :
    (x + y) * (x + y) = 0 := by
  calc
    (x + y) * (x + y) = x * x + (x * y + y * x) + y * y := by noncomm_ring
    _ = 0 := by rw [hx, hy, hxy]; simp

abbrev LocalMat := Matrix (Fin 2) (Fin 2) ℝ
abbrev TwoColorMat := Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ

/-! ## Ordinary two-color tensor product -/

/-- The first color acts on the first factor of the ordinary matrix tensor product. -/
def colorLeft : LocalMat →+* TwoColorMat where
  toFun A := A ⊗ₖ (1 : LocalMat)
  map_one' := by simp
  map_mul' A B := by
    show (A * B) ⊗ₖ (1 : LocalMat) = (A ⊗ₖ (1 : LocalMat)) * (B ⊗ₖ (1 : LocalMat))
    rw [← Matrix.mul_kronecker_mul]
    simp
  map_zero' := by simp
  map_add' A B := by
    change (A + B) ⊗ₖ (1 : LocalMat) = A ⊗ₖ 1 + B ⊗ₖ 1
    exact Matrix.add_kronecker A B 1

/-- The second color acts on the second factor of the ordinary matrix tensor product. -/
def colorRight : LocalMat →+* TwoColorMat where
  toFun A := (1 : LocalMat) ⊗ₖ A
  map_one' := by simp
  map_mul' A B := by
    show (1 : LocalMat) ⊗ₖ (A * B) = ((1 : LocalMat) ⊗ₖ A) * ((1 : LocalMat) ⊗ₖ B)
    rw [← Matrix.mul_kronecker_mul]
    simp
  map_zero' := by simp
  map_add' A B := by
    change (1 : LocalMat) ⊗ₖ (A + B) = 1 ⊗ₖ A + 1 ⊗ₖ B
    exact Matrix.kronecker_add 1 A B

/-- Operators in distinct ordinary tensor factors commute. -/
theorem colorLeft_mul_colorRight (A B : LocalMat) :
    colorLeft A * colorRight B = A ⊗ₖ B := by
  change (A ⊗ₖ (1 : LocalMat)) * ((1 : LocalMat) ⊗ₖ B) = A ⊗ₖ B
  rw [← Matrix.mul_kronecker_mul]
  simp

/-- The reverse ordering gives the same product in the ordinary tensor product. -/
theorem colorRight_mul_colorLeft (A B : LocalMat) :
    colorRight B * colorLeft A = A ⊗ₖ B := by
  change ((1 : LocalMat) ⊗ₖ B) * (A ⊗ₖ (1 : LocalMat)) = A ⊗ₖ B
  rw [← Matrix.mul_kronecker_mul]
  simp

private theorem colorLeft_mul (A B : LocalMat) :
    colorLeft A * colorLeft B = colorLeft (A * B) :=
  (map_mul colorLeft A B).symm

private theorem colorRight_mul (A B : LocalMat) :
    colorRight A * colorRight B = colorRight (A * B) :=
  (map_mul colorRight A B).symm

/-- Commutators split as a sum over the two ordinary tensor factors. -/
theorem lieComm_colorPair (A B : LocalMat) :
    lieComm (colorLeft A + colorRight A) (colorLeft B + colorRight B) =
      colorLeft (lieComm A B) + colorRight (lieComm A B) := by
  unfold lieComm
  simp only [add_mul, mul_add, colorLeft_mul, colorRight_mul,
    colorLeft_mul_colorRight, colorRight_mul_colorLeft, map_sub]
  abel

/-- Green's order-two creation operator: the sum over two ordinary color channels. -/
def greenCreate : TwoColorMat :=
  colorLeft wittCreationBase + colorRight wittCreationBase

/-- Green's order-two annihilation operator: the sum over two ordinary color channels. -/
def greenAnnihilate : TwoColorMat :=
  colorLeft wittAnnihilationBase + colorRight wittAnnihilationBase

/-- The Green creation sum has nonzero square: both colors can be occupied. -/
theorem greenCreate_sq :
    greenCreate * greenCreate =
      (2 : ℝ) • (wittCreationBase ⊗ₖ wittCreationBase) := by
  unfold greenCreate
  calc
    (colorLeft wittCreationBase + colorRight wittCreationBase) *
        (colorLeft wittCreationBase + colorRight wittCreationBase) =
        colorLeft wittCreationBase * colorLeft wittCreationBase +
          colorLeft wittCreationBase * colorRight wittCreationBase +
          colorRight wittCreationBase * colorLeft wittCreationBase +
          colorRight wittCreationBase * colorRight wittCreationBase := by noncomm_ring
    _ = colorLeft (wittCreationBase * wittCreationBase) +
          (wittCreationBase ⊗ₖ wittCreationBase) +
          (wittCreationBase ⊗ₖ wittCreationBase) +
          colorRight (wittCreationBase * wittCreationBase) := by
        rw [← colorLeft.map_mul, colorLeft_mul_colorRight, colorRight_mul_colorLeft,
          ← colorRight.map_mul]
    _ = (2 : ℝ) • (wittCreationBase ⊗ₖ wittCreationBase) := by
      rw [wittCreationBase_sq, map_zero, map_zero]
      module

/-- The two-color Green creation square is genuinely nonzero in this `4 × 4` real matrix model. -/
theorem greenCreate_sq_ne_zero : greenCreate * greenCreate ≠ 0 := by
  rw [greenCreate_sq]
  intro h
  have hentry := congrArg (fun M : TwoColorMat => M (0, 0) (1, 1)) h
  norm_num [Matrix.smul_apply, Matrix.kronecker_apply, wittCreationBase] at hentry

/-- A third creation in the same orbital vanishes: the two-color model has occupancy at most two. -/
theorem greenCreate_cube : greenCreate ^ 3 = 0 := by
  have hpair : (wittCreationBase ⊗ₖ wittCreationBase) * greenCreate = 0 := by
    unfold greenCreate
    rw [mul_add]
    have hleft : (wittCreationBase ⊗ₖ wittCreationBase) *
        colorLeft wittCreationBase = 0 := by
      change (wittCreationBase ⊗ₖ wittCreationBase) *
        (wittCreationBase ⊗ₖ (1 : LocalMat)) = 0
      rw [← Matrix.mul_kronecker_mul]
      simp [wittCreationBase_sq]
    have hright : (wittCreationBase ⊗ₖ wittCreationBase) *
        colorRight wittCreationBase = 0 := by
      change (wittCreationBase ⊗ₖ wittCreationBase) *
        ((1 : LocalMat) ⊗ₖ wittCreationBase) = 0
      rw [← Matrix.mul_kronecker_mul]
      simp [wittCreationBase_sq]
    rw [hleft, hright, add_zero]
  calc
    greenCreate ^ 3 = (greenCreate * greenCreate) * greenCreate := by norm_num [pow_succ]
    _ = ((2 : ℝ) • (wittCreationBase ⊗ₖ wittCreationBase)) * greenCreate := by
      rw [greenCreate_sq]
    _ = (2 : ℝ) • ((wittCreationBase ⊗ₖ wittCreationBase) * greenCreate) := by
      rw [smul_mul_assoc]
    _ = 0 := by rw [hpair]; simp

/-- The local `Cl(1,1)` Witt CAR relation gives the one-mode para-Fermi triple law after the
two ordinary Green colors are summed. -/
theorem green_two_color_paraFermi_triple :
    lieComm (lieComm greenCreate greenAnnihilate) greenCreate =
      (2 : ℤ) • greenCreate := by
  have hlocal :
      lieComm (lieComm wittCreationBase wittAnnihilationBase) wittCreationBase =
        (2 : ℤ) • wittCreationBase := by
    have hcc : jordanAnticomm wittCreationBase wittCreationBase =
        (0 : ℤ) • (1 : LocalMat) := by
      simp [jordanAnticomm, wittCreationBase_sq, zero_zsmul]
    have hca : jordanAnticomm wittAnnihilationBase wittCreationBase =
        (1 : ℤ) • (1 : LocalMat) := by
      rw [one_zsmul]
      have hCAR : wittCreationBase * wittAnnihilationBase +
          wittAnnihilationBase * wittCreationBase = (1 : LocalMat) := by
        rw [← realEncodedWittCreationBase_eq, ← realEncodedWittAnnihilationBase_eq]
        exact realEncodedWitt_anticomm
      simpa [jordanAnticomm, add_comm] using hCAR
    have h := car_implies_paraFermi_triple wittCreationBase wittAnnihilationBase
      wittCreationBase 0 1 hcc hca
    simpa [lieComm, jordanAnticomm, zero_zsmul] using h
  change lieComm
      (lieComm (colorLeft wittCreationBase + colorRight wittCreationBase)
        (colorLeft wittAnnihilationBase + colorRight wittAnnihilationBase))
      (colorLeft wittCreationBase + colorRight wittCreationBase) = _
  rw [lieComm_colorPair, lieComm_colorPair, hlocal]
  simp [greenCreate, two_zsmul, map_ofNat]

/-! ## The contrasting Koszul product -/

noncomputable abbrev Cl11Grading := CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11
abbrev KoszulTwoColor := GradedTensorProduct ℝ Cl11Grading Cl11Grading

/-- The first odd creation operator embedded into the graded/Koszul product. -/
noncomputable def koszulCreateLeft : KoszulTwoColor :=
  GradedTensorProduct.includeLeft Cl11Grading Cl11Grading cl11BDag

/-- The second odd creation operator embedded into the graded/Koszul product. -/
noncomputable def koszulCreateRight : KoszulTwoColor :=
  GradedTensorProduct.includeRight Cl11Grading Cl11Grading cl11BDag

/-- The two odd Koszul embeddings anticommute. -/
theorem koszulCreateLeft_anticommute :
    koszulCreateLeft * koszulCreateRight + koszulCreateRight * koszulCreateLeft = 0 := by
  simpa [koszulCreateLeft, koszulCreateRight] using
    includeLeft_mul_includeRight_anticommute
      (𝒜 := CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11)
      (ℬ := CliffordAlgebra.evenOdd InfoGeometry.Clifford.Cl11Matrix.q11)
      cl11BDag_mem_odd cl11BDag_mem_odd

/-- The sum of two square-zero odd Koszul creation operators is square-zero. -/
theorem koszulCreateSum_sq :
    (koszulCreateLeft + koszulCreateRight) *
      (koszulCreateLeft + koszulCreateRight) = 0 := by
  apply square_add_eq_zero_of_anticommute
  · rw [koszulCreateLeft, ← map_mul, cl11BDag_sq, map_zero]
  · rw [koszulCreateRight, ← map_mul, cl11BDag_sq, map_zero]
  · exact koszulCreateLeft_anticommute

end InfoGeometry.Algebra.GreenAnsatzCl11ChannelBridge

private theorem noncomm_witness_mat_2_Real :
    ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ, X * Y ≠ Y * X := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let Y : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨X, Y, ?_⟩
  intro h
  have h00 : (X * Y) 0 0 = (Y * X) 0 0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  rw [Matrix.mul_apply, Matrix.mul_apply] at h00
  have h1 : (∑ k : Fin 2, X 0 k * Y k 0) = 1 := by
    rw [Finset.sum_eq_single (1 : Fin 2)]
    · simp [X, Y]
    · intro k _ hk; simp [X, Y, hk]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have h0 : (∑ k : Fin 2, Y 0 k * X k 0) = 0 := by
    simp [X, Y]
  rw [h1, h0] at h00
  exact one_ne_zero h00
