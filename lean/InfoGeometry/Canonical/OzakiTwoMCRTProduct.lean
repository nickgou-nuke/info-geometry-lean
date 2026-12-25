/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Data.ZMod.ValMinAbs
import InfoGeometry.Canonical.OzakiIICRTExactness

set_option autoImplicit false

/-!
# Two-product modular multiplication followed by independent Garner recovery

This file composes the ring-level two-product identity with the existing
integer Garner exact-recovery theorem. The coefficient root and inverse of two
are hypotheses at each modulus; no primality or universal root-existence claim
is made. The resulting theorem recovers the real and imaginary entries of a
complex-integer matrix product independently, under separate centered bounds.
-/

namespace InfoGeometry.Canonical.OzakiTwoMCRTProduct

open InfoGeometry.Canonical.OzakiIICRTExactness

open scoped BigOperators

section ModularProduct

variable {m : ℕ}

/-- Reduce every integer entry into `ZMod m`. -/
def intMatrixToZMod {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin a) (Fin b) (ZMod m) :=
  A.map (Int.castRingHom (ZMod m))

/-- The plus-channel matrix for one modulus. -/
def plusChannel {a b : ℕ} (s : ZMod m)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin a) (Fin b) (ZMod m) :=
  twoMPlus s (intMatrixToZMod Areal) (intMatrixToZMod Aimag)

/-- The minus-channel matrix for one modulus. -/
def minusChannel {a b : ℕ} (s : ZMod m)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin a) (Fin b) (ZMod m) :=
  twoMMinus s (intMatrixToZMod Areal) (intMatrixToZMod Aimag)

/-- Modular real component reconstructed from two channel products. -/
def realChannelProduct {a b c : ℕ} (s half : ZMod m)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) : Matrix (Fin a) (Fin c) (ZMod m) :=
  half • (plusChannel s Areal Aimag * plusChannel s Breal Bimag +
    minusChannel s Areal Aimag * minusChannel s Breal Bimag)

/-- Modular imaginary component reconstructed from two channel products. -/
def imagChannelProduct {a b c : ℕ} (s half : ZMod m)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) : Matrix (Fin a) (Fin c) (ZMod m) :=
  (half * s) • (minusChannel s Areal Aimag * minusChannel s Breal Bimag -
    plusChannel s Areal Aimag * plusChannel s Breal Bimag)

/-- The two modular channel products equal the coefficient reductions of the
real and imaginary components of the ordinary complex-integer matrix product.
This is the integer-to-residue coefficient-change step needed before CRT. -/
theorem channel_products_eq_modular_components
    {a b c : ℕ} (s half : ZMod m) (hs : s * s = -1)
    (hhalf : half * 2 = 1)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) :
    realChannelProduct s half Areal Aimag Breal Bimag =
        intMatrixToZMod Areal * intMatrixToZMod Breal -
          intMatrixToZMod Aimag * intMatrixToZMod Bimag ∧
    imagChannelProduct s half Areal Aimag Breal Bimag =
        intMatrixToZMod Areal * intMatrixToZMod Bimag +
          intMatrixToZMod Aimag * intMatrixToZMod Breal := by
  simpa [realChannelProduct, imagChannelProduct, plusChannel, minusChannel,
    intMatrixToZMod] using
      (twoM_matrix_product_reconstruct s half hs hhalf
        (intMatrixToZMod Areal) (intMatrixToZMod Aimag)
        (intMatrixToZMod Breal) (intMatrixToZMod Bimag))

/-- Center a modular channel product as an integer representative. -/
def centeredRealChannelProduct {a b c : ℕ} (s half : ZMod m)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) : Matrix (Fin a) (Fin c) ℤ :=
  (realChannelProduct s half Areal Aimag Breal Bimag).map ZMod.valMinAbs

/-- Center the imaginary modular channel product as an integer representative. -/
def centeredImagChannelProduct {a b c : ℕ} (s half : ZMod m)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) : Matrix (Fin a) (Fin c) ℤ :=
  (imagChannelProduct s half Areal Aimag Breal Bimag).map ZMod.valMinAbs

/-- The centered real channel is congruent to the real part of the integer
complex product. -/
theorem centeredRealChannelProduct_modEq
    {a b c : ℕ} (s half : ZMod m) (hs : s * s = -1)
    (hhalf : half * 2 = 1)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) (i : Fin a) (j : Fin c) :
    centeredRealChannelProduct s half Areal Aimag Breal Bimag i j ≡
      (Areal * Breal - Aimag * Bimag) i j [ZMOD (m : ℤ)] := by
  have h := (channel_products_eq_modular_components s half hs hhalf
    Areal Aimag Breal Bimag).1
  have hmap : realChannelProduct s half Areal Aimag Breal Bimag =
      (Areal * Breal - Aimag * Bimag).map (Int.castRingHom (ZMod m)) := by
    calc
      realChannelProduct s half Areal Aimag Breal Bimag =
          intMatrixToZMod Areal * intMatrixToZMod Breal -
            intMatrixToZMod Aimag * intMatrixToZMod Bimag := h
      _ = (Areal * Breal - Aimag * Bimag).map (Int.castRingHom (ZMod m)) := by
        dsimp [intMatrixToZMod]
        ext i j
        simp [Matrix.map_apply, Matrix.mul_apply]
  have hcast :
      ((centeredRealChannelProduct s half Areal Aimag Breal Bimag i j : ℤ) : ZMod m) =
        ((Areal * Breal - Aimag * Bimag) i j : ZMod m) := by
    change ((realChannelProduct s half Areal Aimag Breal Bimag i j).valMinAbs : ZMod m) = _
    rw [ZMod.coe_valMinAbs]
    have hentry := congrArg (fun C : Matrix (Fin a) (Fin c) (ZMod m) => C i j) hmap
    simpa [realChannelProduct, intMatrixToZMod] using hentry
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast

/-- The centered imaginary channel is congruent to the imaginary part of the
integer complex product. -/
theorem centeredImagChannelProduct_modEq
    {a b c : ℕ} (s half : ZMod m) (hs : s * s = -1)
    (hhalf : half * 2 = 1)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ) (i : Fin a) (j : Fin c) :
    centeredImagChannelProduct s half Areal Aimag Breal Bimag i j ≡
      (Areal * Bimag + Aimag * Breal) i j [ZMOD (m : ℤ)] := by
  have h := (channel_products_eq_modular_components s half hs hhalf
    Areal Aimag Breal Bimag).2
  have hmap : imagChannelProduct s half Areal Aimag Breal Bimag =
      (Areal * Bimag + Aimag * Breal).map (Int.castRingHom (ZMod m)) := by
    calc
      imagChannelProduct s half Areal Aimag Breal Bimag =
          intMatrixToZMod Areal * intMatrixToZMod Bimag +
            intMatrixToZMod Aimag * intMatrixToZMod Breal := h
      _ = (Areal * Bimag + Aimag * Breal).map (Int.castRingHom (ZMod m)) := by
        dsimp [intMatrixToZMod]
        ext i j
        simp [Matrix.map_apply, Matrix.mul_apply]
  have hcast :
      ((centeredImagChannelProduct s half Areal Aimag Breal Bimag i j : ℤ) : ZMod m) =
        ((Areal * Bimag + Aimag * Breal) i j : ZMod m) := by
    change ((imagChannelProduct s half Areal Aimag Breal Bimag i j).valMinAbs : ZMod m) = _
    rw [ZMod.coe_valMinAbs]
    have hentry := congrArg (fun C : Matrix (Fin a) (Fin c) (ZMod m) => C i j) hmap
    simpa [imagChannelProduct, intMatrixToZMod] using hentry
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp hcast

end ModularProduct

section GarnerComposition

variable {a b c : ℕ}

/-- Independent CRT recovery of the real and imaginary matrix-product
components. Each modulus supplies its own square root of `-1` and inverse of
two. The strict bounds are the exact hypotheses needed for centered Garner
recovery of each component. -/
theorem twoM_garner_matrix_product
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (Areal Aimag : Matrix (Fin a) (Fin b) ℤ)
    (Breal Bimag : Matrix (Fin b) (Fin c) ℤ)
    (hboundRe : ∀ i j,
      2 * |(Areal * Breal - Aimag * Bimag) i j| < (ms.prod : ℤ))
    (hboundIm : ∀ i j,
      2 * |(Areal * Bimag + Aimag * Breal) i j| < (ms.prod : ℤ)) :
    (∀ i j, symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m =>
        centeredRealChannelProduct (root m) (half m) Areal Aimag Breal Bimag i j %
          (m : ℤ))) = (Areal * Breal - Aimag * Bimag) i j) ∧
    (∀ i j, symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m =>
        centeredImagChannelProduct (root m) (half m) Areal Aimag Breal Bimag i j %
          (m : ℤ))) = (Areal * Bimag + Aimag * Breal) i j) := by
  constructor
  · intro i j
    apply ozaki_ii_garner_exact_recovery_of_residue_congruence ms hpos hpair
      ((Areal * Breal - Aimag * Bimag) i j) (hboundRe i j)
    intro m hm
    exact centeredRealChannelProduct_modEq (root m) (half m)
      (hroot m hm) (hhalf m hm) Areal Aimag Breal Bimag i j
  · intro i j
    apply ozaki_ii_garner_exact_recovery_of_residue_congruence ms hpos hpair
      ((Areal * Bimag + Aimag * Breal) i j) (hboundIm i j)
    intro m hm
    exact centeredImagChannelProduct_modEq (root m) (half m)
      (hroot m hm) (hhalf m hm) Areal Aimag Breal Bimag i j

end GarnerComposition

section GaussianMatrixProduct

variable {a b c : ℕ}

/-- Additive projection to the real coordinate of a Gaussian integer. -/
def gaussianRealCoordHom : GaussianInt →+ ℤ where
  toFun z := z.re
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Additive projection to the imaginary coordinate of a Gaussian integer. -/
def gaussianImagCoordHom : GaussianInt →+ ℤ where
  toFun z := z.im
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Real-coordinate matrix of a Gaussian-integer matrix. -/
def gaussianRealMatrix (A : Matrix (Fin a) (Fin b) GaussianInt) :
    Matrix (Fin a) (Fin b) ℤ :=
  A.map gaussianRealCoordHom

/-- Imaginary-coordinate matrix of a Gaussian-integer matrix. -/
def gaussianImagMatrix (A : Matrix (Fin a) (Fin b) GaussianInt) :
    Matrix (Fin a) (Fin b) ℤ :=
  A.map gaussianImagCoordHom

/-- Multiplication of Gaussian-integer matrices is the usual ordered complex
product on the real-coordinate matrices. -/
theorem gaussianMatrix_mul_real
    (A : Matrix (Fin a) (Fin b) GaussianInt)
    (B : Matrix (Fin b) (Fin c) GaussianInt) :
    gaussianRealMatrix (A * B) = gaussianRealMatrix A * gaussianRealMatrix B -
      gaussianImagMatrix A * gaussianImagMatrix B := by
  ext i j
  simp only [gaussianRealMatrix, gaussianImagMatrix, Matrix.map_apply,
    Matrix.mul_apply, Matrix.sub_apply]
  rw [map_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  change (A i k * B k j).re =
    (A i k).re * (B k j).re - (A i k).im * (B k j).im
  rw [Zsqrtd.re_mul]
  ring

/-- Multiplication of Gaussian-integer matrices is the usual ordered complex
product on the imaginary-coordinate matrices. -/
theorem gaussianMatrix_mul_imag
    (A : Matrix (Fin a) (Fin b) GaussianInt)
    (B : Matrix (Fin b) (Fin c) GaussianInt) :
    gaussianImagMatrix (A * B) = gaussianRealMatrix A * gaussianImagMatrix B +
      gaussianImagMatrix A * gaussianRealMatrix B := by
  ext i j
  simp only [gaussianRealMatrix, gaussianImagMatrix, Matrix.map_apply,
    Matrix.mul_apply, Matrix.add_apply]
  rw [map_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  change (A i k * B k j).im =
    (A i k).re * (B k j).im + (A i k).im * (B k j).re
  rw [Zsqrtd.im_mul]

/-- Reconstruct a Gaussian-integer matrix entry from its two integer
coordinates. -/
def gaussianMatrixOfCoordinates (Areal Aimag : Matrix (Fin a) (Fin b) ℤ) :
    Matrix (Fin a) (Fin b) GaussianInt :=
  Matrix.of fun i j => ⟨Areal i j, Aimag i j⟩

/-- The finite two-product Garner algorithm on two Gaussian-integer matrices.
The real and imaginary CRT channels are decoded independently. -/
def twoMGarnerMatrixGemm
    (ms : List ℕ) (root half : ∀ m, ZMod m)
    (A : Matrix (Fin a) (Fin b) GaussianInt)
    (B : Matrix (Fin b) (Fin c) GaussianInt) :
    Matrix (Fin a) (Fin c) GaussianInt :=
  gaussianMatrixOfCoordinates
    (Matrix.of fun i j => symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m =>
        centeredRealChannelProduct (root m) (half m)
          (gaussianRealMatrix A) (gaussianImagMatrix A)
          (gaussianRealMatrix B) (gaussianImagMatrix B) i j % (m : ℤ))))
    (Matrix.of fun i j => symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m =>
        centeredImagChannelProduct (root m) (half m)
          (gaussianRealMatrix A) (gaussianImagMatrix A)
          (gaussianRealMatrix B) (gaussianImagMatrix B) i j % (m : ℤ))))

/-- Exact Gaussian-integer matrix GEMM from two modular channels per modulus.
This is a finite CRT theorem, not a claim about floating-point input
quantization, device rounding, or Tensor Core execution. -/
theorem twoMGarnerMatrixGemm_eq_mul
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (A : Matrix (Fin a) (Fin b) GaussianInt)
    (B : Matrix (Fin b) (Fin c) GaussianInt)
    (hboundRe : ∀ i j, 2 * |(gaussianRealMatrix A * gaussianRealMatrix B -
      gaussianImagMatrix A * gaussianImagMatrix B) i j| < (ms.prod : ℤ))
    (hboundIm : ∀ i j, 2 * |(gaussianRealMatrix A * gaussianImagMatrix B +
      gaussianImagMatrix A * gaussianRealMatrix B) i j| < (ms.prod : ℤ)) :
    twoMGarnerMatrixGemm ms root half A B = A * B := by
  have hcomponents := twoM_garner_matrix_product ms hpos hpair root half hroot hhalf
    (gaussianRealMatrix A) (gaussianImagMatrix A)
    (gaussianRealMatrix B) (gaussianImagMatrix B) hboundRe hboundIm
  ext i j
  · change symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m =>
        centeredRealChannelProduct (root m) (half m)
          (gaussianRealMatrix A) (gaussianImagMatrix A)
          (gaussianRealMatrix B) (gaussianImagMatrix B) i j % (m : ℤ))) =
        gaussianRealMatrix (A * B) i j
    rw [gaussianMatrix_mul_real]
    exact hcomponents.1 i j
  · change symmetricCenter ms.prod
      (garnerReconstruct ms (ms.map fun m =>
        centeredImagChannelProduct (root m) (half m)
          (gaussianRealMatrix A) (gaussianImagMatrix A)
          (gaussianRealMatrix B) (gaussianImagMatrix B) i j % (m : ℤ))) =
        gaussianImagMatrix (A * B) i j
    rw [gaussianMatrix_mul_imag]
    exact hcomponents.2 i j

end GaussianMatrixProduct

end InfoGeometry.Canonical.OzakiTwoMCRTProduct
