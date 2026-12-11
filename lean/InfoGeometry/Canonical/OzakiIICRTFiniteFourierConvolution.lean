/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.Fourier.ZMod

/-!
# Finite additive Fourier convolution for the Ozaki CRT lane

This module records the finite Fourier theorem on the additive group `ZMod N`.
The transform is Mathlib's `ZMod.dft`, using its standard additive character.
It proves that the DFT diagonalizes *cyclic additive convolution* of scalar-valued
functions. It does not assert that a DFT diagonalizes arbitrary matrix
multiplication, that Dirichlet (multiplicative) characters diagonalize additive
convolution, or that Garner CRT reconstruction is a Fourier transform.

The CRT/Garner owner remains a separate algebraic construction; no unstated
map from this Fourier transform to the Garner algorithm is claimed.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.OzakiIICRTFiniteFourierConvolution

open scoped BigOperators

/-- Cyclic convolution on the additive finite group `ZMod N`. -/
def cyclicConvolution {N : ℕ} [NeZero N] (f g : ZMod N → ℂ) (x : ZMod N) : ℂ :=
  ∑ y : ZMod N, f y * g (x - y)

private def convolutionPairEquiv {N : ℕ} :
    (ZMod N × ZMod N) ≃ (ZMod N × ZMod N) where
  toFun p := (p.2, p.1 - p.2)
  invFun p := (p.1 + p.2, p.1)
  left_inv p := by
    rcases p with ⟨x, y⟩
    simp
  right_inv p := by
    rcases p with ⟨x, y⟩
    simp

/-- The standard additive DFT converts cyclic convolution to pointwise
multiplication. This is the finite cyclic-group theorem; it is not a theorem
about arbitrary matrix multiplication or multiplicative Dirichlet characters. -/
theorem dft_cyclicConvolution {N : ℕ} [NeZero N]
    (f g : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (cyclicConvolution f g) k =
      ZMod.dft f k * ZMod.dft g k := by
  classical
  simp only [ZMod.dft_apply, smul_eq_mul, cyclicConvolution]
  calc
    _ = ∑ x : ZMod N, ∑ y : ZMod N,
        ZMod.stdAddChar (-(x * k)) * (f y * g (x - y)) := by
          simp only [Finset.mul_sum]
    _ = ∑ p : ZMod N × ZMod N,
        ZMod.stdAddChar (-(p.1 * k)) * (f p.2 * g (p.1 - p.2)) := by
          rw [← Fintype.sum_prod_type']
    _ = ∑ p : ZMod N × ZMod N,
        (ZMod.stdAddChar (-(p.2 * k)) * f p.2) *
          (ZMod.stdAddChar (-(p.1 - p.2) * k) * g (p.1 - p.2)) := by
          apply Fintype.sum_congr
          intro p
          have hadd : p.1 = p.2 + (p.1 - p.2) := by abel
          have hmul : p.1 * k = p.2 * k + (p.1 - p.2) * k := by
            calc
              p.1 * k = (p.2 + (p.1 - p.2)) * k := congrArg (fun x : ZMod N => x * k) hadd
              _ = p.2 * k + (p.1 - p.2) * k := by rw [add_mul]
          have hchar :
              ZMod.stdAddChar (-(p.1 * k)) =
                ZMod.stdAddChar (-(p.2 * k)) *
                  ZMod.stdAddChar (-((p.1 - p.2) * k)) := by
            rw [show -(p.1 * k) = -(p.2 * k + (p.1 - p.2) * k) by rw [hmul],
              neg_add, AddChar.map_add_eq_mul]
          rw [hchar]
          ring_nf
    _ = (∑ y : ZMod N, ZMod.stdAddChar (-(y * k)) * f y) *
        (∑ z : ZMod N, ZMod.stdAddChar (-(z * k)) * g z) := by
          rw [Fintype.sum_mul_sum]
          rw [← Fintype.sum_prod_type']
          apply Fintype.sum_equiv convolutionPairEquiv
          intro p
          dsimp [convolutionPairEquiv]
          simp only [neg_mul]

end InfoGeometry.Canonical.OzakiIICRTFiniteFourierConvolution
