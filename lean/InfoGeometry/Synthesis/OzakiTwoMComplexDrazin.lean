/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OzakiTwoMCRTProduct
import InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge

set_option autoImplicit false

/-!
# Two-product CRT routing through finite Newton--Schulz and Cline iteration

This owner composes the Gaussian-integer matrix product recovered by two
modular channels with the existing finite Newton--Schulz/Cline Drazin theorem.
Every visited product carries explicit per-component centered-range bounds.
It proves exact finite arithmetic over Gaussian integers. It does not prove
floating-point quantization, convergence, hardware execution, or runtime
refinement of the cuBLAS API.
-/

namespace InfoGeometry.Synthesis.OzakiTwoMComplexDrazin

open InfoGeometry.Canonical.OzakiIICRTExactness
open InfoGeometry.Canonical.OzakiTwoMCRTProduct
open InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge

open scoped BigOperators

section ComplexIntegerGemm

variable {d : ℕ}
local notation "GMat" => Matrix (Fin d) (Fin d) GaussianInt

/-- The componentwise centered CRT range condition for a Gaussian-integer
matrix product. The two coordinates are bounded independently. -/
def twoMCenteredRange (ms : List ℕ) (A B : GMat) : Prop :=
  (∀ i j, 2 * |(gaussianRealMatrix A * gaussianRealMatrix B -
      gaussianImagMatrix A * gaussianImagMatrix B) i j| < (ms.prod : ℤ)) ∧
  (∀ i j, 2 * |(gaussianRealMatrix A * gaussianImagMatrix B +
      gaussianImagMatrix A * gaussianRealMatrix B) i j| < (ms.prod : ℤ))

end ComplexIntegerGemm

section FiniteNewtonSchulz

variable {d : ℕ}
local notation "GMat" => Matrix (Fin d) (Fin d) GaussianInt

/-- Finite matrix powers computed using the two-product CRT GEMM. -/
def twoMCRTMatrixPower (ms : List ℕ) (root half : ∀ m, ZMod m)
    (A : GMat) : ℕ → GMat
  | 0 => 1
  | n + 1 => twoMGarnerMatrixGemm ms root half (twoMCRTMatrixPower ms root half A n) A

/-- A finite CRT-routed matrix power agrees with the native power when each
visited multiplication satisfies its componentwise centered bound. -/
theorem twoMCRTMatrixPower_eq_pow
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (A : GMat) (n : ℕ)
    (hbound : ∀ j < n, twoMCenteredRange ms (A ^ j) A) :
    twoMCRTMatrixPower ms root half A n = A ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [twoMCRTMatrixPower, ih (fun j hj => hbound j (Nat.lt_trans hj (Nat.lt_succ_self n)))]
      rw [twoMGarnerMatrixGemm_eq_mul ms hpos hpair root half hroot hhalf
        (A ^ n) A (hbound n (Nat.lt_succ_self n)).1
        (hbound n (Nat.lt_succ_self n)).2, pow_succ]

/-- A finite Newton--Schulz run whose two matrix products are reconstructed by
the per-modulus two-product CRT routine. -/
def twoMCRTNewtonSchulzIter (ms : List ℕ) (root half : ∀ m, ZMod m)
    (A X₀ : GMat) : ℕ → GMat :=
  gemmSchulzIter (twoMGarnerMatrixGemm ms root half) A X₀

/-- If both products in each visited Newton--Schulz step meet their own
componentwise CRT bounds, the two-product CRT iteration equals the native
Gaussian-integer Newton--Schulz iteration at every finite step. -/
theorem twoMCRTNewtonSchulzIter_eq_nsIter
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (A X₀ : GMat) (steps : ℕ)
    (hbound : ∀ n < steps,
      twoMCenteredRange ms A (nsIter A X₀ n) ∧
      twoMCenteredRange ms (nsIter A X₀ n)
        (2 - A * nsIter A X₀ n)) :
    twoMCRTNewtonSchulzIter ms root half A X₀ steps = nsIter A X₀ steps := by
  apply gemmSchulzIter_eq_nsIter
  intro n hn
  obtain ⟨hAX, hstep⟩ := hbound n hn
  apply gemmSchulzStep_eq_nsStep
  · exact twoMGarnerMatrixGemm_eq_mul ms hpos hpair root half hroot hhalf
      A (nsIter A X₀ n) hAX.1 hAX.2
  · exact twoMGarnerMatrixGemm_eq_mul ms hpos hpair root half hroot hhalf
      (nsIter A X₀ n) (2 - A * nsIter A X₀ n) hstep.1 hstep.2

end FiniteNewtonSchulz

section FiniteClineDrazin

variable {d : ℕ}
local notation "GMat" => Matrix (Fin d) (Fin d) GaussianInt

/-- Finite two-product CRT implementation of the Cline lift. -/
def twoMCRTNewtonSchulzClineLift
    (ms : List ℕ) (root half : ∀ m, ZMod m)
    (A G : GMat) (k steps : ℕ) : GMat :=
  twoMGarnerMatrixGemm ms root half
    (twoMGarnerMatrixGemm ms root half
      (twoMCRTMatrixPower ms root half A k)
      (twoMCRTNewtonSchulzIter ms root half
        (twoMCRTMatrixPower ms root half A (2 * k + 1)) G steps))
    (twoMCRTMatrixPower ms root half A k)

/-- The 2M modular implementation of the finite Cline lift returns the
canonical Drazin inverse when the seed satisfies the Cline hypotheses and
every product used in the powers, Newton--Schulz steps, and outer Cline
products meets its explicit centered CRT bounds. This is an exact finite
algebraic theorem over Gaussian integers. -/
theorem twoMCRTNewtonSchulzClineLift_eq_clineSchulzLift
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (A G : GMat) (k steps : ℕ)
    (hpowIndex : ∀ n < 2 * k + 1, twoMCenteredRange ms (A ^ n) A)
    (hbound : ∀ n < steps,
      twoMCenteredRange ms (A ^ (2 * k + 1))
        (nsIter (A ^ (2 * k + 1)) G n) ∧
      twoMCenteredRange ms (nsIter (A ^ (2 * k + 1)) G n)
        (2 - A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G n))
    (houterLeft : twoMCenteredRange ms (A ^ k)
      (nsIter (A ^ (2 * k + 1)) G steps))
    (houterRight : twoMCenteredRange ms
      (A ^ k * nsIter (A ^ (2 * k + 1)) G steps) (A ^ k)) :
    twoMCRTNewtonSchulzClineLift ms root half A G k steps =
      clineSchulzLift A G k steps := by
  have hpowK : ∀ n < k, twoMCenteredRange ms (A ^ n) A := by
    intro n hn
    exact hpowIndex n (by omega)
  have hpowerK := twoMCRTMatrixPower_eq_pow ms hpos hpair root half hroot hhalf A k hpowK
  have hpowerIndex := twoMCRTMatrixPower_eq_pow ms hpos hpair root half hroot hhalf A
    (2 * k + 1) hpowIndex
  have hiter := twoMCRTNewtonSchulzIter_eq_nsIter ms hpos hpair root half hroot hhalf
    (twoMCRTMatrixPower ms root half A (2 * k + 1)) G steps (by
      intro n hn
      simpa [hpowerIndex] using hbound n hn)
  have hiterNative : twoMCRTNewtonSchulzIter ms root half
      (A ^ (2 * k + 1)) G steps = nsIter (A ^ (2 * k + 1)) G steps := by
    simpa [hpowerIndex] using hiter
  have hleft := twoMGarnerMatrixGemm_eq_mul ms hpos hpair root half hroot hhalf
    (A ^ k) (nsIter (A ^ (2 * k + 1)) G steps) houterLeft.1 houterLeft.2
  have hright := twoMGarnerMatrixGemm_eq_mul ms hpos hpair root half hroot hhalf
    (A ^ k * nsIter (A ^ (2 * k + 1)) G steps) (A ^ k) houterRight.1 houterRight.2
  calc
    twoMCRTNewtonSchulzClineLift ms root half A G k steps =
        A ^ k * nsIter (A ^ (2 * k + 1)) G steps * A ^ k := by
      change twoMGarnerMatrixGemm ms root half
        (twoMGarnerMatrixGemm ms root half
          (twoMCRTMatrixPower ms root half A k)
          (twoMCRTNewtonSchulzIter ms root half
            (twoMCRTMatrixPower ms root half A (2 * k + 1)) G steps))
        (twoMCRTMatrixPower ms root half A k) = _
      rw [hpowerK, hpowerIndex, hiterNative, hleft, hright]
    _ = clineSchulzLift A G k steps := rfl

/-- The two-product CRT computation reproduces the exact finite Drazin-lift
residual, including for approximate seeds. This is an algebraic identity; a
norm estimate or convergence conclusion requires additional hypotheses. -/
theorem twoMCRTNewtonSchulzClineLift_error_residual
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (A D G : GMat) (k steps : ℕ)
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k)
    (hpowIndex : ∀ n < 2 * k + 1, twoMCenteredRange ms (A ^ n) A)
    (hbound : ∀ n < steps,
      twoMCenteredRange ms (A ^ (2 * k + 1))
        (nsIter (A ^ (2 * k + 1)) G n) ∧
      twoMCenteredRange ms (nsIter (A ^ (2 * k + 1)) G n)
        (2 - A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G n))
    (houterLeft : twoMCenteredRange ms (A ^ k)
      (nsIter (A ^ (2 * k + 1)) G steps))
    (houterRight : twoMCenteredRange ms
      (A ^ k * nsIter (A ^ (2 * k + 1)) G steps) (A ^ k)) :
    twoMCRTNewtonSchulzClineLift ms root half A G k steps - D =
      D ^ (k + 1) *
        (-((1 - A ^ (2 * k + 1) * G) ^ (2 ^ steps) * A ^ (2 * k + 1))) *
          D ^ (k + 1) := by
  rw [twoMCRTNewtonSchulzClineLift_eq_clineSchulzLift
    ms hpos hpair root half hroot hhalf A G k steps hpowIndex hbound
    houterLeft houterRight]
  exact clineSchulzLift_error_residual hD

/-- The 2M modular implementation of the finite Cline lift returns the
canonical Drazin inverse when the seed satisfies the Cline hypotheses. -/
theorem twoMCRTNewtonSchulzClineLift_eq_drazin
    (ms : List ℕ) (hpos : ∀ m ∈ ms, 0 < m)
    (hpair : ms.Pairwise Nat.Coprime)
    (root half : ∀ m, ZMod m)
    (hroot : ∀ m ∈ ms, root m * root m = -1)
    (hhalf : ∀ m ∈ ms, half m * 2 = 1)
    (A D G : GMat) (k steps : ℕ)
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k)
    (hseed : G * (A ^ (2 * k + 1)) * G = G)
    (hinner : A ^ (2 * k + 1) * G * A ^ (2 * k + 1) = A ^ (2 * k + 1))
    (hpowIndex : ∀ n < 2 * k + 1, twoMCenteredRange ms (A ^ n) A)
    (hbound : ∀ n < steps,
      twoMCenteredRange ms (A ^ (2 * k + 1))
        (nsIter (A ^ (2 * k + 1)) G n) ∧
      twoMCenteredRange ms (nsIter (A ^ (2 * k + 1)) G n)
        (2 - A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G n))
    (houterLeft : twoMCenteredRange ms (A ^ k)
      (nsIter (A ^ (2 * k + 1)) G steps))
    (houterRight : twoMCenteredRange ms
      (A ^ k * nsIter (A ^ (2 * k + 1)) G steps) (A ^ k)) :
    twoMCRTNewtonSchulzClineLift ms root half A G k steps = D := by
  calc
    twoMCRTNewtonSchulzClineLift ms root half A G k steps =
        clineSchulzLift A G k steps :=
      twoMCRTNewtonSchulzClineLift_eq_clineSchulzLift
        ms hpos hpair root half hroot hhalf A G k steps hpowIndex hbound
        houterLeft houterRight
    _ = D := clineSchulzLift_eq_drazin hD hseed hinner

end FiniteClineDrazin

end InfoGeometry.Synthesis.OzakiTwoMComplexDrazin
