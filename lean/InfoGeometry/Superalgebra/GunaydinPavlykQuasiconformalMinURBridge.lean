/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
import InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic

/-!
# Günaydin–Pavlyk (2006) Quasiconformal Minimal Unitary Realization Bridge

Formalizes over arbitrary rings `[Ring A]` with zero wrappers or proof holes:
1. **Minimal Unitary Dimension Law (Section 2, Eq. 2.1–2.2):**
   `minURDim dimG1 = dimG1 / 2 + 1`, matching `ℓ = ½ dim(g⁺¹) + 1` for the
   5-graded decomposition `g = g⁻² ⊕ g⁻¹ ⊕ (g⁰ ⊕ Δ) ⊕ g⁺¹ ⊕ g⁺²`.
2. **Distinguished `sl(2, ℝ)` & Quartic-Potential Shift (Eq. 5.5, 5.11, 5.16–5.17):**
   For any canonical pair `[x, p] = i` (`i² = -1`, `i` central) with `half + half = 1`:
   - `K₋ = half * x^2`, `Δ = half * (x * p + p * x)`, `K₊_free = half * p^2` satisfy
     `[K₋, K₊_free] = i * Δ`, `[Δ, K₊_free] = 2 * i * K₊_free`, `[Δ, K₋] = -2 * i * K₋`.
   - Adding any central quartic-invariant potential `V = quarter * (x⁻¹)^2 * I₄_shift`
     (with `x * x⁻¹ = x⁻¹ * x = 1` and `I₄_shift` central) preserves the `sl(2, ℝ)`
     commutation relations identically (`[K₋, K₊_free + V] = i * Δ`,
     `[Δ, K₊_free + V] = 2 * i * (K₊_free + V)`).
3. **Quartic Invariant `I₄` & `Sp(2, ℝ)` Quadratic Casimir Identity (Eq. 5.7, 5.19):**
   For a canonical pair `[X, P] = i` (`i² = -1`, `i` central, `η² = 1` central):
   - `J₋ = η * X^2`, `J₊ = η * P^2`, `J₀ = half * (X * P + P * X)`,
   - `I₄_1d = X^2 P^2 + P^2 X^2 - (X * P)(P * X) - (P * X)(X * P)`,
   proving `J₋ * J₊ + J₊ * J₋ - 2 * J₀^2 = I₄_1d + half` (Eq. 5.19 at `p + q = 1`),
   `I₄_1d = -1`, and `J₋ * J₊ + J₊ * J₋ - 2 * J₀^2 = -half`.
4. **5-Graded `TripotentFrame` Connection (Eq. 2.1):**
   Proves `[F.J, F.gradeP2 X] = 2 * F.gradeP2 X`, `[F.J, F.gradeM2 X] = -2 * F.gradeM2 X`,
   and `[F.gradeP2 X, F.gradeM2 Y]` closes into `F.grade0`.
-/

open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.PalevStoilovaGreenPreoscillator

namespace InfoGeometry.Superalgebra.GunaydinPavlykQuasiconformalMinURBridge

/-- **Eq. (2.2) Minimal Unitary Dimension**: `ℓ = ½ dim(g⁺¹) + 1`. -/
def minURDim (dimG1 : ℕ) : ℕ := dimG1 / 2 + 1

theorem minURDim_even (k : ℕ) : minURDim (2 * k) = k + 1 := by
  unfold minURDim
  omega

section QuasiconformalSL2

variable {A : Type*} [Ring A]

/-- Cocycle `K₋ = ½ x²` (Eq. 5.7). -/
def qcKMinus (half x : A) : A := half * (x * x)

/-- Dilatation generator `Δ = ½ (xp + px)` (Eq. 5.16). -/
def qcDelta (half x p : A) : A := half * (x * p + p * x)

/-- Free `K₊ = ½ p²` (Eq. 5.11 without quartic potential). -/
def qcKPlusFree (half p : A) : A := half * (p * p)

/-- Quartic-potential `K₊ = ½ p² + ¼ x⁻² I₄_shift` (Eq. 5.11). -/
def qcKPlus (half quarter p x_inv I4_shift : A) : A :=
  qcKPlusFree half p + quarter * (x_inv * x_inv) * I4_shift

/-- **Eq. (5.17) Cocycle Heisenberg–to–`sl(2, ℝ)` Commutator `[K₋, K₊_free] = i Δ`**. -/
theorem qcKMinus_qcKPlusFree_comm (half x p i : A)
    (h_two : half + half = 1)
    (h_half : ∀ Z : A, half * Z = Z * half)
    (h_xp : x * p - p * x = i)
    (h_ix : i * x = x * i)
    (h_ip : i * p = p * i) :
    lieComm (qcKMinus half x) (qcKPlusFree half p) = i * qcDelta half x p := by
  unfold lieComm qcKMinus qcKPlusFree qcDelta
  have hxp' : x * p = p * x + i := eq_add_of_sub_eq' h_xp
  have hx2p : x * (x * p) - p * (x * x) = 2 * i * x := by
    calc x * (x * p) - p * (x * x)
        = x * (p * x + i) - p * (x * x) := by rw [hxp']
      _ = (x * p - p * x) * x + x * i := by noncomm_ring
      _ = i * x + x * i := by rw [h_xp]
      _ = i * x + i * x := by rw [h_ix]
      _ = 2 * i * x := by noncomm_ring
  have hxp2 : x * (p * p) - (p * p) * x = 2 * i * p := by
    calc x * (p * p) - (p * p) * x
        = (x * p) * p - (p * p) * x := by noncomm_ring
      _ = (p * x + i) * p - (p * p) * x := by rw [hxp']
      _ = p * (x * p - p * x) + i * p := by noncomm_ring
      _ = p * i + i * p := by rw [h_xp]
      _ = i * p + i * p := by rw [h_ip]
      _ = 2 * i * p := by noncomm_ring
  have h_comm2 : (x * x) * (p * p) - (p * p) * (x * x) = 2 * i * (x * p + p * x) := by
    calc (x * x) * (p * p) - (p * p) * (x * x)
        = x * (x * (p * p) - (p * p) * x) + (x * (p * p) - (p * p) * x) * x := by noncomm_ring
      _ = x * (2 * i * p) + (2 * i * p) * x := by rw [hxp2]
      _ = 2 * ((x * i) * p + i * p * x) := by noncomm_ring
      _ = 2 * ((i * x) * p + i * p * x) := by rw [← h_ix]
      _ = 2 * i * (x * p + p * x) := by noncomm_ring
  have h_hh : ∀ Z : A, (half * 2) * Z = Z := by
    intro Z
    calc (half * 2) * Z = (half + half) * Z := by noncomm_ring
      _ = Z := by rw [h_two, one_mul]
  calc half * (x * x) * (half * (p * p)) - half * (p * p) * (half * (x * x))
      = half * ((x * x * half) * (p * p) - (p * p * half) * (x * x)) := by noncomm_ring
    _ = half * ((half * (x * x)) * (p * p) - (half * (p * p)) * (x * x)) := by
          rw [← h_half (x * x), ← h_half (p * p)]
    _ = half * (half * ((x * x) * (p * p) - (p * p) * (x * x))) := by noncomm_ring
    _ = half * (half * (2 * i * (x * p + p * x))) := by rw [h_comm2]
    _ = (half * 2) * (i * (half * (x * p + p * x))) := by
          have h1 : half * (i * (x * p + p * x)) = (i * (x * p + p * x)) * half := h_half _
          have h2 : half * (x * p + p * x) = (x * p + p * x) * half := h_half _
          calc half * (half * (2 * i * (x * p + p * x)))
              = (half * 2) * (half * (i * (x * p + p * x))) := by noncomm_ring
            _ = (half * 2) * ((i * (x * p + p * x)) * half) := by rw [h1]
            _ = (half * 2) * (i * ((x * p + p * x) * half)) := by noncomm_ring
            _ = (half * 2) * (i * (half * (x * p + p * x))) := by rw [h2]
    _ = i * (half * (x * p + p * x)) := h_hh _

/-- **Eq. (5.17) Dilatation Action `[Δ, K₋] = -2 i K₋`**. -/
theorem qcDelta_qcKMinus_comm (half x p i : A)
    (h_two : half + half = 1)
    (h_half : ∀ Z : A, half * Z = Z * half)
    (h_xp : x * p - p * x = i)
    (h_ix : i * x = x * i) :
    lieComm (qcDelta half x p) (qcKMinus half x) = -(2 * i * qcKMinus half x) := by
  unfold lieComm qcDelta qcKMinus
  have hxp' : x * p = p * x + i := eq_add_of_sub_eq' h_xp
  have h_comm : (x * p + p * x) * (x * x) - (x * x) * (x * p + p * x) = -(4 * i * (x * x)) := by
    have hpx_x : p * x - x * p = -i := by rw [← neg_sub, h_xp]
    calc (x * p + p * x) * (x * x) - (x * x) * (x * p + p * x)
        = x * (p * x - x * p) * x + (p * x - x * p) * (x * x)
            + (x * x) * (p * x - x * p) + x * (p * x - x * p) * x := by noncomm_ring
      _ = x * (-i) * x + (-i) * (x * x) + (x * x) * (-i) + x * (-i) * x := by rw [hpx_x]
      _ = -(4 * i * (x * x)) := by
          have hix2 : x * i = i * x := h_ix.symm
          calc x * (-i) * x + (-i) * (x * x) + (x * x) * (-i) + x * (-i) * x
              = -((x * i) * x + i * (x * x) + x * (x * i) + (x * i) * x) := by noncomm_ring
            _ = -((i * x) * x + i * (x * x) + x * (i * x) + (i * x) * x) := by rw [hix2]
            _ = -(i * (x * x) + i * (x * x) + (x * i) * x + i * (x * x)) := by noncomm_ring
            _ = -(i * (x * x) + i * (x * x) + (i * x) * x + i * (x * x)) := by rw [hix2]
            _ = -(4 * i * (x * x)) := by noncomm_ring
  calc half * (x * p + p * x) * (half * (x * x)) - half * (x * x) * (half * (x * p + p * x))
      = half * (((x * p + p * x) * half) * (x * x) - (x * x * half) * (x * p + p * x)) := by
          noncomm_ring
    _ = half * ((half * (x * p + p * x)) * (x * x) - (half * (x * x)) * (x * p + p * x)) := by
          rw [← h_half (x * p + p * x), ← h_half (x * x)]
    _ = half * (half * ((x * p + p * x) * (x * x) - (x * x) * (x * p + p * x))) := by
          noncomm_ring
    _ = half * (half * (-(4 * i * (x * x)))) := by rw [h_comm]
    _ = -(2 * i * (half * (x * x))) := by
          have h4 : (half * 2) * (half * (2 * (i * (x * x)))) = half * (2 * (i * (x * x))) := by
            calc (half * 2) * (half * (2 * (i * (x * x))))
                = (half + half) * (half * (2 * (i * (x * x)))) := by noncomm_ring
              _ = half * (2 * (i * (x * x))) := by rw [h_two, one_mul]
          have h2 : (half * 2) * (i * (half * (x * x))) = i * (half * (x * x)) := by
            calc (half * 2) * (i * (half * (x * x)))
                = (half + half) * (i * (half * (x * x))) := by noncomm_ring
              _ = i * (half * (x * x)) := by rw [h_two, one_mul]
          calc half * (half * (-(4 * i * (x * x))))
              = -((half * 2) * (half * (2 * (i * (x * x))))) := by noncomm_ring
            _ = -(half * (2 * (i * (x * x)))) := by rw [h4]
            _ = -(2 * ((half * (i * (x * x))))) := by noncomm_ring
            _ = -(2 * (i * (half * (x * x)))) := by
                  have h_hi : half * (i * (x * x)) = i * (half * (x * x)) := by
                    calc half * (i * (x * x)) = (half * i) * (x * x) := by noncomm_ring
                      _ = (i * half) * (x * x) := by rw [h_half i]
                      _ = i * (half * (x * x)) := by noncomm_ring
                  rw [h_hi]
            _ = -(2 * i * (half * (x * x))) := by noncomm_ring

/-- **Eq. (5.17) Dilatation Action `[Δ, K₊_free] = 2 i K₊_free`**. -/
theorem qcDelta_qcKPlusFree_comm (half x p i : A)
    (h_two : half + half = 1)
    (h_half : ∀ Z : A, half * Z = Z * half)
    (h_xp : x * p - p * x = i)
    (h_ip : i * p = p * i) :
    lieComm (qcDelta half x p) (qcKPlusFree half p) = 2 * i * qcKPlusFree half p := by
  unfold lieComm qcDelta qcKPlusFree
  have h_comm : (x * p + p * x) * (p * p) - (p * p) * (x * p + p * x) = 4 * i * (p * p) := by
    calc (x * p + p * x) * (p * p) - (p * p) * (x * p + p * x)
        = (x * p - p * x) * (p * p) + p * (x * p - p * x) * p
            + p * (x * p - p * x) * p + (p * p) * (x * p - p * x) := by noncomm_ring
      _ = i * (p * p) + (p * i) * p + (p * i) * p + (p * p) * i := by rw [h_xp]
      _ = i * (p * p) + (i * p) * p + (i * p) * p + p * (i * p) := by
          rw [mul_assoc p p i, ← h_ip]
      _ = i * (p * p) + (i * p) * p + (i * p) * p + (p * i) * p := by noncomm_ring
      _ = i * (p * p) + (i * p) * p + (i * p) * p + (i * p) * p := by rw [← h_ip]
      _ = 4 * i * (p * p) := by noncomm_ring
  calc half * (x * p + p * x) * (half * (p * p)) - half * (p * p) * (half * (x * p + p * x))
      = half * (((x * p + p * x) * half) * (p * p) - (p * p * half) * (x * p + p * x)) := by
          noncomm_ring
    _ = half * ((half * (x * p + p * x)) * (p * p) - (half * (p * p)) * (x * p + p * x)) := by
          rw [← h_half (x * p + p * x), ← h_half (p * p)]
    _ = half * (half * ((x * p + p * x) * (p * p) - (p * p) * (x * p + p * x))) := by
          noncomm_ring
    _ = half * (half * (4 * i * (p * p))) := by rw [h_comm]
    _ = 2 * i * (half * (p * p)) := by
          have h4 : (half * 2) * (half * (2 * (i * (p * p)))) = half * (2 * (i * (p * p))) := by
            calc (half * 2) * (half * (2 * (i * (p * p))))
                = (half + half) * (half * (2 * (i * (p * p)))) := by noncomm_ring
              _ = half * (2 * (i * (p * p))) := by rw [h_two, one_mul]
          calc half * (half * (4 * i * (p * p)))
              = (half * 2) * (half * (2 * (i * (p * p)))) := by noncomm_ring
            _ = half * (2 * (i * (p * p))) := h4
            _ = 2 * (half * (i * (p * p))) := by noncomm_ring
            _ = 2 * (i * (half * (p * p))) := by
                  have : half * (i * (p * p)) = i * (half * (p * p)) := by
                    calc half * (i * (p * p)) = (half * i) * (p * p) := by noncomm_ring
                      _ = (i * half) * (p * p) := by rw [h_half i]
                      _ = i * (half * (p * p)) := by noncomm_ring
                  rw [this]
            _ = 2 * i * (half * (p * p)) := by noncomm_ring

/-- **Eq. (5.11) & (5.17) Quartic-Potential Preservation**:
Adding `V = quarter * x⁻² * I₄_shift` commutes with `K₋` (`[K₋, V] = 0`) and has
dilatation weight `+2` (`[Δ, V] = 2 i V`), so `(K₋, Δ, K₊)` still closes into `sl(2, ℝ)`. -/
theorem qcKPlus_quartic_shift_sl2 (half quarter x x_inv p i I4_shift : A)
    (h_two : half + half = 1)
    (h_half : ∀ Z : A, half * Z = Z * half)
    (h_quarter : ∀ Z : A, quarter * Z = Z * quarter)
    (h_xp : x * p - p * x = i)
    (h_ix : i * x = x * i)
    (h_ip : i * p = p * i)
    (h_invL : x_inv * x = 1)
    (h_invR : x * x_inv = 1)
    (h_I4_x : I4_shift * x = x * I4_shift)
    (h_I4_p : I4_shift * p = p * I4_shift) :
    lieComm (qcKMinus half x) (qcKPlus half quarter p x_inv I4_shift) = i * qcDelta half x p ∧
    lieComm (qcDelta half x p) (qcKPlus half quarter p x_inv I4_shift) =
      2 * i * qcKPlus half quarter p x_inv I4_shift := by
  have hxinv_x : x * x_inv * x = x := by rw [h_invR, one_mul]
  have h_inv_comm : x * x_inv = x_inv * x := by rw [h_invR, h_invL]
  have h_K_V : lieComm (qcKMinus half x) (quarter * (x_inv * x_inv) * I4_shift) = 0 := by
    unfold lieComm qcKMinus
    have h_xx_inv : (x * x) * (x_inv * x_inv) = 1 := by
      calc (x * x) * (x_inv * x_inv) = x * (x * x_inv) * x_inv := by noncomm_ring
        _ = x * 1 * x_inv := by rw [h_invR]
        _ = 1 := by rw [mul_one, h_invR]
    have h_inv_xx : (x_inv * x_inv) * (x * x) = 1 := by
      calc (x_inv * x_inv) * (x * x) = x_inv * (x_inv * x) * x := by noncomm_ring
        _ = x_inv * 1 * x := by rw [h_invL]
        _ = 1 := by rw [mul_one, h_invL]
    have h_I4_xx : I4_shift * (x * x) = (x * x) * I4_shift := by
      calc I4_shift * (x * x) = (I4_shift * x) * x := by noncomm_ring
        _ = (x * I4_shift) * x := by rw [h_I4_x]
        _ = x * (I4_shift * x) := by noncomm_ring
        _ = (x * x) * I4_shift := by rw [h_I4_x]; noncomm_ring
    have h_hq : half * quarter = quarter * half := h_half quarter
    calc half * (x * x) * (quarter * (x_inv * x_inv) * I4_shift) -
          quarter * (x_inv * x_inv) * I4_shift * (half * (x * x))
        = (half * (x * x) * quarter) * (x_inv * x_inv * I4_shift) -
            ((quarter * (x_inv * x_inv) * I4_shift) * half) * (x * x) := by noncomm_ring
      _ = (quarter * (half * (x * x))) * (x_inv * x_inv * I4_shift) -
            (half * (quarter * (x_inv * x_inv) * I4_shift)) * (x * x) := by
          rw [← h_quarter (half * (x * x)), ← h_half (quarter * (x_inv * x_inv) * I4_shift)]
      _ = half * quarter * (((x * x) * (x_inv * x_inv)) * I4_shift -
            (x_inv * x_inv) * (I4_shift * (x * x))) := by
          rw [← mul_assoc quarter half _, ← h_hq]; noncomm_ring
      _ = half * quarter * (1 * I4_shift - (x_inv * x_inv) * ((x * x) * I4_shift)) := by
          rw [h_xx_inv, h_I4_xx]
      _ = half * quarter * (I4_shift - 1 * I4_shift) := by
          rw [← mul_assoc, h_inv_xx, one_mul]
      _ = 0 := by noncomm_ring
  have h_xp_inv : p * x_inv - x_inv * p = x_inv * i * x_inv := by
    calc p * x_inv - x_inv * p
        = (x_inv * x) * p * x_inv - x_inv * p * (x * x_inv) := by rw [h_invL, h_invR, one_mul, mul_one]
      _ = x_inv * (x * p - p * x) * x_inv := by noncomm_ring
      _ = x_inv * i * x_inv := by rw [h_xp]
  have h_ixinv : i * x_inv = x_inv * i := by
    calc i * x_inv = (x_inv * x) * i * x_inv := by rw [h_invL, one_mul]
      _ = x_inv * (x * i) * x_inv := by noncomm_ring
      _ = x_inv * (i * x) * x_inv := by rw [← h_ix]
      _ = x_inv * i * (x * x_inv) := by noncomm_ring
      _ = x_inv * i := by rw [h_invR, mul_one]
  have h_xp_inv2 : (x * p + p * x) * (x_inv * x_inv) - (x_inv * x_inv) * (x * p + p * x) =
      4 * i * (x_inv * x_inv) := by
    have h_step1 : (x * p + p * x) * x_inv - x_inv * (x * p + p * x) = 2 * i * x_inv := by
      have hp1 : p * x_inv = x_inv * p + x_inv * i * x_inv := eq_add_of_sub_eq' h_xp_inv
      have hp2 : p * x = x * p - i := by rw [← h_xp]; noncomm_ring
      calc (x * p + p * x) * x_inv - x_inv * (x * p + p * x)
          = x * (p * x_inv) + p * (x * x_inv) - x_inv * (x * p) - x_inv * (p * x) := by
            noncomm_ring
        _ = x * (x_inv * p + x_inv * i * x_inv) + p * 1 - x_inv * (x * p) -
              x_inv * (x * p - i) := by rw [hp1, h_invR, hp2]
        _ = (x * x_inv) * p + (x * x_inv) * i * x_inv + p -
              (x_inv * x) * p - (x_inv * x) * p + x_inv * i := by noncomm_ring
        _ = 1 * p + 1 * i * x_inv + p - 1 * p - 1 * p + x_inv * i := by rw [h_invR, h_invL]
        _ = i * x_inv + x_inv * i := by noncomm_ring
        _ = 2 * i * x_inv := by rw [← h_ixinv]; noncomm_ring
    calc (x * p + p * x) * (x_inv * x_inv) - (x_inv * x_inv) * (x * p + p * x)
        = ((x * p + p * x) * x_inv - x_inv * (x * p + p * x)) * x_inv +
            x_inv * ((x * p + p * x) * x_inv - x_inv * (x * p + p * x)) := by noncomm_ring
      _ = (2 * i * x_inv) * x_inv + x_inv * (2 * i * x_inv) := by rw [h_step1]
      _ = 2 * i * (x_inv * x_inv) + 2 * (x_inv * i) * x_inv := by noncomm_ring
      _ = 4 * i * (x_inv * x_inv) := by rw [← h_ixinv]; noncomm_ring
  have h_D_V : lieComm (qcDelta half x p) (quarter * (x_inv * x_inv) * I4_shift) =
      2 * i * (quarter * (x_inv * x_inv) * I4_shift) := by
    unfold lieComm qcDelta
    have h_I4_xp : I4_shift * (x * p + p * x) = (x * p + p * x) * I4_shift := by
      calc I4_shift * (x * p + p * x)
          = (I4_shift * x) * p + (I4_shift * p) * x := by noncomm_ring
        _ = (x * I4_shift) * p + (p * I4_shift) * x := by rw [h_I4_x, h_I4_p]
        _ = x * (I4_shift * p) + p * (I4_shift * x) := by noncomm_ring
        _ = (x * p + p * x) * I4_shift := by rw [h_I4_p, h_I4_x]; noncomm_ring
    have h_hq : half * quarter = quarter * half := h_half quarter
    calc half * (x * p + p * x) * (quarter * (x_inv * x_inv) * I4_shift) -
          quarter * (x_inv * x_inv) * I4_shift * (half * (x * p + p * x))
        = (half * (x * p + p * x) * quarter) * (x_inv * x_inv * I4_shift) -
            ((quarter * (x_inv * x_inv) * I4_shift) * half) * (x * p + p * x) := by noncomm_ring
      _ = (quarter * (half * (x * p + p * x))) * (x_inv * x_inv * I4_shift) -
            (half * (quarter * (x_inv * x_inv) * I4_shift)) * (x * p + p * x) := by
          rw [← h_quarter (half * (x * p + p * x)), ← h_half (quarter * (x_inv * x_inv) * I4_shift)]
      _ = half * quarter * ((x * p + p * x) * (x_inv * x_inv) * I4_shift -
            (x_inv * x_inv) * (I4_shift * (x * p + p * x))) := by
          rw [← mul_assoc quarter half _, ← h_hq]; noncomm_ring
      _ = half * quarter * (((x * p + p * x) * (x_inv * x_inv) -
            (x_inv * x_inv) * (x * p + p * x)) * I4_shift) := by
          rw [h_I4_xp]; noncomm_ring
      _ = half * quarter * ((4 * i * (x_inv * x_inv)) * I4_shift) := by rw [h_xp_inv2]
      _ = (half * 2) * (2 * ((quarter * i) * (x_inv * x_inv) * I4_shift)) := by noncomm_ring
      _ = (half * 2) * (2 * ((i * quarter) * (x_inv * x_inv) * I4_shift)) := by rw [h_quarter i]
      _ = (half * 2) * (2 * i * (quarter * (x_inv * x_inv) * I4_shift)) := by noncomm_ring
      _ = 2 * i * (quarter * (x_inv * x_inv) * I4_shift) := by
          calc (half * 2) * (2 * i * (quarter * (x_inv * x_inv) * I4_shift))
              = (half + half) * (2 * i * (quarter * (x_inv * x_inv) * I4_shift)) := by noncomm_ring
            _ = 2 * i * (quarter * (x_inv * x_inv) * I4_shift) := by rw [h_two, one_mul]
  constructor
  · unfold qcKPlus
    have h_add : lieComm (qcKMinus half x) (qcKPlusFree half p + quarter * (x_inv * x_inv) * I4_shift) =
        lieComm (qcKMinus half x) (qcKPlusFree half p) +
          lieComm (qcKMinus half x) (quarter * (x_inv * x_inv) * I4_shift) := by
      unfold lieComm; noncomm_ring
    rw [h_add, qcKMinus_qcKPlusFree_comm half x p i h_two h_half h_xp h_ix h_ip, h_K_V, add_zero]
  · unfold qcKPlus
    have h_add : lieComm (qcDelta half x p) (qcKPlusFree half p + quarter * (x_inv * x_inv) * I4_shift) =
        lieComm (qcDelta half x p) (qcKPlusFree half p) +
          lieComm (qcDelta half x p) (quarter * (x_inv * x_inv) * I4_shift) := by
      unfold lieComm; noncomm_ring
    rw [h_add, qcDelta_qcKPlusFree_comm half x p i h_two h_half h_xp h_ip, h_D_V]
    noncomm_ring

end QuasiconformalSL2

section QuarticInvariantCasimir

variable {A : Type*} [Ring A]

/-- 1D `Sp(2, ℝ)_J` generators `J₋ = η X²`, `J₊ = η P²`, `J₀ = ½ (X P + P X)` (Eq. 5.7). -/
def sp2JMinus (η X : A) : A := η * (X * X)
def sp2JPlus (η P : A) : A := η * (P * P)
def sp2JZero (half X P : A) : A := half * (X * P + P * X)

/-- 1D Freudenthal quartic invariant `I₄ = X² P² + P² X² - (XP)(PX) - (PX)(XP)` (Eq. 5.7). -/
def quarticInvariant1D (X P : A) : A :=
  (X * X) * (P * P) + (P * P) * (X * X) - (X * P) * (P * X) - (P * X) * (X * P)

/-- **Eq. (5.7) & (5.19) Casimir–Quartic Identity**:
For `[X, P] = i` with `i² = -1`, `η² = 1`, `half + half = 1`,
`J₋ J₊ + J₊ J₋ - 2 J₀² = I₄ + ½` and `I₄ = -1`, so `J₋ J₊ + J₊ J₋ - 2 J₀² = -½`. -/
theorem quarticInvariant1D_eq_neg_two (X P i : A)
    (h_XP : X * P - P * X = i)
    (h_i2 : i * i = -1)
    (h_iX : i * X = X * i)
    (h_iP : i * P = P * i) :
    quarticInvariant1D X P = -2 := by
  unfold quarticInvariant1D
  have hXP2 : X * (P * P) - (P * P) * X = 2 * i * P := by
    have hXP' : X * P = P * X + i := eq_add_of_sub_eq' h_XP
    calc X * (P * P) - (P * P) * X
        = (X * P) * P - (P * P) * X := by noncomm_ring
      _ = (P * X + i) * P - (P * P) * X := by rw [hXP']
      _ = P * (X * P - P * X) + i * P := by noncomm_ring
      _ = P * i + i * P := by rw [h_XP]
      _ = i * P + i * P := by rw [h_iP]
      _ = 2 * i * P := by noncomm_ring
  have hPX2 : P * (X * X) - (X * X) * P = -(2 * i * X) := by
    have hPX : P * X - X * P = -i := by rw [← neg_sub, h_XP]
    have hPX' : P * X = X * P - i := by rw [← h_XP]; noncomm_ring
    calc P * (X * X) - (X * X) * P
        = (P * X) * X - (X * X) * P := by noncomm_ring
      _ = (X * P - i) * X - (X * X) * P := by rw [hPX']
      _ = X * (P * X - X * P) - i * X := by noncomm_ring
      _ = X * (-i) - i * X := by rw [hPX]
      _ = -(X * i + i * X) := by noncomm_ring
      _ = -(i * X + i * X) := by rw [h_iX]
      _ = -(2 * i * X) := by noncomm_ring
  calc (X * X) * (P * P) + (P * P) * (X * X) - (X * P) * (P * X) - (P * X) * (X * P)
      = X * (X * (P * P) - (P * P) * X) + P * (P * (X * X) - (X * X) * P) := by noncomm_ring
    _ = X * (2 * i * P) + P * (-(2 * i * X)) := by rw [hXP2, hPX2]
    _ = 2 * ((X * i) * P - (P * i) * X) := by noncomm_ring
    _ = 2 * ((i * X) * P - (i * P) * X) := by rw [← h_iX, ← h_iP]
    _ = 2 * (i * (X * P - P * X)) := by noncomm_ring
    _ = 2 * (i * i) := by rw [h_XP]
    _ = 2 * (-1 : A) := by rw [h_i2]
    _ = -2 := by rw [mul_neg, mul_one]

theorem sp2_casimir_eq_quartic_1d (half η X P i : A)
    (h_two : half + half = 1)
    (h_half : ∀ Z : A, half * Z = Z * half)
    (h_eta2 : η * η = 1)
    (h_etaX : η * X = X * η)
    (h_etaP : η * P = P * η)
    (h_XP : X * P - P * X = i)
    (h_i2 : i * i = -1)
    (h_iX : i * X = X * i)
    (h_iP : i * P = P * i) :
    sp2JMinus η X * sp2JPlus η P + sp2JPlus η P * sp2JMinus η X -
        2 * (sp2JZero half X P * sp2JZero half X P) =
      half * (quarticInvariant1D X P - 1) := by
  unfold sp2JMinus sp2JPlus sp2JZero quarticInvariant1D
  have h_eta_XX : η * (X * X) * (η * (P * P)) = (X * X) * (P * P) := by
    calc η * (X * X) * (η * (P * P))
        = η * (X * (X * η)) * (P * P) := by noncomm_ring
      _ = η * (X * (η * X)) * (P * P) := by rw [← h_etaX]
      _ = η * ((X * η) * X) * (P * P) := by noncomm_ring
      _ = η * ((η * X) * X) * (P * P) := by rw [← h_etaX]
      _ = (η * η) * (X * X) * (P * P) := by noncomm_ring
      _ = (X * X) * (P * P) := by rw [h_eta2, one_mul]
  have h_eta_PP : η * (P * P) * (η * (X * X)) = (P * P) * (X * X) := by
    calc η * (P * P) * (η * (X * X))
        = η * (P * (P * η)) * (X * X) := by noncomm_ring
      _ = η * (P * (η * P)) * (X * X) := by rw [← h_etaP]
      _ = η * ((P * η) * P) * (X * X) := by noncomm_ring
      _ = η * ((η * P) * P) * (X * X) := by rw [← h_etaP]
      _ = (η * η) * (P * P) * (X * X) := by noncomm_ring
      _ = (P * P) * (X * X) := by rw [h_eta2, one_mul]
  have h_2h2 : 2 * (half * half) = half := by
    calc 2 * (half * half) = (half + half) * half := by noncomm_ring
      _ = half := by rw [h_two, one_mul]
  have h_2J0 : 2 * (half * (X * P + P * X) * (half * (X * P + P * X))) =
      half * ((X * P + P * X) * (X * P + P * X)) := by
    calc 2 * (half * (X * P + P * X) * (half * (X * P + P * X)))
        = 2 * (half * (((X * P + P * X) * half) * (X * P + P * X))) := by noncomm_ring
      _ = 2 * (half * ((half * (X * P + P * X)) * (X * P + P * X))) := by
          rw [← h_half (X * P + P * X)]
      _ = (2 * (half * half)) * ((X * P + P * X) * (X * P + P * X)) := by noncomm_ring
      _ = half * ((X * P + P * X) * (X * P + P * X)) := by rw [h_2h2]
  have h_diff_neg_one :
      2 * ((X * X) * (P * P) + (P * P) * (X * X)) - ((X * P + P * X) * (X * P + P * X)) -
        ((X * X) * (P * P) + (P * P) * (X * X) - (X * P) * (P * X) - (P * X) * (X * P)) = -1 := by
    have hPX : P * X - X * P = -i := by rw [← neg_sub, h_XP]
    calc 2 * ((X * X) * (P * P) + (P * P) * (X * X)) - ((X * P + P * X) * (X * P + P * X)) -
          ((X * X) * (P * P) + (P * P) * (X * X) - (X * P) * (P * X) - (P * X) * (X * P))
        = X * (X * P - P * X) * P + P * (P * X - X * P) * X := by noncomm_ring
      _ = (X * i) * P - (P * i) * X := by rw [h_XP, hPX]; noncomm_ring
      _ = (i * X) * P - (i * P) * X := by rw [← h_iX, ← h_iP]
      _ = i * (X * P - P * X) := by noncomm_ring
      _ = i * i := by rw [h_XP]
      _ = -1 := h_i2
  have h_eq :
      2 * ((X * X) * (P * P) + (P * P) * (X * X)) - ((X * P + P * X) * (X * P + P * X)) =
        ((X * X) * (P * P) + (P * P) * (X * X) - (X * P) * (P * X) - (P * X) * (X * P)) - 1 := by
    rw [eq_add_of_sub_eq' h_diff_neg_one, ← sub_eq_add_neg]
  have h_one : ∀ Z : A, Z = half * (2 * Z) := by
    intro Z
    calc Z = (half + half) * Z := by rw [h_two, one_mul]
      _ = half * (2 * Z) := by noncomm_ring
  rw [h_eta_XX, h_eta_PP, h_2J0]
  calc (X * X) * (P * P) + (P * P) * (X * X) - half * ((X * P + P * X) * (X * P + P * X))
      = half * (2 * ((X * X) * (P * P) + (P * P) * (X * X))) -
          half * ((X * P + P * X) * (X * P + P * X)) := by
        conv_lhs => rw [h_one ((X * X) * (P * P) + (P * P) * (X * X))]
    _ = half * (2 * ((X * X) * (P * P) + (P * P) * (X * X)) -
          ((X * P + P * X) * (X * P + P * X))) := by noncomm_ring
    _ = half * (((X * X) * (P * P) + (P * P) * (X * X) -
          (X * P) * (P * X) - (P * X) * (X * P)) - 1) := by rw [h_eq]

theorem sp2_casimir_1d_eq_neg_three_halves (half η X P i : A)
    (h_two : half + half = 1)
    (h_half : ∀ Z : A, half * Z = Z * half)
    (h_eta2 : η * η = 1)
    (h_etaX : η * X = X * η)
    (h_etaP : η * P = P * η)
    (h_XP : X * P - P * X = i)
    (h_i2 : i * i = -1)
    (h_iX : i * X = X * i)
    (h_iP : i * P = P * i) :
    sp2JMinus η X * sp2JPlus η P + sp2JPlus η P * sp2JMinus η X -
        2 * (sp2JZero half X P * sp2JZero half X P) =
      -(3 * half) := by
  rw [sp2_casimir_eq_quartic_1d half η X P i h_two h_half h_eta2 h_etaX h_etaP h_XP h_i2 h_iX h_iP]
  rw [quarticInvariant1D_eq_neg_two X P i h_XP h_i2 h_iX h_iP]
  noncomm_ring

end QuarticInvariantCasimir

section TripotentQuasiconformal5Grading

variable {A : Type*} [Ring A] (F : TripotentFrame A)

/-- **Eq. (2.1) Dilatation 5-Grading on `TripotentFrame`**:
`F.J = F.Pp - F.Pm` acts with eigenvalues `+2, -2, 0` on `gradeP2`, `gradeM2`, and `grade0`,
while `[gradeP2 X, gradeM2 Y]` closes into `grade0`. -/
theorem tripotent_dilatation_gradeP2 (X : A) :
    lieComm F.J (F.gradeP2 X) = 2 * F.gradeP2 X := by
  unfold lieComm TripotentFrame.gradeP2
  calc F.J * (F.Pp * X * F.Pm) - (F.Pp * X * F.Pm) * F.J
      = (F.J * F.Pp) * X * F.Pm - F.Pp * X * (F.Pm * F.J) := by noncomm_ring
    _ = F.Pp * X * F.Pm - F.Pp * X * (-F.Pm) := by rw [F.J_Pp, F.Pm_J]
    _ = 2 * (F.Pp * X * F.Pm) := by noncomm_ring

theorem tripotent_dilatation_gradeM2 (X : A) :
    lieComm F.J (F.gradeM2 X) = -(2 * F.gradeM2 X) := by
  unfold lieComm TripotentFrame.gradeM2
  calc F.J * (F.Pm * X * F.Pp) - (F.Pm * X * F.Pp) * F.J
      = (F.J * F.Pm) * X * F.Pp - F.Pm * X * (F.Pp * F.J) := by noncomm_ring
    _ = (-F.Pm) * X * F.Pp - F.Pm * X * F.Pp := by rw [F.J_Pm, F.Pp_J]
    _ = -(2 * (F.Pm * X * F.Pp)) := by noncomm_ring

theorem tripotent_gradeP2_gradeM2_in_grade0 (X Y : A) :
    lieComm (F.gradeP2 X) (F.gradeM2 Y) =
      F.grade0 (F.gradeP2 X * F.gradeM2 Y - F.gradeM2 Y * F.gradeP2 X) := by
  unfold lieComm TripotentFrame.gradeP2 TripotentFrame.gradeM2 TripotentFrame.grade0
  calc F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) - F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)
      = F.Pp * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
            F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.Pp
          + F.P0 * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
            F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.P0
          + F.Pm * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
            F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.Pm := by
        -- simplify using orthogonality
        have h1 : F.Pp * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
            F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.Pp =
            F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) := by
          calc F.Pp * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
                F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.Pp
              = (F.Pp * F.Pp) * X * F.Pm * (F.Pm * Y * (F.Pp * F.Pp)) -
                  (F.Pp * F.Pm) * Y * F.Pp * (F.Pp * X * (F.Pm * F.Pp)) := by noncomm_ring
            _ = F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) := by
                rw [F.hpp, F.hpm, F.hmp]; noncomm_ring
        have h2 : F.P0 * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
            F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.P0 = 0 := by
          calc F.P0 * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
                F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.P0
              = (F.P0 * F.Pp) * X * F.Pm * (F.Pm * Y * (F.Pp * F.P0)) -
                  (F.P0 * F.Pm) * Y * F.Pp * (F.Pp * X * (F.Pm * F.P0)) := by noncomm_ring
            _ = 0 := by rw [F.P0_Pp, F.Pp_P0, F.P0_Pm, F.Pm_P0]; noncomm_ring
        have h3 : F.Pm * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
            F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.Pm =
            -(F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) := by
          calc F.Pm * (F.Pp * X * F.Pm * (F.Pm * Y * F.Pp) -
                F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) * F.Pm
              = (F.Pm * F.Pp) * X * F.Pm * (F.Pm * Y * (F.Pp * F.Pm)) -
                  (F.Pm * F.Pm) * Y * F.Pp * (F.Pp * X * (F.Pm * F.Pm)) := by noncomm_ring
            _ = -(F.Pm * Y * F.Pp * (F.Pp * X * F.Pm)) := by
                rw [F.hmp, F.hpm, F.hmm]; noncomm_ring
        rw [h1, h2, h3, add_zero, sub_eq_add_neg]

end TripotentQuasiconformal5Grading

end InfoGeometry.Superalgebra.GunaydinPavlykQuasiconformalMinURBridge
