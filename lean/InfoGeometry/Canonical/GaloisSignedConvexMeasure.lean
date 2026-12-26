/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.GaloisInvariantSpectralMetric
import InfoGeometry.Canonical.ArithmeticLogarithmicDerivation

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.GaloisSignedConvexMeasure
open Matrix
open scoped ComplexOrder BigOperators
open InfoGeometry.Canonical.GaloisInvariantSpectralMetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Metric Hermitianization of an arithmetic twist. It need not be positive. -/
def signedAtom (H U : Matrix ι ι ℂ) : Matrix ι ι ℂ := H*U+Uᴴ*H

def positiveAtom (H U : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1+U)ᴴ*H*(1+U)
def negativeAtom (H U : Matrix ι ι ℂ) : Matrix ι ι ℂ := (1-U)ᴴ*H*(1-U)

theorem atom_positivity (H U : Matrix ι ι ℂ) (h : H.PosSemidef) :
    (positiveAtom H U).PosSemidef ∧ (negativeAtom H U).PosSemidef :=
  ⟨h.conjTranspose_mul_mul_same _, h.conjTranspose_mul_mul_same _⟩

/-- Difference of two positive Gram atoms recovers the signed twist.
No unitary assumption is required for this polarization identity. -/
theorem signed_atom_polarization (H U : Matrix ι ι ℂ) :
    positiveAtom H U - negativeAtom H U = signedAtom H U + signedAtom H U := by
  unfold positiveAtom negativeAtom signedAtom
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel

theorem galois_atoms_positive {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* (Matrix (Fin d) (Fin d) ℂ)ˣ) (g : G) :
    (positiveAtom (weylGaloisMetric ρ) (ρ g : Matrix (Fin d) (Fin d) ℂ)).PosSemidef ∧
    (negativeAtom (weylGaloisMetric ρ) (ρ g : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
  atom_positivity _ _ (weylGaloisMetric_posDef_and_invariant ρ).1.posSemidef

/-- A one-dimensional unitary sign twist already defeats PSD convexity. -/
theorem invariant_sign_not_positive :
    ((-1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ * 1 *
        (-1 : Matrix (Fin 1) (Fin 1) ℂ) = 1) ∧
    ¬ (signedAtom (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1)).PosSemidef := by
  constructor
  · simp
  · intro h
    have hh := h.diag_nonneg (i := (0 : Fin 1))
    have hr : 0 ≤ (signedAtom (1 : Matrix (Fin 1) (Fin 1) ℂ) (-1) 0 0).re :=
      (Complex.nonneg_iff.mp hh).1
    norm_num [signedAtom, Matrix.add_apply, Matrix.one_apply] at hr

/-- The metric contraction recovers the symmetrized character, not the
unweighted trace of H*U. Hinv is supplied with both inverse identities. -/
theorem signed_atom_character (H Hinv U : Matrix ι ι ℂ)
    (hl : Hinv*H=1) (hr : H*Hinv=1) :
    (Hinv * signedAtom H U).trace = U.trace + star U.trace := by
  unfold signedAtom
  rw [Matrix.mul_add, Matrix.trace_add, ← Matrix.mul_assoc, hl, Matrix.one_mul]
  congr 1
  rw [Matrix.trace_mul_comm, Matrix.mul_assoc, hr, Matrix.mul_one, Matrix.trace_conjTranspose]

variable {κ : Type*}

/-- Finite atomic operator-valued test functional (the weak measure pairing). -/
def atomicFunctional (s : Finset κ) (a w : κ → ℝ)
    (B : κ → Matrix ι ι ℂ) (f : ℝ → ℝ) : Matrix ι ι ℂ :=
  ∑ k ∈ s, (w k * f (a k)) • B k

theorem atomic_functional_psd (s : Finset κ) (a w : κ → ℝ)
    (B : κ → Matrix ι ι ℂ) (f : ℝ → ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hB : ∀ k ∈ s, (B k).PosSemidef)
    (hf : ∀ k ∈ s, 0 ≤ f (a k)) : (atomicFunctional s a w B f).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro k hk
  exact (hB k hk).smul (mul_nonneg (hw k hk) (hf k hk))

/-- The finite positive atom Mellin transform on the real axis. -/
theorem atomic_mellin_psd (s : Finset κ) (a w : κ → ℝ)
    (B : κ → Matrix ι ι ℂ) (β : ℝ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hB : ∀ k ∈ s, (B k).PosSemidef) :
    (atomicFunctional s a w B (fun x => Real.exp (-β*Real.log x))).PosSemidef :=
  atomic_functional_psd s a w B _ hw hB (fun _ _ => (Real.exp_pos _).le)

/-- Finite positive operator-valued hinge primitive. -/
def matrixPrimitive (s : Finset κ) (a w : κ → ℝ)
    (B : κ → Matrix ι ι ℂ) (x : ℝ) : Matrix ι ι ℂ :=
  ∑ k ∈ s, (w k * max (x-a k) 0) • B k

theorem matrix_primitive_psd (s : Finset κ) (a w : κ → ℝ) (B : κ → Matrix ι ι ℂ)
    (hw : ∀ k ∈ s, 0 ≤ w k) (hB : ∀ k ∈ s, (B k).PosSemidef) (x : ℝ) :
    (matrixPrimitive s a w B x).PosSemidef := by
  unfold matrixPrimitive
  apply Matrix.posSemidef_sum
  intro k hk
  exact (hB k hk).smul (mul_nonneg (hw k hk) (le_max_right _ _))

/-- The Loewner-convex Jensen gap is itself a native PSD matrix. -/
theorem matrix_primitive_convex (s : Finset κ) (a w : κ → ℝ)
    (B : κ → Matrix ι ι ℂ) (hw : ∀ k ∈ s, 0 ≤ w k)
    (hB : ∀ k ∈ s, (B k).PosSemidef) (x y r t : ℝ)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r+t=1) :
    (r • matrixPrimitive s a w B x + t • matrixPrimitive s a w B y -
      matrixPrimitive s a w B (r*x+t*y)).PosSemidef := by
  unfold matrixPrimitive
  simp only [Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← add_smul, ← sub_smul]
  apply Matrix.posSemidef_sum
  intro k hk
  apply (hB k hk).smul
  have hh : max (r*x+t*y-a k) 0 ≤ r*max (x-a k) 0+t*max (y-a k) 0 := by
    apply max_le
    · calc r*x+t*y-a k = r*(x-a k)+t*(y-a k) := by
            linear_combination a k * hrt
           _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hr)
              (mul_le_mul_of_nonneg_left (le_max_left _ _) ht)
    · exact add_nonneg (mul_nonneg hr (le_max_right _ _)) (mul_nonneg ht (le_max_right _ _))
  have hh' := mul_le_mul_of_nonneg_left hh (hw k hk)
  simpa [mul_add, mul_left_comm] using hh'

/-- Finite signed arithmetic primitive as difference of two Loewner-convex lifts, up to 2. -/
theorem signed_primitive_polarization (s : Finset κ) (a w : κ → ℝ)
    (H : Matrix ι ι ℂ) (U : κ → Matrix ι ι ℂ) (x : ℝ) :
    matrixPrimitive s a w (positiveAtom H ∘ U) x -
      matrixPrimitive s a w (negativeAtom H ∘ U) x =
      matrixPrimitive s a w (signedAtom H ∘ U) x +
      matrixPrimitive s a w (signedAtom H ∘ U) x := by
  unfold matrixPrimitive
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Function.comp_apply, ← smul_sub, ← smul_add, signed_atom_polarization]

end InfoGeometry.Canonical.GaloisSignedConvexMeasure
