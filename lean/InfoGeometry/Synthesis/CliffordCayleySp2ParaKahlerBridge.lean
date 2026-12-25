/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.CliffordPQCayleyRotor
import InfoGeometry.Krein.DoubleRealKreinGrading
import InfoGeometry.Algebraic.OperatorModularForms
import InfoGeometry.Synthesis.OperatorModularParaKahlerBridge
import Mathlib.Tactic.NoncommRing

/-!
# Layer 0 → Modular/Para-Kähler Bridge: `Cl(p,q)` Cayley–Hestenes Rotor & `ℝ^{4N}` Krein → `Sp₂`

Connects the Layer 0 `O(5,5)`/`Cl(p,q)`/double-Krein suite directly to
`OperatorModularForms.Sp2` and `OperatorModularParaKahlerBridge`:

1. **`sp2DiagUnitary`**: any two-sided unitary `R` (`star R * R = 1`, `R * star R = 1`)
   in any `[Ring A] [StarRing A]` embeds canonically as `diag(R, R) ∈ Sp2 A`.
2. **`cayleyRotorToSp2`**: over any `QuadraticForm ℝ V` and any bivector `B` with
   `IsUnit (1 + B)`, the rational Cayley–Hestenes rotor `cayleyRotor Q B = (1 - B)(1 + B)⁻¹`
   from `CliffordPQCayleyRotor` embeds directly into `Sp2 (CliffordAlgebra Q)` using
   `star_eq_reverse` (`cayleyRotor_mem_unitary` + `cayleyRotor_mul_reverse` +
   `reverse_mul_cayleyRotor`).
3. **`cayleyRotor_mobius_conjugation`**: the Möbius action of `cayleyRotorToSp2 B` on
   any `Z : CliffordAlgebra Q` is exact unitary conjugation `R * Z * star R`!
4. **`cayleyRotor_polarized_diff_equivariant`**: `R * Z₁ * R* - (R * Z₂ * R*)* = R * (Z₁ - Z₂*) * R*`.
5. **`doubledComplexJ_mem_Sp2` & `tau3Mat_preserves_flatLegendre_symplectic`**:
   `DoubleRealKreinGrading.doubledComplexJ n` and `tau3Mat N` embed directly into
   `Sp2 (M_{2n}(ℝ))` / `Sp2 (M_{4N}(ℝ))` and strictly preserve
   `(flatLegendreParaKahlerTriple _).Ω` on both sides via
   `OperatorModularParaKahlerBridge`.
-/

set_option autoImplicit false

namespace InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge

open InfoGeometry.Clifford.CliffordPQCayleyRotor
open InfoGeometry.Krein.DoubleRealKreinGrading
open InfoGeometry.Algebraic.OperatorModularForms
open InfoGeometry.Synthesis.MixedHessianParaKahlerBridge
open InfoGeometry.Synthesis.OperatorModularParaKahlerBridge

-- ============================================================================
-- Section 1: Diagonal Unitary Embedding `U(A) ↪ Sp₂(A)` & Conjugation Law
-- ============================================================================

section UnitaryToSp2

variable {A : Type*} [Ring A] [StarRing A]

/-- Diagonal embedding of any two-sided unitary `R : A` (`R* R = 1`, `R R* = 1`)
    into the two-sided noncommutative symplectic group `Sp2 A`. -/
def sp2DiagUnitary (R : A) (hL : star R * R = 1) (hR : R * star R = 1) : Sp2 A where
  a := R
  b := 0
  c := 0
  d := R
  h_ac := by simp
  h_bd := by simp
  h_ad_cb := by simpa using hL
  h_ab := by simp
  h_cd := by simp
  h_ad_bc := by simpa using hR

/-- `sp2DiagUnitary` respects multiplication: `diag(R₁, R₁) * diag(R₂, R₂) = diag(R₁ R₂, R₁ R₂)`. -/
theorem sp2DiagUnitary_mul (R₁ R₂ : A)
    (hL₁ : star R₁ * R₁ = 1) (hR₁ : R₁ * star R₁ = 1)
    (hL₂ : star R₂ * R₂ = 1) (hR₂ : R₂ * star R₂ = 1) :
    sp2DiagUnitary R₁ hL₁ hR₁ * sp2DiagUnitary R₂ hL₂ hR₂ =
      sp2DiagUnitary (R₁ * R₂)
        (by
          rw [star_mul]
          calc (star R₂ * star R₁) * (R₁ * R₂)
              = star R₂ * (star R₁ * R₁) * R₂ := by noncomm_ring
            _ = star R₂ * R₂ := by rw [hL₁]; noncomm_ring
            _ = 1 := hL₂)
        (by
          rw [star_mul]
          calc (R₁ * R₂) * (star R₂ * star R₁)
              = R₁ * (R₂ * star R₂) * star R₁ := by noncomm_ring
            _ = R₁ * star R₁ := by rw [hR₂]; noncomm_ring
            _ = 1 := hR₁) := by
  change Sp2.mul (sp2DiagUnitary R₁ hL₁ hR₁) (sp2DiagUnitary R₂ hL₂ hR₂) = _
  ext <;> simp [Sp2.mul, sp2DiagUnitary]

/-- The Möbius action of `sp2DiagUnitary R` is exact unitary conjugation `R * Z * R*`. -/
theorem sp2DiagUnitary_mobius_eq_conj (R Z : A)
    (hL : star R * R = 1) (hR : R * star R = 1) :
    let u : Aˣ := ⟨R, star R, hR, hL⟩
    Sp2.j (sp2DiagUnitary R hL hR) Z = u ∧
    Sp2.mobius (sp2DiagUnitary R hL hR) Z u = R * Z * star R := by
  intro u
  constructor
  · simp [Sp2.j, sp2DiagUnitary, u]
  · simp [Sp2.mobius, sp2DiagUnitary, u]

/-- Polarized difference equivariance under unitary conjugation in `Sp2 A`. -/
theorem sp2DiagUnitary_polarized_diff (R Z₁ Z₂ : A)
    (hL : star R * R = 1) (hR : R * star R = 1) :
    R * Z₁ * star R - star (R * Z₂ * star R) = R * (Z₁ - star Z₂) * star R := by
  let u : Aˣ := ⟨R, star R, hR, hL⟩
  have hm₁ := sp2DiagUnitary_mobius_eq_conj R Z₁ hL hR
  have hm₂ := sp2DiagUnitary_mobius_eq_conj R Z₂ hL hR
  have hp := Sp2.polarized_diff_mobius_eq (sp2DiagUnitary R hL hR) Z₁ Z₂ u u hm₁.1 hm₂.1
  rw [hm₁.2, hm₂.2] at hp
  simpa [u, star_star] using hp

end UnitaryToSp2

-- ============================================================================
-- Section 2: `Cl(p,q)` Cayley–Hestenes Rotor → `Sp₂(CliffordAlgebra Q)`
-- ============================================================================

section CliffordRotorToSp2

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (Q : QuadraticForm ℝ V)

/-- **Cayley–Hestenes Rotor Embedding into `Sp₂(CliffordAlgebra Q)`**:
    Using `CliffordPQCayleyRotor`'s exact two-sided unitarity (`reverse R * R = 1`
    and `R * reverse R = 1`) and `star_def` (`star = reverse ∘ involute`, which agrees
    with `reverse` on even elements), every rational Cayley–Hestenes rotor of a bivector
    `B` with `IsUnit (1 + B)` defines a genuine element of `Sp2 (CliffordAlgebra Q)`. -/
noncomputable def cayleyRotorToSp2 (B : CliffordAlgebra Q)
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    Sp2 (CliffordAlgebra Q) :=
  let hMem := Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)
  sp2DiagUnitary (cayleyRotor Q B) hMem.1 hMem.2

/-- The Möbius action of `cayleyRotorToSp2 Q B` on any `Z : CliffordAlgebra Q`
    is exact rotor conjugation `R * Z * reverse R`. -/
theorem cayleyRotorToSp2_mobius_eq_conj (B Z : CliffordAlgebra Q)
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    let hMem := Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)
    let R := cayleyRotor Q B
    let u : (CliffordAlgebra Q)ˣ := ⟨R, star R, hMem.2, hMem.1⟩
    Sp2.mobius (cayleyRotorToSp2 Q B hB hU) Z u = R * Z * star R :=
  (sp2DiagUnitary_mobius_eq_conj (cayleyRotor Q B) Z
    (Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)).1
    (Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)).2).2

/-- Polarized difference equivariance under any `Cl(p,q)` Cayley–Hestenes rotor. -/
theorem cayleyRotor_polarized_diff_equivariant (B Z₁ Z₂ : CliffordAlgebra Q)
    (hB : B ∈ bivectorSubmodule Q) (hU : IsUnit (1 + B)) :
    let R := cayleyRotor Q B
    R * Z₁ * star R - star (R * Z₂ * star R) = R * (Z₁ - star Z₂) * star R :=
  sp2DiagUnitary_polarized_diff (cayleyRotor Q B) Z₁ Z₂
    (Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)).1
    (Unitary.mem_iff.mp (cayleyRotor_mem_unitary Q hB hU)).2

end CliffordRotorToSp2

-- ============================================================================
-- Section 3: `DoubleRealKreinGrading` (`J`, `τ₃`) → `Sp₂` & Flat Legendre `Ω`
-- ============================================================================

section KreinToSp2

/-- `DoubleRealKreinGrading.doubledComplexJ n` (`J² = -1`, `Jᵀ = -J`) embeds into
    `Sp2 (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ)`. -/
def doubledComplexJToSp2 (n : ℕ) : Sp2 (Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) :=
  sp2DiagUnitary (doubledComplexJ n)
    (by
      change (doubledComplexJ n).transpose * doubledComplexJ n = 1
      rw [doubledComplexJ_transpose, neg_mul, doubledComplexJ_sq, neg_neg])
    (by
      change doubledComplexJ n * (doubledComplexJ n).transpose = 1
      rw [doubledComplexJ_transpose, mul_neg, doubledComplexJ_sq, neg_neg])

/-- `doubledComplexJToSp2 n` strictly preserves `(flatLegendreParaKahlerTriple (2 * n)).Ω`
    on both sides via `OperatorModularParaKahlerBridge`. -/
theorem doubledComplexJ_preserves_flatLegendre_symplectic (n : ℕ) :
    let P := flatLegendreParaKahlerTriple (2 * n)
    let g := doubledComplexJToSp2 n
    sp2ToMatrix g * P.Ω * (sp2ToMatrix g).transpose = P.Ω ∧
    (sp2ToMatrix g).transpose * P.Ω * sp2ToMatrix g = P.Ω :=
  ⟨sp2_preserves_flatLegendre_symplectic_right (doubledComplexJToSp2 n),
    sp2_preserves_flatLegendre_symplectic_left (doubledComplexJToSp2 n)⟩

/-- `DoubleRealKreinGrading.tau3Mat N` (`τ₃² = -1`, `τ₃ᵀ = -τ₃`) embeds into
    `Sp2 (Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ)`. -/
def tau3MatToSp2 (N : ℕ) : Sp2 (Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ) :=
  sp2DiagUnitary (tau3Mat N)
    (by
      change (tau3Mat N).transpose * tau3Mat N = 1
      rw [tau3Mat_transpose, neg_mul, tau3Mat_sq, neg_neg])
    (by
      change tau3Mat N * (tau3Mat N).transpose = 1
      rw [tau3Mat_transpose, mul_neg, tau3Mat_sq, neg_neg])

/-- `tau3MatToSp2 N` strictly preserves `(flatLegendreParaKahlerTriple (4 * N)).Ω`
    on both sides via `OperatorModularParaKahlerBridge`. -/
theorem tau3Mat_preserves_flatLegendre_symplectic (N : ℕ) :
    let P := flatLegendreParaKahlerTriple (4 * N)
    let g := tau3MatToSp2 N
    sp2ToMatrix g * P.Ω * (sp2ToMatrix g).transpose = P.Ω ∧
    (sp2ToMatrix g).transpose * P.Ω * sp2ToMatrix g = P.Ω :=
  ⟨sp2_preserves_flatLegendre_symplectic_right (tau3MatToSp2 N),
    sp2_preserves_flatLegendre_symplectic_left (tau3MatToSp2 N)⟩

theorem doubledComplexJ1_mul_flatG_ne :
    let G := (flatLegendreParaKahlerTriple 1).G
    doubledComplexJ 1 * G ≠ G * doubledComplexJ 1 := by
  intro G h
  have h00 := congrArg (fun M : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ => M 0 0) h
  dsimp [G, doubledComplexJ, flatLegendreParaKahlerTriple, mixedHessianParaKahlerTriple, mixedG] at h00
  have h0 : (finSumFinEquiv (m := 1) (n := 1)).symm 0 = Sum.inl 0 := by decide
  have h1 : (finSumFinEquiv (m := 1) (n := 1)).symm 1 = Sum.inr 0 := by decide
  have hr0 : (realifyIndexEquiv 1).symm 0 = (0, 0) := by decide
  have hr1 : (realifyIndexEquiv 1).symm 1 = (1, 0) := by decide
  simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.submatrix_apply,
    sumFinEquivTwoMul, realifyMatrix, h0, h1, hr0, hr1] at h00
  rw [show ((realifyIndexEquiv 1).symm 1).2 = (0 : Fin 1) from Subsingleton.elim _ _] at h00
  simp at h00
  norm_num at h00

end KreinToSp2

-- ============================================================================
-- Section 4: Axiom Footprint Verification
-- ============================================================================

#print axioms sp2DiagUnitary
#print axioms sp2DiagUnitary_mul
#print axioms sp2DiagUnitary_mobius_eq_conj
#print axioms sp2DiagUnitary_polarized_diff
#print axioms cayleyRotorToSp2
#print axioms cayleyRotorToSp2_mobius_eq_conj
#print axioms cayleyRotor_polarized_diff_equivariant
#print axioms doubledComplexJToSp2
#print axioms doubledComplexJ_preserves_flatLegendre_symplectic
#print axioms tau3MatToSp2
#print axioms tau3Mat_preserves_flatLegendre_symplectic
#print axioms doubledComplexJ1_mul_flatG_ne

end InfoGeometry.Synthesis.CliffordCayleySp2ParaKahlerBridge
