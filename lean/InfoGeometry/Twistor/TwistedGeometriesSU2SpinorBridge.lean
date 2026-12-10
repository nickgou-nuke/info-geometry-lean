/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# Twisted Geometries, SU(2) Spinors, Polyhedra Closure, and Twistor Reductions

This module digests and formalizes the core algebraic and geometric structures of twisted
geometries in loop quantum gravity across the six cited references:

1. **Freidel & Speziale (2010), *Twisted geometries: A geometric parametrisation of SU(2) phase space*,
   Phys. Rev. D 82, 084040 (`arXiv:1001.2748`)**:
   - Pauli matrix isomorphism `pauliMat : (Fin 3 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ` and the
     adjoint rotation `su2AdjointVec : IsSU2 g → (Fin 3 → ℝ) → (Fin 3 → ℝ)`.
   - Exact holonomy parametrization `fsHolonomy n ñ ξ = n * exp(-i ξ σ₃ / 2) * ñᴴ`,
     flux transport `su2AdjointVec (fsHolonomy n ñ ξ) X̃ = -X`, area matching
     `normSq3 X = normSq3 X̃`, and Hopf section `U(1)` gauge shift invariance.
2. **Livine & Tambornino (2012), *Spinor Representation for Loop Quantum Gravity*,
   J. Math. Phys. 53, 012503 (`arXiv:1105.3385`)**:
   - Two-component spinor pairing `spinorInner`, antisymmetric `SL(2, ℂ)`-invariant
     symplectic form `spinorSymp`, charge-conjugate dual `dualSpinor`, completeness
     `ketBra z z + ketBra (dualSpinor z) (dualSpinor z) = ‖z‖² • 1`, Hopf 3-vector map
     `spinorVec`, Fierz dot-product identity, `SU(2)` equivariance, and spinorial holonomy
     reconstruction `spinorHolonomy z z̃`.
3. **Rovelli & Speziale (2010), `arXiv:1005.2927` & Bianchi, Donà & Speziale (2011),
   *Polyhedra in loop quantum gravity*, Phys. Rev. D 83, 044035 (`arXiv:1009.3402`)**:
   - Spinor closure `∑ |z_f⟩⟨z_f| = (∑ ‖z_f‖² / 2) • 1 ↔ ∑ V(z_f) = 0`.
   - Closed 4-valent tetrahedron identities and the **explicit twisted-geometry discontinuity
     witness**: two closed area-matched tetrahedra (`regularTet`, `foldedKiteTet`) sharing all
     four face areas yet possessing distinct dihedral angles and distinct Kapovich–Millson
     bending diagonals (`shape mismatch`).
4. **Freidel & Speziale (2010), `arXiv:1006.0199` & Speziale & Wieland (2012),
   *The twistorial structure of loop-gravity transition amplitudes*, Phys. Rev. D 86, 124023
   (`arXiv:1207.6348`)**:
   - Twistor pair `Twistor2` (`ω, π`), area scalar `spinorSymp ω π`, primary helicity
     `Re ⟨π | ω⟩`, Freidel–Speziale `SL(2, ℂ)` twistor holonomy `twistorHolonomy Z Z̃`
     equivalence `det = 1 ↔ twistorAreaScalar Z̃ = twistorAreaScalar Z`, and **exact reduction
     to `SU(2)` under linear simplicity** `ω = c • dualSpinor π`.

## Mathematical Scope Notice

This module proves exact finite-dimensional algebraic, matrix-group, spinorial, polyhedral,
and twistorial identities over `ℂ` and `ℝ`. It does not formalize infinite-dimensional EPRL
quantum amplitudes, continuum Regge action convergence, or Minkowski's general convex-polyhedron
existence theorem for arbitrary valence `F > 4`.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge

open scoped BigOperators Matrix
open Complex

private def mk2 (a b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] private theorem mk2_00 (a b c d : ℂ) : mk2 a b c d 0 0 = a := rfl
@[simp] private theorem mk2_01 (a b c d : ℂ) : mk2 a b c d 0 1 = b := rfl
@[simp] private theorem mk2_10 (a b c d : ℂ) : mk2 a b c d 1 0 = c := rfl
@[simp] private theorem mk2_11 (a b c d : ℂ) : mk2 a b c d 1 1 = d := rfl

private theorem fin2_mat_eq {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ => exact h00
  | ⟨0, _⟩, ⟨1, _⟩ => exact h01
  | ⟨1, _⟩, ⟨0, _⟩ => exact h10
  | ⟨1, _⟩, ⟨1, _⟩ => exact h11

private theorem fin2_vec_eq {α : Type*} {u v : Fin 2 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1

private theorem fin3_vec_eq {α : Type*} {u v : Fin 3 → α}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  funext i
  match i with
  | ⟨0, _⟩ => exact h0
  | ⟨1, _⟩ => exact h1
  | ⟨2, _⟩ => exact h2

private theorem fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2

private theorem cconj_mul_self (z : ℂ) : (starRingEnd ℂ) z * z = (Complex.normSq z : ℂ) := by
  rw [mul_comm, Complex.mul_conj]

private theorem self_mul_cconj (z : ℂ) : z * (starRingEnd ℂ) z = (Complex.normSq z : ℂ) := by
  rw [Complex.mul_conj]

/-! ## Section 1: Pauli Isomorphism, `SU(2) → SO(3)`, & Freidel–Speziale Parametrization -/

section PauliAndSU2

/-- Euclidean squared norm on `ℝ³` (`Fin 3 → ℝ`). -/
def normSq3 (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Euclidean inner product on `ℝ³` (`Fin 3 → ℝ`). -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

theorem normSq3_eq_dot3 (v : Fin 3 → ℝ) : normSq3 v = dot3 v v := by
  unfold normSq3 dot3
  ring

theorem dot3_add_self (u v : Fin 3 → ℝ) :
    normSq3 (u + v) = normSq3 u + 2 * dot3 u v + normSq3 v := by
  unfold normSq3 dot3
  simp only [Pi.add_apply]
  ring

/-- Standard Pauli matrix `σ₁`. -/
def sigma1 : Matrix (Fin 2) (Fin 2) ℂ :=
  mk2 0 1 1 0

/-- Standard Pauli matrix `σ₂`. -/
def sigma2 : Matrix (Fin 2) (Fin 2) ℂ :=
  mk2 0 (-Complex.I) Complex.I 0

/-- Standard Pauli matrix `σ₃`. -/
def sigma3 : Matrix (Fin 2) (Fin 2) ℂ :=
  mk2 1 0 0 (-1)

/-- Indexed Pauli basis `σₐ` (`a : Fin 3`). -/
def sigma : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => sigma1
  | 1 => sigma2
  | 2 => sigma3

/-- Traceless Hermitian `2 × 2` matrix `v · σ = ∑ₐ vₐ σₐ`. -/
def pauliMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mk2 (v 2 : ℂ) ((v 0 : ℂ) - Complex.I * (v 1 : ℂ))
      ((v 0 : ℂ) + Complex.I * (v 1 : ℂ)) (-(v 2 : ℂ))

theorem pauliMat_eq_linear (v : Fin 3 → ℝ) :
    pauliMat v = (v 0 : ℂ) • sigma1 + (v 1 : ℂ) • sigma2 + (v 2 : ℂ) • sigma3 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, sigma1, sigma2, sigma3] <;> ring

@[simp] theorem pauliMat_zero : pauliMat 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat]

theorem pauliMat_add (u v : Fin 3 → ℝ) :
    pauliMat (u + v) = pauliMat u + pauliMat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Pi.add_apply] <;> ring

theorem pauliMat_smul (c : ℝ) (v : Fin 3 → ℝ) :
    pauliMat (c • v) = (c : ℂ) • pauliMat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Pi.smul_apply, smul_eq_mul] <;> ring

@[simp] theorem pauliMat_neg (v : Fin 3 → ℝ) :
    pauliMat (-v) = -pauliMat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat] <;> ring

@[simp] theorem pauliMat_conjTranspose (v : Fin 3 → ℝ) :
    (pauliMat v)ᴴ = pauliMat v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, Matrix.conjTranspose_apply] <;> ring

@[simp] theorem pauliMat_trace (v : Fin 3 → ℝ) :
    Matrix.trace (pauliMat v) = 0 := by
  rw [Matrix.trace_fin_two]
  simp [pauliMat]

@[simp] theorem pauliMat_det (v : Fin 3 → ℝ) :
    Matrix.det (pauliMat v) = -(normSq3 v : ℂ) := by
  rw [Matrix.det_fin_two]
  simp only [pauliMat, mk2_00, mk2_01, mk2_10, mk2_11, normSq3]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    (v 2 : ℂ) * -(v 2 : ℂ) -
        ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ))
        = -((v 2 : ℂ) ^ 2) - ((v 0 : ℂ) ^ 2 - Complex.I ^ 2 * (v 1 : ℂ) ^ 2) := by ring
    _ = -((v 0 : ℂ) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2) := by rw [hI]; ring

theorem trace_pauliMat_mul (u v : Fin 3 → ℝ) :
    Matrix.trace (pauliMat u * pauliMat v) = (2 * dot3 u v : ℂ) := by
  rw [Matrix.trace_fin_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliMat, mk2_00, mk2_01, mk2_10, mk2_11, dot3]
  push_cast
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  calc
    ((u 2 : ℂ) * (v 2 : ℂ) + ((u 0 : ℂ) - Complex.I * (u 1 : ℂ)) * ((v 0 : ℂ) + Complex.I * (v 1 : ℂ))) +
        (((u 0 : ℂ) + Complex.I * (u 1 : ℂ)) * ((v 0 : ℂ) - Complex.I * (v 1 : ℂ)) +
          -(u 2 : ℂ) * -(v 2 : ℂ))
        = 2 * ((u 0 : ℂ) * (v 0 : ℂ) - Complex.I ^ 2 * (u 1 : ℂ) * (v 1 : ℂ) +
            (u 2 : ℂ) * (v 2 : ℂ)) := by ring
    _ = 2 * ((u 0 : ℂ) * (v 0 : ℂ) + (u 1 : ℂ) * (v 1 : ℂ) + (u 2 : ℂ) * (v 2 : ℂ)) := by
          rw [hI]; ring

theorem pauliMat_injective : Function.Injective pauliMat := by
  intro u v huv
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) huv
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) huv
  simp only [pauliMat, mk2_01, mk2_00] at h01 h00
  have h0 : u 0 = v 0 := by
    have hre := congrArg Complex.re h01
    simpa [mul_I_re] using hre
  have h1 : u 1 = v 1 := by
    have him := congrArg Complex.im h01
    simp only [sub_im, ofReal_im, mul_im, I_re, ofReal_re, I_im, mul_zero, one_mul,
      zero_sub] at him
    linarith
  have h2 : u 2 = v 2 := by
    have hre := congrArg Complex.re h00
    simpa using hre
  exact fin3_vec_eq h0 h1 h2

/-- Any Hermitian traceless `2 × 2` complex matrix equals `pauliMat` of its Pauli trace
coordinates `Re((1/2) tr(M σₐ))`. -/
theorem hermitian_traceless_eq_pauliMat (M : Matrix (Fin 2) (Fin 2) ℂ)
    (hH : Mᴴ = M) (htr : Matrix.trace M = 0) :
    M = pauliMat (fun a => ((1 / 2 : ℂ) * Matrix.trace (M * sigma a)).re) := by
  have h00_conj : star (M 0 0) = M 0 0 := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 0 0) hH
  have h01_conj : star (M 0 1) = M 1 0 := by
    simpa [Matrix.conjTranspose_apply] using congrArg (fun A : Matrix (Fin 2) (Fin 2) ℂ => A 1 0) hH
  have h00_im : (M 0 0).im = 0 := by
    have him := congrArg Complex.im h00_conj
    simp only [star_def, conj_im] at him
    linarith
  have h11_eq : M 1 1 = -M 0 0 := by
    have htr' : M 0 0 + M 1 1 = 0 := by
      simpa [Matrix.trace_fin_two] using htr
    exact eq_neg_of_add_eq_zero_right htr'
  have hsigma0 : ((1 / 2 : ℂ) * Matrix.trace (M * sigma 0)).re = (M 0 1).re := by
    have hm : Matrix.trace (M * sigma 0) = M 0 1 + M 1 0 := by
      rw [Matrix.trace_fin_two]
      simp [sigma, sigma1, Matrix.mul_apply, Fin.sum_univ_two]
    have h10_re : (M 1 0).re = (M 0 1).re := by
      rw [← h01_conj]
      simp
    rw [hm, one_div, show (2 : ℂ)⁻¹ * (M 0 1 + M 1 0) = ((M 0 1 + M 1 0) / 2) by ring]
    simp [h10_re]
  have hsigma1 : ((1 / 2 : ℂ) * Matrix.trace (M * sigma 1)).re = -(M 0 1).im := by
    have hm : Matrix.trace (M * sigma 1) = M 0 1 * Complex.I - M 1 0 * Complex.I := by
      rw [Matrix.trace_fin_two]
      simp [sigma, sigma2, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have h10_im : (M 1 0).im = -(M 0 1).im := by
      rw [← h01_conj]
      simp
    rw [hm]
    simp only [one_div, show (2 : ℂ)⁻¹ * (M 0 1 * I - M 1 0 * I) = (M 0 1 * I - M 1 0 * I) / 2 by ring,
      div_ofNat_re, sub_re, mul_I_re, h10_im]
    ring
  have hsigma2 : ((1 / 2 : ℂ) * Matrix.trace (M * sigma 2)).re = (M 0 0).re := by
    have hm : Matrix.trace (M * sigma 2) = 2 * M 0 0 := by
      rw [Matrix.trace_fin_two]
      simp [sigma, sigma3, Matrix.mul_apply, Fin.sum_univ_two, h11_eq]
      ring
    rw [hm, show (1 / 2 : ℂ) * (2 * M 0 0) = M 0 0 by ring]
  apply fin2_mat_eq
  · simp only [pauliMat, mk2_00, hsigma2]
    exact Complex.ext rfl h00_im
  · simp only [pauliMat, mk2_01, hsigma0, hsigma1]
    apply Complex.ext <;> simp
  · rw [← h01_conj]
    simp only [pauliMat, mk2_10, hsigma0, hsigma1]
    apply Complex.ext <;> simp
  · rw [h11_eq]
    simp only [pauliMat, mk2_11, hsigma2]
    exact Complex.ext rfl (by simp [h00_im])

/-- Membership predicate for `SL(2, ℂ)` as `2 × 2` complex matrices of determinant `1`. -/
def IsSL2C (h : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Matrix.det h = 1

/-- Membership predicate for `SU(2)`: unitary (`gᴴ * g = 1`) and special (`det g = 1`). -/
def IsSU2 (g : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  gᴴ * g = 1 ∧ Matrix.det g = 1

theorem isSU2_toSL2C {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) : IsSL2C g :=
  hg.2

theorem isSU2_one : IsSU2 (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  simp [IsSU2]

theorem isSU2_mul {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ} (h₁ : IsSU2 g₁) (h₂ : IsSU2 g₂) :
    IsSU2 (g₁ * g₂) := by
  refine ⟨?_, ?_⟩
  · calc
      (g₁ * g₂)ᴴ * (g₁ * g₂) = g₂ᴴ * (g₁ᴴ * g₁) * g₂ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = g₂ᴴ * 1 * g₂ := by rw [h₁.1]
      _ = 1 := by simpa using h₂.1
  · rw [Matrix.det_mul, h₁.2, h₂.2, mul_one]

theorem isSU2_conjTranspose_eq_adjugate {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) :
    gᴴ = Matrix.adjugate g := by
  have hmul : g * Matrix.adjugate g = 1 := by
    rw [Matrix.mul_adjugate, hg.2, one_smul]
  calc
    gᴴ = gᴴ * 1 := (Matrix.mul_one gᴴ).symm
    _ = gᴴ * (g * Matrix.adjugate g) := by rw [hmul]
    _ = (gᴴ * g) * Matrix.adjugate g := (Matrix.mul_assoc gᴴ g (Matrix.adjugate g)).symm
    _ = 1 * Matrix.adjugate g := by rw [hg.1]
    _ = Matrix.adjugate g := Matrix.one_mul _

theorem isSU2_mul_conjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) :
    g * gᴴ = 1 := by
  rw [isSU2_conjTranspose_eq_adjugate hg, Matrix.mul_adjugate, hg.2, one_smul]

theorem isSU2_conjTranspose {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) :
    IsSU2 gᴴ := by
  refine ⟨?_, ?_⟩
  · simpa using isSU2_mul_conjTranspose hg
  · rw [Matrix.det_conjTranspose, hg.2, star_one]

/-- Canonical `SU(2)` 2×2 matrix coordinate relations:
`g 1 1 = star (g 0 0)`, `g 1 0 = -star (g 0 1)`, and `|g 0 0|² + |g 0 1|² = 1`. -/
theorem su2_entries_form {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) :
    g 1 1 = star (g 0 0) ∧
      g 1 0 = -star (g 0 1) ∧
      Complex.normSq (g 0 0) + Complex.normSq (g 0 1) = 1 := by
  have hadj : gᴴ = Matrix.adjugate g := isSU2_conjTranspose_eq_adjugate hg
  have h00 : g 1 1 = star (g 0 0) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) hadj
    simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using h.symm
  have h10 : g 1 0 = -star (g 0 1) := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) hadj
    simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_zero] at h
    exact (neg_eq_iff_eq_neg.mp h.symm)
  have hnorm : Complex.normSq (g 0 0) + Complex.normSq (g 0 1) = 1 := by
    have hmul := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re)
      (isSU2_mul_conjTranspose hg)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, one_re, add_re, star_def, Complex.mul_conj] at hmul
    simpa using hmul
  exact ⟨h00, h10, hnorm⟩

/-- Adjoint `SO(3)` rotation induced by `g ∈ SU(2)` on `ℝ³`. -/
def su2AdjointVec (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => ((1 / 2 : ℂ) * Matrix.trace (g * pauliMat v * gᴴ * sigma a)).re

/-- Core `SU(2) → SO(3)` intertwining identity: `g (v · σ) gᴴ = (R(g) v) · σ`. -/
theorem su2_conj_pauliMat {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (v : Fin 3 → ℝ) :
    g * pauliMat v * gᴴ = pauliMat (su2AdjointVec g v) := by
  apply hermitian_traceless_eq_pauliMat
  · calc
      (g * pauliMat v * gᴴ)ᴴ = gᴴᴴ * (pauliMat v)ᴴ * gᴴ := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = g * pauliMat v * gᴴ := by
        simp only [Matrix.conjTranspose_conjTranspose, pauliMat_conjTranspose]
  · calc
      Matrix.trace (g * pauliMat v * gᴴ) = Matrix.trace ((gᴴ * g) * pauliMat v) := by
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      _ = Matrix.trace (pauliMat v) := by rw [hg.1, Matrix.one_mul]
      _ = 0 := pauliMat_trace v

theorem su2AdjointVec_add (g : Matrix (Fin 2) (Fin 2) ℂ) (u v : Fin 3 → ℝ) :
    su2AdjointVec g (u + v) = su2AdjointVec g u + su2AdjointVec g v := by
  funext a
  simp only [su2AdjointVec, Pi.add_apply, pauliMat_add, Matrix.add_mul,
    Matrix.trace_add, mul_add, add_re]

theorem su2AdjointVec_neg (g : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 3 → ℝ) :
    su2AdjointVec g (-v) = -su2AdjointVec g v := by
  funext a
  simp only [su2AdjointVec, Pi.neg_apply, pauliMat_neg, Matrix.neg_mul,
    Matrix.trace_neg, mul_neg, neg_re]

theorem su2AdjointVec_smul (g : Matrix (Fin 2) (Fin 2) ℂ) (c : ℝ) (v : Fin 3 → ℝ) :
    su2AdjointVec g (c • v) = c • su2AdjointVec g v := by
  funext a
  simp only [su2AdjointVec, Pi.smul_apply, smul_eq_mul, pauliMat_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul]
  rw [show (1 / 2 : ℂ) * ((c : ℂ) * Matrix.trace (g * pauliMat v * gᴴ * sigma a)) =
      (c : ℂ) * ((1 / 2 : ℂ) * Matrix.trace (g * pauliMat v * gᴴ * sigma a)) by ring,
    Complex.re_ofReal_mul]

theorem su2AdjointVec_normSq {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (v : Fin 3 → ℝ) :
    normSq3 (su2AdjointVec g v) = normSq3 v := by
  have hdet : Matrix.det (pauliMat (su2AdjointVec g v)) = Matrix.det (pauliMat v) := by
    rw [← su2_conj_pauliMat hg v, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose,
      hg.2, star_one, one_mul, mul_one]
  rw [pauliMat_det, pauliMat_det] at hdet
  have hre := congrArg Complex.re hdet
  simp only [neg_re, ofReal_re] at hre
  exact neg_inj.mp hre

theorem su2AdjointVec_dot {g : Matrix (Fin 2) (Fin 2) ℂ} (hg : IsSU2 g) (u v : Fin 3 → ℝ) :
    dot3 (su2AdjointVec g u) (su2AdjointVec g v) = dot3 u v := by
  have hsum := su2AdjointVec_normSq hg (u + v)
  rw [su2AdjointVec_add, dot3_add_self, dot3_add_self, su2AdjointVec_normSq hg u,
    su2AdjointVec_normSq hg v] at hsum
  have hdot : dot3 (su2AdjointVec g u) (su2AdjointVec g v) = dot3 u v := by linarith
  exact hdot

theorem su2AdjointVec_one (v : Fin 3 → ℝ) :
    su2AdjointVec (1 : Matrix (Fin 2) (Fin 2) ℂ) v = v := by
  apply pauliMat_injective
  rw [← su2_conj_pauliMat isSU2_one v]
  simp

theorem su2AdjointVec_mul {g₁ g₂ : Matrix (Fin 2) (Fin 2) ℂ}
    (h₁ : IsSU2 g₁) (h₂ : IsSU2 g₂) (v : Fin 3 → ℝ) :
    su2AdjointVec (g₁ * g₂) v = su2AdjointVec g₁ (su2AdjointVec g₂ v) := by
  apply pauliMat_injective
  rw [← su2_conj_pauliMat (isSU2_mul h₁ h₂) v, ← su2_conj_pauliMat h₁ (su2AdjointVec g₂ v),
    ← su2_conj_pauliMat h₂ v]
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Diagonal `U(1)` rotation `exp(-i ξ σ₃ / 2) ∈ SU(2)`. -/
def su2DiagRot (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mk2 (Complex.exp (-(Complex.I * ((ξ : ℂ) / 2)))) 0
      0 (Complex.exp (Complex.I * ((ξ : ℂ) / 2)))

/-- Reference unit vector `e₃ = (0, 0, 1) ∈ ℝ³`. -/
def e3 : Fin 3 → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 1

theorem normSq3_e3 : normSq3 e3 = 1 := by
  simp [normSq3, e3]

private theorem star_exp_neg_I_half (ξ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((ξ : ℂ) / 2)))) =
      Complex.exp (Complex.I * ((ξ : ℂ) / 2)) := by
  rw [← Complex.exp_conj]
  simp only [map_neg, map_mul, conj_I, conj_ofReal, map_div₀, map_ofNat]
  ring_nf

private theorem star_exp_pos_I_half (ξ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * ((ξ : ℂ) / 2))) =
      Complex.exp (-(Complex.I * ((ξ : ℂ) / 2))) := by
  rw [← Complex.exp_conj]
  simp only [map_mul, conj_I, conj_ofReal, map_div₀, map_ofNat]
  ring_nf

private theorem exp_pos_mul_neg (z : ℂ) : Complex.exp z * Complex.exp (-z) = 1 := by
  rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

private theorem exp_neg_mul_pos (z : ℂ) : Complex.exp (-z) * Complex.exp z = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

theorem isSU2_su2DiagRot (ξ : ℝ) : IsSU2 (su2DiagRot ξ) := by
  refine ⟨?_, ?_⟩
  · apply fin2_mat_eq <;>
      simp [su2DiagRot, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        star_exp_neg_I_half, star_exp_pos_I_half, exp_pos_mul_neg, exp_neg_mul_pos]
  · rw [Matrix.det_fin_two]
    simp only [su2DiagRot, mk2_00, mk2_01, mk2_10, mk2_11, mul_zero, sub_zero]
    exact exp_neg_mul_pos _

theorem su2DiagRot_add (α β : ℝ) :
    su2DiagRot (α + β) = su2DiagRot α * su2DiagRot β := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2DiagRot, mk2, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Complex.exp_add]; congr 1; push_cast; ring
  · rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem su2DiagRot_neg (α : ℝ) :
    (su2DiagRot α)ᴴ = su2DiagRot (-α) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [su2DiagRot, Matrix.conjTranspose_apply, star_exp_neg_I_half, star_exp_pos_I_half] <;>
    congr 1 <;>
    ring

theorem su2AdjointVec_su2DiagRot_e3 (ξ : ℝ) :
    su2AdjointVec (su2DiagRot ξ) e3 = e3 := by
  apply pauliMat_injective
  rw [← su2_conj_pauliMat (isSU2_su2DiagRot ξ) e3]
  apply fin2_mat_eq <;>
    simp [su2DiagRot, pauliMat, e3, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      star_exp_neg_I_half, star_exp_pos_I_half, exp_neg_mul_pos, exp_pos_mul_neg]

/-- Freidel–Speziale holonomy reconstruction `h = n exp(-i ξ σ₃ / 2) ñᴴ`
(`arXiv:1001.2748`, Eq. 20). -/
def fsHolonomy (n nTilde : Matrix (Fin 2) (Fin 2) ℂ) (ξ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  n * su2DiagRot ξ * nTildeᴴ

/-- **Freidel–Speziale `T*SU(2)` Holonomy–Flux Transport (`arXiv:1001.2748`)**:
1. `fsHolonomy n ñ ξ ∈ SU(2)`.
2. `h` maps the normalized target normal `Ñ = R(ñ) e₃` to `N = R(n) e₃` independently of `ξ`.
3. For matching areas (`X = j • N`, `X̃ = (-j) • Ñ`), `R(h) X̃ = -X` and `‖X‖² = ‖X̃‖²`. -/
theorem freidel_speziale_holonomy_transport
    {n nTilde : Matrix (Fin 2) (Fin 2) ℂ}
    (hn : IsSU2 n) (hnTilde : IsSU2 nTilde) (ξ j : ℝ) :
    let N := su2AdjointVec n e3
    let NTilde := su2AdjointVec nTilde e3
    let X := j • N
    let XTilde := (-j) • NTilde
    let h := fsHolonomy n nTilde ξ
    IsSU2 h ∧
      su2AdjointVec h NTilde = N ∧
      su2AdjointVec h XTilde = -X ∧
      normSq3 X = normSq3 XTilde := by
  dsimp only
  have hN_inv : su2AdjointVec nTildeᴴ (su2AdjointVec nTilde e3) = e3 := by
    rw [← su2AdjointVec_mul (isSU2_conjTranspose hnTilde) hnTilde e3, hnTilde.1, su2AdjointVec_one]
  have hh : IsSU2 (fsHolonomy n nTilde ξ) :=
    isSU2_mul (isSU2_mul hn (isSU2_su2DiagRot ξ)) (isSU2_conjTranspose hnTilde)
  have htrans : su2AdjointVec (fsHolonomy n nTilde ξ) (su2AdjointVec nTilde e3) =
      su2AdjointVec n e3 := by
    unfold fsHolonomy
    rw [su2AdjointVec_mul (isSU2_mul hn (isSU2_su2DiagRot ξ)) (isSU2_conjTranspose hnTilde),
      hN_inv, su2AdjointVec_mul hn (isSU2_su2DiagRot ξ), su2AdjointVec_su2DiagRot_e3]
  have hflux : su2AdjointVec (fsHolonomy n nTilde ξ) ((-j) • su2AdjointVec nTilde e3) =
      -(j • su2AdjointVec n e3) := by
    rw [su2AdjointVec_smul, htrans, neg_smul]
  have harea : normSq3 (j • su2AdjointVec n e3) = normSq3 ((-j) • su2AdjointVec nTilde e3) := by
    have hn1 : normSq3 (su2AdjointVec n e3) = 1 := by
      rw [su2AdjointVec_normSq hn e3, normSq3_e3]
    have hn2 : normSq3 (su2AdjointVec nTilde e3) = 1 := by
      rw [su2AdjointVec_normSq hnTilde e3, normSq3_e3]
    unfold normSq3 at hn1 hn2 ⊢
    simp only [Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg j]
  exact ⟨hh, htrans, hflux, harea⟩

/-- **Freidel–Speziale `U(1)` Hopf Section Gauge Invariance**:
Rotating the Hopf sections `(n, ñ) ↦ (n diag(α), ñ diag(α̃))` preserves both normals `N, Ñ`
and shifts the twist angle `ξ ↦ ξ - α + α̃` so `fsHolonomy` is strictly gauge-invariant. -/
theorem freidel_speziale_hopf_gauge_invariance
    {n nTilde : Matrix (Fin 2) (Fin 2) ℂ}
    (hn : IsSU2 n) (hnTilde : IsSU2 nTilde) (ξ α αTilde : ℝ) :
    let n' := n * su2DiagRot α
    let nTilde' := nTilde * su2DiagRot αTilde
    su2AdjointVec n' e3 = su2AdjointVec n e3 ∧
      su2AdjointVec nTilde' e3 = su2AdjointVec nTilde e3 ∧
      fsHolonomy n' nTilde' (ξ - α + αTilde) = fsHolonomy n nTilde ξ := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [su2AdjointVec_mul hn (isSU2_su2DiagRot α), su2AdjointVec_su2DiagRot_e3]
  · rw [su2AdjointVec_mul hnTilde (isSU2_su2DiagRot αTilde), su2AdjointVec_su2DiagRot_e3]
  · unfold fsHolonomy
    simp only [Matrix.conjTranspose_mul, su2DiagRot_neg, Matrix.mul_assoc]
    have hL : su2DiagRot α * su2DiagRot (ξ - α + αTilde) = su2DiagRot (ξ + αTilde) := by
      rw [← su2DiagRot_add]
      congr 1
      abel
    have hR : su2DiagRot (ξ + αTilde) * (su2DiagRot (-αTilde) * nTildeᴴ) =
        su2DiagRot ξ * nTildeᴴ := by
      rw [← Matrix.mul_assoc, ← su2DiagRot_add, add_neg_cancel_right]
    rw [← Matrix.mul_assoc (su2DiagRot α) (su2DiagRot (ξ - α + αTilde)), hL, hR]

end PauliAndSU2

/-! ## Section 2: Livine–Tambornino Spinor Representation (`arXiv:1105.3385`) -/

section SpinorRepresentation

/-- Two-component complex spinor `|z⟩ ∈ ℂ²`. -/
abbrev Spinor : Type := Fin 2 → ℂ

/-- Hermitian inner product `⟨z | w⟩ = z₀* w₀ + z₁* w₁`. -/
def spinorInner (z w : Spinor) : ℂ :=
  star (z 0) * w 0 + star (z 1) * w 1

/-- Squared norm `‖z‖² = |z₀|² + |z₁|²`. -/
def spinorNormSq (z : Spinor) : ℝ :=
  Complex.normSq (z 0) + Complex.normSq (z 1)

theorem spinorNormSq_nonneg (z : Spinor) : 0 ≤ spinorNormSq z := by
  unfold spinorNormSq
  exact add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)

theorem spinorInner_self (z : Spinor) :
    spinorInner z z = (spinorNormSq z : ℂ) := by
  simp only [spinorInner, spinorNormSq, star_def, cconj_mul_self, ofReal_add]

theorem spinorInner_conj_symm (z w : Spinor) :
    star (spinorInner z w) = spinorInner w z := by
  simp only [spinorInner, star_add, star_mul, star_star, mul_comm]

/-- `SL(2, ℂ)`-invariant antisymmetric bilinear pairing `[z | w⟩ = z₀ w₁ - z₁ w₀`. -/
def spinorSymp (z w : Spinor) : ℂ :=
  z 0 * w 1 - z 1 * w 0

theorem spinorSymp_antisymm (z w : Spinor) :
    spinorSymp z w = -spinorSymp w z := by
  unfold spinorSymp
  ring

theorem spinorSymp_self (z : Spinor) :
    spinorSymp z z = 0 := by
  unfold spinorSymp
  ring

theorem spinorSymp_smul_left (c : ℂ) (z w : Spinor) :
    spinorSymp (c • z) w = c * spinorSymp z w := by
  unfold spinorSymp
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem spinorSymp_smul_right (c : ℂ) (z w : Spinor) :
    spinorSymp z (c • w) = c * spinorSymp z w := by
  unfold spinorSymp
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Charge-conjugate / parity-flipped dual spinor `|z] = (-z₁*, z₀*)`. -/
def dualSpinor (z : Spinor) : Spinor
  | 0 => -star (z 1)
  | 1 => star (z 0)

@[simp] theorem dualSpinor_zero (z : Spinor) : dualSpinor z 0 = -star (z 1) := rfl
@[simp] theorem dualSpinor_one (z : Spinor) : dualSpinor z 1 = star (z 0) := rfl

theorem dualSpinor_dualSpinor (z : Spinor) :
    dualSpinor (dualSpinor z) = -z := by
  apply fin2_vec_eq <;> simp

theorem spinorInner_dual_self (z : Spinor) :
    spinorInner z (dualSpinor z) = 0 := by
  simp only [spinorInner, dualSpinor_zero, dualSpinor_one]
  ring

theorem spinorInner_self_dual (z : Spinor) :
    spinorInner (dualSpinor z) z = 0 := by
  simp only [spinorInner, dualSpinor_zero, dualSpinor_one, star_neg, star_star]
  ring

theorem spinorInner_dual_dual (z w : Spinor) :
    spinorInner (dualSpinor z) (dualSpinor w) = spinorInner w z := by
  simp only [spinorInner, dualSpinor_zero, dualSpinor_one, star_neg, star_star, mul_neg, neg_mul,
    neg_neg]
  ring

theorem spinorNormSq_dual (z : Spinor) :
    spinorNormSq (dualSpinor z) = spinorNormSq z := by
  simp only [spinorNormSq, dualSpinor_zero, dualSpinor_one, Complex.normSq_neg, star_def,
    Complex.normSq_conj]
  ring

theorem spinorSymp_dual_left (z w : Spinor) :
    spinorSymp (dualSpinor z) w = -spinorInner z w := by
  simp only [spinorSymp, spinorInner, dualSpinor_zero, dualSpinor_one]
  ring

theorem spinorSymp_left_eq_inner_dual (z w : Spinor) :
    spinorSymp z w = spinorInner (dualSpinor z) w := by
  simp only [spinorSymp, spinorInner, dualSpinor_zero, dualSpinor_one, star_neg, star_star]
  ring

theorem spinorSymp_dual_self (z : Spinor) :
    spinorSymp (dualSpinor z) z = -(spinorNormSq z : ℂ) := by
  rw [spinorSymp_dual_left, spinorInner_self]

/-- Invariance of the symplectic spinor pairing `spinorSymp` under `SL(2, ℂ)`. -/
theorem spinorSymp_sl2_invariant {h : Matrix (Fin 2) (Fin 2) ℂ}
    (hh : IsSL2C h) (z w : Spinor) :
    spinorSymp (h *ᵥ z) (h *ᵥ w) = spinorSymp z w := by
  have hdet : h 0 0 * h 1 1 - h 0 1 * h 1 0 = 1 := by
    simpa [IsSL2C, Matrix.det_fin_two] using hh
  calc
    spinorSymp (h *ᵥ z) (h *ᵥ w)
        = (h 0 0 * h 1 1 - h 0 1 * h 1 0) * (z 0 * w 1 - z 1 * w 0) := by
          have hscalar : (h 0 0 * z 0 + h 0 1 * z 1) * (h 1 0 * w 0 + h 1 1 * w 1) - (h 1 0 * z 0 + h 1 1 * z 1) * (h 0 0 * w 0 + h 0 1 * w 1) = (h 0 0 * h 1 1 - h 0 1 * h 1 0) * (z 0 * w 1 - z 1 * w 0) := by ring
          simp only [spinorSymp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
          exact hscalar
    _ = 1 * spinorSymp z w := by rw [hdet, spinorSymp]
    _ = spinorSymp z w := one_mul _

/-- Outer-product operator `|u⟩⟨v|` as a `2 × 2` complex matrix. -/
def ketBra (u v : Spinor) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => u i * star (v j)

@[simp] theorem ketBra_apply (u v : Spinor) (i j : Fin 2) :
    ketBra u v i j = u i * star (v j) := rfl

theorem ketBra_conjTranspose (u v : Spinor) :
    (ketBra u v)ᴴ = ketBra v u := by
  ext i j
  simp [ketBra, Matrix.conjTranspose_apply, mul_comm]

theorem ketBra_mulVec (u v w : Spinor) :
    ketBra u v *ᵥ w = spinorInner v w • u := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ketBra_apply, spinorInner,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem ketBra_mul_ketBra (u v x y : Spinor) :
    ketBra u v * ketBra x y = spinorInner v x • ketBra u y := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ketBra_apply, Matrix.smul_apply, smul_eq_mul,
    spinorInner]
  ring

theorem mul_ketBra (g : Matrix (Fin 2) (Fin 2) ℂ) (u v : Spinor) :
    g * ketBra u v * gᴴ = ketBra (g *ᵥ u) (g *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, ketBra_apply,
    Matrix.mulVec, dotProduct, star_add, star_mul]
  ring

theorem trace_ketBra (u v : Spinor) :
    Matrix.trace (ketBra u v) = spinorInner v u := by
  simp only [Matrix.trace_fin_two, ketBra_apply, spinorInner]
  ring

theorem trace_ketBra_mul_ketBra (z w : Spinor) :
    Matrix.trace (ketBra z z * ketBra w w) = (Complex.normSq (spinorInner z w) : ℂ) := by
  rw [ketBra_mul_ketBra, Matrix.trace_smul, trace_ketBra, smul_eq_mul,
    ← spinorInner_conj_symm z w, star_def, Complex.mul_conj]

/-- Spinor completeness resolution of identity: `|z⟩⟨z| + |z][z| = ‖z‖² • I₂`. -/
theorem spinor_ketBra_completeness (z : Spinor) :
    ketBra z z + ketBra (dualSpinor z) (dualSpinor z) =
      (spinorNormSq z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.add_apply, ketBra_apply, dualSpinor_zero, dualSpinor_one, Matrix.smul_apply,
      smul_eq_mul, spinorNormSq, self_mul_cconj, cconj_mul_self] <;>
    ring

/-- Livine–Tambornino Hopf 3-vector `V(z)ₐ = (1/2) Re ⟨z | σₐ | z⟩` (`arXiv:1105.3385`). -/
def spinorVec (z : Spinor) : Fin 3 → ℝ
  | 0 => (spinorInner z (sigma1 *ᵥ z)).re / 2
  | 1 => (spinorInner z (sigma2 *ᵥ z)).re / 2
  | 2 => (spinorInner z (sigma3 *ᵥ z)).re / 2

theorem ketBra_eq_scalar_add_pauliMat (z : Spinor) :
    ketBra z z =
      ((spinorNormSq z / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliMat (spinorVec z) := by
  let M := ketBra z z - ((spinorNormSq z / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hH : Mᴴ = M := by
    dsimp [M]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.conj_ofReal] <;> ring
  have htr : Matrix.trace M = 0 := by
    dsimp [M]
    rw [Matrix.trace_sub, trace_ketBra, spinorInner_self, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin]
    simp only [Complex.real_smul, ofReal_div, ofReal_ofNat, smul_eq_mul]
    have htr0 : (spinorNormSq z : ℂ) - (spinorNormSq z : ℂ) / 2 * 2 = 0 := by ring
    exact htr0
  have hM := hermitian_traceless_eq_pauliMat M hH htr
  have hcoord : (fun a => ((1 / 2 : ℂ) * Matrix.trace (M * sigma a)).re) = spinorVec z := by
    funext a
    have htr_pauli : Matrix.trace (sigma a) = 0 := by
      fin_cases a
      · rw [Matrix.trace_fin_two]; simp [sigma, sigma1]
      · rw [Matrix.trace_fin_two]; simp [sigma, sigma2]
      · rw [Matrix.trace_fin_two]; simp [sigma, sigma3]
    have htrM : Matrix.trace (M * sigma a) = spinorInner z (sigma a *ᵥ z) := by
      dsimp [M]
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, htr_pauli, smul_zero, sub_zero, Matrix.trace_fin_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, ketBra_apply, spinorInner, Matrix.mulVec,
        dotProduct]
      ring
    rw [htrM, one_div, show (2 : ℂ)⁻¹ * spinorInner z (sigma a *ᵥ z) =
        spinorInner z (sigma a *ᵥ z) / 2 by ring, div_ofNat_re]
    fin_cases a <;> rfl
  rw [hcoord] at hM
  rw [add_comm]
  exact eq_add_of_sub_eq hM

theorem spinorVec_normSq (z : Spinor) :
    normSq3 (spinorVec z) = (spinorNormSq z / 2) ^ 2 := by
  have hdet := congrArg Matrix.det (ketBra_eq_scalar_add_pauliMat z)
  have hket : Matrix.det (ketBra z z) = 0 := by
    rw [Matrix.det_fin_two]
    simp only [ketBra_apply]
    ring
  have hscalar : Matrix.det
      (((spinorNormSq z / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliMat (spinorVec z)) =
      (((spinorNormSq z / 2) ^ 2 - normSq3 (spinorVec z) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, pauliMat,
      mk2_00, mk2_01, mk2_10, mk2_11, normSq3]
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      ((spinorNormSq z / 2 : ℂ) * 1 + (spinorVec z 2 : ℂ)) *
          ((spinorNormSq z / 2 : ℂ) * 1 + -(spinorVec z 2 : ℂ)) -
          ((spinorNormSq z / 2 : ℂ) * 0 + ((spinorVec z 0 : ℂ) - Complex.I * (spinorVec z 1 : ℂ))) *
          ((spinorNormSq z / 2 : ℂ) * 0 + ((spinorVec z 0 : ℂ) + Complex.I * (spinorVec z 1 : ℂ)))
          = (spinorNormSq z / 2 : ℂ) ^ 2 -
              ((spinorVec z 0 : ℂ) ^ 2 - Complex.I ^ 2 * (spinorVec z 1 : ℂ) ^ 2 +
                (spinorVec z 2 : ℂ) ^ 2) := by ring
    _ = (spinorNormSq z / 2 : ℂ) ^ 2 -
          ((spinorVec z 0 : ℂ) ^ 2 + (spinorVec z 1 : ℂ) ^ 2 + (spinorVec z 2 : ℂ) ^ 2) := by
        rw [hI]; ring
  rw [hket, hscalar] at hdet
  have hre := congrArg Complex.re hdet
  simp only [zero_re, ofReal_re] at hre
  linarith

theorem spinorVec_dual (z : Spinor) :
    spinorVec (dualSpinor z) = -spinorVec z := by
  apply pauliMat_injective
  have h1 := ketBra_eq_scalar_add_pauliMat z
  have h2 := ketBra_eq_scalar_add_pauliMat (dualSpinor z)
  have hcomp := spinor_ketBra_completeness z
  rw [h1, h2, spinorNormSq_dual] at hcomp
  rw [pauliMat_neg]
  have hid : ((spinorNormSq z / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((spinorNormSq z / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (spinorNormSq z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← add_smul]
    congr 1
    push_cast
    ring
  have hcomp' : (spinorNormSq z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (pauliMat (spinorVec z) + pauliMat (spinorVec (dualSpinor z))) =
      (spinorNormSq z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + 0 := by
    rw [add_zero]
    calc
      (spinorNormSq z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
          (pauliMat (spinorVec z) + pauliMat (spinorVec (dualSpinor z)))
          = (((spinorNormSq z / 2 : ℝ) : ℂ) • 1 + pauliMat (spinorVec z)) +
              (((spinorNormSq z / 2 : ℝ) : ℂ) • 1 + pauliMat (spinorVec (dualSpinor z))) := by
            rw [← hid]; abel
      _ = (spinorNormSq z : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := hcomp
  exact eq_neg_of_add_eq_zero_right (add_left_cancel hcomp')

theorem spinorVec_phase_invariant (θ : ℝ) (z : Spinor) :
    spinorVec (Complex.exp (Complex.I * (θ : ℂ)) • z) = spinorVec z := by
  let u : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hu : u * star u = 1 := by
    dsimp [u]
    change Complex.exp (Complex.I * (θ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = 1
    rw [← Complex.exp_conj]
    simp only [map_mul, conj_I, conj_ofReal]
    rw [show -Complex.I * (θ : ℂ) = -(Complex.I * (θ : ℂ)) by ring]
    exact exp_pos_mul_neg (Complex.I * (θ : ℂ))
  have hket : ketBra (u • z) (u • z) = ketBra z z := by
    ext i j
    simp only [ketBra_apply, Pi.smul_apply, smul_eq_mul, star_mul]
    calc
      u * z i * (star (z j) * star u) = (u * star u) * (z i * star (z j)) := by ring
      _ = z i * star (z j) := by rw [hu, one_mul]
  have hnorm : spinorNormSq (u • z) = spinorNormSq z := by
    have htr := congrArg Matrix.trace hket
    rw [trace_ketBra, trace_ketBra, spinorInner_self, spinorInner_self] at htr
    exact Complex.ofReal_inj.mp htr
  apply pauliMat_injective
  have h1 := ketBra_eq_scalar_add_pauliMat (u • z)
  have h2 := ketBra_eq_scalar_add_pauliMat z
  rw [hket, hnorm, h2] at h1
  exact add_left_cancel h1.symm

/-- Exact `SU(2)` equivariance of the spinor Hopf 3-vector map `V(g z) = R(g) V(z)`. -/
theorem spinorVec_su2_equivariant {g : Matrix (Fin 2) (Fin 2) ℂ}
    (hg : IsSU2 g) (z : Spinor) :
    spinorVec (g *ᵥ z) = su2AdjointVec g (spinorVec z) := by
  have hnorm : spinorNormSq (g *ᵥ z) = spinorNormSq z := by
    have hket : ketBra (g *ᵥ z) (g *ᵥ z) = g * ketBra z z * gᴴ := (mul_ketBra g z z).symm
    have htr := congrArg Matrix.trace hket
    rw [trace_ketBra, spinorInner_self, Matrix.trace_mul_cycle, hg.1,
      Matrix.one_mul, trace_ketBra, spinorInner_self] at htr
    exact Complex.ofReal_inj.mp htr
  apply pauliMat_injective
  have hlhs := ketBra_eq_scalar_add_pauliMat (g *ᵥ z)
  have hrhs := ketBra_eq_scalar_add_pauliMat z
  have hconj : ketBra (g *ᵥ z) (g *ᵥ z) = g * ketBra z z * gᴴ := (mul_ketBra g z z).symm
  rw [hrhs, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    isSU2_mul_conjTranspose hg, su2_conj_pauliMat hg, hlhs, hnorm] at hconj
  exact add_left_cancel hconj

/-- Spinor Fierz identity: `V(z) · V(w) = (1/2) |⟨z | w⟩|² - (1/4) ‖z‖² ‖w‖²`. -/
theorem spinor_fierz_dot_product (z w : Spinor) :
    dot3 (spinorVec z) (spinorVec w) =
      Complex.normSq (spinorInner z w) / 2 - spinorNormSq z * spinorNormSq w / 4 := by
  have htr : Matrix.trace (ketBra z z * ketBra w w) =
      ((spinorNormSq z * spinorNormSq w / 2 + 2 * dot3 (spinorVec z) (spinorVec w) : ℝ) : ℂ) := by
    rw [ketBra_eq_scalar_add_pauliMat z, ketBra_eq_scalar_add_pauliMat w]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      pauliMat_trace, add_zero, trace_pauliMat_mul, smul_eq_mul]
    push_cast
    ring
  rw [trace_ketBra_mul_ketBra] at htr
  have hre := congrArg Complex.re htr
  simp only [ofReal_re] at hre
  linarith

/-- Livine–Tambornino canonical spinor holonomy reconstructing `g ∈ SU(2)` from matched spinors
`z` and `z̃` (`g z̃ = J z`): `g(z, z̃) = (1 / ‖z‖²) (|z][z̃| - |z⟩[z̃|)`. -/
def spinorHolonomy (z zTilde : Spinor) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((spinorNormSq z : ℂ)⁻¹) •
    (ketBra (dualSpinor z) zTilde - ketBra z (dualSpinor zTilde))

/-- **Livine–Tambornino Spinor Holonomy Reconstruction (`arXiv:1105.3385`)**:
Whenever `‖z‖² = ‖z̃‖² > 0`, `spinorHolonomy z z̃` is in `SU(2)`, maps `z̃ ↦ dualSpinor z`,
and transports `spinorVec z̃ ↦ -spinorVec z`. -/
theorem livine_tambornino_holonomy_from_spinors
    (z zTilde : Spinor) (hz : 0 < spinorNormSq z) (hmatch : spinorNormSq z = spinorNormSq zTilde) :
    let g := spinorHolonomy z zTilde
    IsSU2 g ∧
      g *ᵥ zTilde = dualSpinor z ∧
      su2AdjointVec g (spinorVec zTilde) = -spinorVec z := by
  dsimp only
  have hzC : (spinorNormSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hnorm_match : (spinorNormSq zTilde : ℂ) = (spinorNormSq z : ℂ) := by rw [hmatch]
  let A : Matrix (Fin 2) (Fin 2) ℂ :=
    ketBra (dualSpinor z) zTilde - ketBra z (dualSpinor zTilde)
  have hAHA : Aᴴ * A = ((spinorNormSq z : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    dsimp [A]
    simp only [Matrix.conjTranspose_sub, ketBra_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
      ketBra_mul_ketBra, spinorInner_dual_self, spinorInner_self_dual, zero_smul, sub_zero,
      zero_sub, sub_neg_eq_add, spinorInner_self, spinorNormSq_dual]
    rw [← smul_add, spinor_ketBra_completeness zTilde, hnorm_match, smul_smul, pow_two]
  have hunit : (spinorHolonomy z zTilde)ᴴ * spinorHolonomy z zTilde = 1 := by
    change (((spinorNormSq z : ℂ)⁻¹) • A)ᴴ * (((spinorNormSq z : ℂ)⁻¹) • A) = 1
    have hstar : star ((spinorNormSq z : ℂ)⁻¹) = (spinorNormSq z : ℂ)⁻¹ := by
      simp
    rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, hAHA, smul_smul,
      smul_smul]
    have hcoeff : (spinorNormSq z : ℂ)⁻¹ * (spinorNormSq z : ℂ)⁻¹ * (spinorNormSq z : ℂ) ^ 2 = 1 := by
      field_simp [hzC]
    rw [hcoeff, one_smul]
  have hdetA : Matrix.det A = (spinorNormSq z : ℂ) * (spinorNormSq zTilde : ℂ) := by
    dsimp [A]
    have hinner1 : (dualSpinor z 0 * star (zTilde 0) - z 0 * star (dualSpinor zTilde 0)) * (dualSpinor z 1 * star (zTilde 1) - z 1 * star (dualSpinor zTilde 1)) - (dualSpinor z 0 * star (zTilde 1) - z 0 * star (dualSpinor zTilde 1)) * (dualSpinor z 1 * star (zTilde 0) - z 1 * star (dualSpinor zTilde 0)) = (dualSpinor z 0 * z 1 - dualSpinor z 1 * z 0) * (star (zTilde 1) * star (dualSpinor zTilde 0) - star (zTilde 0) * star (dualSpinor zTilde 1)) := by ring
    have hL : dualSpinor z 0 * z 1 - dualSpinor z 1 * z 0 = -(spinorNormSq z : ℂ) :=
      spinorSymp_dual_self z
    have hR : star (zTilde 1) * star (dualSpinor zTilde 0) - star (zTilde 0) * star (dualSpinor zTilde 1) = -(spinorNormSq zTilde : ℂ) := by
      simp only [dualSpinor_zero, dualSpinor_one, star_neg, star_def, Complex.conj_conj,
        mul_neg, cconj_mul_self, spinorNormSq]
      push_cast
      have hneg : -(Complex.normSq (zTilde 1) : ℂ) - (Complex.normSq (zTilde 0) : ℂ) = -((Complex.normSq (zTilde 0) : ℂ) + (Complex.normSq (zTilde 1) : ℂ)) := by ring
      exact hneg
    rw [Matrix.det_fin_two]
    simp only [Matrix.sub_apply, ketBra_apply]
    rw [hinner1, hL, hR]
    exact neg_mul_neg _ _
  have hdet : Matrix.det (spinorHolonomy z zTilde) = 1 := by
    change Matrix.det (((spinorNormSq z : ℂ)⁻¹) • A) = 1
    rw [Matrix.det_smul, Fintype.card_fin, hdetA, hnorm_match]
    field_simp [hzC]
  have hg : IsSU2 (spinorHolonomy z zTilde) := ⟨hunit, hdet⟩
  have hmulvec : spinorHolonomy z zTilde *ᵥ zTilde = dualSpinor z := by
    change (((spinorNormSq z : ℂ)⁻¹) • A) *ᵥ zTilde = dualSpinor z
    rw [Matrix.smul_mulVec]
    dsimp [A]
    rw [Matrix.sub_mulVec, ketBra_mulVec, ketBra_mulVec, spinorInner_self_dual, zero_smul,
      sub_zero, spinorInner_self, hnorm_match, smul_smul, inv_mul_cancel₀ hzC, one_smul]
  have hvec : su2AdjointVec (spinorHolonomy z zTilde) (spinorVec zTilde) = -spinorVec z := by
    rw [← spinorVec_su2_equivariant hg zTilde, hmulvec, spinorVec_dual]
  exact ⟨hg, hmulvec, hvec⟩

end SpinorRepresentation

/-! ## Section 3: Polyhedra Closure & Shape-Mismatch Obstruction (`1005.2927`, `1009.3402`) -/

section PolyhedraAndTwistedGeometry

/-- **Livine–Tambornino Spinor Closure Equivalence (`arXiv:1105.3385`)**:
A finite set of face spinors `z : Fin F → Spinor` sums to zero in `ℝ³` (`∑ V(z_f) = 0`)
iff the summed spinor outer products equal `(∑ ‖z_f‖² / 2) • I₂`. -/
theorem spinor_closure_iff_vector_closure {F : ℕ} (z : Fin F → Spinor) :
    (∑ f : Fin F, ketBra (z f) (z f)) =
      (((∑ f : Fin F, spinorNormSq (z f)) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ↔
      (∑ f : Fin F, spinorVec (z f)) = 0 := by
  have hsum : (∑ f : Fin F, ketBra (z f) (z f)) =
      (((∑ f : Fin F, spinorNormSq (z f)) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        pauliMat (∑ f : Fin F, spinorVec (z f)) := by
    calc
      (∑ f : Fin F, ketBra (z f) (z f))
          = ∑ f : Fin F, (((spinorNormSq (z f) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
              pauliMat (spinorVec (z f))) := by
            refine Finset.sum_congr rfl fun f _ => ketBra_eq_scalar_add_pauliMat (z f)
      _ = (∑ f : Fin F, ((spinorNormSq (z f) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
            (∑ f : Fin F, pauliMat (spinorVec (z f))) := Finset.sum_add_distrib
      _ = (((∑ f : Fin F, spinorNormSq (z f)) / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            pauliMat (∑ f : Fin F, spinorVec (z f)) := by
            congr 1
            · rw [← Finset.sum_smul]
              congr 1
              rw [Finset.sum_div]
              push_cast
              rfl
            · induction (Finset.univ : Finset (Fin F)) using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                  rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, pauliMat_add]
  rw [hsum]
  constructor
  · intro h
    have hzero : pauliMat (∑ f : Fin F, spinorVec (z f)) = pauliMat 0 := by
      have hp := add_left_cancel (h.trans (add_zero _).symm)
      simpa using hp
    exact pauliMat_injective hzero
  · intro hvec
    rw [hvec, pauliMat_zero, add_zero]

/-- Dihedral dot-product identity for any closed 4-valent tetrahedron `∑ f : Fin 4, A f = 0`. -/
theorem tetrahedron_closure_dot_sum (A : Fin 4 → (Fin 3 → ℝ))
    (hclosed : (∑ f : Fin 4, A f) = 0) :
    dot3 (A 0) (A 1) + dot3 (A 0) (A 2) + dot3 (A 0) (A 3) = -normSq3 (A 0) := by
  have hsum : ∀ i : Fin 3, A 0 i + A 1 i + A 2 i + A 3 i = 0 := fun i => by
    have h := congrArg (fun f : Fin 3 → ℝ => f i) hclosed
    simpa [Fin.sum_univ_four, add_assoc] using h
  have h1 : A 1 0 + A 2 0 + A 3 0 = -A 0 0 := by linarith [hsum 0]
  have h2 : A 1 1 + A 2 1 + A 3 1 = -A 0 1 := by linarith [hsum 1]
  have h3 : A 1 2 + A 2 2 + A 3 2 = -A 0 2 := by linarith [hsum 2]
  unfold dot3 normSq3
  calc
    (A 0 0 * A 1 0 + A 0 1 * A 1 1 + A 0 2 * A 1 2) +
        (A 0 0 * A 2 0 + A 0 1 * A 2 1 + A 0 2 * A 2 2) +
        (A 0 0 * A 3 0 + A 0 1 * A 3 1 + A 0 2 * A 3 2)
        = A 0 0 * (A 1 0 + A 2 0 + A 3 0) +
          A 0 1 * (A 1 1 + A 2 1 + A 3 1) +
          A 0 2 * (A 1 2 + A 2 2 + A 3 2) := by ring
    _ = A 0 0 * (-A 0 0) + A 0 1 * (-A 0 1) + A 0 2 * (-A 0 2) := by rw [h1, h2, h3]
    _ = -(A 0 0 ^ 2 + A 0 1 ^ 2 + A 0 2 ^ 2) := by ring

/-- Kapovich–Millson bending invariant across opposite face pairs of a closed tetrahedron:
`|A₀ + A₁|² = |A₂ + A₃|²`. -/
theorem tetrahedron_kapovich_millson_bending (A : Fin 4 → (Fin 3 → ℝ))
    (hclosed : (∑ f : Fin 4, A f) = 0) :
    normSq3 (A 0 + A 1) = normSq3 (A 2 + A 3) := by
  have hpair : A 0 + A 1 = -(A 2 + A 3) := by
    have hsum : A 0 + A 1 + (A 2 + A 3) = 0 := by
      simpa [Fin.sum_univ_four, add_assoc] using hclosed
    exact eq_neg_of_add_eq_zero_left hsum
  rw [hpair]
  unfold normSq3
  simp only [Pi.neg_apply, neg_sq]

private def vec3 (x y z : ℝ) : Fin 3 → ℝ
  | 0 => x
  | 1 => y
  | 2 => z

/-- Concrete regular-tetrahedron closed 4-tuple of area normals (all squared areas `3`). -/
def regularTet : Fin 4 → (Fin 3 → ℝ)
  | 0 => vec3 1 1 1
  | 1 => vec3 1 (-1) (-1)
  | 2 => vec3 (-1) 1 (-1)
  | 3 => vec3 (-1) (-1) 1

/-- Concrete folded kite closed 4-tuple sharing the exact same four squared areas (`3, 3, 3, 3`)
as `regularTet` while possessing a distinct dihedral inner product and diagonal length (`0 ≠ 4`). -/
def foldedKiteTet : Fin 4 → (Fin 3 → ℝ)
  | 0 => vec3 1 1 1
  | 1 => vec3 (-1) (-1) (-1)
  | 2 => vec3 1 (-1) 1
  | 3 => vec3 (-1) 1 (-1)

/-- **Twisted Geometry Area-Match Without Shape-Match Witness (`arXiv:1005.2927`, `1009.3402`)**:
Two closed polyhedra sharing identical face areas (`∀ f, ‖A_f‖² = ‖B_f‖² = 3`) along a shared
link can have incompatible shapes (distinct dihedral angles `-1 ≠ -3` and distinct Kapovich–Millson
diagonal lengths `4 ≠ 0`), demonstrating metric discontinuities off the Regge hypersurface. -/
theorem twisted_geometry_area_match_without_shape_match :
    (∑ f : Fin 4, regularTet f) = 0 ∧
      (∑ f : Fin 4, foldedKiteTet f) = 0 ∧
      (∀ f : Fin 4, normSq3 (regularTet f) = normSq3 (foldedKiteTet f)) ∧
      dot3 (regularTet 0) (regularTet 1) ≠ dot3 (foldedKiteTet 0) (foldedKiteTet 1) ∧
      normSq3 (regularTet 0 + regularTet 1) ≠ normSq3 (foldedKiteTet 0 + foldedKiteTet 1) := by
  have hclosed1 : (∑ f : Fin 4, regularTet f) = 0 := by
    apply fin3_vec_eq <;>
      simp [Fin.sum_univ_four, regularTet, vec3]
  have hclosed2 : (∑ f : Fin 4, foldedKiteTet f) = 0 := by
    apply fin3_vec_eq <;>
      simp [Fin.sum_univ_four, foldedKiteTet, vec3]
  have hareas : ∀ f : Fin 4, normSq3 (regularTet f) = normSq3 (foldedKiteTet f) := by
    intro f
    fin_cases f <;> simp [normSq3, regularTet, foldedKiteTet, vec3]
  have hdot : dot3 (regularTet 0) (regularTet 1) ≠ dot3 (foldedKiteTet 0) (foldedKiteTet 1) := by
    simp [dot3, regularTet, foldedKiteTet, vec3]
  have hdiag : normSq3 (regularTet 0 + regularTet 1) ≠
      normSq3 (foldedKiteTet 0 + foldedKiteTet 1) := by
    simp [normSq3, regularTet, foldedKiteTet, vec3]
  exact ⟨hclosed1, hclosed2, hareas, hdot, hdiag⟩

/-- Bundled twisted-geometry phase-space datum over an oriented graph `(V, E)`:
per-link spinors `(z_e, z̃_e)` obeying per-link area matching and per-node Gauss closure. -/
structure TwistedGeometryGraph (V E : Type*) [Fintype E] [DecidableEq V] where
  src : E → V
  tgt : E → V
  zSrc : E → Spinor
  zTgt : E → Spinor
  area_match : ∀ e : E, spinorNormSq (zSrc e) = spinorNormSq (zTgt e)
  gauss_closure : ∀ v : V,
    (∑ e : E, if src e = v then spinorVec (zSrc e) else 0) +
      (∑ e : E, if tgt e = v then spinorVec (zTgt e) else 0) = 0

/-- Summed face areas around every node agree identically across matched endpoints. -/
theorem twistedGeometryGraph_node_spinor_closure
    {V E : Type*} [Fintype E] [DecidableEq V]
    (G : TwistedGeometryGraph V E) (v : V) :
    (∑ e : E, if G.src e = v then spinorVec (G.zSrc e) else 0) =
      -(∑ e : E, if G.tgt e = v then spinorVec (G.zTgt e) else 0) :=
  eq_neg_of_add_eq_zero_left (G.gauss_closure v)

end PolyhedraAndTwistedGeometry

/-! ## Section 4: Twistor Reduction & Simplicity Constraints (`1006.0199`, `1207.6348`) -/

section TwistorReduction

/-- Two-twistor link endpoint datum `Z = (ω, π) ∈ ℂ² × ℂ²` (`arXiv:1006.0199`, `1207.6348`). -/
structure Twistor2 where
  omega : Spinor
  pi : Spinor

/-- Complex area / scale scalar `[ω | π⟩` of a twistor. -/
def twistorAreaScalar (Z : Twistor2) : ℂ :=
  spinorSymp Z.omega Z.pi

/-- Primary simplicity / helicity scalar `Re ⟨π | ω⟩` (`arXiv:1006.0199`, `1207.6348`). -/
def twistorHelicity (Z : Twistor2) : ℝ :=
  (spinorInner Z.pi Z.omega).re

/-- Freidel–Speziale / Speziale–Wieland twistor holonomy matrix `h ∈ M₂(ℂ)` mapping
`Z.omega ↦ Z̃.omega` and `Z.pi ↦ Z̃.pi`:
`h v = (([ω | v⟩) • π̃ - ([π | v⟩) • ω̃) / [ω | π⟩`. -/
def twistorHolonomy (Z ZTilde : Twistor2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let s : ℂ := twistorAreaScalar Z
  mk2 ((Z.pi 1 * ZTilde.omega 0 - Z.omega 1 * ZTilde.pi 0) / s)
      ((Z.omega 0 * ZTilde.pi 0 - Z.pi 0 * ZTilde.omega 0) / s)
      ((Z.pi 1 * ZTilde.omega 1 - Z.omega 1 * ZTilde.pi 1) / s)
      ((Z.omega 0 * ZTilde.pi 1 - Z.pi 0 * ZTilde.omega 1) / s)

theorem twistorHolonomy_mulVec (Z ZTilde : Twistor2) (v : Spinor) :
    twistorHolonomy Z ZTilde *ᵥ v =
      ((twistorAreaScalar Z)⁻¹) •
        (spinorSymp Z.omega v • ZTilde.pi - spinorSymp Z.pi v • ZTilde.omega) := by
  apply fin2_vec_eq <;>
    simp only [twistorHolonomy, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mk2_00, mk2_01,
      mk2_10, mk2_11, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, spinorSymp, div_eq_mul_inv] <;>
    ring

theorem twistorHolonomy_mulVec_omega (Z ZTilde : Twistor2) (harea : twistorAreaScalar Z ≠ 0) :
    twistorHolonomy Z ZTilde *ᵥ Z.omega = ZTilde.omega := by
  rw [twistorHolonomy_mulVec, spinorSymp_self, zero_smul, zero_sub, spinorSymp_antisymm Z.pi Z.omega,
    show spinorSymp Z.omega Z.pi = twistorAreaScalar Z from rfl]
  apply fin2_vec_eq <;>
    simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, neg_mul, neg_neg] <;>
    exact inv_mul_cancel_left₀ harea _

theorem twistorHolonomy_mulVec_pi (Z ZTilde : Twistor2) (harea : twistorAreaScalar Z ≠ 0) :
    twistorHolonomy Z ZTilde *ᵥ Z.pi = ZTilde.pi := by
  rw [twistorHolonomy_mulVec, spinorSymp_self, zero_smul, sub_zero,
    show spinorSymp Z.omega Z.pi = twistorAreaScalar Z from rfl]
  apply fin2_vec_eq <;>
    simp only [Pi.smul_apply, smul_eq_mul] <;>
    exact inv_mul_cancel_left₀ harea _

theorem twistorHolonomy_det (Z ZTilde : Twistor2) (harea : twistorAreaScalar Z ≠ 0) :
    Matrix.det (twistorHolonomy Z ZTilde) = twistorAreaScalar ZTilde / twistorAreaScalar Z := by
  have hnum : (Z.pi 1 * ZTilde.omega 0 - Z.omega 1 * ZTilde.pi 0) *
      (Z.omega 0 * ZTilde.pi 1 - Z.pi 0 * ZTilde.omega 1) -
      (Z.omega 0 * ZTilde.pi 0 - Z.pi 0 * ZTilde.omega 0) *
      (Z.pi 1 * ZTilde.omega 1 - Z.omega 1 * ZTilde.pi 1) =
      twistorAreaScalar Z * twistorAreaScalar ZTilde := by
    simp only [twistorAreaScalar, spinorSymp]
    ring
  rw [Matrix.det_fin_two]
  simp only [twistorHolonomy, mk2_00, mk2_01, mk2_10, mk2_11]
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, hnum]
  exact mul_div_mul_left (twistorAreaScalar ZTilde) (twistorAreaScalar Z) harea

/-- **Freidel–Speziale Twistor Area-Matching Equivalence (`arXiv:1006.0199`)**:
`twistorHolonomy Z Z̃ ∈ SL(2, ℂ)` iff the twistor area scalars match (`[ω̃ | π̃⟩ = [ω | π⟩`). -/
theorem twistorHolonomy_isSL2C_iff (Z ZTilde : Twistor2) (harea : twistorAreaScalar Z ≠ 0) :
    IsSL2C (twistorHolonomy Z ZTilde) ↔ twistorAreaScalar ZTilde = twistorAreaScalar Z := by
  unfold IsSL2C
  rw [twistorHolonomy_det Z ZTilde harea, div_eq_one_iff_eq harea]

/-- Linear simplicity constraint `ω = c • dualSpinor π` (`arXiv:1207.6348`). -/
def SatisfiesLinearSimplicity (c : ℂ) (Z : Twistor2) : Prop :=
  Z.omega = c • dualSpinor Z.pi

theorem twistorHelicity_zero_of_simplicity {c : ℂ} {Z : Twistor2}
    (hZ : SatisfiesLinearSimplicity c Z) :
    twistorHelicity Z = 0 := by
  unfold twistorHelicity SatisfiesLinearSimplicity at *
  rw [hZ]
  have hinner : spinorInner Z.pi (c • dualSpinor Z.pi) = 0 := by
    simp only [spinorInner, Pi.smul_apply, smul_eq_mul]
    calc
      star (Z.pi 0) * (c * dualSpinor Z.pi 0) + star (Z.pi 1) * (c * dualSpinor Z.pi 1)
          = c * spinorInner Z.pi (dualSpinor Z.pi) := by simp [spinorInner]; ring
      _ = 0 := by rw [spinorInner_dual_self, mul_zero]
  rw [hinner, zero_re]

theorem twistorAreaScalar_of_simplicity {c : ℂ} {Z : Twistor2}
    (hZ : SatisfiesLinearSimplicity c Z) :
    twistorAreaScalar Z = -c * (spinorNormSq Z.pi : ℂ) := by
  unfold twistorAreaScalar SatisfiesLinearSimplicity at *
  rw [hZ, spinorSymp_smul_left, spinorSymp_dual_self]
  ring

/-- Specialization to the Barbero–Immirzi linear simplicity scale `c = -(γ + i) / 2`
yields `twistorAreaScalar Z = (γ + i) * (‖π‖² / 2)`. -/
theorem twistorAreaScalar_barbero_immirzi (γ : ℝ) {Z : Twistor2}
    (hZ : SatisfiesLinearSimplicity (-((γ : ℂ) + Complex.I) / 2) Z) :
    twistorAreaScalar Z = ((γ : ℂ) + Complex.I) * ((spinorNormSq Z.pi / 2 : ℝ) : ℂ) := by
  rw [twistorAreaScalar_of_simplicity hZ]
  push_cast
  ring

/-- **Speziale–Wieland Simplicity Reduction (`arXiv:1207.6348`)**:
Under linear simplicity `ω = c • J π` (`c ≠ 0`) and matching spinor norms `‖π‖² = ‖π̃‖² > 0`:
1. Both twistor area scalars match automatically;
2. The non-zero Barbero–Immirzi scale `c` cancels identically inside `twistorHolonomy Z Z̃`,
   yielding `‖π‖⁻² (|π̃⟩⟨π| + |π̃][π|)`;
3. Consequently `twistorHolonomy Z Z̃ ∈ SU(2)`. -/
theorem speziale_wieland_simplicity_reduces_to_su2
    (c : ℂ) (hc : c ≠ 0) (Z ZTilde : Twistor2)
    (hZ : SatisfiesLinearSimplicity c Z) (hZTilde : SatisfiesLinearSimplicity c ZTilde)
    (hpi : 0 < spinorNormSq Z.pi) (heq : spinorNormSq Z.pi = spinorNormSq ZTilde.pi) :
    twistorAreaScalar ZTilde = twistorAreaScalar Z ∧
      twistorHolonomy Z ZTilde =
        ((spinorNormSq Z.pi : ℂ)⁻¹) •
          (ketBra ZTilde.pi Z.pi + ketBra (dualSpinor ZTilde.pi) (dualSpinor Z.pi)) ∧
      IsSU2 (twistorHolonomy Z ZTilde) := by
  have hpiC : (spinorNormSq Z.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
  have hareaZ : twistorAreaScalar Z = -c * (spinorNormSq Z.pi : ℂ) :=
    twistorAreaScalar_of_simplicity hZ
  have hareaZTilde : twistorAreaScalar ZTilde = -c * (spinorNormSq ZTilde.pi : ℂ) :=
    twistorAreaScalar_of_simplicity hZTilde
  have harea_eq : twistorAreaScalar ZTilde = twistorAreaScalar Z := by
    rw [hareaZ, hareaZTilde, heq]
  have harea_ne : twistorAreaScalar Z ≠ 0 := by
    rw [hareaZ]
    exact mul_ne_zero (neg_ne_zero.mpr hc) hpiC
  have hformula : twistorHolonomy Z ZTilde =
      ((spinorNormSq Z.pi : ℂ)⁻¹) •
        (ketBra ZTilde.pi Z.pi + ketBra (dualSpinor ZTilde.pi) (dualSpinor Z.pi)) := by
    unfold SatisfiesLinearSimplicity at hZ hZTilde
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [twistorHolonomy, mk2, hareaZ, hZ, hZTilde, ketBra_apply, dualSpinor_zero,
        dualSpinor_one, smul_eq_mul] <;>
      field_simp [hc, hpiC] <;>
      ring
  have hsu2 : IsSU2 (twistorHolonomy Z ZTilde) := by
    refine ⟨?_, ?_⟩
    · rw [hformula]
      let B := ketBra ZTilde.pi Z.pi + ketBra (dualSpinor ZTilde.pi) (dualSpinor Z.pi)
      have hstar : star ((spinorNormSq Z.pi : ℂ)⁻¹) = (spinorNormSq Z.pi : ℂ)⁻¹ := by
        simp
      have hBHB : Bᴴ * B = ((spinorNormSq Z.pi : ℂ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        dsimp [B]
        simp only [Matrix.conjTranspose_add, ketBra_conjTranspose, Matrix.add_mul, Matrix.mul_add,
          ketBra_mul_ketBra, spinorInner_self, spinorInner_dual_self, spinorInner_self_dual,
          zero_smul, add_zero, zero_add, spinorNormSq_dual, ← heq]
        rw [← smul_add, spinor_ketBra_completeness Z.pi, smul_smul, pow_two]
      rw [Matrix.conjTranspose_smul, hstar, Matrix.smul_mul, Matrix.mul_smul, hBHB, smul_smul,
        smul_smul]
      have hcoeff : (spinorNormSq Z.pi : ℂ)⁻¹ * (spinorNormSq Z.pi : ℂ)⁻¹ * (spinorNormSq Z.pi : ℂ) ^ 2 = 1 := by
        field_simp [hpiC]
      rw [hcoeff, one_smul]
    · exact (twistorHolonomy_isSL2C_iff Z ZTilde harea_ne).mpr harea_eq
  exact ⟨harea_eq, hformula, hsu2⟩

end TwistorReduction

/-- Explicit Pauli non-commutativity witness `σ₁ σ₃ ≠ σ₃ σ₁` in `M₂(ℂ)`. -/
theorem su2_mat2_complex_noncommute :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨sigma1, sigma3, ?_⟩
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [sigma1, sigma3, Matrix.mul_apply, Fin.sum_univ_two] at h01
  norm_num at h01

end InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge
