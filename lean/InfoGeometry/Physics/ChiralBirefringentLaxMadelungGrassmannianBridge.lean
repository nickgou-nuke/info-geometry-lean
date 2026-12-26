/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-!
# Chiral Birefringent `(n₊, n₋)` Lax–Madelung–Grassmannian Bridge

Finite-dimensional, division-minimal owner theorem uniting four pillars over
general associative/commutative rings (zero `sorry`, zero `admit`, zero custom axioms):

1. **Peirce–Madelung chiral `√Dirac` Schrödinger splitting:**
   For any `Np, Nm, Z` in an associative ring `R`, with `Φ = Np + Nm`, `J = Np - Nm`,
   `Σ = [Np, Nm]`, and chiral operators `Ψ₊ = Φ + J`, `Ψ₋ = Φ - J`:
   - `S₊₋(Z) + S₋₊(Z) = 2 (D_visc(J, Z) - Q_Bohm(Φ, Z))`
   - `S₊₋(Z) - S₋₊(Z) = 4 L(Z, Σ)`.
2. **Birefringent `(n₊, n₋)` `√Dirac` operator dispersion:**
   For `D(k₊, k₋, m) = !![k₊, m; m, -k₋]` over any commutative ring `K`:
   - `tr(D) = k₊ - k₋`
   - `det(D) = -(k₊ * k₋ + m^2)`
   - `(2 • D - (k₊ - k₋) • 1)^2 = ((k₊ + k₋)^2 + 4 * m^2) • 1`.
3. **AKNS / Maurer–Cartan zero-curvature flatness & isospectral Lax flow:**
   - Given invertible `F, F⁻¹` in an associative ring `R` and `Θ₁ = F⁻¹ d₁F`,
     `Θ₂ = F⁻¹ d₂F`, `∂₁Θ₂ = -Θ₁ Θ₂`, `∂₂Θ₁ = -Θ₂ Θ₁`:
     `∂₁Θ₂ - ∂₂Θ₁ + [Θ₁, Θ₂] = 0`.
   - For any idempotent `P` (`P * P = P`) and Lax tangent `dP = B * P - P * B`:
     `P * dP * P = 0`, `(1 - P) * dP * (1 - P) = 0`, and `tr(dP) = 0`.
   - For any unitary/invertible Lax transport `U * U⁻¹ = 1`, `U⁻¹ * U = 1`:
     `P' = U * P * U⁻¹` remains idempotent and preserves `tr`.
4. **Three-channel droplet Cartan–Weyl orthogonal decomposition:**
   Over `Matrix n n ℝ` (`n` finite nonempty), every matrix splits orthogonally under
   `⟨A, B⟩_F = tr(Aᵀ B)` into skew rotation `⊕` traceless symmetric shear `⊕` central
   volume, and `tr M = 0 ↔ M_vol = 0`.
-/

namespace InfoGeometry.Physics.ChiralBirefringentLaxMadelungGrassmannianBridge

open Matrix

/-! ## 1. Peirce–Madelung Chiral `√Dirac` Schrödinger Splitting -/

section MadelungChiral

variable {R : Type*} [Ring R]

/-- Commutator bracket `[X, Y] = X * Y - Y * X`. -/
def comm (X Y : R) : R := X * Y - Y * X

/-- Lamb vorticity operator `L(U, Ω) = [Ω, U]`. -/
def lambOp (U Ω : R) : R := comm Ω U

/-- Bohm quantum-pressure double-commutator `Q_Bohm(Φ, Z) = -[Φ, [Φ, Z]]`. -/
def bohmCurv (Φ Z : R) : R := -comm Φ (comm Φ Z)

/-- Viscous/kinetic velocity double-commutator `D_visc(J, Z) = -[J, [J, Z]]`. -/
def viscCurv (J Z : R) : R := -comm J (comm J Z)

/-- Forward chiral Schrödinger double-commutator `[Φ + J, [Φ - J, Z]]`. -/
def chiralSchrodingerPM (Np Nm Z : R) : R :=
  let Φ := Np + Nm
  let J := Np - Nm
  comm (Φ + J) (comm (Φ - J) Z)

/-- Backward chiral Schrödinger double-commutator `[Φ - J, [Φ + J, Z]]`. -/
def chiralSchrodingerMP (Np Nm Z : R) : R :=
  let Φ := Np + Nm
  let J := Np - Nm
  comm (Φ - J) (comm (Φ + J) Z)

/-- Real (Hamilton–Jacobi–Bohm minus viscous) chiral Schrödinger splitting. -/
theorem chiral_schrodinger_real_split (Np Nm Z : R) :
    chiralSchrodingerPM Np Nm Z + chiralSchrodingerMP Np Nm Z =
      (2 : ℤ) • (viscCurv (Np - Nm) Z - bohmCurv (Np + Nm) Z) := by
  have h2 : ∀ x : R, (2 : ℤ) • x = x + x := fun x => by
    rw [show (2 : ℤ) = 1 + 1 by rfl, add_zsmul, one_zsmul]
  rw [h2]
  simp only [chiralSchrodingerPM, chiralSchrodingerMP, viscCurv, bohmCurv, comm]
  noncomm_ring

/-- Imaginary (Lamb-vorticity) chiral Schrödinger splitting. -/
theorem chiral_schrodinger_imag_split (Np Nm Z : R) :
    chiralSchrodingerPM Np Nm Z - chiralSchrodingerMP Np Nm Z =
      (4 : ℤ) • lambOp Z (comm Np Nm) := by
  have h4 : ∀ x : R, (4 : ℤ) • x = x + x + x + x := fun x => by
    rw [show (4 : ℤ) = 1 + 1 + 1 + 1 by rfl, add_zsmul, add_zsmul, add_zsmul, one_zsmul]
  rw [h4]
  simp only [chiralSchrodingerPM, chiralSchrodingerMP, lambOp, comm]
  noncomm_ring

end MadelungChiral

/-! ## 2. Birefringent `(n₊, n₋)` `√Dirac` Dispersion -/

section BirefringentDirac

variable {K : Type*} [CommRing K]

/-- Two-component chiral birefringent `√Dirac` matrix `!![k₊, m; m, -k₋]`. -/
def birefDirac (kp km m : K) : Matrix (Fin 2) (Fin 2) K :=
  !![kp, m; m, -km]

def birefDiag : Matrix (Fin 2) (Fin 2) K := birefDirac 1 0 0
def birefOff : Matrix (Fin 2) (Fin 2) K := birefDirac 0 0 1

/-- A concrete noncommutativity witness for the matrix carrier (over a
nontrivial coefficient ring): the diagonal and off-diagonal generators do
not commute. -/
theorem birefDirac_noncommute [Nontrivial K] :
    birefDiag (K := K) * birefOff (K := K) ≠
      birefOff (K := K) * birefDiag (K := K) := by
  intro h
  have hentry := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simpa [birefDiag, birefOff, birefDirac, Matrix.mul_apply,
    Fin.sum_univ_two] using hentry

/-- Trace equals the birefringent asymmetry `k₊ - k₋`. -/
theorem birefDirac_trace (kp km m : K) :
    trace (birefDirac kp km m) = kp - km := by
  simp [birefDirac, Matrix.trace, Fin.sum_univ_two]
  ring

/-- Determinant equals `-(k₊ * k₋ + m^2)`. -/
theorem birefDirac_det (kp km m : K) :
    det (birefDirac kp km m) = -(kp * km + m ^ 2) := by
  simp [birefDirac, Matrix.det_fin_two]
  ring

/-- Division-free shifted-square dispersion relation:
`(2 • D - (k₊ - k₋) • 1)^2 = ((k₊ + k₋)^2 + 4 * m^2) • 1`. -/
theorem birefDirac_shifted_sq (kp km m : K) :
    ((2 : K) • birefDirac kp km m - (kp - km) • (1 : Matrix (Fin 2) (Fin 2) K)) *
      ((2 : K) • birefDirac kp km m - (kp - km) • (1 : Matrix (Fin 2) (Fin 2) K)) =
      ((kp + km) ^ 2 + 4 * m ^ 2) • (1 : Matrix (Fin 2) (Fin 2) K) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [birefDirac, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

end BirefringentDirac

/-! ## 3. Maurer–Cartan Zero-Curvature Flatness & Isospectral Lax Flow -/

section LaxMaurerCartan

variable {R : Type*} [Ring R]

/-- AKNS / Maurer–Cartan zero-curvature identity in any associative ring:
given `Θ₁ = F⁻¹ d₁F`, `Θ₂ = F⁻¹ d₂F`, `∂₁Θ₂ = -Θ₁ Θ₂`, `∂₂Θ₁ = -Θ₂ Θ₁`,
we have `∂₁Θ₂ - ∂₂Θ₁ + [Θ₁, Θ₂] = 0`. -/
theorem maurer_cartan_lax_zero_curvature (F_inv d1F d2F : R) :
    let θ1 := F_inv * d1F
    let θ2 := F_inv * d2F
    let d1θ2 := -(θ1 * θ2)
    let d2θ1 := -(θ2 * θ1)
    d1θ2 - d2θ1 + comm θ1 θ2 = 0 := by
  intro θ1 θ2 d1θ2 d2θ1
  simp only [d1θ2, d2θ1, comm]
  noncomm_ring

/-- Left Peirce diagonal vanishes for any Lax tangent `dP = [B, P]` of an idempotent `P`. -/
theorem lax_tangent_off_diag_left {P B : R} (hP : P * P = P) :
    P * comm B P * P = 0 := by
  simp only [comm]
  calc P * (B * P - P * B) * P
      = P * B * (P * P) - (P * P) * B * P := by noncomm_ring
    _ = P * B * P - P * B * P := by rw [hP]
    _ = 0 := sub_self _

/-- Right complementary Peirce diagonal vanishes for any Lax tangent `dP = [B, P]`. -/
theorem lax_tangent_off_diag_right {P B : R} (hP : P * P = P) :
    (1 - P) * comm B P * (1 - P) = 0 := by
  have hQ : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  have hPQ : P * (1 - P) = 0 := by
    rw [mul_sub, mul_one, hP, sub_self]
  simp only [comm]
  calc (1 - P) * (B * P - P * B) * (1 - P)
      = (1 - P) * B * (P * (1 - P)) - ((1 - P) * P) * B * (1 - P) := by noncomm_ring
    _ = 0 := by rw [hPQ, hQ]; noncomm_ring

/-- Similarity (unitary/Cayley) Lax transport preserves idempotency. -/
theorem lax_transport_preserves_idempotent {P U U_inv : R}
    (hP : P * P = P) (hU : U_inv * U = 1) :
    (U * P * U_inv) * (U * P * U_inv) = U * P * U_inv := by
  calc (U * P * U_inv) * (U * P * U_inv)
      = U * P * (U_inv * U) * P * U_inv := by noncomm_ring
    _ = U * (P * P) * U_inv := by rw [hU]; noncomm_ring
    _ = U * P * U_inv := by rw [hP]

/-- Lax tangent `dP = [B, P]` is traceless for all finite matrices. -/
theorem lax_tangent_trace_zero {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    (B P : Matrix n n K) :
    trace (comm B P) = 0 := by
  simp only [comm, Matrix.trace_sub, Matrix.trace_mul_comm B P, sub_self]

/-- Similarity Lax transport preserves matrix trace. -/
theorem lax_transport_preserves_trace {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]
    (P U U_inv : Matrix n n K) (hU : U_inv * U = 1) :
    trace (U * P * U_inv) = trace P := by
  rw [Matrix.trace_mul_comm (U * P) U_inv, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end LaxMaurerCartan

/-! ## 4. Three-Channel Droplet Cartan–Weyl Orthogonal Decomposition -/

section DropletSplit

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Frobenius inner product `⟨A, B⟩_F = tr(Aᵀ * B)` on real matrices. -/
def frobInner (A B : Matrix n n ℝ) : ℝ :=
  trace (Aᵀ * B)

/-- Antisymmetric rigid-rotation (Weyl-gauge) channel. -/
noncomputable def dropRot (M : Matrix n n ℝ) : Matrix n n ℝ :=
  ((2 : ℝ)⁻¹) • (M - Mᵀ)

/-- Central Weyl volume (compressibility) channel. -/
noncomputable def dropVol (M : Matrix n n ℝ) : Matrix n n ℝ :=
  (trace M / (Fintype.card n : ℝ)) • (1 : Matrix n n ℝ)

/-- Traceless symmetric quadrupole-shear channel. -/
noncomputable def dropShear (M : Matrix n n ℝ) : Matrix n n ℝ :=
  ((2 : ℝ)⁻¹) • (M + Mᵀ) - dropVol M

/-- Exact three-channel reconstruction `M = dropRot M + dropShear M + dropVol M`. -/
theorem droplet_three_channel_decomp (M : Matrix n n ℝ) :
    dropRot M + dropShear M + dropVol M = M := by
  ext i j
  simp only [dropRot, dropShear, dropVol, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.transpose_apply, smul_eq_mul]
  ring

omit [DecidableEq n] in
/-- Rotation channel is Frobenius-orthogonal to any symmetric matrix. -/
theorem dropRot_ortho_sym {M S : Matrix n n ℝ} (hS : Sᵀ = S) :
    frobInner (dropRot M) S = 0 := by
  unfold frobInner dropRot
  have hT : ((2 : ℝ)⁻¹ • (M - Mᵀ))ᵀ = -((2 : ℝ)⁻¹ • (M - Mᵀ)) := by
    ext i j
    simp [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply]
    ring
  rw [hT, Matrix.neg_mul, Matrix.trace_neg]
  have hsym : trace ((((2 : ℝ)⁻¹) • (M - Mᵀ)) * S) =
      -trace ((((2 : ℝ)⁻¹) • (M - Mᵀ)) * S) := by
    calc trace ((((2 : ℝ)⁻¹) • (M - Mᵀ)) * S)
        = trace (((((2 : ℝ)⁻¹) • (M - Mᵀ)) * S)ᵀ) := (Matrix.trace_transpose _).symm
      _ = trace (Sᵀ * (((2 : ℝ)⁻¹) • (M - Mᵀ))ᵀ) := by rw [Matrix.transpose_mul]
      _ = trace (S * (-((2 : ℝ)⁻¹ • (M - Mᵀ)))) := by rw [hS, hT]
      _ = -trace ((((2 : ℝ)⁻¹) • (M - Mᵀ)) * S) := by
          rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
  linarith

/-- Traceless shear channel is traceless when `n` is nonempty. -/
theorem dropShear_trace_zero [Nonempty n] (M : Matrix n n ℝ) :
    trace (dropShear M) = 0 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  unfold dropShear dropVol
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_one]
  simp only [smul_eq_mul]
  rw [div_mul_cancel₀ _ hcard]
  ring

/-- Shear channel is Frobenius-orthogonal to the central Weyl volume channel. -/
theorem dropShear_ortho_dropVol [Nonempty n] (M : Matrix n n ℝ) :
    frobInner (dropShear M) (dropVol M) = 0 := by
  have hsym : (dropShear M)ᵀ = dropShear M := by
    ext i j
    simp [dropShear, dropVol, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, eq_comm]
    ring
  unfold frobInner dropVol
  rw [hsym, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, dropShear_trace_zero M]
  simp

/-- Incompressibility (`tr M = 0`) holds iff the central Weyl volume channel vanishes. -/
theorem incompressible_iff_dropVol_zero [Nonempty n] (M : Matrix n n ℝ) :
    trace M = 0 ↔ dropVol M = 0 := by
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · intro h
    simp [dropVol, h]
  · intro h
    have htr : trace (dropVol M) = 0 := by simp [h]
    unfold dropVol at htr
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] at htr
    have : trace M / (Fintype.card n : ℝ) * (Fintype.card n : ℝ) = trace M :=
      div_mul_cancel₀ _ hcard
    rw [this] at htr
    exact htr

end DropletSplit

/-! ## 5. Master Unified Bridge Theorem -/

/-- Master finite-dimensional bridge theorem bundling Peirce–Madelung chiral
`√Dirac` splitting, `(n₊, n₋)` birefringent dispersion, Maurer–Cartan zero-curvature
flatness, isospectral Lax flow, and orthogonal 3-channel droplet decomposition. -/
theorem chiral_birefringent_lax_madelung_grassmannian_bridge
    {R : Type*} [Ring R]
    {K : Type*} [CommRing K]
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (Np Nm Z P B F_inv d1F d2F : R) (hP : P * P = P)
    (kp km m : K)
    (M : Matrix n n ℝ) :
    (chiralSchrodingerPM Np Nm Z + chiralSchrodingerMP Np Nm Z =
        (2 : ℤ) • (viscCurv (Np - Nm) Z - bohmCurv (Np + Nm) Z)) ∧
    (chiralSchrodingerPM Np Nm Z - chiralSchrodingerMP Np Nm Z =
        (4 : ℤ) • lambOp Z (comm Np Nm)) ∧
    (det (birefDirac kp km m) = -(kp * km + m ^ 2)) ∧
    (((2 : K) • birefDirac kp km m - (kp - km) • (1 : Matrix (Fin 2) (Fin 2) K)) *
        ((2 : K) • birefDirac kp km m - (kp - km) • (1 : Matrix (Fin 2) (Fin 2) K)) =
        ((kp + km) ^ 2 + 4 * m ^ 2) • (1 : Matrix (Fin 2) (Fin 2) K)) ∧
    ((-(F_inv * d1F * (F_inv * d2F))) - (-(F_inv * d2F * (F_inv * d1F))) +
        comm (F_inv * d1F) (F_inv * d2F) = 0) ∧
    (P * comm B P * P = 0) ∧
    ((1 - P) * comm B P * (1 - P) = 0) ∧
    (dropRot M + dropShear M + dropVol M = M) ∧
    (trace (dropShear M) = 0) ∧
    (frobInner (dropShear M) (dropVol M) = 0) ∧
    (trace M = 0 ↔ dropVol M = 0) :=
  ⟨chiral_schrodinger_real_split Np Nm Z,
   chiral_schrodinger_imag_split Np Nm Z,
   birefDirac_det kp km m,
   birefDirac_shifted_sq kp km m,
   maurer_cartan_lax_zero_curvature F_inv d1F d2F,
   lax_tangent_off_diag_left hP,
   lax_tangent_off_diag_right hP,
   droplet_three_channel_decomp M,
   dropShear_trace_zero M,
   dropShear_ortho_dropVol M,
   incompressible_iff_dropVol_zero M⟩

end InfoGeometry.Physics.ChiralBirefringentLaxMadelungGrassmannianBridge
