/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic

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

/-- Two-component chiral Dirac–BdG matrix with mean-field shift `Σ₀`, velocity `v`,
momentum `k`, and birefringent mass coupling `m_biref`. -/
def chiralDiracBdGMatrix (sigma0 v k m_biref : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![sigma0 + v * k, m_biref;
     m_biref, sigma0 - v * k]

/-- Characteristic polynomial of the chiral Dirac–BdG matrix:
`det(E • 1 - H_BdG(k)) = (E - Σ₀)^2 - ((v * k)^2 + m_biref^2)`. -/
theorem birefringent_dirac_bdg_dispersion (E sigma0 v k m_biref : ℝ) :
    det (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) - chiralDiracBdGMatrix sigma0 v k m_biref) =
      (E - sigma0) ^ 2 - ((v * k) ^ 2 + m_biref ^ 2) := by
  rw [Matrix.det_fin_two]
  simp only [chiralDiracBdGMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul,
    ite_true, ite_false, mul_one, mul_zero]
  norm_num
  ring

/-- Birefringent index-split substitution `m_biref = (n₊ - n₋) / 2`. -/
theorem birefringent_index_split_dispersion (E sigma0 v k nPlus nMinus : ℝ) :
    det (E • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        chiralDiracBdGMatrix sigma0 v k ((nPlus - nMinus) / 2)) = 0 ↔
      (E - sigma0) ^ 2 = (v * k) ^ 2 + ((nPlus - nMinus) / 2) ^ 2 := by
  rw [birefringent_dirac_bdg_dispersion, sub_eq_zero]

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

/-- Lax tangent `Ṗ = [B, P]` preserves the idempotent manifold (`Ṗ * P + P * Ṗ = Ṗ`). -/
theorem lax_tangent_manifold_invariance {P B : R} (hP : P * P = P) :
    comm B P * P + P * comm B P = comm B P := by
  simp only [comm]
  calc (B * P - P * B) * P + P * (B * P - P * B)
      = B * (P * P) - (P * P) * B := by noncomm_ring
    _ = B * P - P * B := by rw [hP]

/-- Metriplectic double-bracket dissipation inequality on complex Hermitian matrices:
along `P_diss = -γ • [P, [P, H]]` (`γ ≥ 0`), `Re Tr(H * P_diss) = -γ * Re Tr([P, H]ᴴ * [P, H]) ≤ 0`. -/
theorem metriplectic_double_bracket_dissipation
    {n : Type*} [Fintype n] [DecidableEq n]
    (P H : Matrix n n ℂ) (hP : Pᴴ = P) (hH : Hᴴ = H)
    (γ : ℝ) (hγ : 0 ≤ γ) :
    let C := P * H - H * P
    let P_diss := (-(γ : ℂ)) • (P * C - C * P)
    (trace (H * P_diss)).re = -γ * (trace (Cᴴ * C)).re ∧
    (trace (H * P_diss)).re ≤ 0 := by
  intro C P_diss
  have hC_skew : Cᴴ = -C := by
    dsimp [C]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP, hH]
    abel
  have htr_id : trace (H * (P * C - C * P)) = trace (Cᴴ * C) := by
    have hcyc : trace (H * (P * C - C * P)) = trace ((H * P - P * H) * C) := by
      calc
        trace (H * (P * C - C * P)) = trace (H * (P * C)) - trace (H * (C * P)) := by
          rw [mul_sub, Matrix.trace_sub]
        _ = trace (H * P * C) - trace (P * H * C) := by
          congr 1
          · rw [Matrix.mul_assoc]
          · rw [Matrix.trace_mul_comm H (C * P), Matrix.mul_assoc,
              Matrix.trace_mul_comm C (P * H)]
        _ = trace ((H * P - P * H) * C) := by
          rw [sub_mul, Matrix.trace_sub]
    have hHP : H * P - P * H = -C := by dsimp [C]; abel
    rw [hcyc, hHP, hC_skew]
  have hre_eq : (trace (H * P_diss)).re = -γ * (trace (Cᴴ * C)).re := by
    dsimp [P_diss]
    rw [Matrix.mul_smul, Matrix.trace_smul, htr_id, smul_eq_mul]
    simp [Complex.mul_re]
  have hnorm_nonneg : 0 ≤ (trace (Cᴴ * C)).re := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    ring_nf
    positivity
  exact ⟨hre_eq, by rw [hre_eq]; nlinarith [hγ, hnorm_nonneg]⟩

/-- Cubic McWeeny polynomial purification step `P ↦ 3 P² - 2 P³`. -/
def mcweenyStep {R : Type*} [Ring R] (P : R) : R :=
  3 * (P * P) - 2 * (P * P * P)

/-- Quadratic McWeeny contraction law in any associative ring:
`(3 P² - 2 P³)² - (3 P² - 2 P³) = (P² - P)² (4 P² - 4 P - 3)`. -/
theorem mcweeny_quadratic_contraction {R : Type*} [Ring R] (P : R) :
    mcweenyStep P * mcweenyStep P - mcweenyStep P =
      (P * P - P) * (P * P - P) * (4 * (P * P) - 4 * P - 3) := by
  unfold mcweenyStep
  noncomm_ring

/-- Exact McWeeny trace/update defect factorization:
`(3 P² - 2 P³) - P = -(P² - P)(2 P - 1)`. -/
theorem mcweeny_defect_factorization {R : Type*} [Ring R] (P : R) :
    mcweenyStep P - P = -((P * P - P) * (2 * P - 1)) := by
  unfold mcweenyStep
  noncomm_ring

/-- Left unitarity of the Cayley double-bracket transform `U = L * (1 + α Ω)`
for skew-Hermitian `Ω` (`Ωᴴ = -Ω`), real `α`, and certified inverse `L` of `1 - α Ω`. -/
theorem cayley_unitary_left
    {n : Type*} [Fintype n] [DecidableEq n]
    (Ω L : Matrix n n ℂ) (α : ℝ)
    (hΩ : Ωᴴ = -Ω)
    (hLA : L * (1 - (α : ℂ) • Ω) = 1)
    (hAL : (1 - (α : ℂ) • Ω) * L = 1) :
    let U := L * (1 + (α : ℂ) • Ω)
    Uᴴ * U = 1 := by
  intro U
  set A : Matrix n n ℂ := 1 - (α : ℂ) • Ω
  set B : Matrix n n ℂ := 1 + (α : ℂ) • Ω
  have hA_conj : Aᴴ = B := by
    simp only [A, B, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hΩ, smul_neg,
      sub_neg_eq_add]
  have hB_conj : Bᴴ = A := by
    simp only [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hΩ, smul_neg,
      sub_eq_add_neg]
  have hLB : L * B = B * L := by
    have hAB : A * B = B * A := by
      simp only [A, B, sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one,
        Matrix.smul_mul, Matrix.mul_smul]
      abel
    calc L * B = L * B * (A * L) := by rw [hAL, mul_one]
      _ = L * (B * A) * L := by noncomm_ring
      _ = L * (A * B) * L := by rw [hAB]
      _ = (L * A) * B * L := by noncomm_ring
      _ = B * L := by rw [hLA, one_mul]
  have hL_conj_B : Lᴴ * B = 1 := by
    have h := congr_arg Matrix.conjTranspose hAL
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hA_conj] at h
    exact h
  have hB_L_conj : B * Lᴴ = 1 := by
    have h := congr_arg Matrix.conjTranspose hLA
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hA_conj] at h
    exact h
  calc Uᴴ * U
      = (Bᴴ * Lᴴ) * (L * B) := by simp only [U, B, Matrix.conjTranspose_mul]
    _ = A * Lᴴ * (B * L) := by rw [hB_conj, hLB]
    _ = A * (Lᴴ * B) * L := by noncomm_ring
    _ = A * L := by rw [hL_conj_B, mul_one]
    _ = 1 := hAL

/-- Right unitarity of the Cayley double-bracket transform `U = L * (1 + α Ω)`. -/
theorem cayley_unitary_right
    {n : Type*} [Fintype n] [DecidableEq n]
    (Ω L : Matrix n n ℂ) (α : ℝ)
    (hΩ : Ωᴴ = -Ω)
    (hLA : L * (1 - (α : ℂ) • Ω) = 1) :
    let U := L * (1 + (α : ℂ) • Ω)
    U * Uᴴ = 1 := by
  intro U
  set A : Matrix n n ℂ := 1 - (α : ℂ) • Ω
  set B : Matrix n n ℂ := 1 + (α : ℂ) • Ω
  have hA_conj : Aᴴ = B := by
    simp only [A, B, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hΩ, smul_neg,
      sub_neg_eq_add]
  have hB_conj : Bᴴ = A := by
    simp only [A, B, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hΩ, smul_neg,
      sub_eq_add_neg]
  have hB_L_conj : B * Lᴴ = 1 := by
    have h := congr_arg Matrix.conjTranspose hLA
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one, hA_conj] at h
    exact h
  have hBA : B * A = A * B := by
    simp only [A, B, sub_mul, add_mul, mul_add, mul_sub, one_mul, mul_one,
      Matrix.smul_mul, Matrix.mul_smul]
    abel
  calc U * Uᴴ
      = (L * B) * (Bᴴ * Lᴴ) := by simp only [U, B, Matrix.conjTranspose_mul]
    _ = L * (B * A) * Lᴴ := by rw [hB_conj]; noncomm_ring
    _ = L * (A * B) * Lᴴ := by rw [hBA]
    _ = (L * A) * (B * Lᴴ) := by noncomm_ring
    _ = 1 := by rw [hLA, hB_L_conj, mul_one]

/-- Exact Grassmannian preservation of Cayley double-bracket transport `P ↦ U P Uᴴ`:
unitarity (`Uᴴ U = U Uᴴ = 1`), idempotency preservation, and trace preservation. -/
theorem cayley_double_bracket_preserves_grassmannian
    {n : Type*} [Fintype n] [DecidableEq n]
    (P Ω L : Matrix n n ℂ) (α : ℝ)
    (hP : P * P = P)
    (hΩ : Ωᴴ = -Ω)
    (hLA : L * (1 - (α : ℂ) • Ω) = 1)
    (hAL : (1 - (α : ℂ) • Ω) * L = 1) :
    let U := L * (1 + (α : ℂ) • Ω)
    Uᴴ * U = 1 ∧
    U * Uᴴ = 1 ∧
    (U * P * Uᴴ) * (U * P * Uᴴ) = U * P * Uᴴ ∧
    trace (U * P * Uᴴ) = trace P := by
  intro U
  have hL : Uᴴ * U = 1 := cayley_unitary_left Ω L α hΩ hLA hAL
  have hR : U * Uᴴ = 1 := cayley_unitary_right Ω L α hΩ hLA
  exact ⟨hL, hR, lax_transport_preserves_idempotent hP hL, lax_transport_preserves_trace P U Uᴴ hL⟩

/-- Quadratic Newton–Schulz matrix-inversion contraction in any associative ring:
`1 - M * (X * (2 - M * X)) = (1 - M * X) * (1 - M * X)`. -/
theorem newton_schulz_quadratic_contraction {R : Type*} [Ring R] (M X : R) :
    1 - M * (X * (2 - M * X)) = (1 - M * X) * (1 - M * X) := by
  noncomm_ring

/-- Horizon-free unit-circle compactification of the Cayley map on the imaginary axis:
for every real `λ`, `1 - iλ ≠ 0` and `normSq ((1 + iλ) / (1 - iλ)) = 1`. -/
theorem cayley_imaginary_axis_unit_circle (lam : ℝ) :
    (1 - (lam : ℂ) * Complex.I) ≠ 0 ∧
    Complex.normSq ((1 + (lam : ℂ) * Complex.I) / (1 - (lam : ℂ) * Complex.I)) = 1 := by
  have hden_ns : Complex.normSq (1 - (lam : ℂ) * Complex.I) = 1 + lam ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hnum_ns : Complex.normSq (1 + (lam : ℂ) * Complex.I) = 1 + lam ^ 2 := by
    simp [Complex.normSq_apply]
    ring
  have hpos : 0 < 1 + lam ^ 2 := by positivity
  have hne : (1 - (lam : ℂ) * Complex.I) ≠ 0 := by
    intro h0
    have : Complex.normSq (1 - (lam : ℂ) * Complex.I) = 0 := by simp [h0]
    linarith
  refine ⟨hne, ?_⟩
  rw [map_div₀, hnum_ns, hden_ns, div_self (ne_of_gt hpos)]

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

/-- Division-free Arnold–SDiff skew rotation `Ω_rot(X) = |n| • (X - Xᵀ)`. -/
def dropletSkewRotation (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (Fintype.card n : ℝ) • (X - Xᵀ)

/-- Division-free traceless quadrupole shear `Σ_shear(X) = |n| • (X + Xᵀ) - (2 * Tr X) • 1`. -/
def dropletQuadrupoleShear (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (Fintype.card n : ℝ) • (X + Xᵀ) - (2 * trace X) • (1 : Matrix n n ℝ)

/-- Weyl conformal volume dilation `Δ_weyl(X) = (2 * Tr X) • 1`. -/
def dropletWeylDilation (X : Matrix n n ℝ) : Matrix n n ℝ :=
  (2 * trace X) • (1 : Matrix n n ℝ)

/-- Division-free incompressible droplet characterization over `Matrix n n ℝ`. -/
theorem incompressible_droplet_characterization [Nonempty n] (X : Matrix n n ℝ) :
    dropletSkewRotation X + dropletQuadrupoleShear X + dropletWeylDilation X =
      (2 * (Fintype.card n : ℝ)) • X ∧
    (dropletSkewRotation X)ᵀ = -dropletSkewRotation X ∧
    trace (dropletQuadrupoleShear X) = 0 ∧
    (dropletWeylDilation X = 0 ↔ trace X = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold dropletSkewRotation dropletQuadrupoleShear dropletWeylDilation
    ext i j
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply]
    ring
  · unfold dropletSkewRotation
    rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose]
    ext i j
    simp [Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply]
    ring
  · unfold dropletQuadrupoleShear
    rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose,
      Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul]
    ring
  · unfold dropletWeylDilation
    constructor
    · intro h0
      have htr := congr_arg trace h0
      rw [Matrix.trace_smul, Matrix.trace_zero, Matrix.trace_one, smul_eq_mul] at htr
      have hcard_ne : (Fintype.card n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have h2 : (2 : ℝ) ≠ 0 := by norm_num
      exact (mul_eq_zero.mp ((mul_eq_zero.mp htr).resolve_right hcard_ne)).resolve_left h2
    · intro htr0
      rw [htr0, mul_zero, zero_smul]

end DropletSplit

/-! ## 5. Strutinsky Shell-Plus-Droplet Peirce `(P, Q)` Trace Decomposition -/

section StrutinskyPeirceSplit

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]

private lemma peirce_pq_zero {P : Matrix n n K} (hP : P * P = P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP, sub_self]

private lemma peirce_qp_zero {P : Matrix n n K} (hP : P * P = P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP, sub_self]

private lemma peirce_q_idem {P : Matrix n n K} (hP : P * P = P) : (1 - P) * (1 - P) = 1 - P := by
  rw [mul_sub, mul_one, sub_mul, one_mul, hP, sub_self, sub_zero]

/-- Off-diagonal Peirce block `P * H * (1 - P)` is traceless. -/
theorem peirce_offdiag_trace_zero_pq {P : Matrix n n K} (hP : P * P = P) (H : Matrix n n K) :
    trace (P * H * (1 - P)) = 0 := by
  rw [Matrix.trace_mul_comm (P * H) (1 - P), ← Matrix.mul_assoc, peirce_qp_zero hP,
    Matrix.zero_mul, Matrix.trace_zero]

/-- Off-diagonal Peirce block `(1 - P) * H * P` is traceless. -/
theorem peirce_offdiag_trace_zero_qp {P : Matrix n n K} (hP : P * P = P) (H : Matrix n n K) :
    trace ((1 - P) * H * P) = 0 := by
  rw [Matrix.trace_mul_comm ((1 - P) * H) P, ← Matrix.mul_assoc, peirce_pq_zero hP,
    Matrix.zero_mul, Matrix.trace_zero]

/-- Exact Peirce bulk-cavity trace split: `tr(H) = tr(PHP) + tr(QHQ)`. -/
theorem peirce_trace_bulk_cavity_split {P : Matrix n n K} (hP : P * P = P) (H : Matrix n n K) :
    trace H = trace (P * H * P) + trace ((1 - P) * H * (1 - P)) := by
  have hdecomp : H = P * H * P + P * H * (1 - P) + (1 - P) * H * P + (1 - P) * H * (1 - P) := by
    noncomm_ring
  calc trace H
      = trace (P * H * P + P * H * (1 - P) + (1 - P) * H * P + (1 - P) * H * (1 - P)) :=
          congr_arg trace hdecomp
    _ = trace (P * H * P) + trace (P * H * (1 - P)) +
          trace ((1 - P) * H * P) + trace ((1 - P) * H * (1 - P)) := by
          simp only [Matrix.trace_add]
    _ = trace (P * H * P) + trace ((1 - P) * H * (1 - P)) := by
          rw [peirce_offdiag_trace_zero_pq hP H, peirce_offdiag_trace_zero_qp hP H]
          ring

/-- Exact Strutinsky–Peirce energy decomposition into macroscopic bulk, shell/cavity,
and off-diagonal pairing blocks:
`tr(ρ H) = tr((PρP)(PHP)) + tr((QρQ)(QHQ)) + tr((PρQ)(QHP) + (QρP)(PHQ))`. -/
theorem strutinsky_peirce_energy_decomp {P : Matrix n n K} (hP : P * P = P)
    (ρ H : Matrix n n K) :
    trace (ρ * H) =
      trace ((P * ρ * P) * (P * H * P)) +
      trace (((1 - P) * ρ * (1 - P)) * ((1 - P) * H * (1 - P))) +
      trace ((P * ρ * (1 - P)) * ((1 - P) * H * P) +
             ((1 - P) * ρ * P) * (P * H * (1 - P))) := by
  have hρ : ρ = (P + (1 - P)) * ρ * (P + (1 - P)) := by simp
  have hsplit : ρ * H = ρ * (P * H * P) + ρ * (P * H * (1 - P)) +
      ρ * ((1 - P) * H * P) + ρ * ((1 - P) * H * (1 - P)) := by
    noncomm_ring
  have h1 : trace (ρ * (P * H * P)) = trace ((P * ρ * P) * (P * H * P)) := by
    calc trace (ρ * (P * H * P))
        = trace (P * (ρ * (P * H * P))) := by
            rw [Matrix.trace_mul_comm ρ (P * H * P)]
            calc trace (P * H * P * ρ)
                = trace ((P * H) * (P * ρ)) := by noncomm_ring
              _ = trace ((P * H * P) * (P * ρ)) := by
                  rw [show P * H * P * (P * ρ) = P * H * (P * P) * ρ by noncomm_ring, hP]
                  noncomm_ring
              _ = trace (P * (ρ * (P * H * P))) := by
                  rw [Matrix.trace_mul_comm (P * H * P) (P * ρ)]
                  congr 1; noncomm_ring
      _ = trace ((P * ρ * P) * (P * H * P)) := by
            congr 1
            calc P * (ρ * (P * H * P))
                = (P * ρ * P) * H * P := by noncomm_ring
              _ = (P * ρ * (P * P)) * H * P := by rw [hP]
              _ = (P * ρ * P) * (P * H * P) := by noncomm_ring
  have hQ : (1 - P) * (1 - P) = 1 - P := peirce_q_idem hP
  have h4 : trace (ρ * ((1 - P) * H * (1 - P))) =
      trace (((1 - P) * ρ * (1 - P)) * ((1 - P) * H * (1 - P))) := by
    calc trace (ρ * ((1 - P) * H * (1 - P)))
        = trace ((1 - P) * H * (1 - P) * ρ) := Matrix.trace_mul_comm _ _
      _ = trace (((1 - P) * H * (1 - P)) * ((1 - P) * ρ)) := by
          congr 1
          calc (1 - P) * H * (1 - P) * ρ
              = (1 - P) * H * ((1 - P) * (1 - P)) * ρ := by rw [hQ]
            _ = (1 - P) * H * (1 - P) * ((1 - P) * ρ) := by noncomm_ring
      _ = trace (((1 - P) * ρ) * ((1 - P) * H * (1 - P))) := Matrix.trace_mul_comm _ _
      _ = trace (((1 - P) * ρ * (1 - P)) * ((1 - P) * H * (1 - P))) := by
          congr 1
          calc (1 - P) * ρ * ((1 - P) * H * (1 - P))
              = (1 - P) * ρ * ((1 - P) * (1 - P)) * H * (1 - P) := by rw [hQ]; noncomm_ring
            _ = (1 - P) * ρ * (1 - P) * ((1 - P) * H * (1 - P)) := by noncomm_ring
  have h2 : trace (ρ * ((1 - P) * H * P)) = trace ((P * ρ * (1 - P)) * ((1 - P) * H * P)) := by
    calc trace (ρ * ((1 - P) * H * P))
        = trace ((1 - P) * H * P * ρ) := Matrix.trace_mul_comm _ _
      _ = trace (((1 - P) * H * P) * (P * ρ)) := by
          congr 1
          calc (1 - P) * H * P * ρ
              = (1 - P) * H * (P * P) * ρ := by rw [hP]
            _ = (1 - P) * H * P * (P * ρ) := by noncomm_ring
      _ = trace ((P * ρ) * ((1 - P) * H * P)) := Matrix.trace_mul_comm _ _
      _ = trace ((P * ρ * (1 - P)) * ((1 - P) * H * P)) := by
          congr 1
          calc P * ρ * ((1 - P) * H * P)
              = P * ρ * ((1 - P) * (1 - P)) * H * P := by rw [hQ]; noncomm_ring
            _ = P * ρ * (1 - P) * ((1 - P) * H * P) := by noncomm_ring
  have h3 : trace (ρ * (P * H * (1 - P))) = trace (((1 - P) * ρ * P) * (P * H * (1 - P))) := by
    calc trace (ρ * (P * H * (1 - P)))
        = trace (P * H * (1 - P) * ρ) := Matrix.trace_mul_comm _ _
      _ = trace ((P * H * (1 - P)) * ((1 - P) * ρ)) := by
          congr 1
          calc P * H * (1 - P) * ρ
              = P * H * ((1 - P) * (1 - P)) * ρ := by rw [hQ]
            _ = P * H * (1 - P) * ((1 - P) * ρ) := by noncomm_ring
      _ = trace (((1 - P) * ρ) * (P * H * (1 - P))) := Matrix.trace_mul_comm _ _
      _ = trace (((1 - P) * ρ * P) * (P * H * (1 - P))) := by
          congr 1
          calc (1 - P) * ρ * (P * H * (1 - P))
              = (1 - P) * ρ * (P * P) * H * (1 - P) := by rw [hP]; noncomm_ring
            _ = (1 - P) * ρ * P * (P * H * (1 - P)) := by noncomm_ring
  rw [hsplit]
  simp only [Matrix.trace_add]
  rw [h1, h2, h3, h4]
  ring

/-- When `[P, ρ] = 0` (normal/unpaired state), off-diagonal pairing energy vanishes identically. -/
theorem strutinsky_normal_state_zero_pairing {P : Matrix n n K} (hP : P * P = P)
    (ρ H : Matrix n n K) (hcomm : P * ρ = ρ * P) :
    trace (ρ * H) =
      trace ((P * ρ * P) * (P * H * P)) +
      trace (((1 - P) * ρ * (1 - P)) * ((1 - P) * H * (1 - P))) := by
  have hρpq : P * ρ * (1 - P) = 0 := by
    rw [hcomm, Matrix.mul_assoc, peirce_pq_zero hP, Matrix.mul_zero]
  have hρqp : (1 - P) * ρ * P = 0 := by
    rw [Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc, peirce_qp_zero hP, Matrix.zero_mul]
  rw [strutinsky_peirce_energy_decomp hP ρ H, hρpq, hρqp,
    Matrix.zero_mul, Matrix.zero_mul, add_zero, Matrix.trace_zero, add_zero]

/-- Second-order Strutinsky stationarity: expanding `ρ = ρ̃ + δρ`, `H = H̃ + δH`,
when the first-order variation vanishes (`tr(δρ H̃) + tr(ρ̃ δH) = 0`), only the
second-order residual `tr(δρ δH)` survives. -/
theorem strutinsky_second_order_stationarity
    (ρ_smooth δρ H_smooth δH : Matrix n n K)
    (hfirst : trace (δρ * H_smooth) + trace (ρ_smooth * δH) = 0) :
    trace ((ρ_smooth + δρ) * (H_smooth + δH)) =
      trace (ρ_smooth * H_smooth) + trace (δρ * δH) := by
  calc trace ((ρ_smooth + δρ) * (H_smooth + δH))
      = trace (ρ_smooth * H_smooth) + trace (ρ_smooth * δH) +
          trace (δρ * H_smooth) + trace (δρ * δH) := by
          rw [add_mul, mul_add, mul_add]
          simp only [Matrix.trace_add]
          ring
    _ = trace (ρ_smooth * H_smooth) + (trace (δρ * H_smooth) + trace (ρ_smooth * δH)) +
          trace (δρ * δH) := by ring
    _ = trace (ρ_smooth * H_smooth) + trace (δρ * δH) := by rw [hfirst, add_zero]

/-- Weyl volume-shift invariance of incompressible Strutinsky shell corrections:
when `dropletWeylDilation (ρ - ρ_smooth) = 0` (i.e. `tr(ρ - ρ_smooth) = 0`), shifting
`H ↦ H + c • 1` leaves `tr((ρ - ρ_smooth) * H)` strictly invariant. -/
theorem strutinsky_shell_weyl_invariant_of_incompressible [Nonempty n]
    (ρ ρ_smooth H : Matrix n n ℝ)
    (hincomp : dropletWeylDilation (ρ - ρ_smooth) = 0) (c : ℝ) :
    trace ((ρ - ρ_smooth) * (H + c • (1 : Matrix n n ℝ))) =
      trace ((ρ - ρ_smooth) * H) := by
  have htr0 : trace (ρ - ρ_smooth) = 0 :=
    (incompressible_droplet_characterization (ρ - ρ_smooth)).2.2.2.mp hincomp
  rw [mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul,
    htr0, smul_eq_mul, mul_zero, add_zero]

end StrutinskyPeirceSplit

/-! ## 6. Master Unified Bridge Theorem -/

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
