/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.ModularFormsWikiComplementBridge

set_option autoImplicit false

/-!
# Noncommutative Operator Modular Forms, Cayley–Logit Slice, Hopf-Cyclic $\mathcal{H}_1$, & Covolume Flows

This module formalizes the exact algebraic, matrix-analytic, and differential-operator identities
for "modular forms on noncommutative operators", directly honoring the noncommutative obstructions:

1. **Operator Upper Half-Plane, $J$-Unitary Congruence vs. Siegel Transpose Differential:**
   * Defines `opIm Z := (2 * Complex.I)⁻¹ • (Z - Zᴴ)` on `M_n(ℂ)` and proves `opIm_hermitian`.
   * Proves `sesquilinear_congruence_opIm`: under a `J`-unitary block matrix `γ = [[A, B], [C, D]]`
     (`Aᴴ C = Cᴴ A`, `Bᴴ D = Dᴴ B`, `Aᴴ D - Cᴴ B = 1`),
     `opIm ((A Z + B) (C Z + D)⁻¹) = ((C Z + D)⁻¹)ᴴ * opIm Z * (C Z + D)⁻¹`.
   * Proves `siegel_transpose_left_factor`: for real symplectic `IsRealSymplecticBlock A B C D`
     acting on symmetric `Zᵀ = Z`, `(C Z + D)ᵀ * (A - ((A Z + B)(C Z + D)⁻¹) C) = 1`, cleanly
     separating **holomorphic transpose (`ᵀ`)** from **sesquilinear adjoint (`ᴴ`)**.
   * Exhibits an explicit `1 × 1` counterexample (`adjoint_vs_transpose_scalar_counterexample`) and
     a concrete non-commuting `2 × 2` left-vs.-right quotient witness
     (`left_right_quotient_ne_witness`).
2. **Operator Cayley Transform, Modular $S$-Inversion Flip, & Real-Cayley Logit Relation:**
   * Defines `opCayley Z := (Z - i I) (Z + i I)⁻¹` and proves exact congruence positivity
     `1 - (opCayley Z)ᴴ * opCayley Z = 4 • (((Z + i I)⁻¹)ᴴ * opIm Z * (Z + i I)⁻¹)`.
   * Proves modular `S`-inversion (`Z ↦ -Z⁻¹`) conjugates to the sign flip `opCayley (-Z⁻¹) = -opCayley Z`.
   * Proves the real Cayley-effect identity `P (1 - P)⁻¹ = (1 + X) (1 - X)⁻¹` for `X = 2 P - 1`.
3. **Modular Differentiation Anomaly, Ramanujan–Serre Derivative, Connes–Moscovici `[Y, X] = +X`,
   & Associative Zagier Rankin–Cohen Brackets:**
   * Proves `modular_deriv_anomaly`: `f'(γ z) = (c z + d)^{k+2} f'(z) + k c (c z + d)^{k+1} f(z)`
     for any `SL(2, ℝ)` weight-`k` automorphic map `f`, plus `serreDeriv_covariant`.
   * Constructs weight-graded linear operators `cmY, cmX : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ)` obeying
     `cmY ∘ₗ cmX - cmX ∘ₗ cmY = cmX` (`[Y, X] = +X`, refuting `[X, Y] = +X`).
   * Formalizes binomial-normalized Zagier Rankin–Cohen brackets `rc0, rc1, rc2` on 2-jets,
     proving `rc1` antisymmetry, `rc2` symmetry, weight-`(k + l + 2)` modular anomaly
     cancellation, and exact `ℏ¹` and `ℏ²` associativity (`rc1_assoc_order1`, `rc2_assoc_order2`).
4. **Punctured Zagier Quantum Modular 1-Cocycle & $\mathrm{GL}_1/\mathrm{GL}_2$ Determinant Flow:**
   * Proves `zagierSlashCocycle_cocycle` (the algebraic right-slash 1-coboundary identity away
     from poles `c₂ x + d₂ ≠ 0`, `c₁₂ x + d₁₂ ≠ 0`) alongside `unslashed_difference_not_cocycle`.
   * Proves group-homomorphism and norm-isometry laws for `gl2DetFlow t` (`(det g)^{it}`), a
     kinematical 1-parameter covolume-determinant character flow on `GL₂⁺(ℚ)`, together with the
     finite Dirichlet-divisor convolution separating `ζ(β)` from `ζ(β) ζ(β - 1)`.

### Honest Scope & Open Closure Debt
* Finite matrices `M_n(ℂ)` always admit a global determinant and automatic two-sided invertibility;
  infinite-dimensional `Sp_res(H)` / Fredholm determinants (`I + L¹`), Kac–Peterson central
  extensions, Riesz–Dunford functional calculus `f(Z) = ∑ a_n e^{2π i n Z / h}` on uniformly
  dissipative `Im Z ≥ ε I`, Rieffel Morita equivalences `A_θ ~ A_{γθ}`, rational `C₂`-cofinite
  Zhu VOA torus traces, real-analytic continuation of Zagier quantum modular cocycles onto
  `ℝ \ {-d/c}`, and state-anchored Tomita–Takesaki KMS flows / `β ∈ {1, 2}` phase transitions on
  the Connes–Marcolli commensurability groupoid `𝒜₂` remain open closure debt.
-/

noncomputable section

namespace InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge

open Complex Matrix UpperHalfPlane
open InfoGeometry.Canonical.ModularFormsWikiComplementBridge
open scoped BigOperators MatrixGroups

/-! ## 1. Operator Imaginary Part, `J`-Unitary Congruence vs. Siegel Transpose Differential -/

/-- Hermitian imaginary part `Im(Z) = (2i)⁻¹ (Z - Zᴴ)` on `M_n(ℂ)`. -/
def opIm {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (2 * Complex.I)⁻¹ • (Z - Zᴴ)

theorem opIm_hermitian {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) :
    (opIm Z)ᴴ = opIm Z := by
  dsimp [opIm]
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
  have hstar : star ((2 * Complex.I)⁻¹) = -((2 * Complex.I)⁻¹) := by
    simp
  rw [hstar, _root_.neg_smul, ← smul_neg, neg_sub]

/-- `J`-unitary block condition `γᴴ J γ = J` for `J = [[0, I], [-I, 0]]` on `M_n(ℂ)`. -/
def IsJUnitaryBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᴴ * C = Cᴴ * A ∧ Bᴴ * D = Dᴴ * B ∧ Aᴴ * D - Cᴴ * B = 1

/-- Dual `J`-unitary block condition `γ J γᴴ = J` (equivalent in finite dimensions, independent
surjectivity axiom in infinite dimensions). -/
def IsDualJUnitaryBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  A * Bᴴ = B * Aᴴ ∧ C * Dᴴ = D * Cᴴ ∧ A * Dᴴ - B * Cᴴ = 1

/-- Real-analytic / bilinear symplectic block condition `γᵀ J γ = J` for Siegel symmetry. -/
def IsRealSymplecticBlock {n : ℕ} (A B C D : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  Aᵀ * C = Cᵀ * A ∧ Bᵀ * D = Dᵀ * B ∧ Aᵀ * D - Cᵀ * B = 1

/-- Exact two-sided sesquilinear congruence for the operator imaginary part under a `J`-unitary
fractional linear map `Z ↦ (A Z + B)(C Z + D)⁻¹`. -/
theorem sesquilinear_congruence_opIm {n : ℕ} {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hJ : IsJUnitaryBlock A B C D) (hinv : IsUnit (C * Z + D)) :
    opIm ((A * Z + B) * (C * Z + D)⁻¹) =
      ((C * Z + D)⁻¹)ᴴ * opIm Z * (C * Z + D)⁻¹ := by
  let W : Matrix (Fin n) (Fin n) ℂ := C * Z + D
  let Winv : Matrix (Fin n) (Fin n) ℂ := W⁻¹
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hinv
  have hLW : Winv * W = 1 := Matrix.nonsing_inv_mul W hdet
  have hRW : W * Winv = 1 := Matrix.mul_nonsing_inv W hdet
  have hLWH : Winvᴴ * Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hRW, Matrix.conjTranspose_one]
  have hRWH : Wᴴ * Winvᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hLW, Matrix.conjTranspose_one]
  have hDA : Dᴴ * A - Bᴴ * C = 1 := by
    have ht := congrArg Matrix.conjTranspose hJ.2.2
    simpa [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul] using ht
  have hmid : Wᴴ * (A * Z + B) - (A * Z + B)ᴴ * W = Z - Zᴴ := by
    have hAC : Cᴴ * A = Aᴴ * C := hJ.1.symm
    have hBD : Dᴴ * B = Bᴴ * D := hJ.2.1.symm
    calc
      Wᴴ * (A * Z + B) - (A * Z + B)ᴴ * W
          = Zᴴ * (Cᴴ * A - Aᴴ * C) * Z + Zᴴ * (Cᴴ * B - Aᴴ * D) +
              (Dᴴ * A - Bᴴ * C) * Z + (Dᴴ * B - Bᴴ * D) := by
            simp only [W, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_mul, mul_add,
              sub_mul, mul_sub, Matrix.mul_assoc]
            abel
      _ = Zᴴ * (0 : Matrix (Fin n) (Fin n) ℂ) * Z + Zᴴ * (-1 : Matrix (Fin n) (Fin n) ℂ) +
            (1 : Matrix (Fin n) (Fin n) ℂ) * Z + (0 : Matrix (Fin n) (Fin n) ℂ) := by
          rw [hAC, sub_self, hBD, sub_self, hDA]
          have hneg : Cᴴ * B - Aᴴ * D = -1 := by
            rw [← hJ.2.2]
            abel
          rw [hneg]
      _ = Z - Zᴴ := by
          simp [sub_eq_add_neg, add_comm]
  have hconj : (A * Z + B) * Winv - ((A * Z + B) * Winv)ᴴ = Winvᴴ * (Z - Zᴴ) * Winv := by
    rw [Matrix.conjTranspose_mul, ← hmid]
    calc
      (A * Z + B) * Winv - Winvᴴ * (A * Z + B)ᴴ
          = (Winvᴴ * Wᴴ) * ((A * Z + B) * Winv) - Winvᴴ * ((A * Z + B)ᴴ * (W * Winv)) := by
            rw [hLWH, Matrix.one_mul, hRW, Matrix.mul_one]
      _ = Winvᴴ * (Wᴴ * (A * Z + B) - (A * Z + B)ᴴ * W) * Winv := by
            simp only [mul_sub, sub_mul, Matrix.mul_assoc]
  dsimp [opIm]
  change (2 * Complex.I)⁻¹ • ((A * Z + B) * Winv - ((A * Z + B) * Winv)ᴴ) =
      Winvᴴ * ((2 * Complex.I)⁻¹ • (Z - Zᴴ)) * Winv
  rw [hconj]
  simp only [smul_mul_assoc, mul_smul_comm]

/-- Holomorphic Siegel left-factor transpose identity on symmetric `Zᵀ = Z`:
`(C Z + D)ᵀ * (A - ((A Z + B)(C Z + D)⁻¹) C) = 1`. -/
theorem siegel_transpose_left_factor {n : ℕ} {A B C D Z : Matrix (Fin n) (Fin n) ℂ}
    (hS : IsRealSymplecticBlock A B C D) (hZ : Zᵀ = Z) (hinv : IsUnit (C * Z + D)) :
    (C * Z + D)ᵀ * (A - (A * Z + B) * (C * Z + D)⁻¹ * C) = 1 := by
  let W : Matrix (Fin n) (Fin n) ℂ := C * Z + D
  let Winv : Matrix (Fin n) (Fin n) ℂ := W⁻¹
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hinv
  have hRW : W * Winv = 1 := Matrix.mul_nonsing_inv W hdet
  have hDA : Dᵀ * A - Bᵀ * C = 1 := by
    have ht := congrArg Matrix.transpose hS.2.2
    simpa [Matrix.transpose_sub, Matrix.transpose_mul] using ht
  have hsymm : Wᵀ * (A * Z + B) = (A * Z + B)ᵀ * W := by
    have hAC : Cᵀ * A = Aᵀ * C := hS.1.symm
    have hBD : Dᵀ * B = Bᵀ * D := hS.2.1.symm
    have hdiff : Wᵀ * (A * Z + B) - (A * Z + B)ᵀ * W = 0 := by
      calc
        Wᵀ * (A * Z + B) - (A * Z + B)ᵀ * W
            = Z * (Cᵀ * A - Aᵀ * C) * Z + Z * (Cᵀ * B - Aᵀ * D) +
                (Dᵀ * A - Bᵀ * C) * Z + (Dᵀ * B - Bᵀ * D) := by
              simp only [W, Matrix.transpose_add, Matrix.transpose_mul, hZ, add_mul, mul_add,
                sub_mul, mul_sub, Matrix.mul_assoc]
              abel
        _ = Z * 0 * Z + Z * (-1) + 1 * Z + 0 := by
            rw [hAC, sub_self, hBD, sub_self, hDA]
            have hneg : Cᵀ * B - Aᵀ * D = -1 := by rw [← hS.2.2]; abel
            rw [hneg]
        _ = 0 := by simp
    exact sub_eq_zero.mp hdiff
  have hswap : Wᵀ * ((A * Z + B) * Winv) = (A * Z + B)ᵀ := by
    calc
      Wᵀ * ((A * Z + B) * Winv) = (Wᵀ * (A * Z + B)) * Winv := by rw [Matrix.mul_assoc]
      _ = ((A * Z + B)ᵀ * W) * Winv := by rw [hsymm]
      _ = (A * Z + B)ᵀ * (W * Winv) := by rw [Matrix.mul_assoc]
      _ = (A * Z + B)ᵀ := by rw [hRW, Matrix.mul_one]
  calc
    Wᵀ * (A - (A * Z + B) * Winv * C)
        = Wᵀ * A - (Wᵀ * ((A * Z + B) * Winv)) * C := by
          simp only [mul_sub, Matrix.mul_assoc]
    _ = (Z * Cᵀ + Dᵀ) * A - (Z * Aᵀ + Bᵀ) * C := by
          rw [hswap]
          simp [W, Matrix.transpose_add, Matrix.transpose_mul, hZ]
    _ = Z * (Cᵀ * A - Aᵀ * C) + (Dᵀ * A - Bᵀ * C) := by
          simp only [add_mul, mul_sub, Matrix.mul_assoc]
          abel
    _ = 1 := by
          rw [hS.1.symm, sub_self, mul_zero, zero_add, hDA]

/-- Scalar `1 × 1` counterexample proving holomorphic transpose `(cz+d)^{-2}` differs from
sesquilinear adjoint `(cz+d)^{-*}(cz+d)^{-1}` at `cz + d = i`. -/
theorem adjoint_vs_transpose_scalar_counterexample :
    star (Complex.I⁻¹) * Complex.I⁻¹ ≠ (Complex.I ^ 2)⁻¹ := by
  rw [Complex.star_def, Complex.conj_inv, Complex.conj_I, Complex.I_sq]
  intro h
  have h1 : Complex.I⁻¹ * (-Complex.I)⁻¹ = (1 : ℂ) := by
    have hi : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hi]
    exact Complex.I_sq.symm
  have h2 : (-Complex.I)⁻¹ * Complex.I⁻¹ = (1 : ℂ) := by
    rw [mul_comm]
    exact h1
  rw [h2] at h
  norm_num at h

/-- Explicit `2 × 2` witness proving right-quotient and left-quotient Möbius fractions diverge on
non-commuting matrices. -/
theorem left_right_quotient_ne_witness :
    ∃ A B C D Z : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit (C * Z + D) ∧ (A * Z + B) * (C * Z + D)⁻¹ ≠ (C * Z + D)⁻¹ * (A * Z + B) := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := 0
  let C : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 2]
  let D : Matrix (Fin 2) (Fin 2) ℂ := 0
  let Z : Matrix (Fin 2) (Fin 2) ℂ := 1
  refine ⟨A, B, C, D, Z, ?_, ?_⟩
  · have hdet : (C * Z + D).det ≠ 0 := by
      simp [C, Z, D, Matrix.det_fin_two]
    exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  · have hCZD : C * Z + D = !![(1 : ℂ), 0; 0, 2] := by
      simp [C, Z, D]
    have hinv : (C * Z + D)⁻¹ = !![(1 : ℂ), 0; 0, (2 : ℂ)⁻¹] := by
      rw [hCZD]
      refine Matrix.inv_eq_right_inv ?_
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply]
    intro heq
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) heq
    rw [hinv] at h01
    norm_num [A, B, Z, Matrix.mul_apply] at h01

/-! ## 2. Operator Cayley Transform, Modular `S`-Inversion Flip, & Real-Cayley Logit Slice -/

/-- Operator Cayley transform `C(Z) = (Z - i I) (Z + i I)⁻¹` mapping `Im(Z) ≻ 0` into `I - Wᴴ W ≻ 0`. -/
def opCayley {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Z - Complex.I • 1) * (Z + Complex.I • 1)⁻¹

/-- Exact two-sided congruence identity `1 - C(Z)ᴴ C(Z) = 4 (Z + i I)⁻ᴴ Im(Z) (Z + i I)⁻¹`. -/
theorem opCayley_congruence_positivity {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (hinv : IsUnit (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    1 - (opCayley Z)ᴴ * opCayley Z =
      (4 : ℂ) • (((Z + Complex.I • 1)⁻¹)ᴴ * opIm Z * (Z + Complex.I • 1)⁻¹) := by
  let W : Matrix (Fin n) (Fin n) ℂ := Z + Complex.I • 1
  let V : Matrix (Fin n) (Fin n) ℂ := Z - Complex.I • 1
  let Winv : Matrix (Fin n) (Fin n) ℂ := W⁻¹
  have hdet : IsUnit W.det := (Matrix.isUnit_iff_isUnit_det W).mp hinv
  have hLW : Winv * W = 1 := Matrix.nonsing_inv_mul W hdet
  have hRW : W * Winv = 1 := Matrix.mul_nonsing_inv W hdet
  have hLWH : Winvᴴ * Wᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hRW, Matrix.conjTranspose_one]
  have hWH : Wᴴ = Zᴴ - Complex.I • 1 := by
    simp [W, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, sub_eq_add_neg]
  have hVH : Vᴴ = Zᴴ + Complex.I • 1 := by
    simp [V, Matrix.conjTranspose_smul]
  have hid : 1 - (opCayley Z)ᴴ * opCayley Z = Winvᴴ * (Wᴴ * W - Vᴴ * V) * Winv := by
    dsimp [opCayley]
    change 1 - (V * Winv)ᴴ * (V * Winv) = Winvᴴ * (Wᴴ * W - Vᴴ * V) * Winv
    rw [Matrix.conjTranspose_mul]
    calc
      1 - Winvᴴ * Vᴴ * (V * Winv)
          = Winvᴴ * (Wᴴ * W) * Winv - Winvᴴ * (Vᴴ * V) * Winv := by
            have h1 : Winvᴴ * (Wᴴ * W) * Winv = 1 := by
              calc
                Winvᴴ * (Wᴴ * W) * Winv = (Winvᴴ * Wᴴ) * (W * Winv) := by
                  simp only [Matrix.mul_assoc]
                _ = 1 * 1 := by rw [hLWH, hRW]
                _ = 1 := Matrix.mul_one 1
            rw [h1]
            simp only [Matrix.mul_assoc]
      _ = Winvᴴ * (Wᴴ * W - Vᴴ * V) * Winv := by
          simp only [mul_sub, sub_mul, Matrix.mul_assoc]
  rw [hid]
  have hmid : Wᴴ * W - Vᴴ * V = (4 : ℂ) • opIm Z := by
    dsimp [opIm]
    rw [smul_smul]
    have hcoeff : (4 : ℂ) * (2 * Complex.I)⁻¹ = -2 * Complex.I := by
      have hi : Complex.I ≠ 0 := Complex.I_ne_zero
      field_simp [hi]
      rw [Complex.I_sq]
      ring
    rw [hcoeff, hWH, hVH]
    simp only [W, V, sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_add, smul_smul]
    rw [show Complex.I * Complex.I = -1 by rw [← pow_two, Complex.I_sq]]
    module
  rw [hmid]
  simp only [smul_mul_assoc, mul_smul_comm]
  rfl

/-- Exact modular `S`-inversion (`Z ↦ -Z⁻¹`) conjugation under operator Cayley transform:
`C(-Z⁻¹) = -C(Z)`. -/
theorem opCayley_S_inversion_flip {n : ℕ} (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : IsUnit Z)
    (hZp : IsUnit (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)))
    (hZinvp : IsUnit (-Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    opCayley (-Z⁻¹) = -opCayley Z := by
  have hdZ : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  have hdZp : IsUnit (Z + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hZp
  have hdZinvp : IsUnit (-Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hZinvp
  have hLZ : Z⁻¹ * Z = 1 := Matrix.nonsing_inv_mul Z hdZ
  have hRZ : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv Z hdZ
  have hRZp : (Z + Complex.I • 1) * (Z + Complex.I • 1)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hdZp
  have hnum : -Z⁻¹ - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (-Complex.I : ℂ) • (Z - Complex.I • 1) * Z⁻¹ := by
    symm
    calc
      (-Complex.I : ℂ) • (Z - Complex.I • 1) * Z⁻¹
          = ((-Complex.I : ℂ) • Z + (Complex.I * Complex.I : ℂ) • 1) * Z⁻¹ := by
            congr 1
            rw [smul_sub, smul_smul]
            module
      _ = ((-Complex.I : ℂ) • Z - 1) * Z⁻¹ := by
            rw [show Complex.I * Complex.I = -1 by rw [← pow_two, Complex.I_sq], neg_one_smul,
              sub_eq_add_neg]
      _ = (-Complex.I : ℂ) • (Z * Z⁻¹) - Z⁻¹ := by
            simp only [sub_mul, smul_mul_assoc, Matrix.one_mul]
      _ = -Z⁻¹ - Complex.I • 1 := by
            rw [hRZ, sub_eq_add_neg, add_comm]
            simp [sub_eq_add_neg]
  have hden : -Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ) =
      (Complex.I • (Z + Complex.I • 1)) * Z⁻¹ := by
    symm
    calc
      (Complex.I • (Z + Complex.I • 1)) * Z⁻¹
          = (Complex.I • Z - 1) * Z⁻¹ := by
            simp only [smul_add, smul_smul, show Complex.I * Complex.I = -1 by
              rw [← pow_two, Complex.I_sq], neg_one_smul, sub_eq_add_neg]
      _ = Complex.I • (Z * Z⁻¹) - Z⁻¹ := by simp only [sub_mul, smul_mul_assoc, Matrix.one_mul]
      _ = -Z⁻¹ + Complex.I • 1 := by rw [hRZ]; abel
  have hinv_den : (-Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (-Complex.I : ℂ) • (Z * (Z + Complex.I • 1)⁻¹) := by
    have hprod : (-Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
        ((-Complex.I : ℂ) • (Z * (Z + Complex.I • 1)⁻¹)) = 1 := by
      calc
        (-Z⁻¹ + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) *
            ((-Complex.I : ℂ) • (Z * (Z + Complex.I • 1)⁻¹))
            = ((-Complex.I : ℂ) * Complex.I) •
                (((Z + Complex.I • 1) * Z⁻¹) * (Z * (Z + Complex.I • 1)⁻¹)) := by
              rw [hden]
              simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
        _ = (1 : ℂ) • ((Z + Complex.I • 1) * (Z⁻¹ * Z) * (Z + Complex.I • 1)⁻¹) := by
            rw [show (-Complex.I : ℂ) * Complex.I = 1 by linear_combination -Complex.I_sq]
            simp only [Matrix.mul_assoc]
        _ = 1 := by rw [one_smul, hLZ, Matrix.mul_one, hRZp]
    exact Matrix.inv_eq_right_inv hprod
  dsimp [opCayley]
  rw [hnum, hinv_den]
  calc
    (-Complex.I : ℂ) • (Z - Complex.I • 1) * Z⁻¹ *
        ((-Complex.I : ℂ) • (Z * (Z + Complex.I • 1)⁻¹))
        = ((-Complex.I : ℂ) * (-Complex.I : ℂ)) •
            ((Z - Complex.I • 1) * (Z⁻¹ * Z) * (Z + Complex.I • 1)⁻¹) := by
          simp only [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.mul_assoc]
    _ = (-1 : ℂ) • ((Z - Complex.I • 1) * (Z + Complex.I • 1)⁻¹) := by
        rw [show (-Complex.I : ℂ) * (-Complex.I : ℂ) = -1 by
          linear_combination Complex.I_sq, hLZ, Matrix.mul_one]
    _ = -((Z - Complex.I • 1) * (Z + Complex.I • 1)⁻¹) := neg_one_smul ℂ _

/-- Operator real-Cayley logit bridge: setting `X = 2 P - 1`, `P (1 - P)⁻¹ = (1 + X) (1 - X)⁻¹`. -/
theorem realCayley_effect_eq {n : ℕ} (P : Matrix (Fin n) (Fin n) ℂ)
    (h1P : IsUnit (1 - P)) :
    let X := (2 : ℂ) • P - 1
    P * (1 - P)⁻¹ = (1 + X) * (1 - X)⁻¹ := by
  intro X
  have hdet1P : IsUnit (1 - P).det := (Matrix.isUnit_iff_isUnit_det _).mp h1P
  have hinvX : (1 - X) * ((2⁻¹ : ℂ) • (1 - P)⁻¹) = 1 := by
    have h1X : 1 - X = (2 : ℂ) • (1 - P) := by
      dsimp [X]
      module
    rw [h1X, smul_mul_assoc, mul_smul_comm, smul_smul,
      show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul, Matrix.mul_nonsing_inv _ hdet1P]
  have hXinv : (1 - X)⁻¹ = (2⁻¹ : ℂ) • (1 - P)⁻¹ := Matrix.inv_eq_right_inv hinvX
  have h1pX : 1 + X = (2 : ℂ) • P := by
    dsimp [X]
    rw [two_smul]
    abel
  rw [hXinv, h1pX, smul_mul_assoc, mul_smul_comm, smul_smul,
    show (2 : ℂ) * 2⁻¹ = 1 by norm_num, one_smul]

/-! ## 3. Differentiation Anomaly, Ramanujan–Serre Derivative, `[Y, X] = X`, & Rankin–Cohen -/

/-- Exact weight-`k` differentiation anomaly under `γ : SL(2, ℝ)`:
`f'(γ z) = (c z + d)^{k+2} f'(z) + k c (c z + d)^{k+1} f(z)`. -/
theorem modular_deriv_anomaly (γ : SL(2, ℝ)) (k : ℤ) (z : ℍ)
    (f : ℂ → ℂ) (f' fγ' : ℂ)
    (hmod : ∀ w : ℍ, f (moebiusC γ w) = ((γ 1 0 : ℂ) * w + γ 1 1) ^ k * f w)
    (hf : HasDerivAt f f' z)
    (hfγ : HasDerivAt f fγ' (moebiusC γ z)) :
    fγ' = ((γ 1 0 : ℂ) * z + γ 1 1) ^ (k + 2) * f' +
      (k : ℂ) * (γ 1 0 : ℂ) * ((γ 1 0 : ℂ) * z + γ 1 1) ^ (k + 1) * f z := by
  let j : ℂ := (γ 1 0 : ℂ) * z + γ 1 1
  let c : ℂ := γ 1 0
  have hj : j ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
    simpa [j, UpperHalfPlane.denom] using h
  have hmoeb : HasDerivAt (moebiusC γ) (j ^ (-2 : ℤ)) z := moebiusC_hasDerivAt γ z
  have hcomp : HasDerivAt (fun w : ℂ => f (moebiusC γ w)) (fγ' * j ^ (-2 : ℤ)) z :=
    hfγ.comp (z : ℂ) hmoeb
  have hlin : HasDerivAt (fun w : ℂ => (γ 1 0 : ℂ) * w + γ 1 1) c z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul c).add_const (γ 1 1 : ℂ)
  have hj_pow : HasDerivAt (fun w : ℂ => ((γ 1 0 : ℂ) * w + γ 1 1) ^ k)
      ((k : ℂ) * j ^ (k - 1) * c) z := by
    change HasDerivAt ((fun x : ℂ => x ^ k) ∘ fun w : ℂ => (γ 1 0 : ℂ) * w + γ 1 1)
      (((k : ℂ) * j ^ (k - 1)) * c) z
    exact (hasDerivAt_zpow k j (Or.inl hj)).comp (z : ℂ) hlin
  have hrhs : HasDerivAt (fun w : ℂ => ((γ 1 0 : ℂ) * w + γ 1 1) ^ k * f w)
      (((k : ℂ) * j ^ (k - 1) * c) * f z + j ^ k * f') z :=
    hj_pow.mul hf
  have hopen : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hev : (fun w : ℂ => f (moebiusC γ w)) =ᶠ[nhds (z : ℂ)]
      (fun w : ℂ => ((γ 1 0 : ℂ) * w + γ 1 1) ^ k * f w) := by
    filter_upwards [hopen.mem_nhds z.im_pos] with w hw
    exact hmod ⟨w, hw⟩
  have hderiv_eq := (hcomp.congr_of_eventuallyEq hev.symm).unique hrhs
  have hmul := congrArg (· * j ^ (2 : ℤ)) hderiv_eq.symm
  have hj2 : j ^ (-2 : ℤ) * j ^ (2 : ℤ) = 1 := by
    rw [← zpow_add₀ hj, neg_add_cancel, zpow_zero]
  rw [mul_assoc fγ' (j ^ (-2 : ℤ)) (j ^ (2 : ℤ)), hj2, mul_one] at hmul
  change fγ' = j ^ (k + 2) * f' + (k : ℂ) * c * j ^ (k + 1) * f z
  rw [← hmul, add_mul]
  have hjk2 : j ^ k * j ^ (2 : ℤ) = j ^ (k + 2) := by
    rw [← zpow_add₀ hj]
  have hjk1 : j ^ (k - 1) * j ^ (2 : ℤ) = j ^ (k + 1) := by
    rw [← zpow_add₀ hj]; congr 1; ring
  linear_combination f' * hjk2 + (k : ℂ) * c * f z * hjk1

/-- Exact cancellation of the modular derivative anomaly via the Ramanujan–Serre covariant
derivative `∂_k f = f' - (k / 12) E₂ f` when `E₂(γ z) = j² E₂(z) + 12 c j` and `j ≠ 0`. -/
theorem serreDeriv_covariant (k : ℤ) {j : ℂ} (hj : j ≠ 0) (c f f' E2 : ℂ) :
    (j ^ (k + 2) * f' + (k : ℂ) * c * j ^ (k + 1) * f) -
        ((k : ℂ) / 12) * (j ^ (2 : ℤ) * E2 + 12 * c * j) * (j ^ k * f) =
      j ^ (k + 2) * (f' - ((k : ℂ) / 12) * E2 * f) := by
  have hjk : j ^ (k + 1) = j * j ^ k := by
    rw [← zpow_one_add₀ hj, add_comm]
  have hjk2 : j ^ (k + 2) = j ^ (2 : ℤ) * j ^ k := by
    rw [← zpow_add₀ hj, add_comm]
  rw [hjk2, hjk]
  ring

/-- Weight-grading operator `cmY` and shift operator `cmX` modeling the Lie relation `[Y, X] = X`
in the Connes–Moscovici Hopf algebra `ℋ₁`. -/
def cmY : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun a n := (n : ℂ) * a n
  map_add' a b := by ext n; simp; ring
  map_smul' c a := by ext n; simp; ring

def cmX : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun a n := if n = 0 then 0 else a (n - 1)
  map_add' a b := by
    ext n
    by_cases h : n = 0 <;> simp [h]
  map_smul' c a := by
    ext n
    by_cases h : n = 0 <;> simp [h]

/-- Exact Connes–Moscovici commutator sign `[Y, X] = +X` (and `[X, Y] ≠ +X`). -/
theorem connesMoscovici_Y_X_comm :
    cmY ∘ₗ cmX - cmX ∘ₗ cmY = cmX ∧
    cmX ∘ₗ cmY - cmY ∘ₗ cmX ≠ cmX := by
  have hcomm : cmY ∘ₗ cmX - cmX ∘ₗ cmY = cmX := by
    ext a n
    cases n with
    | zero => simp [cmY, cmX]
    | succ m =>
      simp [LinearMap.sub_apply, cmY, cmX]
      ring
  refine ⟨hcomm, ?_⟩
  intro hbad
  let a : ℕ → ℂ := fun _ => 1
  have h1 := congrFun (congrArg (fun f : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) => f a) hbad) 1
  have h2 := congrFun (congrArg (fun f : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) => f a) hcomm) 1
  have hv : (cmX ∘ₗ cmY - cmY ∘ₗ cmX) a 1 = -(cmY ∘ₗ cmX - cmX ∘ₗ cmY) a 1 := by
    simp [LinearMap.sub_apply]
  rw [hv, h2] at h1
  simp [cmX, a] at h1
  norm_num at h1

/-- 2-jet `(f, f', f'')` with weight `k` for Rankin–Cohen differential algebra checks. -/
def Jet2 : Type := ℂ × ℂ × ℂ

def Jet2.val (j : Jet2) : ℂ := j.1
def Jet2.d1 (j : Jet2) : ℂ := j.2.1
def Jet2.d2 (j : Jet2) : ℂ := j.2.2

def jetMul (f g : Jet2) : Jet2 :=
  ⟨f.val * g.val, f.d1 * g.val + f.val * g.d1,
    f.d2 * g.val + 2 * f.d1 * g.d1 + f.val * g.d2⟩

/-- Zagier binomial-normalized 0th, 1st, and 2nd Rankin–Cohen brackets `[f, g]_n`. -/
def rc1 (k l : ℂ) (f g : Jet2) : ℂ :=
  k * f.val * g.d1 - l * f.d1 * g.val

def rc2 (k l : ℂ) (f g : Jet2) : ℂ :=
  (k * (k + 1) / 2) * f.val * g.d2 - (k + 1) * (l + 1) * f.d1 * g.d1 +
    (l * (l + 1) / 2) * f.d2 * g.val

theorem rc1_antisymm (k l : ℂ) (f g : Jet2) :
    rc1 k l f g = -rc1 l k g f := by
  dsimp [rc1]; ring

theorem rc2_symm (k l : ℂ) (f g : Jet2) :
    rc2 k l f g = rc2 l k g f := by
  dsimp [rc2]; ring

/-- Modular covariance of `[f, g]_1`: all anomalous derivative terms cancel identically for
integer weights `k, l : ℤ` and nonzero automorphy factor `j ≠ 0`. -/
theorem rc1_anomaly_cancel (k l : ℤ) (c j f0 f1 g0 g1 : ℂ) (hj : j ≠ 0) :
    (k : ℂ) * (j ^ k * f0) * (j ^ (l + 2) * g1 + (l : ℂ) * c * j ^ (l + 1) * g0) -
      (l : ℂ) * (j ^ (k + 2) * f1 + (k : ℂ) * c * j ^ (k + 1) * f0) * (j ^ l * g0) =
    j ^ (k + l + 2) * ((k : ℂ) * f0 * g1 - (l : ℂ) * f1 * g0) := by
  have h1 : j ^ k * j ^ (l + 2) = j ^ (k + l + 2) := by
    rw [← zpow_add₀ hj]; congr 1; ring
  have h2 : j ^ k * j ^ (l + 1) = j ^ (k + l + 1) := by
    rw [← zpow_add₀ hj]; congr 1; ring
  have h3 : j ^ (k + 2) * j ^ l = j ^ (k + l + 2) := by
    rw [← zpow_add₀ hj]; congr 1; ring
  have h4 : j ^ (k + 1) * j ^ l = j ^ (k + l + 1) := by
    rw [← zpow_add₀ hj]; congr 1; ring
  linear_combination
    (k : ℂ) * f0 * g1 * h1 +
    (k : ℂ) * (l : ℂ) * c * f0 * g0 * h2 -
    (l : ℂ) * f1 * g0 * h3 -
    (l : ℂ) * (k : ℂ) * c * f0 * g0 * h4

/-- 1st-derivative lift of `[f, g]_1` on 2-jets for nested Rankin–Cohen composition. -/
def rc1Jet (k l : ℂ) (f g : Jet2) : Jet2 :=
  ⟨rc1 k l f g,
    (k - l) * f.d1 * g.d1 + k * f.val * g.d2 - l * f.d2 * g.val,
    0⟩

/-- Order-`ℏ¹` associativity of the Zagier binomial-normalized Rankin–Cohen deformation product:
`[f g, h]_1 + [f, g]_1 h = [f, g h]_1 + f [g, h]_1`. -/
theorem rc1_assoc_order1 (k l m : ℂ) (f g h : Jet2) :
    rc1 (k + l) m (jetMul f g) h + rc1 k l f g * h.val =
      rc1 k (l + m) f (jetMul g h) + f.val * rc1 l m g h := by
  dsimp [rc1, jetMul, Jet2.val, Jet2.d1, Jet2.d2]
  ring

/-- Order-`ℏ²` associativity of the Zagier binomial-normalized Rankin–Cohen deformation product:
`[f g, h]_2 + [[f, g]_1, h]_1 + [f, g]_2 h = [f, g h]_2 + [f, [g, h]_1]_1 + f [g, h]_2`. -/
theorem rc2_assoc_order2 (k l m : ℂ) (f g h : Jet2) :
    rc2 (k + l) m (jetMul f g) h +
        rc1 (k + l + 2) m (rc1Jet k l f g) h +
        rc2 k l f g * h.val =
      rc2 k (l + m) f (jetMul g h) +
        rc1 k (l + m + 2) f (rc1Jet l m g h) +
        f.val * rc2 l m g h := by
  dsimp [rc2, rc1, rc1Jet, jetMul, Jet2.val, Jet2.d1, Jet2.d2]
  ring

/-! ## 4. Punctured Zagier Quantum Modular 1-Cocycle & `GL₁` / `GL₂` Determinant Flow -/

/-- Right weight-`k` Möbius slash action `(f |_k γ)(x) = (c x + d)^{-k} f(γ x)` on `ℂ`. -/
def zagierSlash (k : ℤ) (f : ℂ → ℂ) (γ : SL(2, ℝ)) (x : ℂ) : ℂ :=
  ((γ 1 0 : ℂ) * x + γ 1 1) ^ (-k) * f (moebiusC γ x)

/-- Punctured cocycle `h_γ(x) = f(x) - (f |_k γ)(x)` on `ℂ`; real-analytic continuation onto
`ℝ \ {-d/c}` for Zagier quantum modular forms remains open closure debt. -/
def zagierSlashCocycle (k : ℤ) (f : ℂ → ℂ) (γ : SL(2, ℝ)) (x : ℂ) : ℂ :=
  f x - zagierSlash k f γ x

/-- Composition law for the Möbius denominator `(c₁₂ x + d₁₂) = (c₁ (γ₂ x) + d₁)(c₂ x + d₂)`. -/
theorem moebiusC_denom_mul (γ₁ γ₂ : SL(2, ℝ)) (x : ℂ)
    (h₂ : (γ₂ 1 0 : ℂ) * x + γ₂ 1 1 ≠ 0) :
    ((γ₁ * γ₂) 1 0 : ℂ) * x + (γ₁ * γ₂) 1 1 =
      ((γ₁ 1 0 : ℂ) * moebiusC γ₂ x + γ₁ 1 1) * ((γ₂ 1 0 : ℂ) * x + γ₂ 1 1) := by
  dsimp [moebiusC]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp [h₂]
  ring

/-- Composition law for Möbius transformations away from poles. -/
theorem moebiusC_mul (γ₁ γ₂ : SL(2, ℝ)) (x : ℂ)
    (h₂ : (γ₂ 1 0 : ℂ) * x + γ₂ 1 1 ≠ 0)
    (h₁₂ : ((γ₁ * γ₂) 1 0 : ℂ) * x + (γ₁ * γ₂) 1 1 ≠ 0) :
    moebiusC (γ₁ * γ₂) x = moebiusC γ₁ (moebiusC γ₂ x) := by
  have hden := moebiusC_denom_mul γ₁ γ₂ x h₂
  have hden1 : (γ₁ 1 0 : ℂ) * moebiusC γ₂ x + γ₁ 1 1 ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hden
    exact h₁₂ hden
  dsimp [moebiusC] at hden1 ⊢
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp [h₂, hden1]
  ring

/-- Right-slash action homomorphism `f |_k (γ₁ * γ₂) = (f |_k γ₁) |_k γ₂` away from poles. -/
theorem zagierSlash_mul (k : ℤ) (f : ℂ → ℂ) (γ₁ γ₂ : SL(2, ℝ)) (x : ℂ)
    (h₂ : (γ₂ 1 0 : ℂ) * x + γ₂ 1 1 ≠ 0)
    (h₁₂ : ((γ₁ * γ₂) 1 0 : ℂ) * x + (γ₁ * γ₂) 1 1 ≠ 0) :
    zagierSlash k f (γ₁ * γ₂) x = zagierSlash k (zagierSlash k f γ₁) γ₂ x := by
  unfold zagierSlash
  rw [moebiusC_mul γ₁ γ₂ x h₂ h₁₂, moebiusC_denom_mul γ₁ γ₂ x h₂, mul_zpow]
  ring

/-- Exact algebraic 1-coboundary identity `h_{γ₁ γ₂}(x) = h_{γ₂}(x) + (h_{γ₁} |_k γ₂)(x)` away from
poles; true Zagier quantum modularity requires additionally real-analyticity on `ℝ \ {-d/c}`. -/
theorem zagierSlashCocycle_cocycle (k : ℤ) (f : ℂ → ℂ) (γ₁ γ₂ : SL(2, ℝ)) (x : ℂ)
    (h₂ : (γ₂ 1 0 : ℂ) * x + γ₂ 1 1 ≠ 0)
    (h₁₂ : ((γ₁ * γ₂) 1 0 : ℂ) * x + (γ₁ * γ₂) 1 1 ≠ 0) :
    zagierSlashCocycle k f (γ₁ * γ₂) x =
      zagierSlashCocycle k f γ₂ x + zagierSlash k (zagierSlashCocycle k f γ₁) γ₂ x := by
  dsimp [zagierSlashCocycle]
  rw [zagierSlash_mul k f γ₁ γ₂ x h₂ h₁₂]
  dsimp [zagierSlash, zagierSlashCocycle]
  ring

/-- Explicit refutation of unslashed cocycle composition: for `k = 2`, `f ≡ 1`, `γ = S`, `x = 2`,
`h_{S^2}(2) = 0 ≠ -9/4 = h_S(2) + h_S(-1/2)`. -/
theorem unslashed_difference_not_cocycle :
    let γ : SL(2, ℝ) := ModularGroup.S.map (Int.castRingHom ℝ)
    let f : ℂ → ℂ := fun _ => 1
    zagierSlashCocycle 2 f (γ * γ) 2 ≠
      zagierSlashCocycle 2 f γ 2 + zagierSlashCocycle 2 f γ (moebiusC γ 2) := by
  intro γ f heq
  have hmat : (γ : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
    ext i j
    change ((ModularGroup.S.1 i j : ℤ) : ℝ) = _
    fin_cases i <;> fin_cases j <;> norm_num [ModularGroup.S]
  have hS00 : (γ 0 0 : ℂ) = 0 := by rw [hmat]; norm_num
  have hS01 : (γ 0 1 : ℂ) = -1 := by rw [hmat]; norm_num
  have hS10 : (γ 1 0 : ℂ) = 1 := by rw [hmat]; norm_num
  have hS11 : (γ 1 1 : ℂ) = 0 := by rw [hmat]; norm_num
  have hS2 : γ * γ = (-1 : SL(2, ℝ)) := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two, hmat,
      Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one, Matrix.neg_apply,
      Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have hLHS : zagierSlashCocycle 2 f (γ * γ) 2 = 0 := by
    rw [hS2]
    dsimp [zagierSlashCocycle, zagierSlash, f]
    norm_num
  have hmoeb2 : moebiusC γ 2 = -(2 : ℂ)⁻¹ := by
    dsimp [moebiusC]
    rw [hS00, hS01, hS10, hS11]
    norm_num
  have hRHS1 : zagierSlashCocycle 2 f γ 2 = 1 - (2 : ℂ) ^ (-2 : ℤ) := by
    dsimp [zagierSlashCocycle, zagierSlash, f]
    rw [hS10, hS11]
    norm_num
  have hRHS2 : zagierSlashCocycle 2 f γ (moebiusC γ 2) = 1 - (-(2 : ℂ)⁻¹) ^ (-2 : ℤ) := by
    rw [hmoeb2]
    dsimp [zagierSlashCocycle, zagierSlash, f]
    rw [hS10, hS11]
    norm_num
  rw [hLHS, hRHS1, hRHS2] at heq
  norm_num at heq

/-- Positive-determinant rational matrices `GL₂⁺(ℚ)`. -/
@[reducible] def GL2PosQ := { g : Matrix (Fin 2) (Fin 2) ℚ // 0 < g.det }

/-- Kinematical 1-parameter covolume-determinant character flow `(det g)^{it}` on `GL₂⁺(ℚ)`.
State-anchored Tomita–Takesaki KMS flows on the Connes–Marcolli groupoid `𝒜₂` remain open closure
debt. -/
def gl2DetFlow (t : ℝ) (f : GL2PosQ → ℂ) (g : GL2PosQ) : ℂ :=
  ((g.1.det : ℝ) : ℂ) ^ (Complex.I * t) * f g

theorem gl2DetFlow_zero (f : GL2PosQ → ℂ) (g : GL2PosQ) :
    gl2DetFlow 0 f g = f g := by
  simp [gl2DetFlow]

theorem gl2DetFlow_add (t₁ t₂ : ℝ) (f : GL2PosQ → ℂ) (g : GL2PosQ) :
    gl2DetFlow (t₁ + t₂) f g = gl2DetFlow t₁ (gl2DetFlow t₂ f) g := by
  let d : ℝ := g.1.det
  have hd_pos : 0 < d := Rat.cast_pos.mpr g.2
  have hne : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd_pos.ne'
  change (d : ℂ) ^ (Complex.I * ((t₁ + t₂ : ℝ) : ℂ)) * f g =
    (d : ℂ) ^ (Complex.I * (t₁ : ℂ)) * ((d : ℂ) ^ (Complex.I * (t₂ : ℂ)) * f g)
  rw [show Complex.I * ((t₁ + t₂ : ℝ) : ℂ) =
      Complex.I * (t₁ : ℂ) + Complex.I * (t₂ : ℂ) by push_cast; ring]
  rw [Complex.cpow_add _ _ hne, mul_assoc]

theorem gl2DetFlow_norm_eq (t : ℝ) (f : GL2PosQ → ℂ) (g : GL2PosQ) :
    ‖gl2DetFlow t f g‖ = ‖f g‖ := by
  let d : ℝ := g.1.det
  have hd_pos : 0 < d := Rat.cast_pos.mpr g.2
  change ‖(d : ℂ) ^ (Complex.I * (t : ℂ)) * f g‖ = ‖f g‖
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hd_pos]
  have hre : (Complex.I * (t : ℂ)).re = 0 := by simp
  rw [hre, Real.rpow_zero, one_mul]

/-- Finite Dirichlet-divisor factorization separating `GL₁` (`ζ(β)`) from `GL₂` (`ζ(β) ζ(β - 1)`):
`∑_{d ∣ n} d^{1 - β} (n / d)^{-β} = (∑_{d ∣ n} d) n^{-β}`. Analytic convergence thresholds `β > 1`
and `β > 2` and the two-transition KMS phase diagram remain open closure debt. -/
theorem dirichlet_divisor_sum_convolution (n : ℕ) (hn : 0 < n) (β : ℂ) :
    ∑ d ∈ n.divisors, (d : ℂ) ^ (1 - β) * ((n / d : ℕ) : ℂ) ^ (-β) =
      (∑ d ∈ n.divisors, (d : ℂ)) * (n : ℂ) ^ (-β) := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd hn)
  have hdC : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
  rw [sub_eq_add_neg, Complex.cpow_add 1 (-β) hdC, Complex.cpow_one, mul_assoc,
    ← Complex.natCast_mul_natCast_cpow]
  have hmul : (d : ℂ) * ((n / d : ℕ) : ℂ) = (n : ℂ) := by
    exact_mod_cast Nat.mul_div_cancel' hd_dvd
  rw [hmul]

private def omfMatA : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0

private def omfMatB : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

theorem omfMat_noncomm : omfMatA * omfMatB ≠ omfMatB * omfMatA := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [omfMatA, omfMatB, Matrix.mul_apply] at h01

theorem omfMatQ_noncomm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply] at h01

theorem omfMatR_noncomm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℝ, a * b ≠ b * a := by
  refine ⟨Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else 0,
    Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0, ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply] at h01

end InfoGeometry.Canonical.OperatorModularFormsNoncommutativeBridge
