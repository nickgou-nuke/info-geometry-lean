/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.Drazin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

set_option autoImplicit false

/-!
# Majorana Equator, Zitterbewegung, Witt Polarization & Drazin Bridge

Formalizes in native Mathlib + `InfoGeometry.Canonical.Drazin`:
1. **Section A:** Ring-theoretic Drazin uniqueness (Drazin 1958) over an arbitrary
   associative `[Ring R]` with no inner product or involution.
2. **Section B:** Witt polarization and two-sheeted maximal isotropic decomposition
   `V = W ⊕ W*`, grade-0 charge involution, grade-`±2` off-diagonal bridge,
   concrete `ℝ` and `ℂ` realizations, and 1D identification with `zitterOp ε Δ`.
3. **Section C:** Parametric `2 × 2` symplectic BdG/Dirac Zitterbewegung family
   `zitterOp ε Δ = !![ε, Δ; -Δ, -ε]` across all three regimes:
   - Elliptic (`ε² < Δ²`) trigonometric symplectic flow,
   - Hyperbolic (`Δ² < ε²`) real spectrum and eigenvectors,
   - Parabolic horizon / Goldstone collision (`ε = ±Δ ≠ 0`) with `M² = 0`, `M ≠ 0`,
     `IsDrazinInverse M 0 2`, explicit Goldstone null vector `q` and conjugate
     Thouless–Valatin shear partner `u` with nonzero symplectic pairing `ω(q, u) ≠ 0`.
4. **Section D:** Dirac velocity Zitterbewegung commutator `H α + α H = 2 p`,
   `[H, α] = 2 (p - α H)` in `[Ring R]`, Heisenberg bracket in `[Algebra ℂ A]`,
   and concrete `2 × 2` complex Dirac `HasDerivAt` witness.
5. **Section E:** Anderson pseudospin Bloch sphere `‖n‖² = 1`, exact equator
   equivalence `‖u‖ = ‖v‖ ↔ ‖v/u‖ = 1 ↔ n_z = 0`, Goldstone `U(1)` equivariance,
   and Andreev / Majorana self-conjugacy + CAR Clifford identities.
6. **Section F:** Cayley transform from the upper half-plane to the unit disk /
   Shilov equator (`1 - ‖z‖² = 4 w.im / ‖w + I‖²`) and elliptic rotation vs.
   parabolic Möbius shear `![w, 1] ↦ ![w + t, 1]` fixing only `![1, 0]`.
-/

noncomputable section

namespace InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge

open scoped Matrix Matrix.Norms.Operator
open Matrix
open InfoGeometry.Canonical.Drazin

/-! ## Closed Non-Commutativity Witnesses (Trap T16) -/

section NoncommWitnesses

/-- Closed non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem mat2R_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Closed non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem mat2C_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A := by
  refine ⟨!![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

end NoncommWitnesses

/-! ## Section A: Ring-Theoretic Drazin Uniqueness (Drazin 1958) -/

section RingDrazinUniqueness

/-- Bridge from the left-multiplied Drazin power axiom `x * a^(k+1) = a^k`
to `InfoGeometry.Canonical.Drazin.IsDrazinInverse a x k` in any associative `[Ring R]`. -/
theorem isDrazinInverse_of_left_power {R : Type*} [Ring R] {a x : R} {k : ℕ}
    (hcomm : a * x = x * a) (hidem : x * a * x = x)
    (hpow : x * a ^ (k + 1) = a ^ k) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse a x k := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk hcomm hidem ?_
  have hc : Commute a x := hcomm
  rw [(hc.pow_left (k + 1)).eq]
  exact hpow

/-- Ring-theoretic Drazin uniqueness (Drazin 1958) over any associative `[Ring R]`,
requiring neither an inner product nor an involution. -/
theorem drazin_unique_of_ring_axioms {R : Type*} [Ring R] {a x y : R} {k m : ℕ}
    (hax : a * x = x * a) (hxax : x * a * x = x) (hxpow : x * a ^ (k + 1) = a ^ k)
    (hay : a * y = y * a) (hyay : y * a * y = y) (hypow : y * a ^ (m + 1) = a ^ m) :
    x = y :=
  InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique_of_indices
    (isDrazinInverse_of_left_power hax hxax hxpow)
    (isDrazinInverse_of_left_power hay hyay hypow)

end RingDrazinUniqueness

/-! ## Section B: Witt Polarization & Two-Sheeted Decomposition `V = W ⊕ W*` -/

section WittPolarization

/-- A submodule `S` is isotropic for a bilinear form `ω` if `ω` vanishes identically on `S`. -/
def IsIsotropic {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (ω : LinearMap.BilinForm 𝕜 V) (S : Submodule 𝕜 V) : Prop :=
  ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → ω x y = 0

/-- A submodule `S` is maximal isotropic for `ω` if it is isotropic and admits no
strictly larger isotropic submodule. -/
def IsMaximalIsotropic {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (ω : LinearMap.BilinForm 𝕜 V) (S : Submodule 𝕜 V) : Prop :=
  IsIsotropic ω S ∧ ∀ T : Submodule 𝕜 V, IsIsotropic ω T → S ≤ T → T = S

/-- A linear endomorphism `L` is infinitesimally symplectic for `ω` if
`ω (L u) v + ω u (L v) = 0` for all `u, v`. -/
def IsInfinitesimallySymplectic {𝕜 V : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (ω : LinearMap.BilinForm 𝕜 V) (L : V →ₗ[𝕜] V) : Prop :=
  ∀ u v : V, ω (L u) v + ω u (L v) = 0

/-- Canonical Witt double space `W × W*`. -/
abbrev WittDouble (𝕜 W : Type*) [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :=
  W × Module.Dual 𝕜 W

/-- Canonical symplectic form on `W × W*`: `((x, φ), (y, ψ)) ↦ φ y - ψ x`. -/
def wittSymplecticForm {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    LinearMap.BilinForm 𝕜 (WittDouble 𝕜 W) :=
  LinearMap.mk₂ 𝕜 (fun u v : WittDouble 𝕜 W => u.2 v.1 - v.2 u.1)
    (fun u₁ u₂ v => by
      simp only [Prod.snd_add, Prod.fst_add, LinearMap.add_apply, map_add]
      abel)
    (fun c u v => by
      simp only [Prod.smul_snd, Prod.smul_fst, LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [mul_sub])
    (fun u v₁ v₂ => by
      simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
      abel)
    (fun c u v => by
      simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, smul_eq_mul]
      rw [mul_sub])

@[simp]
theorem wittSymplecticForm_apply {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (u v : WittDouble 𝕜 W) :
    wittSymplecticForm u v = u.2 v.1 - v.2 u.1 := rfl

/-- The Witt symplectic form is alternating (`ω v v = 0`). -/
theorem wittSymplecticForm_isAlt {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    (wittSymplecticForm (𝕜 := 𝕜) (W := W)).IsAlt := by
  intro v
  simp [sub_self]

/-- The positive isotropic sheet `W × {0} ⊂ W × W*`. -/
def wittSheetPos {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    Submodule 𝕜 (WittDouble 𝕜 W) :=
  LinearMap.range (LinearMap.inl 𝕜 W (Module.Dual 𝕜 W))

/-- The negative (dual) isotropic sheet `{0} × W* ⊂ W × W*`. -/
def wittSheetNeg {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    Submodule 𝕜 (WittDouble 𝕜 W) :=
  LinearMap.range (LinearMap.inr 𝕜 W (Module.Dual 𝕜 W))

/-- The two Witt sheets form a direct-sum decomposition `W ⊕ W*`. -/
theorem wittSheets_isCompl {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    IsCompl (wittSheetPos (𝕜 := 𝕜) (W := W)) (wittSheetNeg (𝕜 := 𝕜) (W := W)) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff]
    ext v
    simp only [Submodule.mem_inf, wittSheetPos, wittSheetNeg, LinearMap.mem_range,
      LinearMap.inl_apply, LinearMap.inr_apply, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨x, hx⟩, ⟨φ, hφ⟩⟩
      have h1 : x = 0 := by
        have := congrArg Prod.fst (hx.trans hφ.symm)
        simpa using this
      subst h1
      exact hx.symm
    · intro hv
      rw [hv]
      exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · rw [codisjoint_iff, eq_top_iff]
    rintro ⟨x, φ⟩ _
    have hsum : (x, φ) = (x, (0 : Module.Dual 𝕜 W)) + ((0 : W), φ) := by
      ext <;> simp
    rw [hsum]
    exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨φ, rfl⟩

/-- `W × {0}` is maximal isotropic over any commutative ring `𝕜` and `𝕜`-module `W`. -/
theorem wittSheetPos_isMaximalIsotropic
    {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := 𝕜) (W := W)) wittSheetPos := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    simp
  · intro T hT hle
    refine le_antisymm ?_ hle
    rintro ⟨x, φ⟩ hxφ
    have hφ0 : φ = 0 := by
      ext y
      have hy : (y, (0 : Module.Dual 𝕜 W)) ∈ T := hle ⟨y, rfl⟩
      have h0 := hT hxφ hy
      simpa using h0
    subst hφ0
    exact ⟨x, rfl⟩

/-- `{0} × W*` is maximal isotropic over any field `𝕜` and finite-dimensional vector space `W`. -/
theorem wittSheetNeg_isMaximalIsotropic
    {𝕜 W : Type*} [Field 𝕜] [AddCommGroup W] [Module 𝕜 W] [FiniteDimensional 𝕜 W] :
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := 𝕜) (W := W)) wittSheetNeg := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨φ, rfl⟩ _ ⟨ψ, rfl⟩
    simp
  · intro T hT hle
    refine le_antisymm ?_ hle
    rintro ⟨x, φ⟩ hxφ
    have hx0 : x = 0 := by
      apply (Module.evalEquiv 𝕜 W).injective
      ext ψ
      have hψ : ((0 : W), ψ) ∈ T := hle ⟨ψ, rfl⟩
      have h0 := hT hxφ hψ
      simp only [wittSymplecticForm_apply, map_zero, zero_sub, neg_eq_zero] at h0
      simpa [Module.evalEquiv] using h0
    subst hx0
    exact ⟨φ, rfl⟩

/-- Grade-0 charge involution `(x, φ) ↦ (x, -φ)` on `W × W*`. -/
def wittChargeGrading {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    WittDouble 𝕜 W →ₗ[𝕜] WittDouble 𝕜 W where
  toFun v := (v.1, -v.2)
  map_add' u v := by ext <;> simp; abel
  map_smul' c v := by ext <;> simp

@[simp]
theorem wittChargeGrading_apply {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (v : WittDouble 𝕜 W) :
    wittChargeGrading v = (v.1, -v.2) := rfl

/-- The grade-0 charge operator squares to the identity. -/
theorem wittChargeGrading_sq {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    (wittChargeGrading (𝕜 := 𝕜) (W := W)).comp wittChargeGrading = LinearMap.id := by
  ext v <;> simp

/-- The grade-0 charge operator is infinitesimally symplectic. -/
theorem wittChargeGrading_infSymplectic
    {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W] :
    IsInfinitesimallySymplectic (wittSymplecticForm (𝕜 := 𝕜) (W := W)) wittChargeGrading := by
  intro u v
  simp only [wittSymplecticForm_apply, wittChargeGrading_apply, LinearMap.neg_apply]
  abel

/-- Off-diagonal grade-`±2` bridge `(x, φ) ↦ (C φ, B x)` across the two Witt sheets. -/
def wittOffDiagBridge {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (B : W →ₗ[𝕜] Module.Dual 𝕜 W) (C : Module.Dual 𝕜 W →ₗ[𝕜] W) :
    WittDouble 𝕜 W →ₗ[𝕜] WittDouble 𝕜 W where
  toFun v := (C v.2, B v.1)
  map_add' u v := by ext <;> simp
  map_smul' c v := by ext <;> simp

@[simp]
theorem wittOffDiagBridge_apply {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (B : W →ₗ[𝕜] Module.Dual 𝕜 W) (C : Module.Dual 𝕜 W →ₗ[𝕜] W) (v : WittDouble 𝕜 W) :
    wittOffDiagBridge B C v = (C v.2, B v.1) := rfl

/-- Exact grade-`±2` anticommutation with the grade-0 charge involution. -/
theorem wittOffDiagBridge_anticomm_chargeGrading
    {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (B : W →ₗ[𝕜] Module.Dual 𝕜 W) (C : Module.Dual 𝕜 W →ₗ[𝕜] W) :
    wittChargeGrading ∘ₗ wittOffDiagBridge B C +
      wittOffDiagBridge B C ∘ₗ wittChargeGrading = 0 := by
  ext v <;> simp

/-- Symmetry of `B` and `C` makes `wittOffDiagBridge B C` infinitesimally symplectic. -/
theorem wittOffDiagBridge_infSymplectic
    {𝕜 W : Type*} [CommRing 𝕜] [AddCommGroup W] [Module 𝕜 W]
    (B : W →ₗ[𝕜] Module.Dual 𝕜 W) (C : Module.Dual 𝕜 W →ₗ[𝕜] W)
    (hB : ∀ x y : W, B x y = B y x)
    (hC : ∀ φ ψ : Module.Dual 𝕜 W, φ (C ψ) = ψ (C φ)) :
    IsInfinitesimallySymplectic (wittSymplecticForm (𝕜 := 𝕜) (W := W))
      (wittOffDiagBridge B C) := by
  intro u v
  simp only [wittSymplecticForm_apply, wittOffDiagBridge_apply]
  rw [hB u.1 v.1, hC u.2 v.2]
  abel

/-- Concrete maximal isotropic sheet decomposition over `ℝ`. -/
theorem realWittDouble_sheets_maximal :
    IsCompl (wittSheetPos (𝕜 := ℝ) (W := ℝ)) wittSheetNeg ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℝ) (W := ℝ)) wittSheetPos ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℝ) (W := ℝ)) wittSheetNeg :=
  ⟨wittSheets_isCompl, wittSheetPos_isMaximalIsotropic, wittSheetNeg_isMaximalIsotropic⟩

/-- Concrete maximal isotropic sheet decomposition over `ℂ`. -/
theorem complexWittDouble_sheets_maximal :
    IsCompl (wittSheetPos (𝕜 := ℂ) (W := ℂ)) wittSheetNeg ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℂ) (W := ℂ)) wittSheetPos ∧
    IsMaximalIsotropic (wittSymplecticForm (𝕜 := ℂ) (W := ℂ)) wittSheetNeg :=
  ⟨wittSheets_isCompl, wittSheetPos_isMaximalIsotropic, wittSheetNeg_isMaximalIsotropic⟩

end WittPolarization

/-! ## Section C: Parametric 2×2 Symplectic BdG/Dirac Zitterbewegung Family -/

section ZitterbewegungFamily

/-- Canonical `2 × 2` real symplectic matrix `J₂`. -/
def J2 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- Canonical 2D symplectic pairing `ω₂(v, w) = v ⬝ (J₂ w) = v₀ w₁ - v₁ w₀`. -/
def omega2 (v w : Fin 2 → ℝ) : ℝ := dotProduct v (J2.mulVec w)

theorem omega2_eq (v w : Fin 2 → ℝ) :
    omega2 v w = v 0 * w 1 - v 1 * w 0 := by
  simp [omega2, J2, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem omega2_antisymm (v w : Fin 2 → ℝ) :
    omega2 v w = -omega2 w v := by
  rw [omega2_eq, omega2_eq]
  ring

/-- Parametric `2 × 2` BdG / Dirac Zitterbewegung generator `!![ε, Δ; -Δ, -ε]`. -/
def zitterOp (ε Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![ε, Δ; -Δ, -ε]

/-- `zitterOp ε Δ` is infinitesimally symplectic for all `ε, Δ : ℝ`. -/
theorem zitterOp_infSymplectic (ε Δ : ℝ) :
    J2 * zitterOp ε Δ + (zitterOp ε Δ)ᵀ * J2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [J2, zitterOp, Matrix.mul_apply, Fin.sum_univ_two]

/-- Exact square law: `(zitterOp ε Δ)² = (ε² - Δ²) • 1`. -/
theorem zitterOp_sq (ε Δ : ℝ) :
    zitterOp ε Δ * zitterOp ε Δ = (ε ^ 2 - Δ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [zitterOp, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem zitterOp_det (ε Δ : ℝ) :
    (zitterOp ε Δ).det = Δ ^ 2 - ε ^ 2 := by
  simp [zitterOp, Matrix.det_fin_two]
  ring

theorem zitterOp_trace (ε Δ : ℝ) :
    Matrix.trace (zitterOp ε Δ) = 0 := by
  simp [zitterOp, Matrix.trace, Fin.sum_univ_two]

/-- Explicit inverse of `zitterOp ε Δ` when `ε² ≠ Δ²`. -/
def zitterInv (ε Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / (ε ^ 2 - Δ ^ 2)) • zitterOp ε Δ

theorem zitterOp_mul_zitterInv {ε Δ : ℝ} (h : ε ^ 2 ≠ Δ ^ 2) :
    zitterOp ε Δ * zitterInv ε Δ = 1 ∧ zitterInv ε Δ * zitterOp ε Δ = 1 := by
  have hne : ε ^ 2 - Δ ^ 2 ≠ 0 := sub_ne_zero.mpr h
  constructor
  · rw [zitterInv, Matrix.mul_smul, zitterOp_sq, smul_smul, one_div, inv_mul_cancel₀ hne,
      one_smul]
  · rw [zitterInv, Matrix.smul_mul, zitterOp_sq, smul_smul, one_div, inv_mul_cancel₀ hne,
      one_smul]

theorem zitterOp_isUnit {ε Δ : ℝ} (h : ε ^ 2 ≠ Δ ^ 2) :
    IsUnit (zitterOp ε Δ) := by
  obtain ⟨hl, hr⟩ := zitterOp_mul_zitterInv h
  exact ⟨⟨zitterOp ε Δ, zitterInv ε Δ, hl, hr⟩, rfl⟩

/-! ### 1D Witt Double Identification with `zitterOp` -/

/-- Pairing bridge `B(x)(y) = -Δ x y` on `W = ℝ`. -/
def witt1DBridgeB (Δ : ℝ) : ℝ →ₗ[ℝ] Module.Dual ℝ ℝ where
  toFun x :=
    { toFun := fun y => -Δ * x * y
      map_add' := fun y₁ y₂ => by ring
      map_smul' := fun c y => by simp only [smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x₁ x₂ := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    ring
  map_smul' c x := by
    ext
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Inverse pairing bridge `C(φ) = Δ · φ(1)` on `W* = (ℝ →ₗ[ℝ] ℝ)`. -/
def witt1DBridgeC (Δ : ℝ) : Module.Dual ℝ ℝ →ₗ[ℝ] ℝ where
  toFun φ := Δ * φ 1
  map_add' φ ψ := by simp [mul_add]
  map_smul' c φ := by simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem witt1DBridgeB_symm (Δ x y : ℝ) :
    witt1DBridgeB Δ x y = witt1DBridgeB Δ y x := by
  simp [witt1DBridgeB]
  ring

theorem witt1DBridgeC_symm (Δ : ℝ) (φ ψ : Module.Dual ℝ ℝ) :
    φ (witt1DBridgeC Δ ψ) = ψ (witt1DBridgeC Δ φ) := by
  have h1 : φ (Δ * ψ 1) = (Δ * ψ 1) * φ 1 := by
    simpa [smul_eq_mul] using φ.map_smul (Δ * ψ 1) (1 : ℝ)
  have h2 : ψ (Δ * φ 1) = (Δ * φ 1) * ψ 1 := by
    simpa [smul_eq_mul] using ψ.map_smul (Δ * φ 1) (1 : ℝ)
  simp only [witt1DBridgeC, LinearMap.coe_mk, AddHom.coe_mk]
  rw [h1, h2]
  ring

/-- Coordinate map `WittDouble ℝ ℝ →ₗ[ℝ] (Fin 2 → ℝ)` sending `(x, φ) ↦ ![x, φ 1]`. -/
def witt1DToVec (v : WittDouble ℝ ℝ) : Fin 2 → ℝ := ![v.1, v.2 1]

/-- Exact identification of the 1D Witt polarization operator
`ε • wittChargeGrading + wittOffDiagBridge (witt1DBridgeB Δ) (witt1DBridgeC Δ)`
with `zitterOp ε Δ`. -/
theorem witt1D_zitterOp_eq (ε Δ : ℝ) (v : WittDouble ℝ ℝ) :
    witt1DToVec ((ε • (wittChargeGrading (𝕜 := ℝ) (W := ℝ)) +
      wittOffDiagBridge (witt1DBridgeB Δ) (witt1DBridgeC Δ)) v) =
      (zitterOp ε Δ).mulVec (witt1DToVec v) := by
  ext i
  fin_cases i <;>
    simp [witt1DToVec, zitterOp, witt1DBridgeB, witt1DBridgeC, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  exact add_comm _ _

/-- Exact identification of `wittSymplecticForm` on `WittDouble ℝ ℝ` with `-omega2`. -/
theorem witt1D_symplectic_eq (u v : WittDouble ℝ ℝ) :
    wittSymplecticForm u v = -omega2 (witt1DToVec u) (witt1DToVec v) := by
  have hφ : u.2 v.1 = v.1 * u.2 1 := by
    simpa [smul_eq_mul] using u.2.map_smul v.1 (1 : ℝ)
  have hψ : v.2 u.1 = u.1 * v.2 1 := by
    simpa [smul_eq_mul] using v.2.map_smul u.1 (1 : ℝ)
  rw [wittSymplecticForm_apply, omega2_eq]
  simp only [witt1DToVec, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hφ, hψ]
  ring

/-! ### Regime 1: Elliptic Zitterbewegung Oscillation (`ε² < Δ²`) -/

/-- Elliptic Zitterbewegung frequency `κ = √(Δ² - ε²)`. -/
def zitterEllipticFreq (ε Δ : ℝ) : ℝ := Real.sqrt (Δ ^ 2 - ε ^ 2)

theorem zitterEllipticFreq_pos {ε Δ : ℝ} (h : ε ^ 2 < Δ ^ 2) :
    0 < zitterEllipticFreq ε Δ :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

theorem zitterEllipticFreq_sq {ε Δ : ℝ} (h : ε ^ 2 < Δ ^ 2) :
    zitterEllipticFreq ε Δ ^ 2 = Δ ^ 2 - ε ^ 2 :=
  Real.sq_sqrt (sub_nonneg.mpr h.le)

/-- `exp`-free trigonometric flow `cos(κ t) I + (sin(κ t) / κ) M` in the elliptic regime. -/
def zitterEllipticFlow (ε Δ t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.cos (zitterEllipticFreq ε Δ * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
    (Real.sin (zitterEllipticFreq ε Δ * t) / zitterEllipticFreq ε Δ) • zitterOp ε Δ

theorem zitterEllipticFlow_zero (ε Δ : ℝ) :
    zitterEllipticFlow ε Δ 0 = 1 := by
  simp [zitterEllipticFlow]

theorem zitterEllipticFlow_add {ε Δ : ℝ} (h : ε ^ 2 < Δ ^ 2) (s t : ℝ) :
    zitterEllipticFlow ε Δ s * zitterEllipticFlow ε Δ t =
      zitterEllipticFlow ε Δ (s + t) := by
  let κ := zitterEllipticFreq ε Δ
  have hκsq : κ ^ 2 = Δ ^ 2 - ε ^ 2 := zitterEllipticFreq_sq h
  have hκne : κ ≠ 0 := ne_of_gt (zitterEllipticFreq_pos h)
  have hMsq : zitterOp ε Δ * zitterOp ε Δ = -(κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [zitterOp_sq, hκsq, ← neg_sub (Δ ^ 2) (ε ^ 2)]
  dsimp only [zitterEllipticFlow]
  rw [add_mul, mul_add, mul_add]
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, mul_one, smul_smul]
  rw [hMsq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, zitterOp,
        Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
      have hκ : zitterEllipticFreq ε Δ = κ := rfl
      rw [hκ, mul_add κ s t, Real.cos_add, Real.sin_add]
      field_simp [hκne]
      ring

theorem zitterEllipticFlow_symplectic {ε Δ : ℝ} (h : ε ^ 2 < Δ ^ 2) (t : ℝ) :
    (zitterEllipticFlow ε Δ t)ᵀ * J2 * zitterEllipticFlow ε Δ t = J2 := by
  let κ := zitterEllipticFreq ε Δ
  have hκsq : κ ^ 2 = Δ ^ 2 - ε ^ 2 := zitterEllipticFreq_sq h
  have hκne : κ ≠ 0 := ne_of_gt (zitterEllipticFreq_pos h)
  have htrig : Real.cos (κ * t) ^ 2 + Real.sin (κ * t) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq (κ * t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    · simp [zitterEllipticFlow, J2, zitterOp, Matrix.mul_apply, Fin.sum_univ_two]
      have hκ : zitterEllipticFreq ε Δ = κ := rfl
      rw [hκ]
      field_simp [hκne]
      nlinarith [hκsq, htrig]

theorem zitterEllipticFlow_preserves_omega2 {ε Δ : ℝ} (h : ε ^ 2 < Δ ^ 2) (t : ℝ)
    (v w : Fin 2 → ℝ) :
    omega2 ((zitterEllipticFlow ε Δ t).mulVec v) ((zitterEllipticFlow ε Δ t).mulVec w) =
      omega2 v w := by
  unfold omega2
  rw [← Matrix.vecMul_transpose (zitterEllipticFlow ε Δ t) v,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    zitterEllipticFlow_symplectic h t]

theorem zitterEllipticFlow_hasDerivAt {ε Δ : ℝ} (h : ε ^ 2 < Δ ^ 2) (t : ℝ) :
    HasDerivAt (zitterEllipticFlow ε Δ) (zitterOp ε Δ * zitterEllipticFlow ε Δ t) t := by
  let κ := zitterEllipticFreq ε Δ
  have hκsq : κ ^ 2 = Δ ^ 2 - ε ^ 2 := zitterEllipticFreq_sq h
  have hκne : κ ≠ 0 := ne_of_gt (zitterEllipticFreq_pos h)
  have hlin : HasDerivAt (fun s : ℝ => κ * s) κ t := by
    simpa using (hasDerivAt_id t).const_mul κ
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (κ * s)) (-Real.sin (κ * t) * κ) t :=
    (Real.hasDerivAt_cos (κ * t)).comp t hlin
  have hsin : HasDerivAt (fun s : ℝ => Real.sin (κ * s) / κ) (Real.cos (κ * t) * κ / κ) t :=
    ((Real.hasDerivAt_sin (κ * t)).comp t hlin).div_const κ
  have hcomb :
      HasDerivAt (zitterEllipticFlow ε Δ)
        ((-Real.sin (κ * t) * κ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
          (Real.cos (κ * t) * κ / κ) • zitterOp ε Δ) t :=
    (hcos.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ)).add (hsin.smul_const (zitterOp ε Δ))
  refine hcomb.congr_deriv ?_
  have hscalar : ε ^ 2 - Δ ^ 2 = -(κ ^ 2) := by
    rw [hκsq]
    ring
  have hMsq : zitterOp ε Δ * zitterOp ε Δ = -(κ ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [zitterOp_sq, hscalar]
  have hκ : zitterEllipticFreq ε Δ = κ := rfl
  have hcoeff1 : Real.cos (κ * t) * κ / κ = Real.cos (κ * t) :=
    mul_div_cancel_right₀ _ hκne
  have hcoeff2 : (Real.sin (κ * t) / κ) * -(κ ^ 2) = -Real.sin (κ * t) * κ := by
    field_simp [hκne]
  dsimp only [zitterEllipticFlow]
  rw [hκ, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_one, hMsq,
    smul_smul, hcoeff1, hcoeff2]
  abel

/-! ### Regime 2: Hyperbolic Sector (`Δ² < ε²`) -/

/-- Hyperbolic Lyapunov rate `κ = √(ε² - Δ²)`. -/
def zitterHyperbolicRate (ε Δ : ℝ) : ℝ := Real.sqrt (ε ^ 2 - Δ ^ 2)

theorem zitterHyperbolicRate_pos {ε Δ : ℝ} (h : Δ ^ 2 < ε ^ 2) :
    0 < zitterHyperbolicRate ε Δ :=
  Real.sqrt_pos.mpr (sub_pos.mpr h)

theorem zitterOp_secular_poly (ε Δ lam : ℝ) :
    Matrix.det (zitterOp ε Δ - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      lam ^ 2 - (ε ^ 2 - Δ ^ 2) := by
  simp [zitterOp, Matrix.det_fin_two]
  ring

theorem zitterOp_hyperbolic_eigen_factor {ε Δ : ℝ} (h : Δ ^ 2 < ε ^ 2) (lam : ℝ) :
    Matrix.det (zitterOp ε Δ - lam • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      (lam - zitterHyperbolicRate ε Δ) * (lam + zitterHyperbolicRate ε Δ) := by
  rw [zitterOp_secular_poly]
  have hsq : zitterHyperbolicRate ε Δ ^ 2 = ε ^ 2 - Δ ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr h.le)
  rw [← hsq]
  ring

theorem zitterOp_hyperbolic_eigenvectors {ε Δ : ℝ} (h : Δ ^ 2 < ε ^ 2) :
    (∃ v_pos : Fin 2 → ℝ, v_pos ≠ 0 ∧
      (zitterOp ε Δ).mulVec v_pos = zitterHyperbolicRate ε Δ • v_pos) ∧
    (∃ v_neg : Fin 2 → ℝ, v_neg ≠ 0 ∧
      (zitterOp ε Δ).mulVec v_neg = (-zitterHyperbolicRate ε Δ) • v_neg) := by
  let κ := zitterHyperbolicRate ε Δ
  have hκpos : 0 < κ := zitterHyperbolicRate_pos h
  have hκsq : κ ^ 2 = ε ^ 2 - Δ ^ 2 := Real.sq_sqrt (sub_nonneg.mpr h.le)
  have hε_ne : ε ≠ 0 := by
    intro h0
    rw [h0] at h
    nlinarith [sq_nonneg Δ]
  rcases lt_or_gt_of_ne hε_ne with hε_neg | hε_pos
  · constructor
    · refine ⟨![Δ, κ - ε], ?_, ?_⟩
      · intro hv
        have h1 := congrFun hv 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
        linarith
      · ext i
        fin_cases i <;>
          · simp [zitterOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            nlinarith [hκsq]
    · refine ⟨![ε - κ, -Δ], ?_, ?_⟩
      · intro hv
        have h0 := congrFun hv 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
        linarith
      · ext i
        fin_cases i <;>
          · simp [zitterOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            nlinarith [hκsq]
  · constructor
    · refine ⟨![ε + κ, -Δ], ?_, ?_⟩
      · intro hv
        have h0 := congrFun hv 0
        simp only [Matrix.cons_val_zero, Pi.zero_apply] at h0
        linarith
      · ext i
        fin_cases i <;>
          · simp [zitterOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            nlinarith [hκsq]
    · refine ⟨![Δ, -(ε + κ)], ?_, ?_⟩
      · intro hv
        have h1 := congrFun hv 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.zero_apply] at h1
        linarith
      · ext i
        fin_cases i <;>
          · simp [zitterOp, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
            nlinarith [hκsq]

/-! ### Regime 3: Parabolic Horizon / Goldstone Collision (`ε = sgn * Δ`, `sgn² = 1`, `Δ ≠ 0`) -/

theorem zitterOp_parabolic_sq_zero {ε Δ sgn : ℝ} (hε : ε = sgn * Δ) (hsgn : sgn ^ 2 = 1) :
    zitterOp ε Δ * zitterOp ε Δ = 0 := by
  rw [zitterOp_sq, hε]
  have hzero : (sgn * Δ) ^ 2 - Δ ^ 2 = 0 := by
    calc
      (sgn * Δ) ^ 2 - Δ ^ 2 = (sgn ^ 2 - 1) * Δ ^ 2 := by ring
      _ = 0 := by rw [hsgn]; ring
  rw [hzero, zero_smul]

theorem zitterOp_parabolic_ne_zero {ε Δ : ℝ} (hΔ : Δ ≠ 0) :
    zitterOp ε Δ ≠ 0 := by
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h
  simp [zitterOp] at h01
  exact hΔ h01

theorem zitterOp_parabolic_drazin_zero {ε Δ sgn : ℝ} (hε : ε = sgn * Δ) (hsgn : sgn ^ 2 = 1) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse (zitterOp ε Δ)
      (0 : Matrix (Fin 2) (Fin 2) ℝ) 2 := by
  refine InfoGeometry.Canonical.Drazin.IsDrazinInverse.mk ?_ ?_ ?_
  · simp
  · simp
  · have hsq := zitterOp_parabolic_sq_zero hε hsgn
    calc
      zitterOp ε Δ ^ (2 + 1) * 0 = 0 := by simp
      _ = zitterOp ε Δ ^ 2 := by simpa [pow_two] using hsq.symm

theorem zitterOp_parabolic_projectors (ε Δ : ℝ) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection (zitterOp ε Δ) 0 = 0 ∧
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection (zitterOp ε Δ) 0 = 1 ∧
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.fittingNilpotentPart (zitterOp ε Δ) 0 =
      zitterOp ε Δ := by
  simp [InfoGeometry.Canonical.Drazin.IsDrazinInverse.projection,
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.complementaryProjection,
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.fittingNilpotentPart]

/-- Explicit null Goldstone zero-mode `q = ![1, -sgn]` on the parabolic horizon. -/
def goldstoneNullVec (sgn : ℝ) : Fin 2 → ℝ := ![1, -sgn]

/-- Explicit conjugate Thouless–Valatin shear partner `u = ![sgn / Δ, 0]`. -/
def thoulessValatinPartner (sgn Δ : ℝ) : Fin 2 → ℝ := ![sgn / Δ, 0]

theorem goldstoneNullVec_ne_zero (sgn : ℝ) : goldstoneNullVec sgn ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  simp [goldstoneNullVec] at h0

theorem zitterOp_parabolic_goldstone_null {ε Δ sgn : ℝ}
    (hε : ε = sgn * Δ) (hsgn : sgn ^ 2 = 1) :
    (zitterOp ε Δ).mulVec (goldstoneNullVec sgn) = 0 := by
  rw [hε]
  ext i
  fin_cases i
  · simp [zitterOp, goldstoneNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  · simp [zitterOp, goldstoneNullVec, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination Δ * hsgn

theorem zitterOp_parabolic_tv_chain {ε Δ sgn : ℝ}
    (hε : ε = sgn * Δ) (hsgn : sgn ^ 2 = 1) (hΔ : Δ ≠ 0) :
    (zitterOp ε Δ).mulVec (thoulessValatinPartner sgn Δ) = goldstoneNullVec sgn := by
  rw [hε]
  ext i
  fin_cases i
  · simp [zitterOp, thoulessValatinPartner, goldstoneNullVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    field_simp [hΔ]
    exact hsgn
  · simp [zitterOp, thoulessValatinPartner, goldstoneNullVec, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
    field_simp [hΔ]

theorem parabolic_goldstone_tv_symplectic_pairing {Δ sgn : ℝ}
    (hsgn : sgn ^ 2 = 1) (hΔ : Δ ≠ 0) :
    omega2 (goldstoneNullVec sgn) (thoulessValatinPartner sgn Δ) = 1 / Δ ∧
    omega2 (goldstoneNullVec sgn) (thoulessValatinPartner sgn Δ) ≠ 0 := by
  have hval : omega2 (goldstoneNullVec sgn) (thoulessValatinPartner sgn Δ) = 1 / Δ := by
    rw [omega2_eq]
    simp only [goldstoneNullVec, thoulessValatinPartner, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hΔ]
    nlinarith [hsgn]
  refine ⟨hval, ?_⟩
  rw [hval]
  exact one_div_ne_zero hΔ

theorem zitterOp_parabolic_exp_shear {ε Δ sgn : ℝ}
    (hε : ε = sgn * Δ) (hsgn : sgn ^ 2 = 1) (t : ℝ) :
    NormedSpace.exp (t • zitterOp ε Δ) = 1 + t • zitterOp ε Δ := by
  have hN : zitterOp ε Δ * zitterOp ε Δ = 0 := zitterOp_parabolic_sq_zero hε hsgn
  have hsq : (t • zitterOp ε Δ) ^ 2 = 0 := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hN, smul_zero]
  have hpow : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → (t • zitterOp ε Δ) ^ n = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn2
    rw [hk, pow_add, hsq, zero_mul]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => by rw [hpow n hn, smul_zero])]
  simp

theorem zitterOp_parabolic_flow_on_tv {ε Δ sgn : ℝ}
    (hε : ε = sgn * Δ) (hsgn : sgn ^ 2 = 1) (hΔ : Δ ≠ 0) (t : ℝ) :
    (NormedSpace.exp (t • zitterOp ε Δ)).mulVec (thoulessValatinPartner sgn Δ) =
      thoulessValatinPartner sgn Δ + t • goldstoneNullVec sgn := by
  rw [zitterOp_parabolic_exp_shear hε hsgn t, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, zitterOp_parabolic_tv_chain hε hsgn hΔ]

end ZitterbewegungFamily

/-! ## Section D: Dirac Velocity Zitterbewegung Commutator Identity -/

section DiracZitterbewegung

theorem dirac_anticomm_momentum {R : Type*} [Ring R] {α β p m : R}
    (hα : α * α = 1) (hαβ : α * β + β * α = 0)
    (hpα : p * α = α * p) (hmα : m * α = α * m) :
    let H := α * p + β * m
    H * α + α * H = 2 * p := by
  intro H
  dsimp [H]
  calc
    (α * p + β * m) * α + α * (α * p + β * m)
        = α * (p * α) + β * (m * α) + (α * α) * p + (α * β) * m := by noncomm_ring
    _ = (α * α) * p + β * (α * m) + (α * α) * p + (α * β) * m := by
        rw [hpα, hmα]
        noncomm_ring
    _ = 1 * p + 1 * p + (α * β + β * α) * m := by
        rw [hα]
        noncomm_ring
    _ = 2 * p := by
        rw [hαβ]
        noncomm_ring

theorem dirac_velocity_commutator {R : Type*} [Ring R] {α β p m : R}
    (hα : α * α = 1) (hαβ : α * β + β * α = 0)
    (hpα : p * α = α * p) (hmα : m * α = α * m) :
    let H := α * p + β * m
    H * α - α * H = 2 * (p - α * H) := by
  intro H
  have hanti := dirac_anticomm_momentum hα hαβ hpα hmα
  calc
    H * α - α * H = (H * α + α * H) - 2 * (α * H) := by noncomm_ring
    _ = 2 * p - 2 * (α * H) := by rw [hanti]
    _ = 2 * (p - α * H) := by noncomm_ring

theorem dirac_heisenberg_bracket {A : Type*} [Ring A] [Algebra ℂ A] {α β : A} {p m : ℂ}
    (hα : α * α = 1) (hαβ : α * β + β * α = 0) :
    let H : A := p • α + m • β
    Complex.I • (H * α - α * H) = (2 * Complex.I) • (p • (1 : A) - α * H) := by
  intro H
  have hp_comm : (p • (1 : A)) * α = α * (p • (1 : A)) := by
    simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hm_comm : (m • (1 : A)) * α = α * (m • (1 : A)) := by
    simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
  have hH : H = α * (p • (1 : A)) + β * (m • (1 : A)) := by
    dsimp [H]
    simp [Algebra.mul_smul_comm]
  have hcomm := dirac_velocity_commutator hα hαβ hp_comm hm_comm
  rw [← hH] at hcomm
  calc
    Complex.I • (H * α - α * H)
        = Complex.I • ((2 : A) * (p • (1 : A) - α * H)) := by rw [hcomm]
    _ = (2 * Complex.I) • (p • (1 : A) - α * H) := by
        have h2 : (2 : A) = (2 : ℂ) • (1 : A) := by
          simp [two_smul, one_add_one_eq_two]
        rw [h2, Algebra.smul_mul_assoc, one_mul, smul_smul, mul_comm Complex.I 2]

/-- Concrete Pauli `σ₁` Dirac velocity matrix `diracAlpha`. -/
def diracAlpha : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Concrete Pauli `σ₃` Dirac mass matrix `diracBeta`. -/
def diracBeta : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem diracAlpha_sq : diracAlpha * diracAlpha = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracAlpha, Matrix.mul_apply, Fin.sum_univ_two]

theorem diracBeta_sq : diracBeta * diracBeta = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracBeta, Matrix.mul_apply, Fin.sum_univ_two]

theorem diracAlpha_anticomm_beta :
    diracAlpha * diracBeta + diracBeta * diracAlpha = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [diracAlpha, diracBeta]

private theorem hasDerivAt_exp_conj_dirac
    (H A₀ : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) * A₀ *
        NormedSpace.exp (s • (-(Complex.I • H))))
      (Complex.I • (H * (NormedSpace.exp (t • (Complex.I • H)) * A₀ *
        NormedSpace.exp (t • (-(Complex.I • H)))) -
        (NormedSpace.exp (t • (Complex.I • H)) * A₀ *
          NormedSpace.exp (t • (-(Complex.I • H)))) * H)) t := by
  have hU : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)))
      ((Complex.I • H) * NormedSpace.exp (t • (Complex.I • H))) t :=
    hasDerivAt_exp_smul_const' (Complex.I • H) t
  have hV : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-(Complex.I • H))))
      (NormedSpace.exp (t • (-(Complex.I • H))) * (-(Complex.I • H))) t :=
    hasDerivAt_exp_smul_const (-(Complex.I • H)) t
  have hprod := (hU.mul_const A₀).mul hV
  refine hprod.congr_deriv ?_
  simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, Matrix.mul_neg,
    smul_sub, mul_assoc]
  abel

private theorem dirac_anticomm_evolved
    (H A₀ : Matrix (Fin 2) (Fin 2) ℂ) (p : ℂ) (t : ℝ)
    (hanti0 : H * A₀ + A₀ * H = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) :
    let αt := NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * A₀ *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)
    H * αt + αt * H = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro αt
  have hUcomm : Commute H (NormedSpace.exp ((Complex.I * (t : ℂ)) • H)) :=
    (Commute.smul_right (Commute.refl H) _).exp_right
  have hVcomm : Commute H (NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) :=
    (Commute.smul_right (Commute.refl H) _).exp_right
  have hUV : NormedSpace.exp ((Complex.I * (t : ℂ)) • H) *
      NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) = 1 := by
    rw [neg_smul]
    have hc : Commute ((Complex.I * (t : ℂ)) • H) (-((Complex.I * (t : ℂ)) • H)) :=
      (Commute.refl _).neg_right
    have hexp := NormedSpace.exp_add_of_commute hc
    rw [add_neg_cancel, NormedSpace.exp_zero] at hexp
    exact hexp.symm
  dsimp [αt]
  calc
    H * (NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * A₀ *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H)) +
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * A₀ *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) * H
        = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) * (H * A₀ + A₀ * H) *
            NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) := by
            simp only [mul_assoc]
            rw [← mul_assoc H, hUcomm.eq]
            simp only [mul_assoc]
            rw [← hVcomm.eq]
            noncomm_ring
    _ = NormedSpace.exp ((Complex.I * (t : ℂ)) • H) *
          ((2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
          NormedSpace.exp (-(Complex.I * (t : ℂ)) • H) := by rw [hanti0]
    _ = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [Algebra.mul_smul_comm, mul_one, Algebra.smul_mul_assoc, hUV]

/-- Concrete `2 × 2` complex Heisenberg Zitterbewegung ODE
`dα/dt = i [H, α(t)] = 2i (p - α(t) H)`. -/
theorem dirac_heisenberg_hasDerivAt (p m : ℂ) (t : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℂ := p • diracAlpha + m • diracBeta
    let αt : ℝ → Matrix (Fin 2) (Fin 2) ℂ :=
      fun s => NormedSpace.exp ((Complex.I * (s : ℂ)) • H) * diracAlpha *
        NormedSpace.exp (-(Complex.I * (s : ℂ)) • H)
    HasDerivAt αt ((2 * Complex.I) • (p • (1 : Matrix (Fin 2) (Fin 2) ℂ) - αt t * H)) t := by
  intro H αt
  have hα_eq : αt = fun s : ℝ => NormedSpace.exp (s • (Complex.I • H)) * diracAlpha *
      NormedSpace.exp (s • (-(Complex.I • H))) := by
    funext s
    dsimp [αt]
    have h1 : (Complex.I * (s : ℂ)) • H = s • (Complex.I • H) := by
      calc
        (Complex.I * (s : ℂ)) • H = ((s : ℂ) * Complex.I) • H := by rw [mul_comm]
        _ = (s : ℂ) • (Complex.I • H) := by rw [← smul_smul]
        _ = s • (Complex.I • H) := algebraMap_smul ℝ s _
    have h2 : (-(Complex.I * (s : ℂ))) • H = s • (-(Complex.I • H)) := by
      calc
        (-(Complex.I * (s : ℂ))) • H = ((s : ℂ) * (-Complex.I)) • H := by congr 1; ring
        _ = (s : ℂ) • ((-Complex.I) • H) := by rw [← smul_smul]
        _ = s • (-(Complex.I • H)) := by
            rw [neg_smul]
            exact algebraMap_smul ℝ s _
    rw [h1, h2]
  have hderiv := hasDerivAt_exp_conj_dirac H diracAlpha t
  rw [← hα_eq] at hderiv
  refine hderiv.congr_deriv ?_
  have hanti0 : H * diracAlpha + diracAlpha * H = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hp_comm : (p • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * diracAlpha =
        diracAlpha * (p • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    have hm_comm : (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * diracAlpha =
        diracAlpha * (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      simp [Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
    have hH : H = diracAlpha * (p • (1 : Matrix (Fin 2) (Fin 2) ℂ)) +
        diracBeta * (m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      dsimp [H]
      simp [Algebra.mul_smul_comm]
    rw [hH]
    rw [dirac_anticomm_momentum diracAlpha_sq diracAlpha_anticomm_beta hp_comm hm_comm]
    calc
      (2 : Matrix (Fin 2) (Fin 2) ℂ) * (p • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          = ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (p • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
              congr 1
              simp [two_smul, one_add_one_eq_two]
      _ = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
              rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, smul_smul]
  have hanti_t : H * αt t + αt t * H = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
    dirac_anticomm_evolved H diracAlpha p t hanti0
  have hcomm_t : H * αt t - αt t * H =
      (2 : ℂ) • (p • (1 : Matrix (Fin 2) (Fin 2) ℂ) - αt t * H) := by
    calc
      H * αt t - αt t * H = (H * αt t + αt t * H) - (2 : ℂ) • (αt t * H) := by
          rw [two_smul]
          noncomm_ring
      _ = (2 * p) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - (2 : ℂ) • (αt t * H) := by rw [hanti_t]
      _ = (2 : ℂ) • (p • (1 : Matrix (Fin 2) (Fin 2) ℂ) - αt t * H) := by
          rw [smul_sub, smul_smul]
  rw [show (NormedSpace.exp (t • (Complex.I • H)) * diracAlpha *
      NormedSpace.exp (t • (-(Complex.I • H)))) = αt t from congrFun hα_eq.symm t]
  rw [hcomm_t, smul_smul, mul_comm Complex.I 2]

end DiracZitterbewegung

/-! ## Section E: Andreev Reflection & Majorana Stars on the Bloch / Celestial Equator -/

section MajoranaEquator

/-- Anderson pseudospin Bloch vector `n(u, v) = (2 Re(u* v), 2 Im(u* v), ‖u‖² - ‖v‖²)`. -/
def blochVector (u v : ℂ) : Fin 3 → ℝ :=
  ![2 * (star u * v).re, 2 * (star u * v).im, ‖u‖ ^ 2 - ‖v‖ ^ 2]

/-- Squared Euclidean norm on `ℝ³` for Bloch vectors. -/
def blochNormSq (n : Fin 3 → ℝ) : ℝ :=
  n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2

/-- Stereographic Majorana star coordinate `z = v / u`. -/
def majoranaStar (u v : ℂ) : ℂ := v / u

theorem blochVector_normSq (u v : ℂ) :
    blochNormSq (blochVector u v) = (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
  have hre : (star u * v).re = u.re * v.re + u.im * v.im := by
    simp [Complex.mul_re]
  have him : (star u * v).im = u.re * v.im - u.im * v.re := by
    simp [Complex.mul_im]
    ring
  have hu : ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hv : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [blochNormSq, blochVector, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [hre, him, hu, hv]
  ring

theorem blochVector_unit_sphere {u v : ℂ} (huv : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1) :
    blochNormSq (blochVector u v) = 1 := by
  rw [blochVector_normSq, huv, one_pow]

theorem norm_eq_iff_bloch_z_zero (u v : ℂ) :
    ‖u‖ = ‖v‖ ↔ blochVector u v 2 = 0 := by
  simp only [blochVector, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  have hu : 0 ≤ ‖u‖ := norm_nonneg u
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  constructor
  · intro h
    rw [h, sub_self]
  · intro h
    have hsq : ‖u‖ ^ 2 = ‖v‖ ^ 2 := sub_eq_zero.mp h
    nlinarith

theorem norm_eq_iff_majoranaStar_norm_one {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    ‖u‖ = ‖v‖ ↔ ‖majoranaStar u v‖ = 1 := by
  have hun : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  rw [majoranaStar, norm_div, div_eq_one_iff_eq hun]
  exact eq_comm

theorem majorana_equator_equiv {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    (‖u‖ = ‖v‖ ↔ ‖majoranaStar u v‖ = 1) ∧
    (‖majoranaStar u v‖ = 1 ↔ blochVector u v 2 = 0) :=
  ⟨norm_eq_iff_majoranaStar_norm_one hu v,
    (norm_eq_iff_majoranaStar_norm_one hu v).symm.trans (norm_eq_iff_bloch_z_zero u v)⟩

/-! ### Exact canonical-pair input bridge

The Julia RHB extractor receives a canonical-pair occupation `n = v²` and a real-gauge
anomalous amplitude `κ = u*v`. The exact purity equation below is the mathematical input
corresponding to its floating-point residual check. Each such pair gives one spin-1/2
projective point. This bridge does not assert that a many-pair RHB vacuum is a single
fixed-total-spin constellation.
-/

/-- Exact real-gauge data for one pure canonical BCS pair.

`occupation` is `v²`, `anomalous` is `u*v`, and `purity` is the two-level purity relation
`κ² = n(1-n)`. -/
structure CanonicalBCSPairData where
  occupation : ℝ
  anomalous : ℝ
  occupation_nonneg : 0 ≤ occupation
  occupation_le_one : occupation ≤ 1
  purity : anomalous ^ 2 = occupation * (1 - occupation)

/-- Canonical BCS occupation from the particle-hole energy difference `ξ` and positive
quasiparticle energy `E`, matching `0.5 * (1 - ξ/E)` in the triaxial RHB solver. -/
def bcsOccupationFromQuasiparticle (ξ E : ℝ) : ℝ := (1 - ξ / E) / 2

/-- Real-gauge anomalous amplitude from a pairing gap `Δ` and positive quasiparticle energy `E`,
matching `0.5 * (Δ/E)` in the triaxial RHB solver. -/
def bcsAnomalousFromPairing (Δ E : ℝ) : ℝ := (Δ / E) / 2

theorem bcsOccupation_bounds_of_dispersion (ξ Δ E : ℝ) (hE : 0 < E)
    (hdisp : E ^ 2 = ξ ^ 2 + Δ ^ 2) :
    0 ≤ bcsOccupationFromQuasiparticle ξ E ∧
      bcsOccupationFromQuasiparticle ξ E ≤ 1 := by
  have hξsq : ξ ^ 2 ≤ E ^ 2 := by nlinarith [hdisp, sq_nonneg Δ]
  have hξabs : |ξ| ≤ E := by
    apply (sq_le_sq₀ (abs_nonneg ξ) hE.le).1
    rw [sq_abs]
    exact hξsq
  have hξlo : -E ≤ ξ := (abs_le.mp hξabs).1
  have hξhi : ξ ≤ E := (abs_le.mp hξabs).2
  have hratio_hi : ξ / E ≤ 1 := (div_le_iff₀ hE).2 (by nlinarith)
  have hratio_lo : -1 ≤ ξ / E := (le_div_iff₀ hE).2 (by nlinarith)
  constructor
  · unfold bcsOccupationFromQuasiparticle
    linarith
  · unfold bcsOccupationFromQuasiparticle
    linarith

theorem bcsAnomalous_purity_of_dispersion (ξ Δ E : ℝ) (hE : E ≠ 0)
    (hdisp : E ^ 2 = ξ ^ 2 + Δ ^ 2) :
    bcsAnomalousFromPairing Δ E ^ 2 =
      bcsOccupationFromQuasiparticle ξ E *
        (1 - bcsOccupationFromQuasiparticle ξ E) := by
  unfold bcsAnomalousFromPairing bcsOccupationFromQuasiparticle
  field_simp [hE]
  nlinarith [hdisp]

/-- Build the canonical BCS pair contract directly from the solver's `ξ`, `Δ`, and `E` data.
The only domain premise is the positive quasiparticle energy and its dispersion identity. -/
def canonicalBCSPairDataOfQuasiparticle (ξ Δ E : ℝ) (hE : 0 < E)
    (hdisp : E ^ 2 = ξ ^ 2 + Δ ^ 2) : CanonicalBCSPairData where
  occupation := bcsOccupationFromQuasiparticle ξ E
  anomalous := bcsAnomalousFromPairing Δ E
  occupation_nonneg := (bcsOccupation_bounds_of_dispersion ξ Δ E hE hdisp).1
  occupation_le_one := (bcsOccupation_bounds_of_dispersion ξ Δ E hE hdisp).2
  purity := bcsAnomalous_purity_of_dispersion ξ Δ E hE.ne' hdisp

/-- Reconstructed particle amplitude `u = sqrt(1-n)` in the real gauge. -/
def bcsPairParticleAmplitude (d : CanonicalBCSPairData) : ℝ :=
  Real.sqrt (1 - d.occupation)

/-- Reconstructed hole amplitude. At full occupation the projective representative is `(u,v)=(0,1)`;
otherwise `v=κ/u`, matching the real-gauge RHB extraction convention. -/
def bcsPairHoleAmplitude (d : CanonicalBCSPairData) : ℝ :=
  if d.occupation = 1 then 1 else d.anomalous / bcsPairParticleAmplitude d

theorem bcsPairParticleAmplitude_sq (d : CanonicalBCSPairData) :
    bcsPairParticleAmplitude d ^ 2 = 1 - d.occupation := by
  unfold bcsPairParticleAmplitude
  exact Real.sq_sqrt (by linarith [d.occupation_le_one])

theorem bcsPairParticleAmplitude_pos {d : CanonicalBCSPairData}
    (hn : d.occupation < 1) : 0 < bcsPairParticleAmplitude d := by
  unfold bcsPairParticleAmplitude
  exact Real.sqrt_pos.mpr (sub_pos.mpr hn)

theorem bcsPairHoleAmplitude_sq (d : CanonicalBCSPairData) :
    bcsPairHoleAmplitude d ^ 2 = d.occupation := by
  by_cases hn : d.occupation = 1
  · simp [bcsPairHoleAmplitude, hn]
  · have hnlt : d.occupation < 1 := lt_of_le_of_ne d.occupation_le_one hn
    have hu : 0 < bcsPairParticleAmplitude d := bcsPairParticleAmplitude_pos hnlt
    have hden : 1 - d.occupation ≠ 0 := by linarith
    have hhole : bcsPairHoleAmplitude d =
        d.anomalous / bcsPairParticleAmplitude d := by
      simp [bcsPairHoleAmplitude, hn]
    rw [hhole, div_pow, d.purity, bcsPairParticleAmplitude_sq]
    field_simp [hden]

theorem bcsPairParticle_mul_hole (d : CanonicalBCSPairData) :
    bcsPairParticleAmplitude d * bcsPairHoleAmplitude d = d.anomalous := by
  by_cases hn : d.occupation = 1
  · have hκ : d.anomalous = 0 := by
      have hsquare : d.anomalous ^ 2 = 0 := by
        rw [d.purity, hn]
        ring
      nlinarith
    simp [bcsPairParticleAmplitude, bcsPairHoleAmplitude, hn, hκ]
  · have hnlt : d.occupation < 1 := lt_of_le_of_ne d.occupation_le_one hn
    have hu : 0 < bcsPairParticleAmplitude d := bcsPairParticleAmplitude_pos hnlt
    have hhole : bcsPairHoleAmplitude d =
        d.anomalous / bcsPairParticleAmplitude d := by
      simp [bcsPairHoleAmplitude, hn]
    rw [hhole]
    exact mul_div_cancel₀ d.anomalous hu.ne'

theorem bcsPairAmplitudes_normalized (d : CanonicalBCSPairData) :
    bcsPairParticleAmplitude d ^ 2 + bcsPairHoleAmplitude d ^ 2 = 1 := by
  rw [bcsPairParticleAmplitude_sq, bcsPairHoleAmplitude_sq]
  ring

/-- Affine degree-one Majorana polynomial of one canonical pair, with root `z=v/u`. -/
def bcsPairMajoranaPolynomial (d : CanonicalBCSPairData) (z : ℂ) : ℂ :=
  (bcsPairParticleAmplitude d : ℂ) * z - (bcsPairHoleAmplitude d : ℂ)

/-- The canonical pair's stellar coordinate. `none` denotes the point at infinity when `u=0`. -/
def bcsPairMajoranaStar (d : CanonicalBCSPairData) : Option ℂ :=
  if d.occupation = 1 then none
  else some (((bcsPairHoleAmplitude d / bcsPairParticleAmplitude d : ℝ) : ℂ))

/-- Homogeneous degree-one Majorana polynomial in projective coordinates `(U,V)`, with affine
coordinate `z=V/U`. -/
def bcsPairMajoranaHomogeneousPolynomial (d : CanonicalBCSPairData)
    (U V : ℂ) : ℂ :=
  (bcsPairParticleAmplitude d : ℂ) * V - (bcsPairHoleAmplitude d : ℂ) * U

/-- Projective representative for the extracted star: `(1,z)` for a finite root and `(0,1)` at
infinity. -/
def bcsPairProjectivePoint (d : CanonicalBCSPairData) : ℂ × ℂ :=
  match bcsPairMajoranaStar d with
  | none => (0, 1)
  | some z => (1, z)

theorem bcsPairProjectivePoint_ne_zero (d : CanonicalBCSPairData) :
    bcsPairProjectivePoint d ≠ (0, 0) := by
  by_cases hn : d.occupation = 1 <;>
    simp [bcsPairProjectivePoint, bcsPairMajoranaStar, hn]

theorem bcsPairMajoranaPolynomial_root (d : CanonicalBCSPairData) :
    match bcsPairMajoranaStar d with
    | none => bcsPairParticleAmplitude d = 0
    | some z => bcsPairMajoranaPolynomial d z = 0 := by
  by_cases hn : d.occupation = 1
  · simp [bcsPairMajoranaStar, bcsPairParticleAmplitude, hn]
  · have hnlt : d.occupation < 1 := lt_of_le_of_ne d.occupation_le_one hn
    have hu : 0 < bcsPairParticleAmplitude d := bcsPairParticleAmplitude_pos hnlt
    have huC : (bcsPairParticleAmplitude d : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    have hroot :
        (bcsPairParticleAmplitude d : ℂ) *
            ((bcsPairHoleAmplitude d / bcsPairParticleAmplitude d : ℝ) : ℂ) -
          (bcsPairHoleAmplitude d : ℂ) = 0 := by
      rw [Complex.ofReal_div]
      field_simp [huC]
      ring
    simpa [bcsPairMajoranaStar, hn, bcsPairMajoranaPolynomial] using hroot

theorem bcsPairHomogeneousPolynomial_affine (d : CanonicalBCSPairData) (z : ℂ) :
    bcsPairMajoranaHomogeneousPolynomial d 1 z = bcsPairMajoranaPolynomial d z := by
  simp [bcsPairMajoranaHomogeneousPolynomial, bcsPairMajoranaPolynomial]

/-- The homogeneous linear polynomial vanishes at the extracted projective star, including the
infinite star at complete occupation. -/
theorem bcsPairHomogeneousPolynomial_vanishes_at_star (d : CanonicalBCSPairData) :
    bcsPairMajoranaHomogeneousPolynomial d
      (bcsPairProjectivePoint d).1 (bcsPairProjectivePoint d).2 = 0 := by
  by_cases hn : d.occupation = 1
  · have hu : bcsPairParticleAmplitude d = 0 := by
      simp [bcsPairParticleAmplitude, hn]
    simp [bcsPairProjectivePoint, bcsPairMajoranaStar, bcsPairMajoranaHomogeneousPolynomial,
      hn, hu]
  · have hroot := bcsPairMajoranaPolynomial_root d
    simp [bcsPairMajoranaStar, hn] at hroot
    have hroot' :
        bcsPairMajoranaPolynomial d
          (((bcsPairHoleAmplitude d / bcsPairParticleAmplitude d : ℝ) : ℂ)) = 0 := by
      simpa only [Complex.ofReal_div] using hroot
    simpa [bcsPairProjectivePoint, bcsPairMajoranaStar, hn,
      bcsPairMajoranaHomogeneousPolynomial, bcsPairMajoranaPolynomial] using hroot'

/-- The exact complex spinor reconstructed from the real canonical BCS pair. -/
def bcsPairSpinor (d : CanonicalBCSPairData) : ℂ × ℂ :=
  ((bcsPairParticleAmplitude d : ℂ), (bcsPairHoleAmplitude d : ℂ))

theorem bcsPairSpinor_normalized (d : CanonicalBCSPairData) :
    ‖(bcsPairSpinor d).1‖ ^ 2 + ‖(bcsPairSpinor d).2‖ ^ 2 = 1 := by
  have hu : ‖(bcsPairParticleAmplitude d : ℂ)‖ ^ 2 =
      bcsPairParticleAmplitude d ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hv : ‖(bcsPairHoleAmplitude d : ℂ)‖ ^ 2 =
      bcsPairHoleAmplitude d ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [bcsPairSpinor, hu, hv, bcsPairAmplitudes_normalized]

/-- The pair pseudospin Bloch vector lies exactly on the unit sphere. -/
theorem bcsPairBlochVector_unit_sphere (d : CanonicalBCSPairData) :
    blochNormSq (blochVector (bcsPairSpinor d).1 (bcsPairSpinor d).2) = 1 := by
  apply blochVector_unit_sphere
  exact bcsPairSpinor_normalized d

/-- Its third Bloch coordinate is `1 - 2n`, so the equator condition is exactly half occupation. -/
theorem bcsPairBloch_z (d : CanonicalBCSPairData) :
    blochVector (bcsPairSpinor d).1 (bcsPairSpinor d).2 2 = 1 - 2 * d.occupation := by
  have hu : ‖(bcsPairParticleAmplitude d : ℂ)‖ ^ 2 =
      bcsPairParticleAmplitude d ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hv : ‖(bcsPairHoleAmplitude d : ℂ)‖ ^ 2 =
      bcsPairHoleAmplitude d ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  change ‖(bcsPairParticleAmplitude d : ℂ)‖ ^ 2 -
      ‖(bcsPairHoleAmplitude d : ℂ)‖ ^ 2 = 1 - 2 * d.occupation
  rw [hu, hv, bcsPairParticleAmplitude_sq, bcsPairHoleAmplitude_sq]
  ring

theorem bcsPairBloch_x (d : CanonicalBCSPairData) :
    blochVector (bcsPairSpinor d).1 (bcsPairSpinor d).2 0 = 2 * d.anomalous := by
  have hreal :
      (star (bcsPairParticleAmplitude d : ℂ) *
        (bcsPairHoleAmplitude d : ℂ)).re =
          bcsPairParticleAmplitude d * bcsPairHoleAmplitude d := by
    simp [Complex.mul_re]
  simp only [bcsPairSpinor, blochVector, Matrix.cons_val_zero]
  rw [hreal, bcsPairParticle_mul_hole]

theorem bcsPairBloch_y (d : CanonicalBCSPairData) :
    blochVector (bcsPairSpinor d).1 (bcsPairSpinor d).2 1 = 0 := by
  have hreal :
      (star (bcsPairParticleAmplitude d : ℂ) *
        (bcsPairHoleAmplitude d : ℂ)).im = 0 := by
    simp [Complex.mul_im]
  simp only [bcsPairSpinor, blochVector, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hreal]
  ring

/-- Exact real-gauge Bloch output matching the Julia pair coordinates
`(2κ, 0, 1-2n)`. -/
theorem bcsPairBlochVector_eq_data (d : CanonicalBCSPairData) :
    blochVector (bcsPairSpinor d).1 (bcsPairSpinor d).2 =
      ![2 * d.anomalous, 0, 1 - 2 * d.occupation] := by
  funext i
  fin_cases i
  · exact bcsPairBloch_x d
  · exact bcsPairBloch_y d
  · exact bcsPairBloch_z d

/-- In the open occupation interval the extracted star agrees with the existing spinor ratio
`majoranaStar u v = v/u`. -/
theorem bcsPairMajoranaStar_eq_spinor_ratio (d : CanonicalBCSPairData)
    (hn : d.occupation < 1) :
    bcsPairMajoranaStar d =
      some (majoranaStar (bcsPairParticleAmplitude d : ℂ)
        (bcsPairHoleAmplitude d : ℂ)) := by
  have hne : d.occupation ≠ 1 := ne_of_lt hn
  simp [bcsPairMajoranaStar, hne, majoranaStar, Complex.ofReal_div]

/-- In the open chart, the root reconstructed from `(n,κ)` is exactly `κ/(1-n)`.
This is the algebraic expression used by the Julia extractor after `u=sqrt(1-n)`. -/
theorem bcsPairMajoranaStar_eq_anomalous_over_vacancy (d : CanonicalBCSPairData)
    (hn : d.occupation < 1) :
    bcsPairMajoranaStar d =
      some ((((d.anomalous / (1 - d.occupation) : ℝ) : ℂ))) := by
  have hne : d.occupation ≠ 1 := ne_of_lt hn
  have hu : 0 < bcsPairParticleAmplitude d := bcsPairParticleAmplitude_pos hn
  have hden : 1 - d.occupation ≠ 0 := by linarith
  have hquot : bcsPairHoleAmplitude d / bcsPairParticleAmplitude d =
      d.anomalous / (1 - d.occupation) := by
    have hhole : bcsPairHoleAmplitude d =
        d.anomalous / bcsPairParticleAmplitude d := by
      simp [bcsPairHoleAmplitude, hne]
    rw [hhole]
    calc d.anomalous / bcsPairParticleAmplitude d /
          bcsPairParticleAmplitude d = d.anomalous /
            bcsPairParticleAmplitude d ^ 2 := by
              field_simp [hu.ne']
      _ = d.anomalous / (1 - d.occupation) := by
          rw [bcsPairParticleAmplitude_sq]
  simp [bcsPairMajoranaStar, hne, hquot]

/-- The extracted Bloch vector is equatorial exactly at half occupation. -/
theorem bcsPair_bloch_equator_iff_half_occupied (d : CanonicalBCSPairData) :
    blochVector (bcsPairSpinor d).1 (bcsPairSpinor d).2 2 = 0 ↔
      d.occupation = 1 / 2 := by
  rw [bcsPairBloch_z]
  constructor <;> intro h <;> linarith

/-- Goldstone `U(1)` phase rotation `(u, v) ↦ (e^{i φ / 2} u, e^{-i φ / 2} v)`. -/
def goldstoneU1Spinor (φ : ℝ) (u v : ℂ) : ℂ × ℂ :=
  (Complex.exp (Complex.I * (φ / 2)) * u, Complex.exp (-Complex.I * (φ / 2)) * v)

theorem goldstoneU1Spinor_preserves_norm (φ : ℝ) (u v : ℂ) :
    ‖(goldstoneU1Spinor φ u v).1‖ = ‖u‖ ∧ ‖(goldstoneU1Spinor φ u v).2‖ = ‖v‖ := by
  have h1 : ‖Complex.exp (Complex.I * ((φ : ℂ) / 2))‖ = 1 := by
    have harg : Complex.I * ((φ : ℂ) / 2) = ((φ / 2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (φ / 2)
  have h2 : ‖Complex.exp (-Complex.I * ((φ : ℂ) / 2))‖ = 1 := by
    have harg : -Complex.I * ((φ : ℂ) / 2) = ((-(φ / 2) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (-(φ / 2))
  simp only [goldstoneU1Spinor, norm_mul]
  rw [h1, h2, one_mul, one_mul]
  exact ⟨rfl, rfl⟩

theorem goldstoneU1Spinor_bloch_action (φ : ℝ) (u v : ℂ) :
    let uv' := goldstoneU1Spinor φ u v
    blochVector uv'.1 uv'.2 0 =
      Real.cos φ * blochVector u v 0 + Real.sin φ * blochVector u v 1 ∧
    blochVector uv'.1 uv'.2 1 =
      -Real.sin φ * blochVector u v 0 + Real.cos φ * blochVector u v 1 ∧
    blochVector uv'.1 uv'.2 2 = blochVector u v 2 := by
  intro uv'
  have hprod : star uv'.1 * uv'.2 = Complex.exp (-Complex.I * (φ : ℂ)) * (star u * v) := by
    dsimp [uv', goldstoneU1Spinor]
    have hstar : starRingEnd ℂ (Complex.exp (Complex.I * ((φ : ℂ) / 2))) =
        Complex.exp (-Complex.I * ((φ : ℂ) / 2)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp [map_div₀, map_ofNat]
    rw [map_mul, hstar]
    calc
      Complex.exp (-Complex.I * ((φ : ℂ) / 2)) * (starRingEnd ℂ u) *
          (Complex.exp (-Complex.I * ((φ : ℂ) / 2)) * v)
          = (Complex.exp (-Complex.I * ((φ : ℂ) / 2)) *
              Complex.exp (-Complex.I * ((φ : ℂ) / 2))) * (star u * v) := by
              change _ = (Complex.exp (-Complex.I * ((φ : ℂ) / 2)) *
                Complex.exp (-Complex.I * ((φ : ℂ) / 2))) * (starRingEnd ℂ u * v)
              ring
      _ = Complex.exp (-Complex.I * (φ : ℂ)) * (star u * v) := by
          rw [← Complex.exp_add]
          congr 2
          ring
  have hexp : Complex.exp (-Complex.I * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    have harg : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, Complex.exp_ofReal_mul_I]
    simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hnorm := goldstoneU1Spinor_preserves_norm φ u v
  refine ⟨?_, ?_, ?_⟩
  · simp only [blochVector, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hprod, hexp]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [blochVector, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hprod, hexp]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  · simp only [blochVector, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [hnorm.1, hnorm.2]

theorem goldstoneU1Spinor_majoranaStar {u : ℂ} (hu : u ≠ 0) (φ : ℝ) (v : ℂ) :
    let uv' := goldstoneU1Spinor φ u v
    majoranaStar uv'.1 uv'.2 = Complex.exp (-Complex.I * φ) * majoranaStar u v ∧
    ‖majoranaStar uv'.1 uv'.2‖ = ‖majoranaStar u v‖ := by
  intro uv'
  have h1 : Complex.exp (Complex.I * ((φ : ℂ) / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hstar : majoranaStar uv'.1 uv'.2 =
      Complex.exp (-Complex.I * (φ : ℂ)) * majoranaStar u v := by
    dsimp [uv', goldstoneU1Spinor, majoranaStar]
    have hexp_ratio :
        Complex.exp (-Complex.I * ((φ : ℂ) / 2)) /
          Complex.exp (Complex.I * ((φ : ℂ) / 2)) =
        Complex.exp (-Complex.I * (φ : ℂ)) := by
      rw [← Complex.exp_sub]
      congr 1
      ring
    calc
      Complex.exp (-Complex.I * ((φ : ℂ) / 2)) * v /
          (Complex.exp (Complex.I * ((φ : ℂ) / 2)) * u)
          = (Complex.exp (-Complex.I * ((φ : ℂ) / 2)) /
              Complex.exp (Complex.I * ((φ : ℂ) / 2))) * (v / u) := by
            field_simp [h1, hu]
      _ = Complex.exp (-Complex.I * (φ : ℂ)) * (v / u) := by rw [hexp_ratio]
  refine ⟨hstar, ?_⟩
  rw [hstar, norm_mul]
  have hnorm_exp : ‖Complex.exp (-Complex.I * (φ : ℂ))‖ = 1 := by
    have harg : -Complex.I * (φ : ℂ) = ((-φ : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I (-φ)
  rw [hnorm_exp, one_mul]

/-- Andreev / Majorana superposition `γ = u • c + star u • star c` across the two CAR sheets. -/
def majoranaSuperposition {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : ℂ) (c : A) : A :=
  u • c + star u • star c

theorem majoranaSuperposition_selfAdjoint {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    [StarModule ℂ A] (u : ℂ) (c : A) :
    star (majoranaSuperposition u c) = majoranaSuperposition u c := by
  simp [majoranaSuperposition, star_add, star_smul, star_star, add_comm]

theorem majoranaSuperposition_sq_of_car {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u : ℂ) (c : A) (hc2 : c * c = 0) (hcar : c * star c + star c * c = 1) :
    majoranaSuperposition u c * majoranaSuperposition u c =
      ((‖u‖ ^ 2 : ℝ) : ℂ) • (1 : A) := by
  have hcstar2 : star c * star c = 0 := by
    have h := congrArg star hc2
    simpa [star_mul] using h
  have hu : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hsu : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, hu]
  dsimp [majoranaSuperposition]
  calc
    (u • c + star u • star c) * (u • c + star u • star c)
        = (u * u) • (c * c) + (star u * u) • (c * star c) +
          (u * star u) • (star c * c) + (star u * star u) • (star c * star c) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
            smul_smul]
          abel
    _ = ((‖u‖ ^ 2 : ℝ) : ℂ) • (c * star c + star c * c) := by
          rw [hc2, hcstar2, smul_zero, smul_zero, add_zero, zero_add, hu, hsu, smul_add]
    _ = ((‖u‖ ^ 2 : ℝ) : ℂ) • (1 : A) := by rw [hcar]

theorem majoranaSuperposition_anticomm_of_car {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
    (u₁ u₂ : ℂ) (c : A) (hc2 : c * c = 0) (hcar : c * star c + star c * c = 1)
    (horth : u₁ * star u₂ + star u₁ * u₂ = 0) :
    majoranaSuperposition u₁ c * majoranaSuperposition u₂ c +
      majoranaSuperposition u₂ c * majoranaSuperposition u₁ c = 0 := by
  have hcstar2 : star c * star c = 0 := by
    have h := congrArg star hc2
    simpa [star_mul] using h
  have hcross1 : star u₂ * u₁ + star u₁ * u₂ = u₁ * star u₂ + star u₁ * u₂ := by
    rw [mul_comm (star u₂) u₁]
  have hcross2 : u₂ * star u₁ + u₁ * star u₂ = u₁ * star u₂ + star u₁ * u₂ := by
    rw [mul_comm u₂ (star u₁), add_comm]
  dsimp [majoranaSuperposition]
  calc
    (u₁ • c + star u₁ • star c) * (u₂ • c + star u₂ • star c) +
        (u₂ • c + star u₂ • star c) * (u₁ • c + star u₁ • star c)
        = (u₂ * u₁ + u₁ * u₂) • (c * c) +
          (star u₂ * u₁ + star u₁ * u₂) • (c * star c) +
          (u₂ * star u₁ + u₁ * star u₂) • (star c * c) +
          (star u₂ * star u₁ + star u₁ * star u₂) • (star c * star c) := by
          simp only [add_mul, mul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_add,
            smul_smul, add_smul]
          abel
    _ = (u₁ * star u₂ + star u₁ * u₂) • (c * star c + star c * c) := by
          rw [hc2, hcstar2, hcross1, hcross2, smul_zero, smul_zero, add_zero, zero_add, smul_add]
    _ = (u₁ * star u₂ + star u₁ * u₂) • (1 : A) := by rw [hcar]
    _ = 0 := by rw [horth, zero_smul]

end MajoranaEquator

/-! ## Section F: Cayley Transform & Parabolic vs. Elliptic Möbius Translation -/

section CayleyMobius

/-- Cayley transform `w ↦ (w - i) / (w + i)` mapping the upper half-plane to the unit disk
and the real axis to the unit circle / Shilov boundary equator. -/
def cayleyTransform (w : ℂ) : ℂ := (w - Complex.I) / (w + Complex.I)

theorem add_I_ne_zero_of_im_nonneg {w : ℂ} (hw : 0 ≤ w.im) :
    w + Complex.I ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at him
  linarith [hw]

theorem one_sub_normSq_cayleyTransform {w : ℂ} (hw : w + Complex.I ≠ 0) :
    1 - ‖cayleyTransform w‖ ^ 2 = 4 * w.im / ‖w + Complex.I‖ ^ 2 := by
  have hn : ‖w + Complex.I‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hplus : ‖w + Complex.I‖ ^ 2 = w.re ^ 2 + (w.im + 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.I_re, add_zero, Complex.add_im, Complex.I_im]
    ring
  have hminus : ‖w - Complex.I‖ ^ 2 = w.re ^ 2 + (w.im - 1) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.I_re, sub_zero, Complex.sub_im, Complex.I_im]
    ring
  rw [cayleyTransform, norm_div, div_pow, one_sub_div (pow_ne_zero 2 hn), hplus, hminus]
  have hdiff : (w.re ^ 2 + (w.im + 1) ^ 2) - (w.re ^ 2 + (w.im - 1) ^ 2) = 4 * w.im := by ring
  rw [hdiff]

theorem cayleyTransform_norm_lt_one_iff {w : ℂ} (hw : w + Complex.I ≠ 0) :
    ‖cayleyTransform w‖ < 1 ↔ 0 < w.im := by
  have hden : 0 < ‖w + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hid := one_sub_normSq_cayleyTransform hw
  have hnn : 0 ≤ ‖cayleyTransform w‖ := norm_nonneg _
  constructor
  · intro h
    have hpos : 0 < 1 - ‖cayleyTransform w‖ ^ 2 := by nlinarith
    rw [hid] at hpos
    exact (div_pos_iff_of_pos_right hden).mp hpos |> fun hp => by linarith
  · intro him
    have hpos : 0 < 1 - ‖cayleyTransform w‖ ^ 2 := by
      rw [hid]
      exact div_pos (by linarith) hden
    nlinarith

theorem cayleyTransform_norm_eq_one_iff {w : ℂ} (hw : w + Complex.I ≠ 0) :
    ‖cayleyTransform w‖ = 1 ↔ w.im = 0 := by
  have hden : ‖w + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hid := one_sub_normSq_cayleyTransform hw
  have hnn : 0 ≤ ‖cayleyTransform w‖ := norm_nonneg _
  constructor
  · intro h
    have hz : 1 - ‖cayleyTransform w‖ ^ 2 = 0 := by rw [h]; ring
    rw [hid, div_eq_zero_iff] at hz
    rcases hz with hnum | hden0
    · linarith
    · exact absurd hden0 hden
  · intro him
    have hz : 1 - ‖cayleyTransform w‖ ^ 2 = 0 := by rw [hid, him]; simp
    nlinarith

theorem cayleyTransform_one_lt_norm_iff {w : ℂ} (hw : w + Complex.I ≠ 0) :
    1 < ‖cayleyTransform w‖ ↔ w.im < 0 := by
  have hden : 0 < ‖w + Complex.I‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hid := one_sub_normSq_cayleyTransform hw
  have hnn : 0 ≤ ‖cayleyTransform w‖ := norm_nonneg _
  constructor
  · intro h
    have hneg : 1 - ‖cayleyTransform w‖ ^ 2 < 0 := by nlinarith
    rw [hid, div_neg_iff] at hneg
    rcases hneg with ⟨hnum, _⟩ | ⟨_, hden_neg⟩
    · linarith
    · linarith
  · intro him
    have hneg : 1 - ‖cayleyTransform w‖ ^ 2 < 0 := by
      rw [hid]
      exact div_neg_of_neg_of_pos (by linarith) hden
    nlinarith

/-- Elliptic Möbius rotation `z ↦ e^{i ω t} z` fixing `0` (and `∞`). -/
def ellipticMobius (ω t : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (ω * t)) * z

theorem ellipticMobius_norm (ω t : ℝ) (z : ℂ) :
    ‖ellipticMobius ω t z‖ = ‖z‖ := by
  dsimp [ellipticMobius]
  have harg : Complex.I * ((ω : ℂ) * (t : ℂ)) = ((ω * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul]

theorem ellipticMobius_zero_fixed (ω t : ℝ) :
    ellipticMobius ω t 0 = 0 := by
  simp [ellipticMobius]

theorem ellipticMobius_group (ω s t : ℝ) (z : ℂ) :
    ellipticMobius ω s (ellipticMobius ω t z) = ellipticMobius ω (s + t) z := by
  dsimp [ellipticMobius]
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Parabolic Möbius shear generator `!![0, 1; 0, 0]`. -/
def parabolicShear : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

theorem parabolicShear_sq_zero :
    parabolicShear * parabolicShear = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [parabolicShear, Matrix.mul_apply, Fin.sum_univ_two]

theorem parabolicShear_exp (t : ℂ) :
    NormedSpace.exp (t • parabolicShear) = 1 + t • parabolicShear := by
  have hsq : (t • parabolicShear) ^ 2 = 0 := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul, parabolicShear_sq_zero, smul_zero]
  have hpow : ∀ n : ℕ, n ∉ ({0, 1} : Finset ℕ) → (t • parabolicShear) ^ n = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn2
    rw [hk, pow_add, hsq, zero_mul]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => by rw [hpow n hn, smul_zero])]
  simp

theorem parabolicShear_action_affine (t w : ℂ) :
    (NormedSpace.exp (t • parabolicShear)).mulVec ![w, 1] = ![w + t, 1] := by
  rw [parabolicShear_exp]
  ext i
  fin_cases i <;>
    simp [parabolicShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem parabolicShear_action_ratio (t w : ℂ) :
    let v := (NormedSpace.exp (t • parabolicShear)).mulVec ![w, 1]
    v 0 / v 1 = w + t := by
  intro v
  dsimp [v]
  rw [parabolicShear_action_affine]
  simp

theorem parabolicShear_preserves_shilov_boundary (t : ℝ) {w : ℂ} (hw : w.im = 0) :
    let v := (NormedSpace.exp ((t : ℂ) • parabolicShear)).mulVec ![w, 1]
    (v 0 / v 1).im = 0 := by
  intro v
  have hv : v 0 / v 1 = w + (t : ℂ) := parabolicShear_action_ratio (t : ℂ) w
  rw [hv]
  simp [hw]

theorem parabolicShear_unique_fixed_point {t : ℂ} (ht : t ≠ 0) :
    (NormedSpace.exp (t • parabolicShear)).mulVec ![1, 0] = ![1, 0] ∧
    ∀ w z lam : ℂ, z ≠ 0 →
      (NormedSpace.exp (t • parabolicShear)).mulVec ![w, z] = lam • ![w, z] → False := by
  rw [parabolicShear_exp]
  constructor
  · ext i
    fin_cases i <;>
      simp [parabolicShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro w z lam hz hfix
    have h0 := congrFun hfix 0
    have h1 := congrFun hfix 1
    simp [parabolicShear, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    have hlam : lam = 1 := by
      have : (lam - 1) * z = 0 := by linear_combination -h1
      rcases mul_eq_zero.mp this with hlam0 | hz0
      · exact sub_eq_zero.mp hlam0
      · exact absurd hz0 hz
    rw [hlam, one_mul] at h0
    have htz : t * z = 0 := by linear_combination h0
    rcases mul_eq_zero.mp htz with ht0 | hz0
    · exact ht ht0
    · exact absurd hz0 hz

end CayleyMobius

end InfoGeometry.Physics.MajoranaEquatorZitterbewegungDrazinBridge
