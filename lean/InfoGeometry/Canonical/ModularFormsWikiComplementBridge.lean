/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Mathlib.NumberTheory.ModularForms.Petersson
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.Analysis.Calculus.Deriv.Inv
import InfoGeometry.Compatibility.MathlibModularShadow
import InfoGeometry.Thermodynamics.SouriauModularS
import InfoGeometry.GrandUnification.SiegelModuliSpace
import InfoGeometry.Canonical.E8RootDecomposition

set_option autoImplicit false

/-!
# Modular Forms: Finite Algebraic Complement Bridge

This module records finite and algebraic facts adjacent to classical modular forms. It does not
construct the compactified modular curve, Hodge bundle, theta series of lattices, classical Hecke
actions on modular-form spaces, or the Siegel symplectic-group action. The statements below are
limited to the Lean carriers and hypotheses appearing in their types:

1. **Real-Core ↔ Mathlib `SL(2, ℤ)` Generators (`S`, `T`):**
   * Bridges `InfoGeometry.Algebraic.matrixT` directly to `ModularGroup.T` and
     `PositiveSouriauTemperature.modularS` directly to `sl2zToSL2R ModularGroup.S`.
   * Proves `f (S • z) = z ^ k * f z` and `f (T • z) = f z` for `f : ModularForm 𝒮ℒ k`, and
     exposes `SlashInvariantForm.slash_action_generators_SL2Z`.
2. **Lattice-Basis Homogeneity ↔ Upper-Half-Plane Slash Invariance (without regularity):**
   * Defines `IsLatticeModularWeight k F` for homogeneous lattice-basis functions `F ω₁ ω₂` and
     constructs explicit inverse maps `latticeToUHP` and `uhpToLattice`, proving equivalence of
     weight-`k` `SL(2, ℤ)` slash-invariance and lattice basis/scaling homogeneity.
3. **Level-1 Dimensions, Eisenstein/Cusp Decomposition, Weight-8 Uniqueness, & Subgroup Restriction:**
   * Records `Module.rank ℂ (ModularForm 𝒮ℒ k)` for `k ∈ {0, 2, 4, 6, 8, 10, 12, 14}`.
   * Proves existence of a constant-term/Eisenstein plus cusp-form decomposition for natural even
     weights `k ≥ 4` at level one; uniqueness is not established by this declaration.
   * Proves normalized weight-8 uniqueness for Mathlib's level-one modular-form carrier. This
     is not itself a theorem about lattice theta series; applying it to Milnor's example would
     additionally require proving that the two lattice theta series are normalized weight-8
     forms.
   * Proves congruence-subgroup divisibility inclusions and injective restriction maps on modular
     and cusp forms. These are subgroup pullbacks, not the full collection of classical oldform
     degeneracy maps or the Atkin–Lehner newform decomposition.
4. **Coefficient-Sequence Operator Model (not a modular-form Hecke action):**
   * Defines a linear operator on arbitrary complex sequences using a Hecke-style coefficient
     formula and proves algebraic commutation/eigenvector consequences for that operator. No
     modular-form space is acted on by this operator. A conditional corollary applies its
     prime-square recurrence to the actual level-one `qExpansion` coefficients when that
     coefficient sequence is assumed to be an eigenvector; the eigenform correspondence remains
     unconstructed.
5. **Weight-2 Differential Invariance & Generic Character 1-Cocycles:**
   * Proves `HasDerivAt` for the complex Möbius fractional linear map `(a z + b) / (c z + d)` on
     `ℍ` giving derivative `(c z + d) ^ (-2 : ℤ)` and weight-2 `1`-form invariance
     `f (γ • z) * deriv (moebiusC γ) z = f z`.
   * Proves the exact factor law for an arbitrary group character `ε : Γ →* ℂˣ`; this does not
     impose the extra structure of a Dirichlet nebentypus.
6. **Siegel Matrix Algebra Identities (without a group action):**
   * Proves a matrix inverse-cancellation identity and its determinant consequence for arbitrary
     matrices under an invertibility hypothesis. No Siegel automorphy factor or symplectic action
     is defined by these lemmas.

### Honest Scope & Remaining Closure Debt
* Analytic Petersson integration over a fundamental domain `Γ \ ℍ`, full Atkin–Lehner
  newform orthogonal complements, the algebraic-geometry Kodaira–Spencer isomorphism `ω^⊗2 ≅ K_X(D)`
  on compactified modular curves `X_0(N)`, Deligne's Weil-conjecture bound `|τ(p)| ≤ 2 p^{11/2}`,
  non-holomorphic Maass wave forms / mock theta functions, Hilbert modular forms, analytic
  Fourier–Jacobi / Siegel modular form spaces, and Wiles' modularity theorem remain open closure
  debt outside what is already in Mathlib (`Mathlib.NumberTheory.ModularForms.*`).
-/

noncomputable section

namespace InfoGeometry.Canonical.ModularFormsWikiComplementBridge

open Complex Matrix UpperHalfPlane ModularGroup CongruenceSubgroup ModularForm
  SlashInvariantForm SlashInvariantFormClass
open scoped BigOperators MatrixGroups

/-! ## 1. Real-Core ↔ Mathlib `SL(2, ℤ)` Generator & Automorphy Bridge -/

/-- The real-core matrix `InfoGeometry.Algebraic.matrixT` is identical to `ModularGroup.T`. -/
theorem matrixT_eq_modularGroup_T :
    InfoGeometry.Algebraic.matrixT = ModularGroup.T := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The standard modular generators do not commute: `S T` and `T S` differ already in their
upper-left matrix entry. -/
theorem modularGroup_ST_matrices_ne_TS :
    ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
        (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) ≠
      ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) *
        (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) := by
  intro h
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℤ => A 0 0) h
  norm_num [ModularGroup.S, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- The standard generators provide an explicit pair of noncommuting integer matrices. -/
theorem exists_noncommuting_modular_generator_matrices :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℤ, A * B ≠ B * A :=
  ⟨ModularGroup.S, ModularGroup.T, modularGroup_ST_matrices_ne_TS⟩

/-- Noncommutativity of the standard modular generators in `SL(2, ℤ)`, witnessed by their
underlying matrix products. -/
theorem modularGroup_ST_ne_TS : ModularGroup.S * ModularGroup.T ≠
    ModularGroup.T * ModularGroup.S := by
  intro h
  have hmat := congrArg (fun γ : SL(2, ℤ) => (γ : Matrix (Fin 2) (Fin 2) ℤ)) h
  have hmat' :
      ((ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ) *
          (ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ)) =
        ((ModularGroup.T : Matrix (Fin 2) (Fin 2) ℤ) *
          (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ)) := by
    simpa only [Matrix.SpecialLinearGroup.coe_mul] using hmat
  exact modularGroup_ST_matrices_ne_TS hmat'

/-- The Souriau modular-`S` element lifts cleanly from `ModularGroup.S` via `sl2zToSL2R`. -/
theorem modularS_eq_map_modularGroup_S :
    InfoGeometry.Thermodynamics.PositiveSouriauTemperature.modularS =
      InfoGeometry.Algebraic.sl2zToSL2R ModularGroup.S := by
  ext i j
  change InfoGeometry.Thermodynamics.PositiveSouriauTemperature.modularS.1 i j =
      ((ModularGroup.S.1 i j : ℤ) : ℝ)
  fin_cases i <;> fin_cases j <;>
    norm_num [InfoGeometry.Thermodynamics.PositiveSouriauTemperature.modularS, ModularGroup.S]

/-- Standard inversion law `f (S • z) = z ^ k * f z` for level-1 modular forms. -/
theorem modularForm_S_law {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    f (ModularGroup.S • z) = (z : ℂ) ^ k * f z := by
  have hS : (f : ℍ → ℂ) ∣[k] ModularGroup.S = (f : ℍ → ℂ) := by
    rw [SL_slash]
    exact f.slash_action_eq' (ModularGroup.S : GL (Fin 2) ℝ) ⟨ModularGroup.S, rfl⟩
  have hval := congrFun hS z
  rw [SL_slash_apply, denom_S, _root_.zpow_neg] at hval
  have hz : (z : ℂ) ^ k ≠ 0 := zpow_ne_zero k z.ne_zero
  calc
    f (ModularGroup.S • z)
        = (f (ModularGroup.S • z) * ((z : ℂ) ^ k)⁻¹) * (z : ℂ) ^ k := by
          field_simp [hz]
    _ = (z : ℂ) ^ k * f z := by rw [hval, mul_comm]

/-- Standard translation periodicity `f (T • z) = f z` for level-1 modular forms. -/
theorem modularForm_T_law {k : ℤ} (f : ModularForm 𝒮ℒ k) (z : ℍ) :
    f (ModularGroup.T • z) = f z := by
  have hT : (f : ℍ → ℂ) ∣[k] ModularGroup.T = (f : ℍ → ℂ) := by
    rw [SL_slash]
    exact f.slash_action_eq' (ModularGroup.T : GL (Fin 2) ℝ) ⟨ModularGroup.T, rfl⟩
  have hval := congrFun hT z
  rw [SL_slash_apply, UpperHalfPlane.denom] at hval
  change f (ModularGroup.T • z) *
      ((ModularGroup.T 1 0 : ℂ) * z + (ModularGroup.T 1 1 : ℂ)) ^ (-k) = f z at hval
  simpa [ModularGroup.T, _root_.one_zpow] using hval

/-- Generator criterion on `SL(2, ℤ)`: slash invariance under `S` and `T` yields all `SL(2, ℤ)`. -/
theorem slash_invariant_SL2Z_of_S_T {f : ℍ → ℂ} {k : ℤ}
    (hS : f ∣[k] ModularGroup.S = f) (hT : f ∣[k] ModularGroup.T = f) :
    ∀ γ : SL(2, ℤ), f ∣[k] γ = f :=
  SlashInvariantForm.slash_action_generators_SL2Z hS hT

/-- Central parity obstruction for slash-invariant functions: if `-1` belongs to the acting
subgroup and the weight is odd, the underlying function vanishes. No holomorphy or cusp
boundedness assumptions are needed; the obstruction comes solely from the stabilizer action. -/
theorem odd_weight_slashInvariantFunction_eq_zero
    {F : Type*} {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    [FunLike F ℍ ℂ] [SlashInvariantFormClass F Γ k] [Γ.HasDetOne]
    (hneg : -1 ∈ Γ) (hk : Odd k) (f : F) :
    (f : ℍ → ℂ) = 0 := by
  ext z
  have hf := SlashInvariantForm.slash_action_eqn'' f hneg z
  rw [neg_smul, one_smul, denom_neg, denom_one, hk.neg_one_zpow] at hf
  have h2 : (2 : ℂ) * f z = 0 := by linear_combination hf
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-! ## 2. Lattice-Basis Homogeneity ↔ Upper-Half-Plane Slash Invariance -/

/-- Complex `SL(2, ℤ)`-invariance and degree-`(-k)` lattice homogeneity for functions on
positively oriented complex lattice bases `(ω₁, ω₂)` (`Im(ω₁ / ω₂) > 0`). -/
def IsLatticeModularWeight (k : ℤ) (F : ℂ → ℂ → ℂ) : Prop :=
  (∀ (α ω₁ ω₂ : ℂ), α ≠ 0 → 0 < (ω₁ / ω₂).im →
      F (α * ω₁) (α * ω₂) = α ^ (-k) * F ω₁ ω₂) ∧
  (∀ (γ : SL(2, ℤ)) (ω₁ ω₂ : ℂ), 0 < (ω₁ / ω₂).im →
      F ((γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂)
        ((γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂) = F ω₁ ω₂)

/-- De-homogenization from oriented lattice bases `(ω₁, ω₂)` to `ℍ` via `τ ↦ F(τ, 1)`. -/
def latticeToUHP (F : ℂ → ℂ → ℂ) (τ : ℍ) : ℂ :=
  F (τ : ℂ) 1

/-- Homogenization from functions on `ℍ` to weight-`(-k)` lattice-basis functions
`(ω₁, ω₂) ↦ ω₂ ^ (-k) * f(ω₁ / ω₂)`. -/
def uhpToLattice (k : ℤ) (f : ℍ → ℂ) (ω₁ ω₂ : ℂ) : ℂ :=
  if h : 0 < (ω₁ / ω₂).im then ω₂ ^ (-k) * f ⟨ω₁ / ω₂, h⟩ else 0

lemma uhpToLattice_pos {k : ℤ} (f : ℍ → ℂ) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    uhpToLattice k f ω₁ ω₂ = ω₂ ^ (-k) * f ⟨ω₁ / ω₂, h⟩ := by
  simp [uhpToLattice, h]

private lemma im_div_pos_ne_zero {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) : ω₂ ≠ 0 := by
  intro h0
  rw [h0, div_zero, Complex.zero_im] at h
  exact lt_irrefl 0 h

private lemma sl2z_gl_entry (γ : SL(2, ℤ)) (i j : Fin 2) :
    ((Matrix.SpecialLinearGroup.mapGL ℝ γ : GL (Fin 2) ℝ) i j : ℂ) = (γ i j : ℂ) :=
  by simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix, Matrix.map_apply]

private lemma lattice_basis_coe_smul (γ : SL(2, ℤ)) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    ((γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂) /
        ((γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂) =
      ↑(γ • (⟨ω₁ / ω₂, h⟩ : ℍ)) := by
  have hω₂ : ω₂ ≠ 0 := im_div_pos_ne_zero h
  let τ : ℍ := ⟨ω₁ / ω₂, h⟩
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hpos : 0 < g.det.val := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ)
    simp
  change ((γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂) /
      ((γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂) = ↑(g • τ)
  rw [UpperHalfPlane.coe_smul_of_det_pos hpos τ]
  have h1 : (γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂ = UpperHalfPlane.num g τ * ω₂ := by
    rw [UpperHalfPlane.num, sl2z_gl_entry, sl2z_gl_entry]
    change (γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂ =
      ((γ 0 0 : ℂ) * (ω₁ / ω₂) + (γ 0 1 : ℂ)) * ω₂
    field_simp [hω₂]
  have h2 : (γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂ = UpperHalfPlane.denom g τ * ω₂ := by
    rw [UpperHalfPlane.denom, sl2z_gl_entry, sl2z_gl_entry]
    change (γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂ =
      ((γ 1 0 : ℂ) * (ω₁ / ω₂) + (γ 1 1 : ℂ)) * ω₂
    field_simp [hω₂]
  rw [h1, h2, mul_div_mul_right _ _ hω₂]

/-- De-homogenizing a homogeneous `SL(2, ℤ)`-invariant lattice function yields a slash-invariant
function of weight `k` on `ℍ`. -/
theorem latticeToUHP_slash_invariant {k : ℤ} {F : ℂ → ℂ → ℂ}
    (hF : IsLatticeModularWeight k F) (γ : SL(2, ℤ)) :
    latticeToUHP F ∣[k] γ = latticeToUHP F := by
  ext τ
  rw [SL_slash_apply, latticeToUHP, latticeToUHP]
  let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
  have hpos : 0 < g.det.val := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ)
    simp
  have hden : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hhom := hF.1 (UpperHalfPlane.denom g τ) ↑(γ • τ) 1 hden (by simpa using (γ • τ).im_pos)
  have hnum : UpperHalfPlane.denom g τ * ↑(γ • τ) =
      (γ 0 0 : ℂ) * (τ : ℂ) + (γ 0 1 : ℂ) * 1 := by
    have hcoe : (↑(γ • τ) : ℂ) = UpperHalfPlane.num g τ / UpperHalfPlane.denom g τ :=
      UpperHalfPlane.coe_smul_of_det_pos hpos τ
    rw [hcoe, mul_div_cancel₀ _ hden, UpperHalfPlane.num, sl2z_gl_entry, sl2z_gl_entry, mul_one]
  have hden_eq : UpperHalfPlane.denom g τ * 1 =
      (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) * 1 := by
    rw [mul_one, UpperHalfPlane.denom, sl2z_gl_entry, sl2z_gl_entry, mul_one]
  have hinv := hF.2 γ (τ : ℂ) 1 hτ
  rw [← hnum, ← hden_eq, hhom] at hinv
  change F (↑(γ • τ)) 1 * (UpperHalfPlane.denom g τ) ^ (-k) = F (τ : ℂ) 1
  rw [mul_comm, hinv]

/-- Homogenizing a weight-`k` `SL(2, ℤ)` slash-invariant function on `ℍ` produces a
homogeneous `SL(2, ℤ)`-invariant lattice function. -/
theorem uhpToLattice_isLatticeModularWeight {k : ℤ} {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), f ∣[k] γ = f) :
    IsLatticeModularWeight k (uhpToLattice k f) := by
  refine ⟨?_, ?_⟩
  · intro α ω₁ ω₂ hα hω
    have him : 0 < ((α * ω₁) / (α * ω₂)).im := by
      simpa [mul_div_mul_left _ _ hα] using hω
    rw [uhpToLattice_pos f him, uhpToLattice_pos f hω]
    have hpt : (⟨(α * ω₁) / (α * ω₂), him⟩ : ℍ) = ⟨ω₁ / ω₂, hω⟩ := by
      ext
      exact mul_div_mul_left ω₁ ω₂ hα
    rw [hpt, mul_zpow, mul_assoc]
  · intro γ ω₁ ω₂ hω
    have hω₂ : ω₂ ≠ 0 := im_div_pos_ne_zero hω
    let τ : ℍ := ⟨ω₁ / ω₂, hω⟩
    let g : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ
    have him' : 0 < (((γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂) /
        ((γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂)).im := by
      rw [lattice_basis_coe_smul γ hω]
      exact (γ • τ).im_pos
    rw [uhpToLattice_pos f him', uhpToLattice_pos f hω]
    have hpt' : (⟨((γ 0 0 : ℂ) * ω₁ + (γ 0 1 : ℂ) * ω₂) /
        ((γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂), him'⟩ : ℍ) = γ • τ := by
      ext
      exact lattice_basis_coe_smul γ hω
    have hden' : (γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂ = UpperHalfPlane.denom g τ * ω₂ := by
      rw [UpperHalfPlane.denom, sl2z_gl_entry, sl2z_gl_entry]
      change (γ 1 0 : ℂ) * ω₁ + (γ 1 1 : ℂ) * ω₂ =
        ((γ 1 0 : ℂ) * (ω₁ / ω₂) + (γ 1 1 : ℂ)) * ω₂
      field_simp [hω₂]
    have hslash := congrFun (hf γ) τ
    rw [SL_slash_apply] at hslash
    change f (γ • τ) * UpperHalfPlane.denom g τ ^ (-k) = f τ at hslash
    rw [hpt', hden', mul_zpow]
    calc
      (UpperHalfPlane.denom g τ ^ (-k) * ω₂ ^ (-k)) * f (γ • τ)
          = ω₂ ^ (-k) * (f (γ • τ) * UpperHalfPlane.denom g τ ^ (-k)) := by ring
      _ = ω₂ ^ (-k) * f τ := by rw [hslash]

/-- Round-trip inversion `latticeToUHP (uhpToLattice k f) = f`. -/
theorem latticeToUHP_uhpToLattice (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    latticeToUHP (uhpToLattice k f) τ = f τ := by
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  rw [latticeToUHP, uhpToLattice_pos f hτ, _root_.one_zpow, one_mul]
  congr 1
  ext
  simp

/-- Round-trip inversion `uhpToLattice k (latticeToUHP F) = F` on all oriented lattice bases. -/
theorem uhpToLattice_latticeToUHP {k : ℤ} {F : ℂ → ℂ → ℂ}
    (hF : IsLatticeModularWeight k F) {ω₁ ω₂ : ℂ} (h : 0 < (ω₁ / ω₂).im) :
    uhpToLattice k (latticeToUHP F) ω₁ ω₂ = F ω₁ ω₂ := by
  have hω₂ : ω₂ ≠ 0 := im_div_pos_ne_zero h
  rw [uhpToLattice_pos (latticeToUHP F) h, latticeToUHP]
  have hhom := hF.1 ω₂ (ω₁ / ω₂) 1 hω₂ (by simpa using h)
  have hmul : ω₂ * (ω₁ / ω₂) = ω₁ := mul_div_cancel₀ ω₁ hω₂
  rw [hmul, mul_one] at hhom
  exact hhom.symm

/-! ## 3. Level-1 Dimensions, Weight-8 Uniqueness, & Subgroup Restriction -/

/-- Exact dimensions of level-1 modular forms `M_k(SL(2, ℤ))` for `k ∈ {0, 2, 4, 6, 8, 10, 12, 14}`. -/
theorem levelOne_dim_small_weights :
    Module.rank ℂ (ModularForm 𝒮ℒ 0) = 1 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 2) = 0 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 4) = 1 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 6) = 1 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 8) = 1 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 10) = 1 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 12) = 2 ∧
    Module.rank ℂ (ModularForm 𝒮ℒ 14) = 1 := by
  refine ⟨levelOne_weight_zero_rank_one, levelOne_weight_two_rank_zero,
    levelOne_weight_four_rank_one, levelOne_weight_six_rank_one, ?_, ?_, ?_, ?_⟩
  · have h := ModularForm.dimension_level_one 8 (by decide)
    norm_num [Nat.ModEq] at h
    exact h
  · have h := ModularForm.dimension_level_one 10 (by decide)
    norm_num [Nat.ModEq] at h
    exact h
  · have h := ModularForm.dimension_level_one 12 (by decide)
    norm_num [Nat.ModEq] at h
    exact h
  · have h := ModularForm.dimension_level_one 14 (by decide)
    norm_num [Nat.ModEq] at h
    exact h

/-- Any two weight-8 level-1 modular forms with the same constant `q`-expansion coefficient
are identically equal. This theorem concerns modular forms only; no lattice theta series are
defined here. -/
theorem levelOne_weight_eight_unique_of_coeff_zero {f g : ModularForm 𝒮ℒ 8}
    (h0 : (qExpansion 1 f).coeff 0 = (qExpansion 1 g).coeff 0) :
    f = g := by
  have hsub0 : (qExpansion 1 (f - g)).coeff 0 = 0 := by
    have hq := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL f g
    rw [hq, map_sub, sub_eq_zero]
    exact h0
  let hcusp : CuspForm 𝒮ℒ 8 := ModularForm.toCuspForm (f - g) hsub0
  have hrank : Module.rank ℂ (CuspForm 𝒮ℒ 8) = 0 :=
    CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num)
  have hzero : hcusp = 0 := (rank_zero_iff_forall_zero.mp hrank) hcusp
  have hfg : f - g = 0 := by
    ext z
    have hz := congrArg (fun c : CuspForm 𝒮ℒ 8 => c z) hzero
    change f z - g z = 0 at hz
    exact hz
  exact sub_eq_zero.mp hfg

/-- Normalized weight-8 uniqueness: every weight-8 level-1 modular form with constant term `1`
equals `E₄²`. -/
theorem levelOne_weight_eight_eq_E₄_sq (f : ModularForm 𝒮ℒ 8)
    (h0 : (qExpansion 1 f).coeff 0 = 1) :
    f = ModularForm.mcast (by decide) (ModularForm.E₄.pow 2) := by
  refine levelOne_weight_eight_unique_of_coeff_zero ?_
  rw [h0]
  have hE₄0 : (qExpansion 1 (ModularForm.E₄ : ModularForm 𝒮ℒ 4)).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩
  have hpow : qExpansion 1 ((ModularForm.mcast (by decide) (ModularForm.E₄.pow 2) :
      ModularForm 𝒮ℒ 8) : ℍ → ℂ) =
      qExpansion 1 (ModularForm.E₄ : ModularForm 𝒮ℒ 4) ^ 2 := by
    rw [show (⇑(ModularForm.mcast (by decide) (ModularForm.E₄.pow 2) : ModularForm 𝒮ℒ 8) :
        ℍ → ℂ) = ⇑(ModularForm.E₄.pow 2) by rfl]
    exact ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL ModularForm.E₄ 2
  rw [hpow, pow_two, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, hE₄0, mul_one]

/-- Every level-one modular form of even natural weight `k ≥ 4` is a scalar multiple of the
normalized Eisenstein series plus a modular form satisfying the cusp predicate. This gives
existence only; uniqueness is not claimed in this Lean bridge. -/
theorem levelOne_eisenstein_cusp_decomposition_exists {k : ℕ} (hk : 4 ≤ k)
    (hkEven : Even k) (f : ModularForm 𝒮ℒ k) :
    ∃ a : ℂ, ∃ s : ModularForm 𝒮ℒ k,
      ModularForm.IsCuspForm s ∧
        f = a • ModularForm.E (Nat.le_trans (by decide : 3 ≤ 4) hk) + s := by
  let hk3 : 3 ≤ k := Nat.le_trans (by decide : 3 ≤ 4) hk
  let Eₖ : ModularForm 𝒮ℒ k := ModularForm.E hk3
  have hE₀ : (qExpansion 1 Eₖ).coeff 0 = 1 :=
    EisensteinSeries.E_qExpansion_coeff_zero hk3 hkEven
  let a : ℂ := (qExpansion 1 f).coeff 0
  have hresCusp : ModularForm.IsCuspForm (f - a • Eₖ) := by
    exact ModularForm.sub_smul_isCuspForm f Eₖ hE₀
  refine ⟨a, f - a • Eₖ, hresCusp, ?_⟩
  calc
    f = (f - a • Eₖ) + a • Eₖ := (sub_add_cancel f (a • Eₖ)).symm
    _ = a • Eₖ + (f - a • Eₖ) := add_comm _ _

/-- Divisibility reversal for congruence subgroups `Γ₀(N) ≤ Γ₀(M)` when `M ∣ N`. -/
theorem gamma0_le_of_dvd {M N : ℕ} (hMN : M ∣ N) : Gamma0 N ≤ Gamma0 M := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  have hmap := congrArg (ZMod.castHom hMN (ZMod M)) hA
  simpa only [map_intCast, map_zero] using hmap

/-- Divisibility reversal for congruence subgroups `Γ₁(N) ≤ Γ₁(M)` when `M ∣ N`. -/
theorem gamma1_le_of_dvd {M N : ℕ} (hMN : M ∣ N) : Gamma1 N ≤ Gamma1 M := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  refine ⟨?_, ?_, ?_⟩
  · simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hMN (ZMod M)) hA.1
  · simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hMN (ZMod M)) hA.2.1
  · simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom hMN (ZMod M)) hA.2.2

/-- Divisibility reversal for principal congruence subgroups `Γ(N) ≤ Γ(M)` when `M ∣ N`. -/
theorem gamma_le_of_dvd {M N : ℕ} (hMN : M ∣ N) :
    CongruenceSubgroup.Gamma N ≤ CongruenceSubgroup.Gamma M := by
  intro A hA
  rw [Gamma_mem] at hA ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hMN (ZMod M)) hA.1
  · simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom hMN (ZMod M)) hA.2.1
  · simpa only [map_intCast, map_zero] using congrArg (ZMod.castHom hMN (ZMod M)) hA.2.2.1
  · simpa only [map_intCast, map_one] using congrArg (ZMod.castHom hMN (ZMod M)) hA.2.2.2

/-- Injective `ℂ`-linear subgroup restriction map `M_k(Γ₁) →ₗ[ℂ] M_k(Γ₂)` whenever `Γ₂ ≤ Γ₁`.
This is the same-function inclusion, not a degeneracy map such as `f z ↦ f (d z)`. -/
def subgroupRestrictionFormMap {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    [Γ₁.HasDetOne] [Γ₂.HasDetOne]
    {k : ℤ} (h : Γ₂ ≤ Γ₁) :
    ModularForm Γ₁ k →ₗ[ℂ] ModularForm Γ₂ k where
  toFun f :=
    { toFun := f
      slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (h hγ)
      holo' := f.holo'
      bdd_at_cusps' := fun {_c} hc => f.bdd_at_cusps' (hc.mono h) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem subgroupRestrictionFormMap_injective {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    [Γ₁.HasDetOne] [Γ₂.HasDetOne]
    {k : ℤ} (h : Γ₂ ≤ Γ₁) :
    Function.Injective (subgroupRestrictionFormMap (k := k) h) := by
  intro f g hfg
  ext z
  exact congrArg (fun u : ModularForm Γ₂ k => u z) hfg

/-- Injective `ℂ`-linear subgroup restriction map on cusp forms, given `Γ₂ ≤ Γ₁`. -/
def subgroupRestrictionCuspFormMap {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    [Γ₁.HasDetOne] [Γ₂.HasDetOne]
    {k : ℤ} (h : Γ₂ ≤ Γ₁) :
    CuspForm Γ₁ k →ₗ[ℂ] CuspForm Γ₂ k where
  toFun f :=
    { toFun := f
      slash_action_eq' := fun γ hγ => f.slash_action_eq' γ (h hγ)
      holo' := f.holo'
      zero_at_cusps' := fun {_c} hc => f.zero_at_cusps' (hc.mono h) }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem subgroupRestrictionCuspFormMap_injective {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)}
    [Γ₁.HasDetOne]
    [Γ₂.HasDetOne] {k : ℤ} (h : Γ₂ ≤ Γ₁) :
    Function.Injective (subgroupRestrictionCuspFormMap (k := k) h) := by
  intro f g hfg
  ext z
  exact congrArg (fun u : CuspForm Γ₂ k => u z) hfg

/-! ## 4. Coefficient-Sequence Operator Model -/

/-- A Hecke-style coefficient-sequence operator on arbitrary complex sequences. The natural
number exponent is `k - 1` using truncated subtraction; this definition alone does not identify
the operator with a classical Hecke action on modular forms. -/
def coefficientSequenceOp (k p : ℕ) : (ℕ → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun a n := a (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0
  map_add' a b := by
    ext n
    by_cases h : p ∣ n
    · simp [h]; ring
    · simp [h]
  map_smul' c a := by
    ext n
    by_cases h : p ∣ n
    · simp [h]; ring
    · simp [h]

private lemma coefficientSequenceOp_apply (k p : ℕ) (a : ℕ → ℂ) (n : ℕ) :
    coefficientSequenceOp k p a n =
      a (p * n) + if p ∣ n then (p : ℂ) ^ (k - 1) * a (n / p) else 0 :=
  rfl

/-- Commutativity of the coefficient-sequence operators at prime indices. -/
theorem coefficientSequenceOp_comm (k : ℕ) {p q : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) :
    coefficientSequenceOp k p ∘ₗ coefficientSequenceOp k q =
      coefficientSequenceOp k q ∘ₗ coefficientSequenceOp k p := by
  ext a n
  by_cases hpq : p = q
  · subst hpq; rfl
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  have hd_pn : q ∣ p * n ↔ q ∣ n := hcop.symm.dvd_mul_left
  have hd_qn : p ∣ q * n ↔ p ∣ n := hcop.dvd_mul_left
  simp only [LinearMap.coe_comp, Function.comp_apply, coefficientSequenceOp_apply,
    hd_pn, hd_qn]
  by_cases hpn : p ∣ n <;> by_cases hqn : q ∣ n
  · have hqp : q ∣ n / p := by
      have hmul : q ∣ p * (n / p) := by rwa [Nat.mul_div_cancel' hpn]
      exact hcop.symm.dvd_of_dvd_mul_left hmul
    have hpq' : p ∣ n / q := by
      have hmul : p ∣ q * (n / q) := by rwa [Nat.mul_div_cancel' hqn]
      exact hcop.dvd_of_dvd_mul_left hmul
    simp only [hpn, hqn, hqp, hpq', ↓reduceIte]
    have hm1 : q * (p * n) = p * (q * n) := by ring
    have hd1 : p * n / q = p * (n / q) := Nat.mul_div_assoc p hqn
    have hd2 : q * n / p = q * (n / p) := Nat.mul_div_assoc q hpn
    have hd3 : n / p / q = n / q / p := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm p q]
    rw [hm1, hd1, hd2, hd3]
    ring
  · have hqp : ¬ q ∣ n / p := by
      intro hdiv
      exact hqn ((Nat.mul_div_cancel' hpn) ▸ dvd_mul_of_dvd_right hdiv p)
    simp only [hpn, hqn, hqp, ↓reduceIte, add_zero]
    rw [show q * (p * n) = p * (q * n) by ring, Nat.mul_div_assoc q hpn]
  · have hpq' : ¬ p ∣ n / q := by
      intro hdiv
      exact hpn ((Nat.mul_div_cancel' hqn) ▸ dvd_mul_of_dvd_right hdiv q)
    simp only [hpn, hqn, hpq', ↓reduceIte, add_zero]
    rw [show q * (p * n) = p * (q * n) by ring, Nat.mul_div_assoc p hqn]
  · simp [hpn, hqn, show q * (p * n) = p * (q * n) by ring]

/-- Eigenvalue normalization for the coefficient-sequence operator: if `a 1 = 1` and
`coefficientSequenceOp k p a = λ • a`, then `λ = a p`. -/
theorem coefficientSequence_eigen_val {k p : ℕ} (hp : 1 < p) {a : ℕ → ℂ} {lam : ℂ}
    (ha1 : a 1 = 1) (heig : coefficientSequenceOp k p a = lam • a) :
    lam = a p := by
  have h1 := congrFun (congrArg (fun f => (f : ℕ → ℂ)) heig) 1
  have hnot : ¬ p ∣ 1 := Nat.not_dvd_of_pos_of_lt Nat.one_pos hp
  simp only [coefficientSequenceOp_apply, mul_one, hnot, ↓reduceIte,
    add_zero, Pi.smul_apply,
    smul_eq_mul, ha1, mul_one] at h1
  exact h1.symm

/-- Multiplicativity at indices coprime to `p` for a normalized eigen-sequence of the defined
coefficient operator. -/
theorem coefficientSequence_eigen_mul_coprime {k p m : ℕ} (hp : 1 < p)
    {a : ℕ → ℂ} {lam : ℂ} (ha1 : a 1 = 1)
    (heig : coefficientSequenceOp k p a = lam • a) (hm : ¬ p ∣ m) :
    a (p * m) = a p * a m := by
  have hlam : lam = a p := coefficientSequence_eigen_val hp ha1 heig
  have hm_eq := congrFun (congrArg (fun f => (f : ℕ → ℂ)) heig) m
  simp only [coefficientSequenceOp_apply, hm, ↓reduceIte, add_zero,
    Pi.smul_apply, smul_eq_mul,
    hlam] at hm_eq
  exact hm_eq

/-- Index-square recurrence at `p > 1` for a normalized eigen-sequence of the defined coefficient
operator. The statement does not require `p` to be prime. -/
theorem coefficientSequence_eigen_sq_recurrence {k p : ℕ} (hp : 1 < p)
    {a : ℕ → ℂ} {lam : ℂ} (ha1 : a 1 = 1)
    (heig : coefficientSequenceOp k p a = lam • a) :
    a (p ^ 2) = a p ^ 2 - (p : ℂ) ^ (k - 1) := by
  have hp0 : 0 < p := Nat.zero_lt_of_lt hp
  have hlam : lam = a p := coefficientSequence_eigen_val hp ha1 heig
  have hp_eq := congrFun (congrArg (fun f => (f : ℕ → ℂ)) heig) p
  simp only [coefficientSequenceOp_apply, dvd_refl, ↓reduceIte,
    Nat.div_self hp0, ha1, mul_one,
    Pi.smul_apply, smul_eq_mul, hlam, ← pow_two] at hp_eq
  exact eq_sub_of_add_eq hp_eq

/-- The sequence of Fourier coefficients at the standard level-one cusp. -/
def levelOneQCoefficientSequence {k : ℤ} (f : ModularForm 𝒮ℒ k) : ℕ → ℂ :=
  fun n => (qExpansion 1 f).coeff n

/-- If the actual `qExpansion` coefficient sequence of a normalized level-one form is an
eigenvector of the separately defined coefficient-sequence operator, its coefficients satisfy
the corresponding prime-square recurrence. This is a conditional coefficient identity; it does
not assert that the operator is induced by a map on modular forms. -/
theorem levelOneQCoefficientSequence_eigen_sq_recurrence {k p : ℕ}
    (hp : 1 < p) (f : ModularForm 𝒮ℒ k) {lam : ℂ}
    (h₁ : levelOneQCoefficientSequence f 1 = 1)
    (heig : coefficientSequenceOp k p (levelOneQCoefficientSequence f) =
      lam • levelOneQCoefficientSequence f) :
    levelOneQCoefficientSequence f (p ^ 2) =
      levelOneQCoefficientSequence f p ^ 2 - (p : ℂ) ^ (k - 1) := by
  exact coefficientSequence_eigen_sq_recurrence hp h₁ heig

/-! ## 5. Weight-2 Differential Invariance & Generic Character 1-Cocycle -/

/-- Complex Möbius fractional linear map `(a w + b) / (c w + d)` associated to `γ : SL(2, ℝ)`. -/
def moebiusC (γ : SL(2, ℝ)) (w : ℂ) : ℂ :=
  ((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) / ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))

/-- Exact complex derivative `d/dw ((a w + b)/(c w + d)) = (c w + d) ^ (-2 : ℤ)` on `ℍ`. -/
theorem moebiusC_hasDerivAt (γ : SL(2, ℝ)) (z : ℍ) :
    HasDerivAt (moebiusC γ) (((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (-2 : ℤ)) z := by
  have hden_ne : (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) ≠ 0 := by
    have h := UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ γ) z
    simpa [UpperHalfPlane.denom] using h
  have hnum : HasDerivAt (fun w : ℂ => (γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) (γ 0 0 : ℂ) z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul (γ 0 0 : ℂ)).add_const (γ 0 1 : ℂ)
  have hden : HasDerivAt (fun w : ℂ => (γ 1 0 : ℂ) * w + (γ 1 1 : ℂ)) (γ 1 0 : ℂ) z := by
    simpa using ((hasDerivAt_id (z : ℂ)).const_mul (γ 1 0 : ℂ)).add_const (γ 1 1 : ℂ)
  have hq := hnum.div hden hden_ne
  have hdetR : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℝ) := by
    rw [← Matrix.det_fin_two γ.1]
    exact γ.2
  have hdetC : (γ 0 0 : ℂ) * (γ 1 1 : ℂ) - (γ 0 1 : ℂ) * (γ 1 0 : ℂ) = 1 := by
    exact_mod_cast hdetR
  have hfn : moebiusC γ = (fun w : ℂ => ((γ 0 0 : ℂ) * w + (γ 0 1 : ℂ)) /
      ((γ 1 0 : ℂ) * w + (γ 1 1 : ℂ))) := rfl
  rw [hfn]
  convert hq using 1
  rw [_root_.zpow_neg, show ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ (2 : ℤ) =
    ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) ^ 2 by norm_cast]
  have hval : ((γ 0 0 : ℂ) * ((γ 1 0 : ℂ) * z + (γ 1 1 : ℂ)) -
      ((γ 0 0 : ℂ) * z + (γ 0 1 : ℂ)) * (γ 1 0 : ℂ)) = 1 := by
    linear_combination hdetC
  rw [hval, one_div]

/-- Weight-2 differential `1`-form invariance: `f (γ • z) * (moebiusC γ)'(z) = f z` for any
weight-2 slash-invariant form. This formula alone does not construct the Kodaira–Spencer
isomorphism on a compactified modular curve. -/
theorem weight_two_differential_invariant {F : Type*} [FunLike F ℍ ℂ]
    {Γ : Subgroup (GL (Fin 2) ℝ)} [SlashInvariantFormClass F Γ 2]
    (f : F) (γ : SL(2, ℤ)) (hγ : (γ : GL (Fin 2) ℝ) ∈ Γ) (z : ℍ) :
    f (γ • z) * deriv (moebiusC (γ.map (Int.castRingHom ℝ))) z = f z := by
  let γR : SL(2, ℝ) := γ.map (Int.castRingHom ℝ)
  have hderiv : deriv (moebiusC γR) z =
      (UpperHalfPlane.denom (γ : GL (Fin 2) ℝ) z) ^ (-2 : ℤ) := by
    rw [(moebiusC_hasDerivAt γR z).deriv]
    simp [γR, UpperHalfPlane.denom]
  rw [hderiv]
  have hsl := slash_action_eqn f (γ : GL (Fin 2) ℝ) hγ
  rw [← SL_slash] at hsl
  have hval := congrFun hsl z
  rw [SL_slash_apply] at hval
  exact hval

/-- A factor formed from an arbitrary group character `ε : Γ →* ℂˣ` and the Möbius denominator.
This does not assert that `ε` is a classical Dirichlet nebentypus. -/
def characterFactor {Γ : Subgroup SL(2, ℤ)} (ε : Γ →* ℂˣ) (k : ℤ)
    (γ : Γ) (z : ℍ) : ℂ :=
  (ε γ : ℂ) * (UpperHalfPlane.denom (γ : SL(2, ℤ)) z) ^ k

/-- Exact factor identity for the generic character factor. -/
theorem characterFactor_cocycle {Γ : Subgroup SL(2, ℤ)} (ε : Γ →* ℂˣ) (k : ℤ)
    (γ₁ γ₂ : Γ) (z : ℍ) :
    characterFactor ε k (γ₁ * γ₂) z =
      characterFactor ε k γ₁ (γ₂.1 • z) * characterFactor ε k γ₂ z := by
  dsimp [characterFactor]
  let g₁ : GL (Fin 2) ℝ := ((γ₁ : SL(2, ℤ)) : GL (Fin 2) ℝ)
  let g₂ : GL (Fin 2) ℝ := ((γ₂ : SL(2, ℤ)) : GL (Fin 2) ℝ)
  have hcoc := UpperHalfPlane.denom_cocycle' g₁ g₂ z
  have hdet : 0 < g₂.det.val := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ (γ₂ : SL(2, ℤ))).det : ℝ)
    simp
  have hσ : UpperHalfPlane.σ g₂ = ContinuousAlgEquiv.refl ℝ ℂ := by
    dsimp [UpperHalfPlane.σ]
    split_ifs
    rfl
  rw [hσ, ContinuousAlgEquiv.refl_apply] at hcoc
  have hsmul : UpperHalfPlane.smulAux g₂ z = (γ₂.1 • z : ℍ) := rfl
  have hden_mul :
      UpperHalfPlane.denom
          (((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ)) : SL(2, ℤ)) : GL (Fin 2) ℝ) z =
        UpperHalfPlane.denom g₁ ↑(γ₂.1 • z) * UpperHalfPlane.denom g₂ z := by
    simpa [g₁, g₂, hsmul, map_mul] using hcoc
  have hchar : ε (γ₁ * γ₂) = ε γ₁ * ε γ₂ := map_mul ε γ₁ γ₂
  change (ε (γ₁ * γ₂) : ℂ) *
      UpperHalfPlane.denom (((γ₁ : SL(2, ℤ)) * (γ₂ : SL(2, ℤ)) : SL(2, ℤ)) : GL (Fin 2) ℝ) z ^ k =
    (ε γ₁ : ℂ) * UpperHalfPlane.denom g₁ ↑(γ₂.1 • z) ^ k *
      ((ε γ₂ : ℂ) * UpperHalfPlane.denom g₂ z ^ k)
  rw [hchar, Units.val_mul, hden_mul, mul_zpow]
  ring

/-! ## 6. Siegel Matrix Algebra Identities -/

open InfoGeometry.GrandUnification

/-- Matrix inverse-cancellation/distributivity identity on a `SiegelUpperHalfSpace` carrier.
The arbitrary matrix parameters are not constrained to a symplectic group, so this is not an
automorphy cocycle theorem. -/
theorem siegelMatrixFactor_identity {g : ℕ}
    (A₂ B₂ C₁ C₂ D₁ D₂ : Matrix (Fin g) (Fin g) ℂ)
    (Z : SiegelUpperHalfSpace g)
    (hinv : IsUnit (C₂ * Z.val + D₂)) :
    (C₁ * ((A₂ * Z.val + B₂) * (C₂ * Z.val + D₂)⁻¹) + D₁) * (C₂ * Z.val + D₂) =
      (C₁ * A₂ + D₁ * C₂) * Z.val + (C₁ * B₂ + D₁ * D₂) := by
  have hmul : (C₂ * Z.val + D₂)⁻¹ * (C₂ * Z.val + D₂) = 1 :=
    Matrix.nonsing_inv_mul (C₂ * Z.val + D₂) ((Matrix.isUnit_iff_isUnit_det _).mp hinv)
  calc
    (C₁ * ((A₂ * Z.val + B₂) * (C₂ * Z.val + D₂)⁻¹) + D₁) * (C₂ * Z.val + D₂)
        = C₁ * ((A₂ * Z.val + B₂) * ((C₂ * Z.val + D₂)⁻¹ * (C₂ * Z.val + D₂))) +
            D₁ * (C₂ * Z.val + D₂) := by
          simp only [add_mul, Matrix.mul_assoc]
    _ = C₁ * (A₂ * Z.val + B₂) + D₁ * (C₂ * Z.val + D₂) := by
          rw [hmul, Matrix.mul_one]
    _ = (C₁ * A₂ + D₁ * C₂) * Z.val + (C₁ * B₂ + D₁ * D₂) := by
          simp only [mul_add, add_mul, Matrix.mul_assoc]
          abel

/-- Determinant consequence of `siegelMatrixFactor_identity`; no Siegel group action is assumed. -/
theorem siegelMatrixDet_identity_zpow {g : ℕ}
    (A₂ B₂ C₁ C₂ D₁ D₂ : Matrix (Fin g) (Fin g) ℂ)
    (Z : SiegelUpperHalfSpace g) (k : ℤ)
    (hinv : IsUnit (C₂ * Z.val + D₂)) :
    (C₁ * ((A₂ * Z.val + B₂) * (C₂ * Z.val + D₂)⁻¹) + D₁).det ^ k *
        (C₂ * Z.val + D₂).det ^ k =
      ((C₁ * A₂ + D₁ * C₂) * Z.val + (C₁ * B₂ + D₁ * D₂)).det ^ k := by
  rw [← mul_zpow, ← Matrix.det_mul,
    siegelMatrixFactor_identity A₂ B₂ C₁ C₂ D₁ D₂ Z hinv]

/-! ## 7. A Conditional Root-Norm Obstruction -/

/-- A root of squared norm two cannot map isometrically to a target with zero
of squared norm zero and every nonzero point of squared norm at least four.
This is a rootwise conditional obstruction; it does not identify any
constructed code lattice with the standard Leech lattice or assert an `E₈³`
embedding result. -/
theorem e8Root_normGap_contradicts_isometry
    {Y : Type*} [Zero Y] (normSq : Y → ℝ) (φ : (Fin 8 → ℚ) → Y)
    (v : Fin 8 → ℚ) (hv : v ∈ InfoGeometry.Canonical.E8RootDecomposition.E8Roots)
    (hnormZero : normSq 0 = 0)
    (hgap : ∀ y, y ≠ 0 → 4 ≤ normSq y)
    (hnorm : ∀ v, v ∈ InfoGeometry.Canonical.E8RootDecomposition.E8Roots →
      (InfoGeometry.Canonical.E8RootDecomposition.e8NormSq v : ℝ) = normSq (φ v)) :
    False := by
  have hroot :
      (InfoGeometry.Canonical.E8RootDecomposition.e8NormSq v : ℝ) = 2 := by
    exact_mod_cast InfoGeometry.Canonical.E8RootDecomposition.e8_roots_norm v hv
  have hpres := hnorm v hv
  by_cases hφ : φ v = 0
  · rw [hφ, hnormZero] at hpres
    rw [hroot] at hpres
    norm_num at hpres
  · have hgap' := hgap (φ v) hφ
    rw [← hpres, hroot] at hgap'
    norm_num at hgap'

end InfoGeometry.Canonical.ModularFormsWikiComplementBridge
