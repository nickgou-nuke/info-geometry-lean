/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic
import InfoGeometry.Algebraic.CartanSouriauAffineCocycle
import InfoGeometry.Algebraic.CartanSouriauMassieu
import InfoGeometry.Canonical.SouriauCoadjointOrbitSymplecticReduction
import InfoGeometry.Canonical.SouriauFenchelOnsagerBridge
import InfoGeometry.Canonical.SouriauCoadjointCovariance
import InfoGeometry.Geometry.RealSiegelSpace
import InfoGeometry.Geometry.SiegelSplitCliffordBridge
import InfoGeometry.Canonical.KuboMoriBogoliubovMetric
import InfoGeometry.InformationGeometry.BKMMetricModularBridge
import InfoGeometry.Canonical.FiniteMatrixTomitaPolar

/-!
# Souriau Dynamics, Lie-Group Thermodynamics, and Siegel–Koszul–KMS Lifting

Formalizes Complement 5 across three connected layers, with explicit epistemic scope labels:

1. **Souriau Momentum Map, Affine Coadjoint 1-Cocycle & Symplectic 2-Cocycle (`[kernel_verified]`)**:
   - Reuses `CartanSouriauAffineCocycle.{Datum, AffineMomentMap}` (`J(g·x) = Ad*_g J(x) + θ(g)`).
   - Defines `LieOneCocycle` (`dθ : L →ₗ[R] (L →ₗ[R] R)` with skew-symmetry and the
     Chevalley–Eilenberg Leibniz condition `dθ ⁅X, Y⁆ Z = -(dθ Y ⁅X, Z⁆) + dθ X ⁅Y, Z⁆`).
   - Proves `souriauTwoCocycle_skew`, `souriauTwoCocycle_jacobi` (`Σ ∈ Z²(𝔤, R)`), and
     skew-symmetry/closedness of `souriauSymplecticForm = kksForm μ - souriauTwoCocycle c`.
   - Exhibits `abelianTwoCocycle` on `Fin 2 → ℝ` (`⁅X, Y⁆ = 0`) as a concrete nontrivial
     cohomology class: `abelianTwoCocycle ![1, 0] ![0, 1] = 1 ≠ 0` and
     `abelianTwoCocycle_not_exact` (`¬ ∃ f, ∀ X Y, Σ X Y = f ⁅X, Y⁆`).

2. **Temperature Cone, Massieu Potential, Fisher–Souriau Hessian & KMB Lift (`[kernel_verified]`)**:
   - `MatrixTempCone n = {β : M_n(ℝ) | βᵀ = β ∧ β.PosDef}` proved closed under positive scaling
     and addition (`matrixTempCone_smul`, `matrixTempCone_add`).
   - `massieuNegLogZ F β = -CartanSouriauMassieu.massieu F β` (`Φ(β) = -log Z(β)`).
   - Exact 1D Massieu derivatives: `Φ'(t) = mean_E(t)`, `(mean_E)'(t) = -Var_t(E)`, hence
     `-Φ''(t) = Var_t(E) ≥ 0` (`> 0` when `∃ m n, E m ≠ E n`), bridged to
     `CartanSouriauMassieu.chargeCovariance` along rays `t • v`.
   - 2D Fisher–Souriau Hessian `fisherSouriauHessian F β` proved `PosSemidef` (and `PosDef`
     under `ChargesSeparateDirections F`).
   - $G$-invariance of Legendre-dual Souriau entropy `S(Q) = ⟨Q, β(Q)⟩ - Φ(β(Q))` along
     affine coadjoint orbits (`souriau_legendre_entropy_affine_invariant`) reusing
     `SouriauFenchelOnsagerBridge.operatorLegendre_entropy_affineCoAd_invariant`.
   - Isometric noncommutative lift into Kubo–Mori–Bogoliubov metric `g_KMB` on centered
     diagonal observables (`bkm_centeredCharge_eq_chargeCovariance`,
     `kmb_centeredCharge_real_lift`, `kmb_lift_posDef_on_matrix`).

3. **Siegel Tube `𝔤 + iΩ ↪ ℙ¹(M_n(ℂ))` & Finite KMS `2πβ` Strip (`[kernel_verified]` /
   `[accepted_limited_scope]` / `[bucket_3_open_debt]`)**:
   - `[kernel_verified]`: For `Ω : RealSiegelSpace n`, `siegelMat Ω + iI` is invertible
     (`siegelMat_add_I_isUnit`), and its Cayley image `W = (Z - iI)(Z + iI)⁻¹` satisfies the
     exact defect identity `1 - Wᴴ W = 4 Rᴴ Y R` and strict contraction `(1 - Wᴴ W).PosDef`
     (`siegel_tube_cayley_strict_contraction`).
   - `[accepted_limited_scope]`: Finite-matrix KMS `2πβ` boundary witness via
     `FiniteMatrixTomitaPolar.modularOp_kms_identity` and `2πβ`-rescaled
     `KuboMoriBogoliubov.FaithfulDensityState.modularStripCorrelation_reflection`.
   - `[bucket_3_open_debt]`: Infinite-dimensional extensions remain unformalized open debt
     beyond current repository owners:
     * Type III₁ von Neumann factors (absence of a faithful semifinite normal trace);
     * Unbounded modular operators `Δ_Ω` with continuous spectrum `[0, ∞)`;
     * Analytic strip `0 ≤ Im z ≤ 2πβ` KMS boundary continuation for unbounded observables;
     * Infinite-dimensional Koszul–Kähler Bergman/Siegel tube potential theory and
       infinite-dimensional smooth Lie-group coadjoint manifolds.
-/

noncomputable section

namespace InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift

open scoped BigOperators Matrix
open Finset

/-! ## Section 1: Souriau Momentum Map, Affine Coadjoint 1-Cocycle & Symplectic 2-Cocycle -/

section SouriauCocycleAndSymplectic

open InfoGeometry.Algebraic.CartanSouriauAffineCocycle
open SouriauReduction

/-- Reused affine equivariance law `J(g · x) = Ad*_g J(x) + θ(g)` for Souriau moment maps.
`[kernel_verified]` -/
theorem souriau_moment_affine_law {G M X : Type*} [Group G] [AddCommGroup M]
    (D : Datum (G := G) (M := M)) (A : AffineMomentMap D X) (g : G) (x : X) :
    A.moment (A.stateAction g x) = D.dualAction g (A.moment x) + D.theta g ∧
      A.moment (A.stateAction g x) = affineAction D g (A.moment x) :=
  ⟨A.moment_affine_equivariant g x, A.moment_eq_affineAction D X g x⟩

/-- Reused affine 1-cocycle composition law `θ(g h) = θ(g) + Ad*_g θ(h)`. `[kernel_verified]` -/
theorem souriau_theta_cocycle_law {G M : Type*} [Group G] [AddCommGroup M]
    (D : Datum (G := G) (M := M)) (g h : G) :
    D.theta (g * h) = D.theta g + D.dualAction g (D.theta h) :=
  theta_cocycle D g h

/-- Reused cancellation of the affine cocycle on differences of moment-map charges.
`[kernel_verified]` -/
theorem souriau_moment_difference_linear {G M X : Type*} [Group G] [AddCommGroup M]
    (D : Datum (G := G) (M := M)) (A : AffineMomentMap D X) (g : G) (x y : X) :
    A.moment (A.stateAction g x) - A.moment (A.stateAction g y) =
      D.dualAction g (A.moment x - A.moment y) :=
  A.moment_sub_eq_dualAction D X g x y

/-- Infinitesimal Souriau Lie-algebra 1-cocycle `dθ : L →ₗ[R] (L →ₗ[R] R)` with skew-symmetry
and the Chevalley–Eilenberg 1-cocycle / Leibniz identity `dθ ⁅X, Y⁆ Z = -(dθ Y ⁅X, Z⁆) + dθ X ⁅Y, Z⁆`. -/
structure LieOneCocycle (R L : Type*) [CommRing R] [LieRing L] [LieAlgebra R L] where
  dθ : L →ₗ[R] (L →ₗ[R] R)
  skew : ∀ X Y : L, dθ X Y = -dθ Y X
  leibniz : ∀ X Y Z : L, dθ ⁅X, Y⁆ Z = -(dθ Y ⁅X, Z⁆) + dθ X ⁅Y, Z⁆

/-- Souriau symplectic 2-cocycle `Σ(X, Y) = dθ(X)(Y)` induced by a Lie-algebra 1-cocycle. -/
def souriauTwoCocycle {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : LieOneCocycle R L) (X Y : L) : R :=
  c.dθ X Y

/-- Skew-symmetry of the Souriau 2-cocycle. `[kernel_verified]` -/
theorem souriauTwoCocycle_skew {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : LieOneCocycle R L) (X Y : L) :
    souriauTwoCocycle c X Y = -souriauTwoCocycle c Y X :=
  c.skew X Y

/-- Chevalley–Eilenberg 2-cocycle closedness (`Σ ∈ Z²(𝔤, R)`):
`Σ ⁅X, Y⁆ Z + Σ ⁅Y, Z⁆ X + Σ ⁅Z, X⁆ Y = 0`. `[kernel_verified]` -/
theorem souriauTwoCocycle_jacobi {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (c : LieOneCocycle R L) (X Y Z : L) :
    souriauTwoCocycle c ⁅X, Y⁆ Z + souriauTwoCocycle c ⁅Y, Z⁆ X + souriauTwoCocycle c ⁅Z, X⁆ Y = 0 := by
  unfold souriauTwoCocycle
  rw [c.leibniz X Y Z]
  have h1 : c.dθ Y ⁅X, Z⁆ = c.dθ ⁅Z, X⁆ Y := by
    rw [c.skew Y ⁅X, Z⁆, ← lie_skew Z X, map_neg, LinearMap.neg_apply]
  have h2 : c.dθ X ⁅Y, Z⁆ = -c.dθ ⁅Y, Z⁆ X := c.skew X ⁅Y, Z⁆
  rw [h1, h2]
  abel

/-- Souriau-modified KKS symplectic 2-form `ω_μ(X, Y) = μ ⁅X, Y⁆ - Σ(X, Y)`. -/
def souriauSymplecticForm {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (μ : L →ₗ[R] R) (c : LieOneCocycle R L) (X Y : L) : R :=
  kksForm μ X Y - souriauTwoCocycle c X Y

/-- Skew-symmetry of the Souriau-modified KKS 2-form. `[kernel_verified]` -/
theorem souriauSymplecticForm_skew {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (μ : L →ₗ[R] R) (c : LieOneCocycle R L) (X Y : L) :
    souriauSymplecticForm μ c X Y = -souriauSymplecticForm μ c Y X := by
  unfold souriauSymplecticForm kksForm
  rw [← lie_skew Y X, map_neg, souriauTwoCocycle_skew c X Y]
  abel

/-- Closedness (Jacobi identity) of the Souriau-modified KKS 2-form. `[kernel_verified]` -/
theorem souriauSymplecticForm_jacobi {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (μ : L →ₗ[R] R) (c : LieOneCocycle R L) (X Y Z : L) :
    souriauSymplecticForm μ c ⁅X, Y⁆ Z + souriauSymplecticForm μ c ⁅Y, Z⁆ X +
      souriauSymplecticForm μ c ⁅Z, X⁆ Y = 0 := by
  have hjac : ⁅⁅X, Y⁆, Z⁆ + ⁅⁅Y, Z⁆, X⁆ + ⁅⁅Z, X⁆, Y⁆ = 0 := by
    rw [← lie_skew ⁅X, Y⁆ Z, ← lie_skew ⁅Y, Z⁆ X, ← lie_skew ⁅Z, X⁆ Y]
    calc
      -⁅Z, ⁅X, Y⁆⁆ + -⁅X, ⁅Y, Z⁆⁆ + -⁅Y, ⁅Z, X⁆⁆
        = -(⁅X, ⁅Y, Z⁆⁆ + ⁅Y, ⁅Z, X⁆⁆ + ⁅Z, ⁅X, Y⁆⁆) := by abel
      _ = -0 := by rw [lie_jacobi X Y Z]
      _ = 0 := neg_zero
  have hkks : kksForm μ ⁅X, Y⁆ Z + kksForm μ ⁅Y, Z⁆ X + kksForm μ ⁅Z, X⁆ Y = 0 := by
    unfold kksForm
    rw [← map_add, ← map_add, hjac, map_zero]
  have hcoc := souriauTwoCocycle_jacobi c X Y Z
  unfold souriauSymplecticForm
  calc
    (kksForm μ ⁅X, Y⁆ Z - souriauTwoCocycle c ⁅X, Y⁆ Z) +
        (kksForm μ ⁅Y, Z⁆ X - souriauTwoCocycle c ⁅Y, Z⁆ X) +
        (kksForm μ ⁅Z, X⁆ Y - souriauTwoCocycle c ⁅Z, X⁆ Y)
      = (kksForm μ ⁅X, Y⁆ Z + kksForm μ ⁅Y, Z⁆ X + kksForm μ ⁅Z, X⁆ Y) -
          (souriauTwoCocycle c ⁅X, Y⁆ Z + souriauTwoCocycle c ⁅Y, Z⁆ X +
            souriauTwoCocycle c ⁅Z, X⁆ Y) := by abel
    _ = 0 - 0 := by rw [hkks, hcoc]
    _ = 0 := sub_zero 0

/-- Compatibility with `SouriauReduction.reducedKKSForm` on coadjoint isotropy data.
`[kernel_verified]` -/
theorem souriauSymplecticForm_eq_reducedKKS_sub {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] (data : CoadjointIsotropyData (R := R) (L := L))
    (c : LieOneCocycle R L) (X Y : L) :
    souriauSymplecticForm data.mu c X Y = reducedKKSForm data X Y - souriauTwoCocycle c X Y :=
  rfl

attribute [local instance] LieRing.ofAssociativeRing

/-- On the commutative ring `Fin 2 → ℝ`, the associative commutator Lie bracket vanishes.
`[kernel_verified]` -/
theorem abelian_bracket_eq_zero (X Y : Fin 2 → ℝ) : ⁅X, Y⁆ = 0 := by
  rw [Ring.lie_def, mul_comm, sub_self]

/-- Standard symplectic area 2-cocycle `Σ(u, v) = u₀ v₁ - u₁ v₀` on the abelian Lie algebra `ℝ²`. -/
def abelianTwoCocycle (u v : Fin 2 → ℝ) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- `abelianTwoCocycle` packaged as a `LieOneCocycle` on `Fin 2 → ℝ`. -/
def abelianOneCocycle : LieOneCocycle ℝ (Fin 2 → ℝ) where
  dθ :=
    { toFun := fun u =>
        { toFun := fun v => u 0 * v 1 - u 1 * v 0
          map_add' := fun v w => by simp only [Pi.add_apply]; ring
          map_smul' := fun r v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u w => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, LinearMap.add_apply]
        ring
      map_smul' := fun r u => LinearMap.ext fun v => by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
          LinearMap.smul_apply, RingHom.id_apply]
        ring }
  skew := fun X Y => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    ring
  leibniz := fun X Y Z => by
    rw [abelian_bracket_eq_zero X Y, abelian_bracket_eq_zero X Z, abelian_bracket_eq_zero Y Z]
    simp

/-- `abelianTwoCocycle` agrees with `souriauTwoCocycle abelianOneCocycle`. `[kernel_verified]` -/
theorem abelianTwoCocycle_eq_souriauTwoCocycle (u v : Fin 2 → ℝ) :
    abelianTwoCocycle u v = souriauTwoCocycle abelianOneCocycle u v :=
  rfl

/-- Skew-symmetry of `abelianTwoCocycle`. `[kernel_verified]` -/
theorem abelianTwoCocycle_skew (u v : Fin 2 → ℝ) :
    abelianTwoCocycle u v = -abelianTwoCocycle v u := by
  unfold abelianTwoCocycle
  ring

/-- 2-cocycle closedness of `abelianTwoCocycle`. `[kernel_verified]` -/
theorem abelianTwoCocycle_jacobi (u v w : Fin 2 → ℝ) :
    abelianTwoCocycle ⁅u, v⁆ w + abelianTwoCocycle ⁅v, w⁆ u + abelianTwoCocycle ⁅w, u⁆ v = 0 :=
  souriauTwoCocycle_jacobi abelianOneCocycle u v w

/-- Nontriviality witness: `abelianTwoCocycle ![1, 0] ![0, 1] = 1 ≠ 0`. `[kernel_verified]` -/
theorem abelianTwoCocycle_nontrivial :
    abelianTwoCocycle ![1, 0] ![0, 1] = 1 ∧ abelianTwoCocycle ![1, 0] ![0, 1] ≠ 0 := by
  have h : abelianTwoCocycle ![1, 0] ![0, 1] = 1 := by
    simp [abelianTwoCocycle]
  exact ⟨h, by rw [h]; exact one_ne_zero⟩

/-- Cohomological non-exactness: `abelianTwoCocycle` is not a Chevalley–Eilenberg coboundary
`f ⁅X, Y⁆` on `ℝ²`, so `[Σ] ≠ 0 ∈ H²(ℝ², ℝ)`. `[kernel_verified]` -/
theorem abelianTwoCocycle_not_exact :
    ¬ ∃ f : (Fin 2 → ℝ) →ₗ[ℝ] ℝ, ∀ X Y : Fin 2 → ℝ, abelianTwoCocycle X Y = f ⁅X, Y⁆ := by
  rintro ⟨f, hf⟩
  have h1 := hf ![1, 0] ![0, 1]
  rw [abelian_bracket_eq_zero, map_zero] at h1
  have h2 := abelianTwoCocycle_nontrivial.1
  linarith

end SouriauCocycleAndSymplectic

/-! ## Section 2: Temperature Cone, Massieu Potential, Fisher–Souriau Hessian & KMB Lift -/

section TemperatureConeMassieuAndKMBLift

open InfoGeometry.Algebraic.CartanSouriauMassieu
open InfoGeometry.Canonical.SouriauFenchelOnsagerBridge
open InfoGeometry.InformationGeometry.BKM
open KuboMoriBogoliubov

/-- Symmetric positive-definite matrix temperature cone `Ω ⊂ Sym_n(ℝ)`. -/
def MatrixTempCone (n : ℕ) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {β | βᵀ = β ∧ β.PosDef}

/-- Positive scalar closure of `MatrixTempCone n`. `[kernel_verified]` -/
theorem matrixTempCone_smul {n : ℕ} {c : ℝ} {β : Matrix (Fin n) (Fin n) ℝ}
    (hc : 0 < c) (hβ : β ∈ MatrixTempCone n) :
    c • β ∈ MatrixTempCone n := by
  have hsymm : (c • β)ᵀ = c • β := by
    rw [Matrix.transpose_smul, hβ.1]
  refine ⟨hsymm, Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_pos hc (hβ.2.dotProduct_mulVec_pos hv)

/-- Additive closure of `MatrixTempCone n`, establishing convexity of the cone.
`[kernel_verified]` -/
theorem matrixTempCone_add {n : ℕ} {β₁ β₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : β₁ ∈ MatrixTempCone n) (h₂ : β₂ ∈ MatrixTempCone n) :
    β₁ + β₂ ∈ MatrixTempCone n := by
  refine ⟨?_, h₁.2.add h₂.2⟩
  rw [Matrix.transpose_add, h₁.1, h₂.1]

/-- Negative Massieu potential `Φ(β) = -log Z(β) = -Ψ(β)`, where
`CartanSouriauMassieu.massieu F β = log Z(β)`. -/
def massieuNegLogZ {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β : Fin 2 → ℝ) : ℝ :=
  -massieu F β

/-- Explicit sign convention relating `Φ(β) = -log Z(β)` to `partition F β`.
`[kernel_verified]` -/
theorem massieuNegLogZ_eq_neg_log_partition {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β : Fin 2 → ℝ) :
    massieuNegLogZ F β = -Real.log (partition F β) :=
  rfl

section OneDimMassieu

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- 1D canonical partition function `Z(t) = ∑ m, w_m * exp(-t * E_m)`. -/
def partition1D (w E : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ m : ι, w m * Real.exp (-(t * E m))

/-- 1D negative Massieu potential `Φ(t) = -log Z(t)`. -/
def massieu1D (w E : ι → ℝ) (t : ℝ) : ℝ :=
  -Real.log (partition1D w E t)

/-- 1D Gibbs probability weights `p_m(t) = w_m * exp(-t * E_m) / Z(t)`. -/
def prob1D (w E : ι → ℝ) (t : ℝ) (m : ι) : ℝ :=
  (w m * Real.exp (-(t * E m))) / partition1D w E t

/-- 1D expected energy `E_t[E] = ∑ m, p_m(t) * E_m`. -/
def mean1D (w E : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ m : ι, prob1D w E t m * E m

/-- 1D energy variance `Var_t(E) = ∑ m, p_m(t) * (E_m - E_t[E])^2`. -/
def var1D (w E : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ m : ι, prob1D w E t m * (E m - mean1D w E t) ^ 2

theorem partition1D_pos {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) :
    0 < partition1D w E t := by
  unfold partition1D
  exact Finset.sum_pos (fun m _ => mul_pos (hw m) (Real.exp_pos _)) Finset.univ_nonempty

theorem prob1D_pos {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) (m : ι) :
    0 < prob1D w E t m :=
  div_pos (mul_pos (hw m) (Real.exp_pos _)) (partition1D_pos hw E t)

theorem prob1D_sum_one {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) :
    ∑ m : ι, prob1D w E t m = 1 := by
  unfold prob1D partition1D
  have hne : (∑ m : ι, w m * Real.exp (-(t * E m))) ≠ 0 := (partition1D_pos hw E t).ne'
  rw [← Finset.sum_div, div_self hne]

omit [Nonempty ι] in
theorem hasDerivAt_partition1D (w E : ι → ℝ) (t : ℝ) :
    HasDerivAt (partition1D w E) (-(∑ m : ι, w m * Real.exp (-(t * E m)) * E m)) t := by
  have hterm : ∀ m ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s : ℝ => w m * Real.exp (-(s * E m)))
        (-(w m * Real.exp (-(t * E m)) * E m)) t := by
    intro m _
    have hlin : HasDerivAt (fun s : ℝ => -(s * E m)) (-E m) t := by
      simpa using ((hasDerivAt_id t).mul_const (E m)).fun_neg
    have hmul := hlin.exp.const_mul (w m)
    refine hmul.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  simp [Finset.sum_neg_distrib]

omit [Nonempty ι] in
theorem hasDerivAt_num1D (w E : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∑ m : ι, w m * Real.exp (-(s * E m)) * E m)
      (-(∑ m : ι, w m * Real.exp (-(t * E m)) * (E m) ^ 2)) t := by
  have hterm : ∀ m ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s : ℝ => w m * Real.exp (-(s * E m)) * E m)
        (-(w m * Real.exp (-(t * E m)) * (E m) ^ 2)) t := by
    intro m _
    have hlin : HasDerivAt (fun s : ℝ => -(s * E m)) (-E m) t := by
      simpa using ((hasDerivAt_id t).mul_const (E m)).fun_neg
    have hmul := (hlin.exp.const_mul (w m)).mul_const (E m)
    refine hmul.congr_deriv ?_
    ring
  have hsum := HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  simp [Finset.sum_neg_distrib]

/-- First derivative of the 1D negative Massieu potential: `d/dt (-log Z(t)) = E_t[E]`.
`[kernel_verified]` -/
theorem hasDerivAt_massieu1D {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) :
    HasDerivAt (massieu1D w E) (mean1D w E t) t := by
  have hZ := hasDerivAt_partition1D w E t
  have hZpos : partition1D w E t ≠ 0 := (partition1D_pos hw E t).ne'
  have hlog := (hZ.log hZpos).fun_neg
  refine hlog.congr_deriv ?_
  unfold mean1D prob1D
  simp_rw [div_mul_eq_mul_div]
  rw [← Finset.sum_div]
  ring

theorem var1D_eq_second_moment_sub_sq {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) :
    var1D w E t = (∑ m : ι, prob1D w E t m * (E m) ^ 2) - (mean1D w E t) ^ 2 := by
  have hsum := prob1D_sum_one hw E t
  unfold var1D
  have hexp :
      ∑ m : ι, prob1D w E t m * (E m - mean1D w E t) ^ 2 =
        ∑ m : ι, (prob1D w E t m * (E m) ^ 2 -
          2 * mean1D w E t * (prob1D w E t m * E m) +
          (mean1D w E t) ^ 2 * prob1D w E t m) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hsum]
  unfold mean1D
  ring

/-- Derivative of the 1D mean charge equals negative variance: `d/dt E_t[E] = -Var_t(E)`.
`[kernel_verified]` -/
theorem hasDerivAt_mean1D {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) :
    HasDerivAt (mean1D w E) (-var1D w E t) t := by
  have hfun : mean1D w E = fun s : ℝ =>
      (∑ m : ι, w m * Real.exp (-(s * E m)) * E m) / partition1D w E s := by
    funext s
    unfold mean1D prob1D
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [hfun]
  have hN := hasDerivAt_num1D w E t
  have hZ := hasDerivAt_partition1D w E t
  have hZne : partition1D w E t ≠ 0 := (partition1D_pos hw E t).ne'
  have hdiv : HasDerivAt
      (fun s : ℝ => (∑ m : ι, w m * Real.exp (-(s * E m)) * E m) / partition1D w E s)
      ((-(∑ m : ι, w m * Real.exp (-(t * E m)) * (E m) ^ 2) * partition1D w E t -
        (∑ m : ι, w m * Real.exp (-(t * E m)) * E m) *
          (-(∑ m : ι, w m * Real.exp (-(t * E m)) * E m))) / partition1D w E t ^ 2) t := by
    convert hN.div hZ hZne using 1
  refine hdiv.congr_deriv ?_
  rw [var1D_eq_second_moment_sub_sq hw E t]
  have hsm : ∑ m : ι, prob1D w E t m * (E m) ^ 2 =
      (∑ m : ι, w m * Real.exp (-(t * E m)) * (E m) ^ 2) / partition1D w E t := by
    unfold prob1D
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  have hm : mean1D w E t =
      (∑ m : ι, w m * Real.exp (-(t * E m)) * E m) / partition1D w E t := by
    unfold mean1D prob1D
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
  rw [hsm, hm]
  field_simp [hZne]
  ring

/-- Second derivative identity `-d²Φ/dt² = Var_t(E)`. `[kernel_verified]` -/
theorem neg_second_deriv_massieu1D_eq_var {w : ι → ℝ} (hw : ∀ m, 0 < w m)
    (E : ι → ℝ) (t : ℝ) :
    -deriv (deriv (massieu1D w E)) t = var1D w E t := by
  have hfirst : deriv (massieu1D w E) = mean1D w E := by
    funext s
    exact (hasDerivAt_massieu1D hw E s).deriv
  rw [hfirst, (hasDerivAt_mean1D hw E t).deriv, neg_neg]

/-- Nonnegativity of the 1D Fisher–Souriau heat-capacity variance `Var_t(E) ≥ 0`.
`[kernel_verified]` -/
theorem var1D_nonneg {w : ι → ℝ} (hw : ∀ m, 0 < w m) (E : ι → ℝ) (t : ℝ) :
    0 ≤ var1D w E t := by
  unfold var1D
  exact Finset.sum_nonneg fun m _ => mul_nonneg (prob1D_pos hw E t m).le (sq_nonneg _)

/-- Strict positivity `Var_t(E) > 0` whenever `E` takes at least two distinct values.
`[kernel_verified]` -/
theorem var1D_pos_of_nonconst {w : ι → ℝ} (hw : ∀ m, 0 < w m) {E : ι → ℝ}
    (hne : ∃ m n : ι, E m ≠ E n) (t : ℝ) :
    0 < var1D w E t := by
  have hnonneg := var1D_nonneg hw E t
  refine lt_of_le_of_ne hnonneg ?_
  intro hzero
  have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ =>
    mul_nonneg (prob1D_pos hw E t m).le (sq_nonneg _))).mp hzero.symm
  obtain ⟨m, n, hmn⟩ := hne
  have hm := mul_eq_zero.mp (hsum0 m (Finset.mem_univ m))
  have hn := mul_eq_zero.mp (hsum0 n (Finset.mem_univ n))
  have hm' : E m = mean1D w E t :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hm.resolve_left (prob1D_pos hw E t m).ne'))
  have hn' : E n = mean1D w E t :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (hn.resolve_left (prob1D_pos hw E t n).ne'))
  exact hmn (hm'.trans hn'.symm)

/-- Directional bridge from `CartanSouriauMassieu.Family` along a ray `t • v` to 1D Massieu
potential: `-d²/dt² Φ(t • v) = vᵀ Cov_{t•v}(J, J) v`. `[kernel_verified]` -/
theorem neg_second_deriv_massieuNegLogZ_ray_eq_covariance (F : Family ι) (v : Fin 2 → ℝ) (t : ℝ) :
    -deriv (deriv (fun s : ℝ => massieuNegLogZ F (s • v))) t =
      ∑ a : Fin 2, ∑ b : Fin 2, v a * chargeCovariance F (t • v) a b * v b := by
  let E : ι → ℝ := directionalCharge F v
  have hex (s : ℝ) (k : ι) :
      (∑ a : Fin 2, (s • v) a * F.charge k a) = s * E k := by
    dsimp only [E]
    unfold directionalCharge
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => by ring
  have hfun : (fun s : ℝ => massieuNegLogZ F (s • v)) = massieu1D F.weight E := by
    funext s
    unfold massieuNegLogZ massieu partition massieu1D partition1D unnormalizedWeight energy
    refine congrArg (fun x => -Real.log x) (Finset.sum_congr rfl fun m _ => ?_)
    rw [hex s m]
  have hpart : ∀ m, prob1D F.weight E t m = probability F (t • v) m := by
    intro m
    unfold prob1D probability partition1D partition unnormalizedWeight energy
    rw [hex t m]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hex t k]
  have hmean : mean1D F.weight E t = ∑ a : Fin 2, v a * chargeMean F (t • v) a := by
    unfold mean1D chargeMean
    calc
      ∑ m : ι, prob1D F.weight E t m * E m
        = ∑ m : ι, ∑ a : Fin 2, probability F (t • v) m * (v a * F.charge m a) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [hpart m]
            dsimp only [E]
            unfold directionalCharge
            rw [Finset.mul_sum]
      _ = ∑ a : Fin 2, ∑ m : ι, probability F (t • v) m * (v a * F.charge m a) :=
            Finset.sum_comm
      _ = ∑ a : Fin 2, v a * ∑ m : ι, probability F (t • v) m * F.charge m a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun m _ => by ring
  have hvar : var1D F.weight E t =
      ∑ a : Fin 2, ∑ b : Fin 2, v a * chargeCovariance F (t • v) a b * v b := by
    rw [chargeCovariance_quadratic_eq_expect_sq]
    unfold var1D
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hpart m, hmean]
    congr 1
    congr 1
    dsimp only [E]
    unfold directionalCharge centeredCharge
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by ring
  rw [hfun, neg_second_deriv_massieu1D_eq_var F.weight_pos E t, hvar]

end OneDimMassieu

/-- 2D Fisher–Souriau Hessian matrix `I(β)_{ab} = Cov_β(J_a, J_b)`. -/
def fisherSouriauHessian {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  chargeCovarianceMatrix F β

/-- The 2D Fisher–Souriau Hessian is symmetric positive semidefinite. `[kernel_verified]` -/
theorem fisherSouriauHessian_posSemidef {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β : Fin 2 → ℝ) :
    (fisherSouriauHessian F β).PosSemidef := by
  have hherm : (fisherSouriauHessian F β).IsHermitian := by
    ext a b
    exact chargeCovariance_symm F β b a
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun v => ?_
  have h := chargeCovariance_posSemidefinite F β v
  have heq : star v ⬝ᵥ (fisherSouriauHessian F β *ᵥ v) =
      ∑ a : Fin 2, ∑ b : Fin 2, v a * chargeCovariance F β a b * v b := by
    simp [fisherSouriauHessian, chargeCovarianceMatrix, dotProduct, Matrix.mulVec, mul_assoc]
    ring
  rw [heq]
  exact h

/-- Under `ChargesSeparateDirections F`, the 2D Fisher–Souriau Hessian is strictly positive
definite. `[kernel_verified]` -/
theorem fisherSouriauHessian_posDef_of_separatesDirections {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (hF : ChargesSeparateDirections F) (β : Fin 2 → ℝ) :
    (fisherSouriauHessian F β).PosDef := by
  have hherm : (fisherSouriauHessian F β).IsHermitian := by
    ext a b
    exact chargeCovariance_symm F β b a
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv => ?_
  have h := chargeCovariance_posDef_of_separatesDirections F hF β v hv
  have heq : star v ⬝ᵥ (fisherSouriauHessian F β *ᵥ v) =
      ∑ a : Fin 2, ∑ b : Fin 2, v a * chargeCovariance F β a b * v b := by
    simp [fisherSouriauHessian, chargeCovarianceMatrix, dotProduct, Matrix.mulVec, mul_assoc]
    ring
  rw [heq]
  exact h

/-- $G$-invariance of the Legendre-dual Souriau entropy `S(Q) = ⟨Q, β(Q)⟩ - Φ(β(Q))` along
affine coadjoint orbits `Ad#_g Q = Ad*_g Q + θ(g)`, combining `CartanSouriauAffineCocycle.Datum`
with `SouriauFenchelOnsagerBridge.operatorLegendre_entropy_affineCoAd_invariant`.
`[kernel_verified]` -/
theorem souriau_legendre_entropy_affine_invariant
    {G Lie LieDual : Type*} [Group G] [AddCommGroup LieDual]
    (D : InfoGeometry.Algebraic.CartanSouriauAffineCocycle.Datum (G := G) (M := LieDual))
    (Ad : G → Lie → Lie)
    (pair : LieDual → Lie → ℝ)
    (massieuPot : Lie → ℝ)
    (entropy : LieDual → ℝ)
    (beta : LieDual → Lie)
    (hentropy_legendre : ∀ Q, entropy Q = pair Q (beta Q) - massieuPot (beta Q))
    (hbeta_affine : ∀ g Q,
      beta (InfoGeometry.Algebraic.CartanSouriauAffineCocycle.affineAction D g Q) = Ad g (beta Q))
    (hpair_add : ∀ Q R ξ, pair (Q + R) ξ = pair Q ξ + pair R ξ)
    (hpair_coAd_Ad : ∀ g Q ξ, pair (D.dualAction g Q) (Ad g ξ) = pair Q ξ)
    (hmassieu_affine : ∀ g ξ, massieuPot (Ad g ξ) = massieuPot ξ + pair (D.theta g) (Ad g ξ))
    (g : G) (Q : LieDual) :
    entropy (InfoGeometry.Algebraic.CartanSouriauAffineCocycle.affineAction D g Q) = entropy Q :=
  operatorLegendre_entropy_affineCoAd_invariant Ad (fun g Q => D.dualAction g Q) D.theta
    pair massieuPot entropy beta hentropy_legendre hbeta_affine hpair_add hpair_coAd_Ad
    hmassieu_affine g Q

/-- Reused linear coadjoint entropy invariance `S(Ad_g β) = S(β)` when `θ = 0`.
`[kernel_verified]` -/
theorem souriau_linear_entropy_invariant {G V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (sys : SouriauCoadjoint.SouriauThermodynamicAction G V)
    (g : G)
    (h_Psi_cov : ∀ (g : G) (β : V),
      sys.Psi (sys.action.Ad g β) = sys.Psi β - sys.cocycle g (sys.action.Ad g β))
    (h_heat_cov : ∀ (g : G) (β : V),
      sys.heatVector (sys.action.Ad g β) =
        SouriauCoadjoint.coadjoint (sys.action.Ad g) (sys.heatVector β) + sys.cocycle g)
    (h_zero_cocycle : sys.cocycle g = 0) (β : V) :
    SouriauCoadjoint.souriauEntropy sys (sys.action.Ad g β) =
      SouriauCoadjoint.souriauEntropy sys β :=
  SouriauCoadjoint.souriau_entropy_linear_invariance sys g h_Psi_cov h_heat_cov h_zero_cocycle β

/-- Faithful Gibbs density state `ρ = diag(p_m(β))` induced by a `CartanSouriauMassieu.Family`. -/
def gibbsDensityState {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : Family ι) (β : Fin 2 → ℝ) : FaithfulDensityState ι where
  eigenvalues := probability F β
  p_pos := probability_pos F β
  p_sum := probability_sum_one F β

/-- Modular energy coordinates `K_m = -log p_m(β)` associated to the Gibbs state. -/
def gibbsModularEnergy {ι : Type*} [Fintype ι] [Nonempty ι]
    (F : Family ι) (β : Fin 2 → ℝ) (m : ι) : ℝ :=
  -Real.log (probability F β m)

/-- Centered diagonal observable `diag(ΔJ_a)` in the energy eigenbasis. -/
def centeredChargeDiagObs {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : Family ι) (β : Fin 2 → ℝ) (a : Fin 2) : Matrix ι ι ℂ :=
  diagObservable (fun m => (centeredCharge F β m a : ℂ))

/-- Isometric KMB lift of the Fisher–Souriau covariance on centered diagonal observables:
`⟨diag(ΔJ_a), diag(ΔJ_b)⟩_BKM = Cov_β(J_a, J_b)`. `[kernel_verified]` -/
theorem bkm_centeredCharge_eq_chargeCovariance {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : Family ι) (β : Fin 2 → ℝ) (a b : Fin 2) :
    InfoGeometry.InformationGeometry.BKM.bkmInnerProduct (gibbsModularEnergy F β)
        (centeredChargeDiagObs F β a) (centeredChargeDiagObs F β b) =
      (chargeCovariance F β a b : ℂ) := by
  unfold centeredChargeDiagObs
  rw [bkm_classical_fisher_reduction]
  unfold gibbsModularEnergy chargeCovariance centeredCharge
  have hexp (m : ι) : Real.exp (- -Real.log (probability F β m)) = probability F β m := by
    rw [neg_neg, Real.exp_log (probability_pos F β m)]
  simp_rw [hexp]
  push_cast
  refine Finset.sum_congr rfl fun m _ => ?_
  have hconj : starRingEnd ℂ ((F.charge m a : ℂ) - (chargeMean F β a : ℂ)) =
      (F.charge m a : ℂ) - (chargeMean F β a : ℂ) := by
    rw [map_sub, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
  rw [hconj]

/-- Real-part KMB/Onsager diagonal covariance readout `(g_KMB(diag(ΔJ_a), diag(ΔJ_a))).re = Cov_β(J_a, J_a)`.
`[kernel_verified]` -/
theorem bkm_centeredCharge_re_eq_chargeCovariance_self {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (F : Family ι) (β : Fin 2 → ℝ) (a : Fin 2) :
    (InfoGeometry.InformationGeometry.BKM.bkmInnerProduct (gibbsModularEnergy F β)
        (centeredChargeDiagObs F β a) (centeredChargeDiagObs F β a)).re =
      chargeCovariance F β a a := by
  rw [bkm_centeredCharge_eq_chargeCovariance F β a a, Complex.ofReal_re]

/-- Real matrix KMB inner product on centered diagonal charge matrices equals `Cov_β(J_a, J_b)`
and agrees with `BKMMetricModularBridge.bkmInnerProduct`. `[kernel_verified]` -/
theorem kmb_centeredCharge_real_lift {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (F : Family ι) (β : Fin 2 → ℝ) (a b : Fin 2) :
    ((gibbsDensityState F β).bkmInnerProduct
        (Matrix.diagonal fun m => centeredCharge F β m a)
        (Matrix.diagonal fun m => centeredCharge F β m b) : ℂ) =
      (chargeCovariance F β a b : ℂ) := by
  rw [← bkmInnerProduct_log_density_transpose_eq (gibbsDensityState F β)]
  have hdiag (c : Fin 2) :
      (fun i j : ι => (((Matrix.diagonal fun m => centeredCharge F β m c) j i : ℝ) : ℂ)) =
        centeredChargeDiagObs F β c := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [centeredChargeDiagObs, diagObservable]
    · simp [centeredChargeDiagObs, diagObservable, hij, Ne.symm hij]
  rw [hdiag a, hdiag b]
  exact bkm_centeredCharge_eq_chargeCovariance F β a b

/-- The ambient noncommutative KMB metric extending the classical Fisher–Souriau Hessian is
strictly positive definite on all `n × n` real matrix observables. `[kernel_verified]` -/
theorem kmb_lift_posDef_on_matrix {n : ℕ} [NeZero n]
    (F : Family (Fin n)) (β : Fin 2 → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    (gibbsDensityState F β).bkmInnerProduct A A = 0 ↔ A = 0 :=
  (gibbsDensityState F β).bkm_metric_pos_def A

end TemperatureConeMassieuAndKMBLift

/-! ## Section 3: Siegel Tube `𝔤 + iΩ ↪ ℙ¹(M_n(ℂ))` & Finite KMS `2πβ` Boundary -/

section SiegelTubeAndKMS

open InfoGeometry.Geometry.Cartan
open InfoGeometry.Geometry.SiegelSplitCliffordBridge
open InfoGeometry.Canonical.FiniteMatrixTomitaPolar
open KuboMoriBogoliubov
open scoped ComplexOrder

/-- On the Siegel upper half-space `Ω = X + iY`, `(siegelMat Ω + iI) *ᵥ v` is injective.
`[kernel_verified]` -/
theorem siegelMat_add_I_mulVec_injective {n : ℕ} (Ω : RealSiegelSpace n) :
    Function.Injective (siegelMat Ω + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVec := by
  let A : Matrix (Fin n) (Fin n) ℂ := siegelMat Ω + Complex.I • 1
  have hker : ∀ v : Fin n → ℂ, A *ᵥ v = 0 → v = 0 := by
    intro v hv
    by_contra hv_ne
    have him_pos : 0 < (star v ⬝ᵥ (siegelMat Ω *ᵥ v)).im :=
      siegelGraph_im_hermitian_pos Ω hv_ne
    have hv_norm_nonneg : 0 ≤ (star v ⬝ᵥ v).re := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def]
      have hre : (∑ i : Fin n, starRingEnd ℂ (v i) * v i).re =
          ∑ i : Fin n, Complex.normSq (v i) := by
        change Complex.reCLM (∑ i : Fin n, starRingEnd ℂ (v i) * v i) = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (starRingEnd ℂ (v i) * v i).re = Complex.normSq (v i)
        simp [Complex.normSq]
      rw [hre]
      exact Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (v i)
    have hsum_eq :
        star v ⬝ᵥ (A *ᵥ v) = star v ⬝ᵥ (siegelMat Ω *ᵥ v) + Complex.I * (star v ⬝ᵥ v) := by
      dsimp only [A]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
        dotProduct_smul, smul_eq_mul]
    have hzero : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := by
      rw [hv, dotProduct_zero, Complex.zero_im]
    rw [hsum_eq, Complex.add_im] at hzero
    have hI : (Complex.I * (star v ⬝ᵥ v)).im = (star v ⬝ᵥ v).re := by
      simp [Complex.mul_im]
    linarith
  intro u w huw
  have hsub : A *ᵥ (u - w) = 0 := by
    rw [Matrix.mulVec_sub, huw, sub_self]
  exact sub_eq_zero.mp (hker (u - w) hsub)

/-- Every point `Ω` in `RealSiegelSpace n` has `siegelMat Ω + iI` invertible in `M_n(ℂ)`.
`[kernel_verified]` -/
theorem siegelMat_add_I_isUnit {n : ℕ} (Ω : RealSiegelSpace n) :
    IsUnit (siegelMat Ω + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) :=
  Matrix.mulVec_injective_iff_isUnit.mp (siegelMat_add_I_mulVec_injective Ω)

/-- Cayley transform embedding `siegelMat Ω` into the complex matrix unit disk `ℙ¹(M_n(ℂ))`:
`W = (Ω - iI)(Ω + iI)⁻¹`. -/
def siegelCayley {n : ℕ} (Ω : RealSiegelSpace n) : Matrix (Fin n) (Fin n) ℂ :=
  (siegelMat Ω - Complex.I • 1) * (siegelMat Ω + Complex.I • 1)⁻¹

/-- Projective ray coordinates `(Ω - iI, Ω + iI)` in `ℙ¹(M_n(ℂ))` for a Siegel point `Ω`. -/
def siegelTubeProj1 {n : ℕ} (Ω : RealSiegelSpace n) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (siegelMat Ω - Complex.I • 1, siegelMat Ω + Complex.I • 1)

theorem siegelTubeProj1_rightRay {n : ℕ} (Ω : RealSiegelSpace n) :
    (siegelTubeProj1 Ω).1 * Ring.inverse (siegelTubeProj1 Ω).2 = siegelCayley Ω := by
  unfold siegelTubeProj1 siegelCayley
  let A : Matrix (Fin n) (Fin n) ℂ := siegelMat Ω + Complex.I • 1
  have hu : IsUnit A := siegelMat_add_I_isUnit Ω
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hu
  have hmul : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hdet
  have hinv : Ring.inverse A = A⁻¹ := by
    calc
      Ring.inverse A = Ring.inverse A * 1 := (mul_one _).symm
      _ = Ring.inverse A * (A * A⁻¹) := by rw [hmul]
      _ = (Ring.inverse A * A) * A⁻¹ := (mul_assoc _ _ _).symm
      _ = 1 * A⁻¹ := by rw [Ring.inverse_mul_cancel _ hu]
      _ = A⁻¹ := one_mul _
  rw [hinv]

private theorem ofReal_symm_hermitian {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hM : Mᵀ = M) :
    (M.map Complex.ofReal)ᴴ = M.map Complex.ofReal := by
  ext i j
  have hij := congrFun (congrFun hM i) j
  simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal]
  simpa [Matrix.transpose_apply] using congrArg Complex.ofReal hij

private theorem hermitian_quad_im_zero {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (hH : Hᴴ = H) (u : Fin n → ℂ) :
    (star u ⬝ᵥ (H *ᵥ u)).im = 0 := by
  have hstar : star (star u ⬝ᵥ (H *ᵥ u)) = star u ⬝ᵥ (H *ᵥ u) := by
    calc
      star (star u ⬝ᵥ (H *ᵥ u))
        = ∑ i : Fin n, star (star (u i) * (H *ᵥ u) i) := by
            simp [dotProduct, star_sum]
      _ = ∑ i : Fin n, star ((H *ᵥ u) i) * u i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [star_mul, star_star]
      _ = star (H *ᵥ u) ⬝ᵥ u := rfl
      _ = (star u ᵥ* Hᴴ) ⬝ᵥ u := by rw [Matrix.star_mulVec]
      _ = star u ⬝ᵥ (Hᴴ *ᵥ u) := (Matrix.dotProduct_mulVec (star u) Hᴴ u).symm
      _ = star u ⬝ᵥ (H *ᵥ u) := by rw [hH]
  exact Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hstar)

/-- Exact Siegel–Cayley defect identity `1 - Wᴴ W = 4 Rᴴ Y R` where `R = (Ω + iI)⁻¹` and
`Y = Ω.Y.map Complex.ofReal`. `[kernel_verified]` -/
theorem siegel_tube_cayley_defect_eq {n : ℕ} (Ω : RealSiegelSpace n) :
    let W := siegelCayley Ω
    let R := (siegelMat Ω + Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹
    1 - Wᴴ * W = (4 : ℂ) • (Rᴴ * Ω.Y.map Complex.ofReal * R) := by
  intro W R
  let Z : Matrix (Fin n) (Fin n) ℂ := siegelMat Ω
  let A : Matrix (Fin n) (Fin n) ℂ := Z + Complex.I • 1
  let B : Matrix (Fin n) (Fin n) ℂ := Z - Complex.I • 1
  let Xℂ : Matrix (Fin n) (Fin n) ℂ := Ω.X.map Complex.ofReal
  let Yℂ : Matrix (Fin n) (Fin n) ℂ := Ω.Y.map Complex.ofReal
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (siegelMat_add_I_isUnit Ω)
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hdet
  have hRH_AH : Rᴴ * Aᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hAR, Matrix.conjTranspose_one]
  have hX_herm : Xℂᴴ = Xℂ := ofReal_symm_hermitian Ω.X Ω.X_symm.eq
  have hY_herm : Yℂᴴ = Yℂ := ofReal_symm_hermitian Ω.Y Ω.Y_symm.eq
  have hZ_sub : Z - Zᴴ = (2 * Complex.I) • Yℂ := by
    have hZH : Zᴴ = Xℂ - Complex.I • Yℂ := by
      dsimp only [Z, siegelMat]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX_herm, hY_herm]
      simp [sub_eq_add_neg]
    have hZ_eq : Z = Xℂ + Complex.I • Yℂ := rfl
    rw [hZH, hZ_eq]
    ext i j
    simp [Xℂ, Yℂ]
    ring
  have hAB : Aᴴ * A - Bᴴ * B = (4 : ℂ) • Yℂ := by
    have hAH : Aᴴ = Zᴴ - Complex.I • 1 := by
      dsimp only [A]
      rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp [sub_eq_add_neg]
    have hBH : Bᴴ = Zᴴ + Complex.I • 1 := by
      dsimp only [B]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp [sub_eq_add_neg]
    rw [hAH, hBH]
    dsimp only [A, B]
    calc
      (Zᴴ - Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ)) * (Z + Complex.I • 1) -
          (Zᴴ + Complex.I • 1) * (Z - Complex.I • 1)
        = (Zᴴ * Z + Complex.I • Zᴴ - Complex.I • Z - (Complex.I * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ)) -
            (Zᴴ * Z - Complex.I • Zᴴ + Complex.I • Z - (Complex.I * Complex.I) • 1) := by
            simp only [sub_mul, mul_sub, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
              one_mul, mul_one]
            module
      _ = (2 * Complex.I) • (Zᴴ - Z) := by
            rw [show (2 * Complex.I) • (Zᴴ - Z) =
                (2 * Complex.I) • Zᴴ - (2 * Complex.I) • Z from smul_sub _ _ _]
            rw [show (2 * Complex.I : ℂ) = Complex.I + Complex.I by ring, add_smul]
            module
      _ = -(2 * Complex.I) • (Z - Zᴴ) := by
            rw [← neg_sub Z Zᴴ, smul_neg, neg_smul]
      _ = (4 : ℂ) • Yℂ := by
            rw [hZ_sub, smul_smul]
            congr 1
            calc
              -(2 * Complex.I) * (2 * Complex.I) = -(4 * (Complex.I * Complex.I)) := by ring
              _ = 4 := by rw [Complex.I_mul_I]; ring
  calc
    1 - Wᴴ * W = Rᴴ * Aᴴ * (A * R) - (B * R)ᴴ * (B * R) := by
          rw [hRH_AH, hAR, Matrix.mul_one]
          rfl
    _ = Rᴴ * (Aᴴ * A - Bᴴ * B) * R := by
          rw [Matrix.conjTranspose_mul]
          noncomm_ring
    _ = Rᴴ * ((4 : ℂ) • Yℂ) * R := by rw [hAB]
    _ = (4 : ℂ) • (Rᴴ * Yℂ * R) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]

/-- The Cayley transform `W = (Ω - iI)(Ω + iI)⁻¹` of any Siegel point `Ω = X + iY` is a strict
matrix contraction: `(1 - Wᴴ W).PosDef`. `[kernel_verified]` -/
theorem siegel_tube_cayley_strict_contraction {n : ℕ} (Ω : RealSiegelSpace n) :
    (1 - (siegelCayley Ω)ᴴ * siegelCayley Ω).PosDef := by
  let W := siegelCayley Ω
  let A : Matrix (Fin n) (Fin n) ℂ := siegelMat Ω + Complex.I • 1
  let R := A⁻¹
  let Xℂ : Matrix (Fin n) (Fin n) ℂ := Ω.X.map Complex.ofReal
  let Yℂ : Matrix (Fin n) (Fin n) ℂ := Ω.Y.map Complex.ofReal
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp (siegelMat_add_I_isUnit Ω)
  have hAR : A * R = 1 := Matrix.mul_nonsing_inv A hdet
  have hherm : (1 - Wᴴ * W).IsHermitian := by
    change (1 - Wᴴ * W)ᴴ = 1 - Wᴴ * W
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv => ?_
  rw [siegel_tube_cayley_defect_eq Ω]
  let u : Fin n → ℂ := R *ᵥ v
  have hu_ne : u ≠ 0 := by
    intro hu0
    apply hv
    calc
      v = (1 : Matrix (Fin n) (Fin n) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (A * R) *ᵥ v := by rw [hAR]
      _ = A *ᵥ u := (Matrix.mulVec_mulVec v A R).symm
      _ = A *ᵥ 0 := by rw [hu0]
      _ = 0 := Matrix.mulVec_zero A
  have hquad_eq :
      star v ⬝ᵥ (((4 : ℂ) • (Rᴴ * Yℂ * R)) *ᵥ v) =
        (4 : ℂ) * (star u ⬝ᵥ (Yℂ *ᵥ u)) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    calc
      star v ⬝ᵥ ((Rᴴ * Yℂ * R) *ᵥ v)
        = star v ⬝ᵥ (Rᴴ *ᵥ (Yℂ *ᵥ u)) := by
            dsimp only [u]
            rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star v ᵥ* Rᴴ) ⬝ᵥ (Yℂ *ᵥ u) := Matrix.dotProduct_mulVec (star v) Rᴴ (Yℂ *ᵥ u)
      _ = star u ⬝ᵥ (Yℂ *ᵥ u) := by rw [← Matrix.star_mulVec]
  have hX_im : (star u ⬝ᵥ (Xℂ *ᵥ u)).im = 0 :=
    hermitian_quad_im_zero Xℂ (ofReal_symm_hermitian Ω.X Ω.X_symm.eq) u
  have hY_im : (star u ⬝ᵥ (Yℂ *ᵥ u)).im = 0 :=
    hermitian_quad_im_zero Yℂ (ofReal_symm_hermitian Ω.Y Ω.Y_symm.eq) u
  have hY_re_eq : (star u ⬝ᵥ (Yℂ *ᵥ u)).re = (star u ⬝ᵥ (siegelMat Ω *ᵥ u)).im := by
    have hsplit : star u ⬝ᵥ (siegelMat Ω *ᵥ u) =
        star u ⬝ᵥ (Xℂ *ᵥ u) + Complex.I * (star u ⬝ᵥ (Yℂ *ᵥ u)) := by
      dsimp only [siegelMat, Xℂ, Yℂ]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [hsplit, Complex.add_im, hX_im, zero_add]
    simp [Complex.mul_im]
  have hY_pos : 0 < (star u ⬝ᵥ (Yℂ *ᵥ u)).re := by
    rw [hY_re_eq]
    exact siegelGraph_im_hermitian_pos Ω hu_ne
  have h4_eq : (4 : ℂ) * (star u ⬝ᵥ (Yℂ *ᵥ u)) =
      ((4 * (star u ⬝ᵥ (Yℂ *ᵥ u)).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [Complex.mul_re]
    · simp [Complex.mul_im, hY_im]
  change 0 < star v ⬝ᵥ (((4 : ℂ) • (Rᴴ * Yℂ * R)) *ᵥ v)
  rw [hquad_eq, h4_eq, Complex.lt_def]
  simp only [Complex.zero_re, Complex.ofReal_re, Complex.zero_im, Complex.ofReal_im]
  exact ⟨by linarith, trivial⟩

/-- Temperature-rescaled `2πβ` KMS strip correlation in a finite faithful density state.
`[accepted_limited_scope]` (finite `Matrix n n ℝ` carrier; infinite-dimensional Type III₁ KMS
boundary continuation is `[bucket_3_open_debt]`). -/
def kmsStripCorrelation2PiBeta {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) (β : ℝ) (A B : Matrix n n ℝ) (t : ℝ) : ℝ :=
  rho.modularStripCorrelation A B (t / (2 * Real.pi * β))

theorem kmsStripCorrelation2PiBeta_zero {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) (β : ℝ) (A B : Matrix n n ℝ) :
    kmsStripCorrelation2PiBeta rho β A B 0 = Matrix.trace (rho.densityMatrix * A * B) := by
  unfold kmsStripCorrelation2PiBeta
  rw [zero_div]
  exact rho.modularStripCorrelation_zero A B

theorem kmsStripCorrelation2PiBeta_boundary {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) {β : ℝ} (hβ : β ≠ 0) (A B : Matrix n n ℝ) :
    kmsStripCorrelation2PiBeta rho β A B (2 * Real.pi * β) =
      Matrix.trace (rho.densityMatrix * B * A) := by
  unfold kmsStripCorrelation2PiBeta
  have hne : 2 * Real.pi * β ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ
  rw [div_self hne]
  exact rho.modularStripCorrelation_one A B

theorem kmsStripCorrelation2PiBeta_reflection {n : Type*} [Fintype n] [DecidableEq n]
    (rho : FaithfulDensityState n) {β : ℝ} (hβ : β ≠ 0) (A B : Matrix n n ℝ) (t : ℝ) :
    kmsStripCorrelation2PiBeta rho β A B t =
      kmsStripCorrelation2PiBeta rho β B A (2 * Real.pi * β - t) := by
  unfold kmsStripCorrelation2PiBeta
  have hne : 2 * Real.pi * β ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ
  rw [rho.modularStripCorrelation_reflection A B (t / (2 * Real.pi * β))]
  congr 1
  field_simp [hne]

/-- Finite-matrix KMS `2πβ` algebraic + strip witness combining
`FiniteMatrixTomitaPolar.modularOp_kms_identity` and `kmsStripCorrelation2PiBeta_boundary`.
`[accepted_limited_scope]` -/
theorem finite_kms_2pi_beta_witness {m : ℕ} [NeZero m]
    (F : PositiveRealDensityFactor m) (rho : FaithfulDensityState (Fin m))
    {β : ℝ} (hβ : β ≠ 0) (A B : Matrix (Fin m) (Fin m) ℝ) :
    state F (A * modularOp F B) = state F (B * A) ∧
      kmsStripCorrelation2PiBeta rho β A B (2 * Real.pi * β) =
        Matrix.trace (rho.densityMatrix * B * A) :=
  ⟨modularOp_kms_identity F A B, kmsStripCorrelation2PiBeta_boundary rho hβ A B⟩

end SiegelTubeAndKMS

end InfoGeometry.Canonical.SouriauMassieuSiegelKMSLift
