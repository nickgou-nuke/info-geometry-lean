/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.PluckerInfinityChart
import InfoGeometry.Twistor.PluckerPenroseIncidence
import InfoGeometry.Twistor.PluckerBlockInversion
import InfoGeometry.Twistor.InfinityTwistor
import InfoGeometry.Twistor.TwoTwistorGramMass
import InfoGeometry.Twistor.TwoTwistorInfinityBlocks
import InfoGeometry.Twistor.TwistorConstituentKinematics
import InfoGeometry.Twistor.TwistorKinematicTensor
import InfoGeometry.Quantum.PauliSoldering
import InfoGeometry.Topology.MobiusGeometry
import InfoGeometry.Twistor.RollingSpinorMobiusBridge
import InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
import Mathlib.Data.Sym.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Twin Spheres, Conformal Inversion, Majorana (1932) Stars, and Infinity Twistor

## i. Overview
This module formalizes the projective twistor geometry of the origin/infinity twin
spheres $L_0, L_\infty \subset \mathbb{PT} = \mathbb{CP}^3$, the parabolic Bruhat
translations $g_+(X)$ and special-conformal transformations $g_-(Y)$, conformal
inversion $S_{\mathrm{inv}} \in \mathrm{SU}(2,2)$, the Majorana (1932) stellar
representation on $L_X$ with compact Wigner $\mathrm{SU}(2)$ Möbius rotations, and
the $\Lambda$-deformed infinity twistor $I_{\alpha\beta}(\Lambda)$ together with its
flat ($\Lambda = 0$) index-1 Drazin structure and two-twistor invariant rest mass.

## ii. Key results
- BUCKET 1 (Exact algebraic carriers and block operators):
  `bruhatExpLower4`, `dualGraphPlucker`, `conformalInversion4`, `majoranaStarCP1`,
  `majoranaPolynomial`, `diagSpinor4`, `su2Matrix`, `infinityLowerDeformed`,
  `infinityUpperDeformed`, and `infinityBivectorPairing`.
- BUCKET 2 (Twin spheres, conformal inversion, and Majorana-Wigner SU(2) actions):
  $g_+(X)$ fixes $L_\infty$ pointwise and maps $L_0 \to L_X$; $g_-(Y)$ fixes $L_0$
  pointwise and maps $L_\infty \to L_Y^\vee$ in the $p_{01} \neq 0$ chart;
  $S_{\mathrm{inv}} \in \mathrm{SU}(2,2)$ swaps $L_0 \leftrightarrow L_\infty$, realizes
  $X \mapsto -X^{-1}$, and conjugates $g_+(X)$ to $g_-(-X)$; $g_+(X)$ fixes all
  $2J$ Majorana stars while $\mathrm{diag}(R, R)$ ($R \in \mathrm{SU}(2)$) acts on
  star ratios $z_a = \pi^{(a)}_{1'}/\pi^{(a)}_{0'}$ by
  $z_a \mapsto (a z_a + b) / (-\bar{b} z_a + \bar{a})$.
- BUCKET 3 (Infinity twistor, Drazin radical, and two-twistor rest mass):
  $I_{\alpha\gamma}(\Lambda) I^{\gamma\beta}(\Lambda) = (\Lambda / 6) \mathbf{I}_4$,
  $\det I_{\alpha\beta}(\Lambda) = (\Lambda / 6)^2$; at $\Lambda = 0$,
  $I_{\alpha\beta}(0)$ has rank 2, radical $L_\infty$, and index-1 Drazin inverse
  $-I_{\alpha\beta}(0)$, extracts $p_{23} = \frac{1}{2} I \cdot P$, and yields the
  two-twistor rest mass $m^2 = \det(2(\pi_1\pi_1^\dagger + \pi_2\pi_2^\dagger)) =
  4|\langle\pi_1, \pi_2\rangle|^2 = |I \cdot X|^2$; for $\Lambda \neq 0$,
  $I_{\alpha\beta}(\Lambda)$ is invertible with inverse $(6/\Lambda) I^{\alpha\beta}$.

## iii. Table of contents
- Section 1: Twin spheres $L_0, L_\infty$, Bruhat $g_\pm$, and conformal inversion.
- Section 2: Majorana (1932) stars on $L_X$ and compact Wigner $\mathrm{SU}(2)$.
- Section 3: $\Lambda$-deformed infinity twistor, $\Lambda = 0$ limit, and $m^2$.

## iv. References
- R. Penrose and W. Rindler, *Spinors and Space-Time*, Vol. 2 (1986).
- E. Majorana, *Atomi orientati in campo magnetico variabile*, Nuovo Cim. 9 (1932).
- InfoGeometry owners: `PluckerInfinityChart`, `PluckerPenroseIncidence`,
  `PluckerBlockInversion`, `InfinityTwistor`, `TwoTwistorGramMass`,
  `TwoTwistorInfinityBlocks`, `TwistorConstituentKinematics`, `MobiusGeometry`,
  and `TwistorPluckerSolderingChartBridge`.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.PureMath.TwistorTwinSpheresMajoranaInfinityBridge

open InfoGeometry.Projective.KleinQuadricPlucker
open InfoGeometry.Projective.KleinQuadricPlucker.Plucker6
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.PluckerInfinityChart
open InfoGeometry.Twistor.PluckerPenroseIncidence
open InfoGeometry.Twistor.PluckerBlockInversion
open InfoGeometry.Twistor.TwoTwistorPlucker
open InfoGeometry.Twistor.InfinityTwistor
open InfoGeometry.Twistor.TwistorKinematicTensor
open InfoGeometry.Twistor.TwistorConstituentKinematics
open InfoGeometry.Twistor.TwoTwistorGramMass
open InfoGeometry.Twistor.TwoTwistorInfinityBlocks
open InfoGeometry.Twistor.ConstituentColumnEquivalence
open InfoGeometry.Twistor.SpinorOuterProduct
open InfoGeometry.Quantum.PauliSoldering
open InfoGeometry.PureMath.TwistorPluckerSolderingChartBridge
open scoped BigOperators Matrix ComplexConjugate

/-! ## 1. Twin Spheres, Parabolic Bruhat Maps, and Conformal Inversion -/

/-- Reconstruct a `Twistor4` pair `(ω, π)` from a `Fin 2 ⊕ Fin 2 → ℂ` vector. -/
def twistorOfVec (v : Fin 2 ⊕ Fin 2 → ℂ) : Twistor4 :=
  (fun i => v (.inl i), fun i => v (.inr i))

/-- Complex linear equivalence identifying `Twistor4` with `Fin 2 ⊕ Fin 2 → ℂ`. -/
def twistorLinearEquiv : Twistor4 ≃ₗ[ℂ] (Fin 2 ⊕ Fin 2 → ℂ) where
  toFun := component
  invFun := twistorOfVec
  left_inv Z := by
    rcases Z with ⟨ω, π⟩
    apply Prod.ext <;> funext i <;> simp [component, twistorOfVec]
  right_inv v := by
    funext a
    rcases a with i | i <;> simp [component, twistorOfVec]
  map_add' Z W := by
    funext a
    simp [component_add]
  map_smul' c Z := by
    funext a
    simp [component_smul]

/-- Left action of a `4 × 4` block matrix on `Twistor4 = Spinor2 × Spinor2`. -/
def twistorAct4 (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (Z : Twistor4) : Twistor4 :=
  twistorOfVec (M *ᵥ component Z)

/-- Linear map packaging of `twistorAct4 M`. -/
def twistorAct4Lin (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :
    Twistor4 →ₗ[ℂ] Twistor4 where
  toFun := twistorAct4 M
  map_add' Z W := by
    have hadd : component (Z + W) = component Z + component W := funext (component_add Z W)
    simp only [twistorAct4, hadd, Matrix.mulVec_add]
    rfl
  map_smul' c Z := by
    have hsmul : component (c • Z) = c • component Z := funext (component_smul c Z)
    simp only [twistorAct4, hsmul, Matrix.mulVec_smul]
    rfl

/-- Block-matrix evaluation of `twistorAct4` on `(ω, π)`. -/
lemma twistor_act4_from_blocks (A B C D : ComplexSpacetime) (Z : Twistor4) :
    twistorAct4 (Matrix.fromBlocks A B C D) Z =
      (A *ᵥ Z.1 + B *ᵥ Z.2, C *ᵥ Z.1 + D *ᵥ Z.2) := by
  rcases Z with ⟨ω, π⟩
  apply Prod.ext <;> funext i <;>
    simp [twistorAct4, twistorOfVec, component, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Fin.sum_univ_two]

/-- Identity matrix acts trivially on `Twistor4`. -/
lemma twistor_act4_one (Z : Twistor4) :
    twistorAct4 (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) Z = Z := by
  rcases Z with ⟨ω, π⟩
  apply Prod.ext <;> funext i <;>
    simp [twistorAct4, twistorOfVec, component, Matrix.one_mulVec]

/-- Associativity of the `4 × 4` block-matrix action on `Twistor4`. -/
lemma twistor_act4_mul (M N : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (Z : Twistor4) :
    twistorAct4 (M * N) Z = twistorAct4 M (twistorAct4 N Z) := by
  have hcomp : ∀ v : Fin 2 ⊕ Fin 2 → ℂ, component (twistorOfVec v) = v := by
    intro v
    funext a
    rcases a with i | i <;> simp [component, twistorOfVec]
  simp only [twistorAct4, hcomp, Matrix.mulVec_mulVec]

/-- Origin twistor line $L_0 = \{(0, \pi) \mid \pi \in \mathrm{Spinor2}\} \subset \mathbb{PT}$. -/
def originPlane : Submodule ℂ Twistor4 :=
  LinearMap.range (graphIncidence 0)

/-- Infinity twistor line $L_\infty = \{(\omega, 0)\} = \ker I_{\alpha\beta} \subset \mathbb{PT}$.
-/
def infinityPlane : Submodule ℂ Twistor4 :=
  LinearMap.ker infinityTwistor

/-- Membership in $L_0$ holds if and only if the upper spinor $\omega$ vanishes. -/
lemma mem_origin_plane_iff (Z : Twistor4) : Z ∈ originPlane ↔ Z.1 = 0 := by
  constructor
  · rintro ⟨π, rfl⟩
    simp [graphIncidence_apply]
  · intro h
    refine ⟨Z.2, ?_⟩
    rcases Z with ⟨ω, π⟩
    simp only at h
    subst h
    simp [graphIncidence_apply]

/-- Membership in $L_\infty$ holds if and only if the lower spinor $\pi$ vanishes. -/
lemma mem_infinity_plane_iff (Z : Twistor4) : Z ∈ infinityPlane ↔ Z.2 = 0 := by
  rw [infinityPlane, LinearMap.mem_ker]
  exact infinityTwistor_radical Z

/-- The twin spheres $L_0$ and $L_\infty$ are disjoint in $\mathbb{PT}$
($L_0 \cap L_\infty = \{0\}$). -/
lemma origin_plane_inf_infinity_plane_eq_bot : originPlane ⊓ infinityPlane = ⊥ := by
  rw [eq_bot_iff]
  intro Z hZ
  rcases hZ with ⟨h0, hinf⟩
  rw [Submodule.mem_bot]
  apply Prod.ext
  · exact (mem_origin_plane_iff Z).mp h0
  · exact (mem_infinity_plane_iff Z).mp hinf

/-- The twin spheres $L_0$ and $L_\infty$ span the ambient 4-dimensional twistor space. -/
lemma origin_plane_sup_infinity_plane_eq_top : originPlane ⊔ infinityPlane = ⊤ := by
  rw [eq_top_iff]
  intro Z _
  have hZ : Z = (0, Z.2) + (Z.1, 0) := by
    ext i <;> simp
  rw [hZ]
  apply Submodule.add_mem_sup
  · exact (mem_origin_plane_iff (0, Z.2)).mpr rfl
  · exact (mem_infinity_plane_iff (Z.1, 0)).mpr rfl

/-- Standard basis of $L_0$ yields `graphPlucker 0` with $p_{23} = 1$. -/
lemma twistor_pair_plucker_origin_basis :
    twistorPairPlucker (graphIncidence 0 ![1, 0]) (graphIncidence 0 ![0, 1]) =
      graphPlucker 0 := by
  rw [← graphPlucker_eq_twistorPairPlucker]

/-- Standard basis of $L_\infty$ yields `infinityPlucker` with $p_{01} = 1$. -/
lemma twistor_pair_plucker_infinity_basis :
    twistorPairPlucker ((![1, 0] : Spinor2), (0 : Spinor2))
        ((![0, 1] : Spinor2), (0 : Spinor2)) =
      infinityPlucker := by
  apply Plucker6.ext <;>
    simp [twistorPairPlucker, twistorProjectiveVector, pluckerLine, infinityPlucker_coordinates]

/-- Block representation of $g_+(X) = \mathrm{bruhatExpUpper4}(X)$. -/
lemma bruhat_exp_upper4_eq_from_blocks {R : Type*} [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) :
    bruhatExpUpper4 X = Matrix.fromBlocks 1 X 0 1 := by
  simp [bruhatExpUpper4, bruhatUpper4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]

/-- Every upper Bruhat translation $g_+(X)$ has unit determinant. -/
lemma bruhat_exp_upper4_det {R : Type*} [CommRing R]
    (X : Matrix (Fin 2) (Fin 2) R) :
    (bruhatExpUpper4 X).det = 1 := by
  rw [bruhat_exp_upper4_eq_from_blocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Explicit action of $g_+(X)$ on a twistor $(\omega, \pi)$. -/
lemma twistor_act4_bruhat_exp_upper4 (X : ComplexSpacetime) (Z : Twistor4) :
    twistorAct4 (bruhatExpUpper4 X) Z = (Z.1 + X *ᵥ Z.2, Z.2) := by
  rw [bruhat_exp_upper4_eq_from_blocks, twistor_act4_from_blocks]
  simp [Matrix.one_mulVec, Matrix.zero_mulVec]

/-- $g_+(X)$ fixes $L_\infty$ pointwise. -/
lemma bruhat_exp_upper4_fixes_infinity_plane (X : ComplexSpacetime) (Z : Twistor4)
    (hZ : Z ∈ infinityPlane) :
    twistorAct4 (bruhatExpUpper4 X) Z = Z := by
  rw [mem_infinity_plane_iff] at hZ
  rcases Z with ⟨ω, π⟩
  simp only at hZ
  subst hZ
  simp [twistor_act4_bruhat_exp_upper4, Matrix.mulVec_zero]

/-- $g_+(X)$ translates `graphIncidence 0 π` to `graphIncidence X π`. -/
lemma bruhat_exp_upper4_maps_origin_to_graph (X : ComplexSpacetime) (π : Spinor2) :
    twistorAct4 (bruhatExpUpper4 X) (graphIncidence 0 π) = graphIncidence X π := by
  simp [twistor_act4_bruhat_exp_upper4, graphIncidence_apply]

/-- $g_+(X)$ translates `graphIncidence X₀ π` to `graphIncidence (X₀ + X) π`. -/
lemma bruhat_exp_upper4_maps_graph (X X₀ : ComplexSpacetime) (π : Spinor2) :
    twistorAct4 (bruhatExpUpper4 X) (graphIncidence X₀ π) = graphIncidence (X₀ + X) π := by
  simp [twistor_act4_bruhat_exp_upper4, graphIncidence_apply, Matrix.add_mulVec, add_comm]

/-- Lower Bruhat special-conformal exponential $g_-(Y) = \mathbf{I}_4 + K(Y)$. -/
def bruhatExpLower4 {R : Type*} [CommRing R] (Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  1 + bruhatLower4 Y

/-- Block representation of $g_-(Y) = \mathrm{bruhatExpLower4}(Y)$. -/
lemma bruhat_exp_lower4_eq_from_blocks {R : Type*} [CommRing R]
    (Y : Matrix (Fin 2) (Fin 2) R) :
    bruhatExpLower4 Y = Matrix.fromBlocks 1 0 Y 1 := by
  simp [bruhatExpLower4, bruhatLower4, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]

/-- Order-1 lower Bruhat homomorphism $g_-(Y_1) g_-(Y_2) = g_-(Y_1 + Y_2)$. -/
lemma bruhat_exp_lower4_hom {R : Type*} [CommRing R]
    (Y₁ Y₂ : Matrix (Fin 2) (Fin 2) R) :
    bruhatExpLower4 Y₁ * bruhatExpLower4 Y₂ = bruhatExpLower4 (Y₁ + Y₂) := by
  calc
    (1 + bruhatLower4 Y₁) * (1 + bruhatLower4 Y₂)
        = 1 + bruhatLower4 Y₁ + bruhatLower4 Y₂ + bruhatLower4 Y₁ * bruhatLower4 Y₂ := by
            noncomm_ring
    _ = 1 + (bruhatLower4 Y₁ + bruhatLower4 Y₂) := by
            rw [bruhat_lower4_mul_zero, add_zero, add_assoc]
    _ = 1 + bruhatLower4 (Y₁ + Y₂) := by
            congr 1
            simp [bruhatLower4, Matrix.fromBlocks_add]

/-- Every lower Bruhat map $g_-(Y)$ has unit determinant. -/
lemma bruhat_exp_lower4_det {R : Type*} [CommRing R]
    (Y : Matrix (Fin 2) (Fin 2) R) :
    (bruhatExpLower4 Y).det = 1 := by
  rw [bruhat_exp_lower4_eq_from_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

/-- $g_-(Y)$ preserves the twistor metric $\mathcal{J}$ if and only if $Y^\dagger = Y$. -/
lemma bruhat_exp_lower4_preserves_twistor_metric_iff (Y : ComplexSpacetime) :
    (bruhatExpLower4 Y)ᴴ * twistorMetric4 * bruhatExpLower4 Y = twistorMetric4 ↔ Yᴴ = Y := by
  have hprod :
      (bruhatExpLower4 Y)ᴴ * twistorMetric4 * bruhatExpLower4 Y =
        Matrix.fromBlocks (Complex.I • (Y - Yᴴ))
          (Complex.I • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          ((-Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) 0 := by
    rw [bruhat_exp_lower4_eq_from_blocks, twistorMetric4, Matrix.fromBlocks_conjTranspose,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [sub_eq_add_neg, add_comm]
  rw [hprod, twistorMetric4]
  constructor
  · intro h
    have h11 : Complex.I • (Y - Yᴴ) = 0 := by
      have hblk := congrArg Matrix.toBlocks₁₁ h
      simpa using hblk
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h11).resolve_left Complex.I_ne_zero)).symm
  · intro hY
    rw [hY, sub_self, smul_zero]

/-- Explicit action of $g_-(Y)$ on a twistor $(\omega, \pi)$. -/
lemma twistor_act4_bruhat_exp_lower4 (Y : ComplexSpacetime) (Z : Twistor4) :
    twistorAct4 (bruhatExpLower4 Y) Z = (Z.1, Y *ᵥ Z.1 + Z.2) := by
  rw [bruhat_exp_lower4_eq_from_blocks, twistor_act4_from_blocks]
  simp [Matrix.one_mulVec, Matrix.zero_mulVec]

/-- $g_-(Y)$ fixes $L_0$ pointwise. -/
lemma bruhat_exp_lower4_fixes_origin_plane (Y : ComplexSpacetime) (Z : Twistor4)
    (hZ : Z ∈ originPlane) :
    twistorAct4 (bruhatExpLower4 Y) Z = Z := by
  rw [mem_origin_plane_iff] at hZ
  rcases Z with ⟨ω, π⟩
  simp only at hZ
  subst hZ
  simp [twistor_act4_bruhat_exp_lower4, Matrix.mulVec_zero]

/-- Dual incidence map $\omega \mapsto (\omega, Y\omega)$ parametrizing $L_Y^\vee$. -/
def dualGraphIncidence (Y : ComplexSpacetime) : Spinor2 →ₗ[ℂ] Twistor4 where
  toFun ω := (ω, Y *ᵥ ω)
  map_add' ω₁ ω₂ := by
    ext i <;> simp [Matrix.mulVec_add]
  map_smul' c ω := by
    ext i <;> simp [Matrix.mulVec_smul]

/-- Subspace $L_Y^\vee = \{(\omega, Y\omega) \mid \omega \in \mathrm{Spinor2}\}
\subset \mathbb{PT}$. -/
def dualGraphPlane (Y : ComplexSpacetime) : Submodule ℂ Twistor4 :=
  LinearMap.range (dualGraphIncidence Y)

/-- $g_-(Y)$ maps $L_\infty$ onto the dual graph plane $L_Y^\vee$. -/
lemma bruhat_exp_lower4_maps_infinity_to_dual_graph (Y : ComplexSpacetime) (ω : Spinor2) :
    twistorAct4 (bruhatExpLower4 Y) (ω, 0) = dualGraphIncidence Y ω := by
  simp [twistor_act4_bruhat_exp_lower4, dualGraphIncidence]

/-- Plücker coordinates of the dual graph plane $L_Y^\vee = \{(\omega, Y\omega)\}$
in the $p_{01} \neq 0$ chart. -/
def dualGraphPlucker {R : Type*} [Ring R] (Y : Matrix (Fin 2) (Fin 2) R) : Plucker6 R :=
  pluckerLine ⟨1, 0, Y 0 0, Y 1 0⟩ ⟨0, 1, Y 0 1, Y 1 1⟩

/-- Explicit coordinates of `dualGraphPlucker Y`: `⟨1, Y 0 1, Y 1 1, -Y 0 0, -Y 1 0, Y.det⟩`. -/
lemma dual_graph_plucker_coordinates {R : Type*} [CommRing R]
    (Y : Matrix (Fin 2) (Fin 2) R) :
    dualGraphPlucker Y = ⟨1, Y 0 1, Y 1 1, -Y 0 0, -Y 1 0, Y.det⟩ := by
  apply Plucker6.ext <;>
    simp [dualGraphPlucker, pluckerLine, Matrix.det_fin_two]
  ring

/-- `dualGraphPlucker Y` satisfies the Klein quadric relation. -/
lemma klein_q_dual_graph_plucker {R : Type*} [CommRing R]
    (Y : Matrix (Fin 2) (Fin 2) R) :
    kleinQ (dualGraphPlucker Y) = 0 := by
  unfold dualGraphPlucker
  exact kleinQ_pluckerLine _ _

/-- `dualGraphPlucker Y` lies in the affine chart $p_{01} = 1 \neq 0$. -/
lemma dual_graph_plucker_p01 {R : Type*} [Ring R]
    (Y : Matrix (Fin 2) (Fin 2) R) :
    (dualGraphPlucker Y).p01 = 1 := by
  simp [dualGraphPlucker, pluckerLine]

/-- Agreement of `dualGraphPlucker Y` with `twistorPairPlucker` of the $L_Y^\vee$ basis. -/
lemma dual_graph_plucker_eq_twistor_pair_plucker (Y : ComplexSpacetime) :
    dualGraphPlucker Y =
      twistorPairPlucker (dualGraphIncidence Y ![1, 0]) (dualGraphIncidence Y ![0, 1]) := by
  apply Plucker6.ext <;>
    simp [dualGraphPlucker, twistorPairPlucker, twistorProjectiveVector, dualGraphIncidence,
      pluckerLine, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `dualGraphPlucker Y` sits in the $p_{01} \neq 0$ local chart of the Klein quadric. -/
lemma dual_graph_plucker_in_p01_chart {R : Type*} [Field R]
    (Y : Matrix (Fin 2) (Fin 2) R) :
    ∃ u v : Vec4 R, pluckerLine u v = dualGraphPlucker Y := by
  refine kleinRel_exists_pluckerLine_of_p01_ne_zero (dualGraphPlucker Y)
    (klein_q_dual_graph_plucker Y) ?_
  rw [dual_graph_plucker_p01]
  exact one_ne_zero

/-- At $Y = 0$, the dual graph Plücker vector reduces to `infinityPlucker`. -/
lemma dual_graph_plucker_zero {R : Type*} [CommRing R] :
    dualGraphPlucker (0 : Matrix (Fin 2) (Fin 2) R) = infinityPlucker := by
  apply Plucker6.ext <;>
    simp [dual_graph_plucker_coordinates, infinityPlucker_coordinates]

/-- For invertible $Y$, `dualGraphPlucker Y` equals `Y.det • graphPlucker Y⁻¹`. -/
lemma dual_graph_plucker_eq_scale_graph_plucker_inv {R : Type*} [Field R]
    (Y : Matrix (Fin 2) (Fin 2) R) (hY : Y.det ≠ 0) :
    dualGraphPlucker Y = scale Y.det (graphPlucker Y⁻¹) := by
  apply Plucker6.ext
  · simp [dual_graph_plucker_coordinates, graphPlucker_coordinates, scale,
      Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hY]
  · simp [dual_graph_plucker_coordinates, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hY]
  · simp [dual_graph_plucker_coordinates, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hY]
  · simp [dual_graph_plucker_coordinates, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hY]
  · simp [dual_graph_plucker_coordinates, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hY]
  · simp [dual_graph_plucker_coordinates, graphPlucker_coordinates, scale]

/-- Conformal inversion
$S_{\mathrm{inv}} = \begin{pmatrix} 0 & -\mathbf{I}_2 \\ \mathbf{I}_2 & 0 \end{pmatrix}$. -/
def conformalInversion4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 (-1) 1 0

/-- Bruhat factorization $S_{\mathrm{inv}} = g_+(-I) g_-(I) g_+(-I)$. -/
lemma conformal_inversion4_factorization :
    conformalInversion4 = bruhatExpUpper4 (-1) * bruhatExpLower4 1 * bruhatExpUpper4 (-1) := by
  rw [conformalInversion4, bruhat_exp_upper4_eq_from_blocks, bruhat_exp_lower4_eq_from_blocks,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Conformal inversion has unit determinant: $\det S_{\mathrm{inv}} = 1$. -/
lemma conformal_inversion4_det : conformalInversion4.det = 1 := by
  rw [conformal_inversion4_factorization, Matrix.det_mul, Matrix.det_mul,
    bruhat_exp_upper4_det, bruhat_exp_lower4_det]
  ring

/-- Conformal inversion preserves the twistor metric $\mathcal{J}$, hence
$S_{\mathrm{inv}} \in \mathrm{SU}(2,2)$. -/
lemma conformal_inversion4_preserves_twistor_metric :
    conformalInversion4ᴴ * twistorMetric4 * conformalInversion4 = twistorMetric4 := by
  rw [conformalInversion4, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- Squaring conformal inversion gives $-\mathbf{I}_4$. -/
lemma conformal_inversion4_sq : conformalInversion4 * conformalInversion4 = -1 := by
  rw [conformalInversion4, Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]

/-- Right inverse identity $S_{\mathrm{inv}} (-S_{\mathrm{inv}}) = \mathbf{I}_4$. -/
lemma conformal_inversion4_mul_neg : conformalInversion4 * (-conformalInversion4) = 1 := by
  rw [Matrix.mul_neg, conformal_inversion4_sq, neg_neg]

/-- Left inverse identity $(-S_{\mathrm{inv}}) S_{\mathrm{inv}} = \mathbf{I}_4$. -/
lemma neg_mul_conformal_inversion4 : (-conformalInversion4) * conformalInversion4 = 1 := by
  rw [Matrix.neg_mul, conformal_inversion4_sq, neg_neg]

/-- Explicit inverse $S_{\mathrm{inv}}^{-1} = -S_{\mathrm{inv}}$. -/
lemma conformal_inversion4_inv : conformalInversion4⁻¹ = -conformalInversion4 := by
  exact Matrix.inv_eq_right_inv conformal_inversion4_mul_neg

/-- Action of $S_{\mathrm{inv}}$ on a twistor $(\omega, \pi)$ is $(-\pi, \omega)$. -/
lemma twistor_act4_conformal_inversion4 (Z : Twistor4) :
    twistorAct4 conformalInversion4 Z = (-Z.2, Z.1) := by
  rw [conformalInversion4, twistor_act4_from_blocks]
  simp [Matrix.zero_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec]

/-- $S_{\mathrm{inv}}$ sends every vector $(0, \pi) \in L_0$ to $(-\pi, 0) \in L_\infty$. -/
lemma conformal_inversion4_maps_origin_to_infinity (π : Spinor2) :
    twistorAct4 conformalInversion4 (0, π) = (-π, 0) ∧
      twistorAct4 conformalInversion4 (0, π) ∈ infinityPlane := by
  rw [twistor_act4_conformal_inversion4, mem_infinity_plane_iff]
  exact ⟨rfl, rfl⟩

/-- $S_{\mathrm{inv}}$ sends every vector $(\omega, 0) \in L_\infty$ to $(0, \omega) \in L_0$. -/
lemma conformal_inversion4_maps_infinity_to_origin (ω : Spinor2) :
    twistorAct4 conformalInversion4 (ω, 0) = (0, ω) ∧
      twistorAct4 conformalInversion4 (ω, 0) ∈ originPlane := by
  rw [twistor_act4_conformal_inversion4, mem_origin_plane_iff]
  simp

/-- Subspace-level swap $S_{\mathrm{inv}}(L_0) = L_\infty$ and
$S_{\mathrm{inv}}(L_\infty) = L_0$. -/
lemma conformal_inversion4_swaps_origin_infinity_planes :
    Submodule.map (twistorAct4Lin conformalInversion4) originPlane = infinityPlane ∧
      Submodule.map (twistorAct4Lin conformalInversion4) infinityPlane = originPlane := by
  constructor
  · ext Z
    simp only [Submodule.mem_map, twistorAct4Lin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [mem_origin_plane_iff] at hW
      rw [mem_infinity_plane_iff, twistor_act4_conformal_inversion4]
      exact hW
    · intro hZ
      rw [mem_infinity_plane_iff] at hZ
      refine ⟨(0, -Z.1), (mem_origin_plane_iff _).mpr rfl, ?_⟩
      rw [twistor_act4_conformal_inversion4]
      apply Prod.ext
      · simp
      · simpa using hZ.symm
  · ext Z
    simp only [Submodule.mem_map, twistorAct4Lin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [mem_infinity_plane_iff] at hW
      rw [mem_origin_plane_iff, twistor_act4_conformal_inversion4]
      simp [hW]
    · intro hZ
      rw [mem_origin_plane_iff] at hZ
      refine ⟨(Z.2, 0), (mem_infinity_plane_iff _).mpr rfl, ?_⟩
      rw [twistor_act4_conformal_inversion4]
      apply Prod.ext
      · simpa using hZ.symm
      · simp

/-- Homogeneous 4-vector action induced by $S_{\mathrm{inv}}$: $(-\pi, \omega)$. -/
def invSwapVec {R : Type*} [Ring R] (Z : Vec4 R) : Vec4 R :=
  ⟨-Z.x2, -Z.x3, Z.x0, Z.x1⟩

/-- Plücker readout of $S_{\mathrm{inv}}$ acting on the $L_0$ frame gives `infinityPlucker`. -/
lemma conformal_inversion4_plucker_origin :
    twistorPairPlucker (twistorAct4 conformalInversion4 (graphIncidence 0 ![1, 0]))
        (twistorAct4 conformalInversion4 (graphIncidence 0 ![0, 1])) =
      infinityPlucker := by
  apply Plucker6.ext <;>
    simp [twistor_act4_conformal_inversion4, graphIncidence_apply, twistorPairPlucker,
      twistorProjectiveVector, pluckerLine, infinityPlucker_coordinates]

/-- Plücker readout of $S_{\mathrm{inv}}$ acting on the $L_\infty$ frame gives `graphPlucker 0`. -/
lemma conformal_inversion4_plucker_infinity :
    twistorPairPlucker (twistorAct4 conformalInversion4 ((![1, 0] : Spinor2), (0 : Spinor2)))
        (twistorAct4 conformalInversion4 ((![0, 1] : Spinor2), (0 : Spinor2))) =
      graphPlucker 0 := by
  apply Plucker6.ext <;>
    simp [twistor_act4_conformal_inversion4, twistorPairPlucker, twistorProjectiveVector,
      pluckerLine, graphPlucker_coordinates]

/-- Spacetime inversion $X \mapsto -X^{-1}$ on the Penrose incidence map for invertible $X$. -/
lemma conformal_inversion4_graph_incidence (X : ComplexSpacetime) (hX : X.det ≠ 0)
    (π : Spinor2) :
    twistorAct4 conformalInversion4 (graphIncidence X π) =
      graphIncidence (-X⁻¹) (X *ᵥ π) := by
  have hinv : X⁻¹ * X = 1 := Matrix.nonsing_inv_mul X (isUnit_iff_ne_zero.mpr hX)
  rw [graphIncidence_apply, twistor_act4_conformal_inversion4, graphIncidence_apply,
    Matrix.neg_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- On Plücker coordinates of $L_X$, `invSwapVec` sends `graphPlucker X` to
`scale X.det (graphPlucker (-X⁻¹))`. -/
lemma conformal_inversion4_plucker_graph (X : ComplexSpacetime) (hX : X.det ≠ 0) :
    pluckerLine (invSwapVec (graphFirst X)) (invSwapVec (graphSecond X)) =
      scale X.det (graphPlucker (-X⁻¹)) := by
  apply Plucker6.ext
  · simp [invSwapVec, graphFirst, graphSecond, pluckerLine, graphPlucker_coordinates, scale,
      Matrix.det_neg, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hX]
  · simp [invSwapVec, graphFirst, graphSecond, pluckerLine, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hX]
  · simp [invSwapVec, graphFirst, graphSecond, pluckerLine, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hX]
  · simp [invSwapVec, graphFirst, graphSecond, pluckerLine, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hX]
  · simp [invSwapVec, graphFirst, graphSecond, pluckerLine, graphPlucker_coordinates, scale,
      Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two]
    field_simp [hX]
  · simp [invSwapVec, graphFirst, graphSecond, pluckerLine, graphPlucker_coordinates, scale,
      Matrix.det_fin_two]
    ring

/-- Exact Bruhat conjugation identity $S_{\mathrm{inv}} g_+(X) S_{\mathrm{inv}}^{-1} = g_-(-X)$. -/
lemma conformal_inversion4_conj_bruhat_exp_upper4 (X : ComplexSpacetime) :
    conformalInversion4 * bruhatExpUpper4 X * conformalInversion4⁻¹ = bruhatExpLower4 (-X) := by
  rw [conformal_inversion4_inv, conformalInversion4, bruhat_exp_upper4_eq_from_blocks,
    bruhat_exp_lower4_eq_from_blocks, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  simp

/-- Explicit `4 × 4` non-commutativity witness: $S_{\mathrm{inv}}$ and $g_+(\mathbf{I}_2)$
do not commute. -/
lemma conformal_inversion4_bruhat_upper_noncomm :
    conformalInversion4 * bruhatExpUpper4 1 ≠ bruhatExpUpper4 1 * conformalInversion4 := by
  intro h
  have h00 := congrArg (fun M => M (Sum.inl 0) (Sum.inl 0)) h
  simp [conformalInversion4, bruhat_exp_upper4_eq_from_blocks, Matrix.fromBlocks_multiply] at h00

/-- Explicit `2 × 2` complex matrix non-commutativity witness:
$\sigma_1 \sigma_2 \neq \sigma_2 \sigma_1$. -/
lemma pauli_one_two_noncomm : σ1 * σ2 ≠ σ2 * σ1 := by
  intro h
  have h00 := congrArg (fun M => M 0 0) h
  simp [σ1, σ2, Matrix.mul_apply, Fin.sum_univ_two] at h00
  have him := congrArg Complex.im h00
  norm_num at him

/-! ## 2. Majorana (1932) Stars on $L_X$ and Compact Wigner $\mathrm{SU}(2)$ -/

/-- A nonzero two-spinor has at least one nonzero entry. -/
lemma spinor_components_ne_zero_of_ne_zero (π : Spinor2) (hπ : π ≠ 0) :
    π 1 ≠ 0 ∨ π 0 ≠ 0 := by
  by_contra h
  push Not at h
  apply hπ
  funext i
  fin_cases i
  · exact h.2
  · exact h.1

/-- Majorana (1932) star on $\mathbb{CP}^1$ associated to a nonzero spinor
$\pi \in \mathbb{C}^2 \setminus \{0\}$, with ratio $z = \pi_{1'} / \pi_{0'}$. -/
def majoranaStarCP1 (π : Spinor2) (hπ : π ≠ 0) : InfoGeometry.CP1 where
  z1 := π 1
  z2 := π 0
  not_both_zero := spinor_components_ne_zero_of_ne_zero π hπ

/-- Rational ratio $z(\pi) = \pi_{1'} / \pi_{0'} \in \mathbb{CP}^1 = \mathbb{C} \cup \{\infty\}$. -/
def spinorRatio (π : Spinor2) : InfoGeometry.RiemannSphere :=
  if π 0 = 0 then none else some (π 1 / π 0)

/-- The `CP1` Majorana star projects to `spinorRatio π` on `RiemannSphere`. -/
lemma majorana_star_cp1_to_riemann_sphere (π : Spinor2) (hπ : π ≠ 0) :
    (majoranaStarCP1 π hπ).toRiemannSphere = spinorRatio π := by
  unfold InfoGeometry.CP1.toRiemannSphere spinorRatio
  by_cases h0 : π 0 = 0
  · simp [majoranaStarCP1, h0]
  · simp [majoranaStarCP1, h0]

/-- Nonzero spinor rescaling $\pi \mapsto c \pi$ preserves the homogeneous
`CP1` equivalence class. -/
lemma majorana_star_cp1_smul_equiv (c : ℂ) (hc : c ≠ 0) (π : Spinor2) (hπ : π ≠ 0) :
    InfoGeometry.CP1.equiv (majoranaStarCP1 (c • π) (smul_ne_zero hc hπ))
      (majoranaStarCP1 π hπ) := by
  refine ⟨c, hc, ?_, ?_⟩ <;> simp [majoranaStarCP1, smul_eq_mul]

/-- Nonzero spinor rescaling leaves the projected Majorana star ratio invariant on
`RiemannSphere`. -/
lemma spinor_ratio_smul (c : ℂ) (hc : c ≠ 0) (π : Spinor2) :
    spinorRatio (c • π) = spinorRatio π := by
  simp only [spinorRatio, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hc, false_or]
  by_cases h0 : π 0 = 0
  · simp [h0]
  · simp [h0, mul_div_mul_left _ _ hc]

/-- Ordered Majorana (1932) constellation of $2J$ nonzero spinors. -/
abbrev MajoranaConstellation (J : ℕ) := Fin (2 * J) → { π : Spinor2 // π ≠ 0 }

/-- Ordered tuple of $2J$ Majorana stars in $(\mathbb{CP}^1)^{2J}$. -/
def majoranaStarsCP1 {J : ℕ} (c : MajoranaConstellation J) :
    Fin (2 * J) → InfoGeometry.CP1 :=
  fun a => majoranaStarCP1 (c a).1 (c a).2

/-- Ordered tuple of $2J$ Majorana star ratios in $(\mathbb{C} \cup \{\infty\})^{2J}$. -/
def majoranaStarsSphere {J : ℕ} (c : MajoranaConstellation J) :
    Fin (2 * J) → InfoGeometry.RiemannSphere :=
  fun a => (majoranaStarsCP1 c a).toRiemannSphere

/-- Unordered Majorana constellation in $\mathrm{Sym}^{2J}(\mathbb{CP}^1)$. -/
def majoranaSymCP1 {J : ℕ} (c : MajoranaConstellation J) :
    Sym InfoGeometry.CP1 (2 * J) :=
  Sym.mk (Multiset.ofList (List.ofFn (majoranaStarsCP1 c))) (by simp)

/-- Unordered Majorana constellation in $\mathrm{Sym}^{2J}(\mathbb{C} \cup \{\infty\})$. -/
def majoranaSymSphere {J : ℕ} (c : MajoranaConstellation J) :
    Sym InfoGeometry.RiemannSphere (2 * J) :=
  Sym.map InfoGeometry.CP1.toRiemannSphere (majoranaSymCP1 c)

/-- Unordered `RiemannSphere` stars are obtained by projecting the ordered sphere tuple. -/
lemma majorana_sym_sphere_eq_of_fn {J : ℕ} (c : MajoranaConstellation J) :
    majoranaSymSphere c =
      Sym.mk (Multiset.ofList (List.ofFn (majoranaStarsSphere c))) (by simp) := by
  apply Sym.ext
  change Multiset.map InfoGeometry.CP1.toRiemannSphere
      (Multiset.ofList (List.ofFn (majoranaStarsCP1 c))) =
    Multiset.ofList (List.ofFn (majoranaStarsSphere c))
  rw [Multiset.map_coe, List.map_ofFn]
  rfl

/-- `CP1.equiv`-equivalent constellations define identical elements in
`Sym RiemannSphere (2 * J)`. -/
lemma majorana_constellation_cp1_equiv_sym_sphere {J : ℕ}
    (c₁ c₂ : MajoranaConstellation J)
    (heq : ∀ a : Fin (2 * J), InfoGeometry.CP1.equiv (majoranaStarsCP1 c₁ a)
      (majoranaStarsCP1 c₂ a)) :
    majoranaSymSphere c₁ = majoranaSymSphere c₂ := by
  rw [majorana_sym_sphere_eq_of_fn, majorana_sym_sphere_eq_of_fn]
  have hfn : majoranaStarsSphere c₁ = majoranaStarsSphere c₂ := by
    funext a
    rcases heq a with ⟨lam, hlam, hz1, hz2⟩
    simp only [majoranaStarsSphere, InfoGeometry.CP1.toRiemannSphere, hz1, hz2,
      mul_eq_zero, hlam, false_or]
    by_cases h0 : (majoranaStarsCP1 c₂ a).z2 = 0
    · simp [h0]
    · simp [h0, mul_div_mul_left _ _ hlam]
  rw [hfn]

/-- Majorana (1932) polynomial $\prod_{a=0}^{2J-1} (\pi^{(a)}_{0'} z - \pi^{(a)}_{1'})$. -/
def majoranaPolynomial {J : ℕ} (c : MajoranaConstellation J) : Polynomial ℂ :=
  ∏ a : Fin (2 * J), (Polynomial.C ((c a).1 0) * Polynomial.X - Polynomial.C ((c a).1 1))

/-- Pointwise evaluation of the Majorana polynomial. -/
lemma majorana_polynomial_eval {J : ℕ} (c : MajoranaConstellation J) (z : ℂ) :
    (majoranaPolynomial c).eval z = ∏ a : Fin (2 * J), ((c a).1 0 * z - (c a).1 1) := by
  rw [majoranaPolynomial, Polynomial.eval_prod]
  refine Finset.prod_congr rfl ?_
  intro a _
  simp

/-- Roots of the Majorana polynomial are precisely points matching a star equation
$\pi_0 z = \pi_1$. -/
lemma majorana_polynomial_root_iff {J : ℕ} (c : MajoranaConstellation J) (z : ℂ) :
    (majoranaPolynomial c).eval z = 0 ↔ ∃ a : Fin (2 * J), (c a).1 0 * z = (c a).1 1 := by
  rw [majorana_polynomial_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, _, ha⟩
    exact ⟨a, sub_eq_zero.mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, Finset.mem_univ a, sub_eq_zero.mpr ha⟩

/-- Every finite Majorana star ratio $z_a = \pi^{(a)}_{1'} / \pi^{(a)}_{0'}$ is a root of the
Majorana polynomial. -/
lemma majorana_polynomial_root_of_ratio {J : ℕ} (c : MajoranaConstellation J)
    (a : Fin (2 * J)) (ha : (c a).1 0 ≠ 0) :
    (majoranaPolynomial c).eval ((c a).1 1 / (c a).1 0) = 0 := by
  rw [majorana_polynomial_root_iff]
  refine ⟨a, ?_⟩
  exact mul_div_cancel₀ _ ha

/-- Lifted $2J$-twistor constellation on the sphere $L_X \subset \mathbb{PT}$. -/
def graphConstellation {J : ℕ} (X : ComplexSpacetime)
    (c : MajoranaConstellation J) : Fin (2 * J) → Twistor4 :=
  fun a => graphIncidence X (c a).1

/-- $g_+(X')$ preserves the lower spinor of every twistor on $L_X$ identically. -/
lemma bruhat_exp_upper4_fixes_constellation_lower_spinor {J : ℕ}
    (X X' : ComplexSpacetime) (c : MajoranaConstellation J) (a : Fin (2 * J)) :
    (twistorAct4 (bruhatExpUpper4 X') (graphConstellation X c a)).2 = (c a).1 := by
  rw [graphConstellation, graphIncidence_apply, twistor_act4_bruhat_exp_upper4]

/-- $g_+(X')$ acts as the identity on all $2J$ homogeneous `CP1` Majorana stars. -/
lemma bruhat_exp_upper4_fixes_majorana_stars_cp1 {J : ℕ}
    (X X' : ComplexSpacetime) (c : MajoranaConstellation J) (a : Fin (2 * J)) :
    majoranaStarCP1 (twistorAct4 (bruhatExpUpper4 X') (graphConstellation X c a)).2
        (by
          rw [bruhat_exp_upper4_fixes_constellation_lower_spinor]
          exact (c a).2) =
      majoranaStarsCP1 c a := by
  simp only [majoranaStarCP1, majoranaStarsCP1,
    bruhat_exp_upper4_fixes_constellation_lower_spinor]

/-- $g_+(X')$ acts as the identity on all $2J$ star ratios $z_a = \pi^{(a)}_{1'}/\pi^{(a)}_{0'}$. -/
lemma bruhat_exp_upper4_fixes_majorana_stars_sphere {J : ℕ}
    (X X' : ComplexSpacetime) (c : MajoranaConstellation J) (a : Fin (2 * J)) :
    spinorRatio (twistorAct4 (bruhatExpUpper4 X') (graphConstellation X c a)).2 =
      majoranaStarsSphere c a := by
  rw [bruhat_exp_upper4_fixes_constellation_lower_spinor]
  exact (majorana_star_cp1_to_riemann_sphere (c a).1 (c a).2).symm

/-- Rebuilding a `MajoranaConstellation` after applying $g_+(X')$ on $L_X$. -/
def transformedConstellationUpper {J : ℕ} (X X' : ComplexSpacetime)
    (c : MajoranaConstellation J) : MajoranaConstellation J :=
  fun a =>
    ⟨(twistorAct4 (bruhatExpUpper4 X') (graphConstellation X c a)).2, by
      rw [bruhat_exp_upper4_fixes_constellation_lower_spinor]
      exact (c a).2⟩

/-- $g_+(X')$ fixes the unordered `Sym CP1 (2 * J)` constellation identically. -/
lemma bruhat_exp_upper4_fixes_majorana_sym_cp1 {J : ℕ}
    (X X' : ComplexSpacetime) (c : MajoranaConstellation J) :
    majoranaSymCP1 (transformedConstellationUpper X X' c) = majoranaSymCP1 c := by
  apply Sym.ext
  have hfn :
      majoranaStarsCP1 (transformedConstellationUpper X X' c) = majoranaStarsCP1 c := by
    funext a
    exact bruhat_exp_upper4_fixes_majorana_stars_cp1 X X' c a
  change Multiset.ofList (List.ofFn (majoranaStarsCP1 (transformedConstellationUpper X X' c))) =
    Multiset.ofList (List.ofFn (majoranaStarsCP1 c))
  rw [hfn]

/-- $g_+(X')$ fixes the unordered `Sym RiemannSphere (2 * J)` constellation identically. -/
lemma bruhat_exp_upper4_fixes_majorana_sym_sphere {J : ℕ}
    (X X' : ComplexSpacetime) (c : MajoranaConstellation J) :
    majoranaSymSphere (transformedConstellationUpper X X' c) = majoranaSymSphere c := by
  simp only [majoranaSymSphere, bruhat_exp_upper4_fixes_majorana_sym_cp1]

/-- $g_+(X')$ leaves the Majorana polynomial completely invariant. -/
lemma bruhat_exp_upper4_fixes_majorana_polynomial {J : ℕ}
    (X X' : ComplexSpacetime) (c : MajoranaConstellation J) :
    majoranaPolynomial (transformedConstellationUpper X X' c) = majoranaPolynomial c := by
  unfold majoranaPolynomial
  refine Finset.prod_congr rfl ?_
  intro a _
  simp [transformedConstellationUpper, bruhat_exp_upper4_fixes_constellation_lower_spinor]

/-- Compact diagonal spinor transformation $\mathrm{diag}(R, R)$ on $\mathbb{C}^4$. -/
def diagSpinor4 (R : ComplexSpacetime) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks R 0 0 R

/-- For unitary $R$ ($R^\dagger R = \mathbf{I}_2$), $\mathrm{diag}(R, R)$ preserves
$\mathcal{J}$. -/
lemma diag_spinor4_preserves_twistor_metric (R : ComplexSpacetime) (hR : Rᴴ * R = 1) :
    (diagSpinor4 R)ᴴ * twistorMetric4 * diagSpinor4 R = twistorMetric4 := by
  rw [diagSpinor4, twistorMetric4, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [hR]

/-- Determinant of $\mathrm{diag}(R, R)$ is $(\det R)^2$ (hence $1$ for $R \in \mathrm{SU}(2)$). -/
lemma diag_spinor4_det (R : ComplexSpacetime) :
    (diagSpinor4 R).det = R.det * R.det := by
  rw [diagSpinor4, Matrix.det_fromBlocks_zero₂₁]

/-- $\mathrm{diag}(R, R)$ maps $L_0$ to $L_0$ and $L_\infty$ to $L_\infty$ for unitary $R$. -/
lemma diag_spinor4_preserves_twin_spheres (R : ComplexSpacetime) (hR : Rᴴ * R = 1) :
    Submodule.map (twistorAct4Lin (diagSpinor4 R)) originPlane = originPlane ∧
      Submodule.map (twistorAct4Lin (diagSpinor4 R)) infinityPlane = infinityPlane := by
  have hdet_ne : R.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hR
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at hd
    exact zero_ne_one hd
  have hmulR : R * Rᴴ = 1 := by
    rw [← Matrix.inv_eq_left_inv hR, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)]
  constructor
  · ext Z
    simp only [Submodule.mem_map, twistorAct4Lin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [mem_origin_plane_iff] at hW
      rw [mem_origin_plane_iff, diagSpinor4, twistor_act4_from_blocks]
      simp [hW]
    · intro hZ
      rw [mem_origin_plane_iff] at hZ
      refine ⟨(0, Rᴴ *ᵥ Z.2), (mem_origin_plane_iff _).mpr rfl, ?_⟩
      rw [diagSpinor4, twistor_act4_from_blocks]
      apply Prod.ext
      · simpa using hZ.symm
      · simp [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
  · ext Z
    simp only [Submodule.mem_map, twistorAct4Lin, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨W, hW, rfl⟩
      rw [mem_infinity_plane_iff] at hW
      rw [mem_infinity_plane_iff, diagSpinor4, twistor_act4_from_blocks]
      simp [hW]
    · intro hZ
      rw [mem_infinity_plane_iff] at hZ
      refine ⟨(Rᴴ *ᵥ Z.1, 0), (mem_infinity_plane_iff _).mpr rfl, ?_⟩
      rw [diagSpinor4, twistor_act4_from_blocks]
      apply Prod.ext
      · simp [Matrix.mulVec_mulVec, hmulR, Matrix.one_mulVec]
      · simpa using hZ.symm

/-- For $R \in \mathrm{SU}(2)$, $\mathrm{diag}(R, R)$ fixes `graphPlucker 0` and
`infinityPlucker`. -/
lemma diag_spinor4_preserves_twin_plucker (R : ComplexSpacetime) (hdet : R.det = 1) :
    twistorPairPlucker (twistorAct4 (diagSpinor4 R) (graphIncidence 0 ![1, 0]))
        (twistorAct4 (diagSpinor4 R) (graphIncidence 0 ![0, 1])) = graphPlucker 0 ∧
      twistorPairPlucker (twistorAct4 (diagSpinor4 R) ((![1, 0] : Spinor2), (0 : Spinor2)))
        (twistorAct4 (diagSpinor4 R) ((![0, 1] : Spinor2), (0 : Spinor2))) = infinityPlucker := by
  have hdet' : R 0 0 * R 1 1 - R 1 0 * R 0 1 = 1 := by
    rw [mul_comm (R 1 0) (R 0 1), ← Matrix.det_fin_two R]
    exact hdet
  constructor
  · apply Plucker6.ext <;>
      simp [diagSpinor4, twistor_act4_from_blocks, graphIncidence_apply, twistorPairPlucker,
        twistorProjectiveVector, pluckerLine, graphPlucker_coordinates,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact hdet'
  · apply Plucker6.ext <;>
      simp [diagSpinor4, twistor_act4_from_blocks, twistorPairPlucker,
        twistorProjectiveVector, pluckerLine, infinityPlucker_coordinates,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    exact hdet'

/-- Action of $\mathrm{diag}(R, R)$ on `graphIncidence X π` when $R^\dagger R = \mathbf{I}_2$. -/
lemma diag_spinor4_graph_incidence (R X : ComplexSpacetime) (hR : Rᴴ * R = 1) (π : Spinor2) :
    twistorAct4 (diagSpinor4 R) (graphIncidence X π) =
      graphIncidence (R * X * Rᴴ) (R *ᵥ π) := by
  rw [graphIncidence_apply, diagSpinor4, twistor_act4_from_blocks, graphIncidence_apply]
  apply Prod.ext
  · simp [Matrix.zero_mulVec, Matrix.mul_assoc, Matrix.mulVec_mulVec, hR]
  · simp [Matrix.zero_mulVec]

/-- Standard Cayley-Klein parameterization of $\mathrm{SU}(2)$:
`su2Matrix a b = !![star a, -star b; b, a]`. -/
def su2Matrix (a b : ℂ) : ComplexSpacetime :=
  !![star a, -star b; b, a]

/-- Adjoint relation $R(a, b)^\dagger = R(\bar{a}, -b)$. -/
lemma su2_adjoint_eq_su2_conj_neg (a b : ℂ) :
    (su2Matrix a b)ᴴ = su2Matrix (star a) (-b) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2Matrix]

/-- Every $R \in \mathrm{SU}(2)$ ($R^\dagger R = \mathbf{I}_2$ and $\det R = 1$) equals
`su2Matrix (R 1 1) (R 1 0)` and satisfies $|R_{11}|^2 + |R_{10}|^2 = 1$. -/
lemma su2_entries_of_unitary_det_one (R : ComplexSpacetime)
    (hR : Rᴴ * R = 1) (hdet : R.det = 1) :
    R = su2Matrix (R 1 1) (R 1 0) ∧
      Complex.normSq (R 1 1) + Complex.normSq (R 1 0) = 1 := by
  have hunit : IsUnit R := (Matrix.isUnit_iff_isUnit_det R).mpr (by rw [hdet]; exact isUnit_one)
  have hinv_eq : R⁻¹ = Rᴴ := Matrix.inv_eq_left_inv hR
  have hinv_adj : R⁻¹ = R.adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have heq : R.adjugate = Rᴴ := hinv_adj.symm.trans hinv_eq
  have h00 : R 1 1 = star (R 0 0) := by
    simpa [Matrix.adjugate_fin_two] using congrArg (fun M => M 0 0) heq
  have h01 : -R 0 1 = star (R 1 0) := by
    simpa [Matrix.adjugate_fin_two] using congrArg (fun M => M 0 1) heq
  have hR00 : R 0 0 = star (R 1 1) := by
    simpa using (congrArg star h00).symm
  have hR01 : R 0 1 = -star (R 1 0) := by
    simpa using neg_eq_iff_eq_neg.mp h01
  have hmat : R = su2Matrix (R 1 1) (R 1 0) := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hR00
    · exact hR01
    · rfl
    · rfl
  refine ⟨hmat, ?_⟩
  have hdet' : star (R 1 1) * R 1 1 - (-star (R 1 0)) * R 1 0 = 1 := by
    rw [← hR00, ← hR01]
    simpa [Matrix.det_fin_two] using hdet
  have hnorm : (Complex.normSq (R 1 1) + Complex.normSq (R 1 0) : ℂ) = 1 := by
    simp only [Complex.normSq_eq_conj_mul_self]
    change (star (R 1 1) * R 1 1 + star (R 1 0) * R 1 0 : ℂ) = 1
    linear_combination hdet'
  exact_mod_cast hnorm

/-- Möbius transformation associated to `su2Matrix a b` ($|a|^2 + |b|^2 = 1$). -/
def su2Mobius (a b : ℂ) (hab : Complex.normSq a + Complex.normSq b = 1) :
    InfoGeometry.MobiusTransform where
  a := a
  b := b
  c := -star b
  d := star a
  det_ne_zero := by
    have hdet : a * star a - b * (-star b) = (Complex.normSq a + Complex.normSq b : ℝ) := by
      simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
      change a * star a - b * (-star b) = star a * a + star b * b
      ring
    rw [hdet, hab]
    norm_num

/-- On `CP1`, `su2Matrix a b` acts identically as `su2Mobius a b hab`. -/
lemma su2_act_cp1_eq_mobius_act_cp1 (a b : ℂ)
    (hab : Complex.normSq a + Complex.normSq b = 1) (π : Spinor2) (hπ : π ≠ 0)
    (hRπ : su2Matrix a b *ᵥ π ≠ 0) :
    majoranaStarCP1 (su2Matrix a b *ᵥ π) hRπ =
      (su2Mobius a b hab).actCP1 (majoranaStarCP1 π hπ) := by
  have hz1 : (su2Matrix a b *ᵥ π) 1 = a * π 1 + b * π 0 := by
    simp [su2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  have hz2 : (su2Matrix a b *ᵥ π) 0 = (-star b) * π 1 + star a * π 0 := by
    simp [su2Matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  simp [majoranaStarCP1, InfoGeometry.MobiusTransform.actCP1, su2Mobius, hz1, hz2]

/-- Wigner $\mathrm{SU}(2)$ rotation $R \in \mathrm{SU}(2)$ acts on every Majorana star ratio
$z_a = \pi^{(a)}_{1'} / \pi^{(a)}_{0'}$ by the Möbius transformation
$z_a \mapsto (a z_a + b) / (-\bar{b} z_a + \bar{a})$ with $a = R_{11}, b = R_{10}$. -/
lemma su2_star_ratio_mobius (R : ComplexSpacetime) (hR : Rᴴ * R = 1) (hdet : R.det = 1)
    (π : Spinor2) (hπ : π ≠ 0) (hRπ : R *ᵥ π ≠ 0) :
    ∃ hab : Complex.normSq (R 1 1) + Complex.normSq (R 1 0) = 1,
      (majoranaStarCP1 (R *ᵥ π) hRπ).toRiemannSphere =
        (su2Mobius (R 1 1) (R 1 0) hab).eval (majoranaStarCP1 π hπ).toRiemannSphere := by
  obtain ⟨hmat, hab⟩ := su2_entries_of_unitary_det_one R hR hdet
  refine ⟨hab, ?_⟩
  have hRπ' : su2Matrix (R 1 1) (R 1 0) *ᵥ π ≠ 0 := by
    rw [← hmat]
    exact hRπ
  have hcp :
      majoranaStarCP1 (R *ᵥ π) hRπ =
        majoranaStarCP1 (su2Matrix (R 1 1) (R 1 0) *ᵥ π) hRπ' := by
    simp_rw [← hmat]
  rw [hcp, su2_act_cp1_eq_mobius_act_cp1 (R 1 1) (R 1 0) hab π hπ hRπ']
  exact InfoGeometry.mobius_action_correspondence (su2Mobius (R 1 1) (R 1 0) hab)
    (majoranaStarCP1 π hπ)

/-- Explicit finite-ratio Möbius formula $z \mapsto (a z + b) / (-\bar{b} z + \bar{a})$
for a finite star $z = \pi_1 / \pi_0$ under `su2Matrix a b`. -/
lemma su2_finite_star_ratio_formula (a b : ℂ)
    (hab : Complex.normSq a + Complex.normSq b = 1) (π : Spinor2)
    (hπ0 : π 0 ≠ 0) (hden : (-star b) * (π 1 / π 0) + star a ≠ 0) :
    spinorRatio (su2Matrix a b *ᵥ π) =
      some ((a * (π 1 / π 0) + b) / ((-star b) * (π 1 / π 0) + star a)) := by
  have hπ : π ≠ 0 := fun h => hπ0 (congrFun h 0)
  have hdet : (su2Matrix a b).det = 1 := by
    simp only [su2Matrix, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hnorm : star a * a - (-star b) * b = (Complex.normSq a + Complex.normSq b : ℝ) := by
      simp only [Complex.ofReal_add, Complex.normSq_eq_conj_mul_self]
      change star a * a - (-star b) * b = star a * a + star b * b
      ring
    rw [hnorm, hab]
    norm_num
  have hdet_unit : IsUnit (su2Matrix a b).det := by
    rw [hdet]
    exact isUnit_one
  have hRπ : su2Matrix a b *ᵥ π ≠ 0 := by
    intro hzero
    apply hπ
    have hmul := congrArg (fun v => (su2Matrix a b)⁻¹ *ᵥ v) hzero
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit] using hmul
  rw [← majorana_star_cp1_to_riemann_sphere _ hRπ,
    su2_act_cp1_eq_mobius_act_cp1 a b hab π hπ hRπ,
    InfoGeometry.mobius_action_correspondence, majorana_star_cp1_to_riemann_sphere]
  unfold spinorRatio InfoGeometry.MobiusTransform.eval
  simp only [hπ0, ↓reduceIte]
  split_ifs with hzero
  · exfalso
    apply hden
    simpa [su2Mobius] using hzero
  · simp [su2Mobius]

/-- Action of $\mathrm{diag}(R, R)$ ($R \in \mathrm{SU}(2)$) on a $2J$-star constellation
pushes forward `majoranaSymSphere` by `Sym.map (su2Mobius ...).eval`. -/
lemma su2_constellation_sym_sphere_map {J : ℕ} (R : ComplexSpacetime)
    (hR : Rᴴ * R = 1) (hdet : R.det = 1) (c : MajoranaConstellation J) :
    ∃ hab : Complex.normSq (R 1 1) + Complex.normSq (R 1 0) = 1,
      Sym.mk (Multiset.ofList (List.ofFn (fun a => spinorRatio (R *ᵥ (c a).1)))) (by simp) =
        Sym.map (su2Mobius (R 1 1) (R 1 0) hab).eval (majoranaSymSphere c) := by
  obtain ⟨hmat, hab⟩ := su2_entries_of_unitary_det_one R hR hdet
  refine ⟨hab, ?_⟩
  have hdet_unit : IsUnit R.det := by
    rw [hdet]
    exact isUnit_one
  have hRπ : ∀ a : Fin (2 * J), R *ᵥ (c a).1 ≠ 0 := by
    intro a hzero
    apply (c a).2
    have hmul := congrArg (fun v => R⁻¹ *ᵥ v) hzero
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet_unit] using hmul
  rw [majorana_sym_sphere_eq_of_fn]
  apply Sym.ext
  change Multiset.ofList (List.ofFn (fun a => spinorRatio (R *ᵥ (c a).1))) =
    Multiset.map (su2Mobius (R 1 1) (R 1 0) hab).eval
      (Multiset.ofList (List.ofFn (majoranaStarsSphere c)))
  rw [Multiset.map_coe, List.map_ofFn]
  congr 1
  congr 1
  funext a
  rw [← majorana_star_cp1_to_riemann_sphere (R *ᵥ (c a).1) (hRπ a)]
  have hcp :
      majoranaStarCP1 (R *ᵥ (c a).1) (hRπ a) =
        (su2Mobius (R 1 1) (R 1 0) hab).actCP1 (majoranaStarCP1 (c a).1 (c a).2) := by
    have hRπ' : su2Matrix (R 1 1) (R 1 0) *ᵥ (c a).1 ≠ 0 := by
      rw [← hmat]
      exact hRπ a
    calc
      majoranaStarCP1 (R *ᵥ (c a).1) (hRπ a)
          = majoranaStarCP1 (su2Matrix (R 1 1) (R 1 0) *ᵥ (c a).1) hRπ' := by
              simp_rw [← hmat]
      _ = _ := su2_act_cp1_eq_mobius_act_cp1 (R 1 1) (R 1 0) hab (c a).1 (c a).2 hRπ'
  rw [hcp]
  exact InfoGeometry.mobius_action_correspondence (su2Mobius (R 1 1) (R 1 0) hab)
    (majoranaStarCP1 (c a).1 (c a).2)

/-! ## 3. $\Lambda$-Deformed Infinity Twistor, $\Lambda = 0$ Drazin Limit, and Rest Mass -/

/-- Lower-index spinor Levi-Civita symbol $\varepsilon_{\mathrm{low}} = -\varepsilon$. -/
def epsilonLow : ComplexSpacetime := -epsilon

/-- $\varepsilon_{\mathrm{low}} \varepsilon^{\mathrm{up}} = \mathbf{I}_2$. -/
lemma epsilon_low_mul_epsilon : epsilonLow * epsilon = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epsilonLow, epsilon, Matrix.mul_apply, Fin.sum_univ_two]

/-- $\varepsilon^{\mathrm{up}} \varepsilon_{\mathrm{low}} = \mathbf{I}_2$. -/
lemma epsilon_mul_epsilon_low : epsilon * epsilonLow = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [epsilonLow, epsilon, Matrix.mul_apply, Fin.sum_univ_two]

/-- $\Lambda$-deformed covariant infinity twistor $I_{\alpha\beta}(\Lambda)$. -/
def infinityLowerDeformed (Λ : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks ((Λ / 6) • epsilonLow) 0 0 epsilon

/-- $\Lambda$-deformed contravariant infinity twistor $I^{\alpha\beta}(\Lambda)$. -/
def infinityUpperDeformed (Λ : ℂ) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks epsilon 0 0 ((Λ / 6) • epsilonLow)

/-- Universal contraction
$I_{\alpha\gamma}(\Lambda) I^{\gamma\beta}(\Lambda) = \frac{\Lambda}{6} \mathbf{I}_4$. -/
lemma infinity_lower_deformed_mul_upper (Λ : ℂ) :
    infinityLowerDeformed Λ * infinityUpperDeformed Λ =
      (Λ / 6) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [infinityLowerDeformed, infinityUpperDeformed, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, epsilon_low_mul_epsilon, epsilon_mul_epsilon_low,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

/-- Universal contraction
$I^{\alpha\gamma}(\Lambda) I_{\gamma\beta}(\Lambda) = \frac{\Lambda}{6} \mathbf{I}_4$. -/
lemma infinity_upper_deformed_mul_lower (Λ : ℂ) :
    infinityUpperDeformed Λ * infinityLowerDeformed Λ =
      (Λ / 6) • (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) := by
  rw [infinityUpperDeformed, infinityLowerDeformed, Matrix.fromBlocks_multiply]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, epsilon_low_mul_epsilon, epsilon_mul_epsilon_low,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero]

/-- Exact determinant $\det I_{\alpha\beta}(\Lambda) = (\Lambda / 6)^2$. -/
lemma infinity_lower_deformed_det (Λ : ℂ) :
    (infinityLowerDeformed Λ).det = (Λ / 6) ^ 2 := by
  have heps : epsilon.det = 1 := by
    simp [epsilon, Matrix.det_fin_two]
  have hepsLow : epsilonLow.det = 1 := by
    simp [epsilonLow, epsilon, Matrix.det_fin_two]
  rw [infinityLowerDeformed, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Fintype.card_fin, hepsLow, heps]
  ring

/-- Exact determinant $\det I^{\alpha\beta}(\Lambda) = (\Lambda / 6)^2$. -/
lemma infinity_upper_deformed_det (Λ : ℂ) :
    (infinityUpperDeformed Λ).det = (Λ / 6) ^ 2 := by
  have heps : epsilon.det = 1 := by
    simp [epsilon, Matrix.det_fin_two]
  have hepsLow : epsilonLow.det = 1 := by
    simp [epsilonLow, epsilon, Matrix.det_fin_two]
  rw [infinityUpperDeformed, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul,
    Fintype.card_fin, hepsLow, heps]
  ring

/-- At $\Lambda = 0$, $I_{\alpha\beta}(0)$ agrees entrywise with
`TwoTwistorInfinityBlocks.infinityLower`. -/
lemma infinity_lower_deformed_zero_entry (a b : Fin 2 ⊕ Fin 2) :
    infinityLowerDeformed 0 a b = infinityLower (finSumFinEquiv a) (finSumFinEquiv b) := by
  rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [infinityLowerDeformed, infinityLower, epsilon] <;> rfl

/-- At $\Lambda = 0$, $I_{\alpha\gamma}(0) I^{\gamma\beta}(0) = 0$. -/
lemma infinity_lower_deformed_zero_mul_upper :
    infinityLowerDeformed 0 * infinityUpperDeformed 0 = 0 := by
  rw [infinity_lower_deformed_mul_upper, zero_div, zero_smul]

/-- Action of $I_{\alpha\beta}(0)$ on a twistor $Z$ vanishes iff $Z \in L_\infty$. -/
lemma twistor_act4_infinity_lower_deformed_zero_eq_zero_iff (Z : Twistor4) :
    twistorAct4 (infinityLowerDeformed 0) Z = 0 ↔ Z ∈ infinityPlane := by
  rw [infinityLowerDeformed, zero_div, zero_smul, twistor_act4_from_blocks, mem_infinity_plane_iff]
  simp only [Matrix.zero_mulVec, zero_add, Prod.mk_eq_zero, true_and]
  have heps : IsUnit epsilon.det := by
    simp [epsilon, Matrix.det_fin_two]
  constructor
  · intro h
    have hmul := congrArg (fun v => epsilon⁻¹ *ᵥ v) h
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ heps] using hmul
  · intro h
    rw [h, Matrix.mulVec_zero]

/-- Kernel of `Matrix.toLin' (infinityLowerDeformed 0)` is the image of $L_\infty$. -/
lemma ker_infinity_lower_deformed_zero_eq_map_infinity_plane :
    LinearMap.ker (Matrix.toLin' (infinityLowerDeformed 0)) =
      Submodule.map twistorLinearEquiv.toLinearMap infinityPlane := by
  ext v
  simp only [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_map]
  constructor
  · intro hv
    refine ⟨twistorOfVec v, ?_, ?_⟩
    · rw [← twistor_act4_infinity_lower_deformed_zero_eq_zero_iff]
      have hcomp : component (twistorOfVec v) = v := by
        funext a
        rcases a with i | i <;> simp [component, twistorOfVec]
      simp only [twistorAct4, hcomp, hv]
      apply Prod.ext <;> funext i <;> simp [twistorOfVec]
    · funext a
      rcases a with i | i <;> simp [twistorLinearEquiv, component, twistorOfVec]
  · rintro ⟨Z, hZ, rfl⟩
    rw [← twistor_act4_infinity_lower_deformed_zero_eq_zero_iff] at hZ
    have hcomp : component (twistorAct4 (infinityLowerDeformed 0) Z) =
        infinityLowerDeformed 0 *ᵥ component Z := by
      funext a
      rcases a with i | i <;> simp [twistorAct4, component, twistorOfVec]
    have h0 : component 0 = 0 := funext component_zero
    have hcz := congrArg component hZ
    rw [hcomp, h0] at hcz
    exact hcz

/-- At $\Lambda = 0$, $I_{\alpha\beta}(0)$ has rank 2. -/
lemma finrank_range_infinity_lower_deformed_zero :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (infinityLowerDeformed 0))) = 2 := by
  have hdim := LinearMap.finrank_range_add_finrank_ker (Matrix.toLin' (infinityLowerDeformed 0))
  have hker_inf : Module.finrank ℂ infinityPlane = 2 := by
    have hs := LinearMap.finrank_range_add_finrank_ker (LinearMap.snd ℂ Spinor2 Spinor2)
    have hr : LinearMap.range (LinearMap.snd ℂ Spinor2 Spinor2) = ⊤ :=
      LinearMap.range_eq_top.mpr LinearMap.snd_surjective
    have hrange_dim : Module.finrank ℂ (LinearMap.range (LinearMap.snd ℂ Spinor2 Spinor2)) = 2 := by
      rw [hr, finrank_top]
      exact Module.finrank_fin_fun ℂ
    have htw : Module.finrank ℂ Twistor4 = 4 := by
      rw [Module.finrank_prod, Module.finrank_fin_fun]
    rw [hrange_dim, htw] at hs
    rw [infinityPlane, ker_infinityTwistor]
    linarith
  have hker :
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (infinityLowerDeformed 0))) = 2 := by
    rw [ker_infinity_lower_deformed_zero_eq_map_infinity_plane,
      LinearEquiv.finrank_map_eq, hker_inf]
  have hdom : Module.finrank ℂ (Fin 2 ⊕ Fin 2 → ℂ) = 4 := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin]
  have h4 : 2 + 2 = 4 := by norm_num
  rw [hker, hdom, ← h4] at hdim
  exact Nat.add_right_cancel hdim

/-- Squaring $I_{\alpha\beta}(0)$ gives minus the lower block projector. -/
lemma infinity_lower_deformed_zero_sq :
    infinityLowerDeformed 0 * infinityLowerDeformed 0 =
      -(Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have heps2 : epsilon * epsilon = -1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [epsilon, Matrix.mul_apply, Fin.sum_univ_two]
  rw [infinityLowerDeformed, zero_div, zero_smul, Matrix.fromBlocks_multiply]
  simp [heps2, Matrix.fromBlocks_neg]

/-- Index-1 Drazin inverse axioms for $I_{\alpha\beta}(0)$ with
$I_{\alpha\beta}(0)^D = -I_{\alpha\beta}(0)$. -/
lemma infinity_lower_deformed_zero_drazin :
    let I0 := infinityLowerDeformed 0
    let D := -infinityLowerDeformed 0
    I0 * D = D * I0 ∧ D * I0 * D = D ∧ I0 * D * I0 = I0 := by
  intro I0 D
  have hI0_sq : I0 * I0 = -(Matrix.fromBlocks 0 0 0 (1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
    infinity_lower_deformed_zero_sq
  have hI0_cube : I0 * I0 * I0 = -I0 := by
    rw [hI0_sq, Matrix.neg_mul]
    simp [I0, infinityLowerDeformed, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]
  refine ⟨?_, ?_, ?_⟩
  · dsimp [I0, D]
    rw [Matrix.mul_neg, Matrix.neg_mul]
  · simp only [D, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hI0_cube]
  · simp only [D, Matrix.mul_neg, Matrix.neg_mul]
    rw [hI0_cube, neg_neg]

/-- Block Witt matrix
$W = \begin{pmatrix} 0 & \mathbf{I}_2 \\ \mathbf{I}_2 & 0 \end{pmatrix}$ on `Fin 2 ⊕ Fin 2`. -/
def wittMatrix4 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
  Matrix.fromBlocks 0 1 1 0

/-- Raising $I_{\alpha\beta}(0)$ with `wittMatrix4` produces a square-zero operator. -/
lemma witt_raised_infinity_lower_deformed_zero_sq :
    (wittMatrix4 * infinityLowerDeformed 0) * (wittMatrix4 * infinityLowerDeformed 0) = 0 := by
  rw [wittMatrix4, infinityLowerDeformed, zero_div, zero_smul,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_zero]

/-- Einstein contraction $I \cdot P = \sum_{\alpha,\beta} I_{\alpha\beta}(0) P^{\alpha\beta}$
for the two-twistor bivector $P^{\alpha\beta} = Z_1^\alpha Z_2^\beta - Z_2^\alpha Z_1^\beta$. -/
def infinityBivectorPairing (Z₁ Z₂ : Twistor4) : ℂ :=
  ∑ a : Fin 2 ⊕ Fin 2, ∑ b : Fin 2 ⊕ Fin 2,
    infinityLowerDeformed 0 a b * bivector ![Z₁, Z₂] a b

/-- `infinityBivectorPairing Z₁ Z₂` coincides with
`TwoTwistorInfinityBlocks.infinityContraction`. -/
lemma infinity_bivector_pairing_eq_infinity_contraction (Z₁ Z₂ : Twistor4) :
    infinityBivectorPairing Z₁ Z₂ = infinityContraction ![Z₁, Z₂] := by
  have hcol (a : Fin 2 ⊕ Fin 2) (i : Fin 2) :
      columnEquiv ![Z₁, Z₂] (finSumFinEquiv a) i = component (![Z₁, Z₂] i) a :=
    columnEquiv_packetMatrix ![Z₁, Z₂] a i
  simp only [infinityBivectorPairing, infinityContraction, bivector]
  apply Fintype.sum_equiv finSumFinEquiv
  intro a
  apply Fintype.sum_equiv finSumFinEquiv
  intro b
  rw [infinity_lower_deformed_zero_entry, hcol a 0, hcol b 1, hcol a 1, hcol b 0]

/-- Contraction with $I_{\alpha\beta}(0)$ equals $2 p_{23}$. -/
lemma infinity_bivector_pairing_eq_twice_p23 (Z₁ Z₂ : Twistor4) :
    infinityBivectorPairing Z₁ Z₂ = 2 * (twistorPairPlucker Z₁ Z₂).p23 := by
  rw [infinity_bivector_pairing_eq_infinity_contraction, infinityContraction_eq_twice_pairing,
    infinityTwistor_eq_plucker_p23]
  rfl

/-- $p_{23} = \frac{1}{2} I \cdot P$ extraction identity. -/
lemma plucker_p23_eq_half_infinity_bivector_pairing (Z₁ Z₂ : Twistor4) :
    (twistorPairPlucker Z₁ Z₂).p23 = infinityBivectorPairing Z₁ Z₂ / 2 := by
  rw [infinity_bivector_pairing_eq_twice_p23]
  ring

/-- Normalized spacetime interval in terms of `kleinPolar` and $\frac{1}{2} I \cdot P$. -/
lemma normalized_interval_eq_klein_polar_div_half_pairings
    (Z₁ Z₂ W₁ W₂ : Twistor4)
    (hp23 : (twistorPairPlucker Z₁ Z₂).p23 ≠ 0)
    (hq23 : (twistorPairPlucker W₁ W₂).p23 ≠ 0) :
    (chartMatrix (twistorPairPlucker Z₁ Z₂) - chartMatrix (twistorPairPlucker W₁ W₂)).det =
      kleinPolar (twistorPairPlucker Z₁ Z₂) (twistorPairPlucker W₁ W₂) /
        ((infinityBivectorPairing Z₁ Z₂ / 2) * (infinityBivectorPairing W₁ W₂ / 2)) := by
  rw [← normalizedInterval_eq_det_chart_sub _ _
    (twistorPairPlucker_on_klein Z₁ Z₂) (twistorPairPlucker_on_klein W₁ W₂) hp23 hq23,
    normalizedInterval, plucker_p23_eq_half_infinity_bivector_pairing Z₁ Z₂,
    plucker_p23_eq_half_infinity_bivector_pairing W₁ W₂]

/-- Two-twistor invariant rest mass squared $m^2 = 4 |\langle \pi_1, \pi_2 \rangle|^2$. -/
def twoTwistorRestMassSq (Z₁ Z₂ : Twistor4) : ℝ :=
  4 * pairMassSq Z₁ Z₂

/-- `twoTwistorRestMassSq` is `2 * paperMassSq`. -/
lemma two_twistor_rest_mass_sq_eq_twice_paper_mass_sq (Z₁ Z₂ : Twistor4) :
    twoTwistorRestMassSq Z₁ Z₂ = 2 * paperMassSq ![Z₁, Z₂] := by
  rw [twoTwistorRestMassSq, paperMassSq_eq_twice_pairMassSq]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- `twoTwistorRestMassSq` equals $4 |\langle \pi_1, \pi_2 \rangle|^2$. -/
lemma two_twistor_rest_mass_sq_eq_four_norm_sq_spinor_minor (Z₁ Z₂ : Twistor4) :
    twoTwistorRestMassSq Z₁ Z₂ = 4 * Complex.normSq (spinorMinor Z₁.2 Z₂.2) := by
  rw [twoTwistorRestMassSq, pairMassSq]

/-- `twoTwistorRestMassSq` equals $|I_{\alpha\beta} X^{\alpha\beta}|^2$. -/
lemma two_twistor_rest_mass_sq_eq_norm_sq_infinity_bivector (Z₁ Z₂ : Twistor4) :
    (twoTwistorRestMassSq Z₁ Z₂ : ℂ) =
      (Complex.normSq (infinityBivectorPairing Z₁ Z₂) : ℂ) := by
  rw [infinity_bivector_pairing_eq_infinity_contraction, infinityContraction_eq_twice_pairing,
    Complex.normSq_mul]
  have h4 : Complex.normSq (2 : ℂ) = 4 := by
    norm_num [Complex.normSq_apply]
  rw [h4]
  simp [twoTwistorRestMassSq, pairMassSq, infinityTwistor, spinorMinor]

/-- `twoTwistorRestMassSq` equals $\det(2(\pi_1 \pi_1^\dagger + \pi_2 \pi_2^\dagger))$. -/
lemma two_twistor_rest_mass_sq_eq_gram_det_outer (Z₁ Z₂ : Twistor4) :
    ((2 : ℂ) • (Matrix.vecMulVec Z₁.2 (star Z₁.2) + Matrix.vecMulVec Z₂.2 (star Z₂.2))).det =
      (twoTwistorRestMassSq Z₁ Z₂ : ℂ) := by
  rw [Matrix.det_smul, Fintype.card_fin, det_sum_self_outer]
  simp only [twoTwistorRestMassSq, pairMassSq, spinorMinor]
  push_cast
  rw [show (Complex.normSq (Z₁.2 0 * Z₂.2 1 - Z₁.2 1 * Z₂.2 0) : ℂ) =
      (Z₁.2 0 * Z₂.2 1 - Z₁.2 1 * Z₂.2 0) *
        star (Z₁.2 0 * Z₂.2 1 - Z₁.2 1 * Z₂.2 0) from
    (Complex.mul_conj _).symm]
  ring

/-- `twoTwistorRestMassSq` equals $\det(\mathrm{solder}(p(\pi_1)) + \mathrm{solder}(p(\pi_2)))$. -/
lemma two_twistor_rest_mass_sq_eq_det_sum_pauli_solder (Z₁ Z₂ : Twistor4) :
    (InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum (Z₁.2 0) (Z₁.2 1)) +
        InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum (Z₂.2 0) (Z₂.2 1))).det =
      (twoTwistorRestMassSq Z₁ Z₂ : ℂ) := by
  have h1 :
      InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum (Z₁.2 0) (Z₁.2 1)) =
        (2 : ℂ) • (Matrix.vecMulVec Z₁.2 (star Z₁.2))ᵀ := by
    simpa [show ![Z₁.2 0, Z₁.2 1] = Z₁.2 from by ext i; fin_cases i <;> rfl,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.diracRow] using
      massless_solder_eq_two_smul_dyad (Z₁.2 0) (Z₁.2 1)
  have h2 :
      InfoGeometry.Quantum.PauliSoldering.solder (masslessMomentum (Z₂.2 0) (Z₂.2 1)) =
        (2 : ℂ) • (Matrix.vecMulVec Z₂.2 (star Z₂.2))ᵀ := by
    simpa [show ![Z₂.2 0, Z₂.2 1] = Z₂.2 from by ext i; fin_cases i <;> rfl,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.solder,
      InfoGeometry.CliffordWeyl.SpinorBilinearSoldering.diracRow] using
      massless_solder_eq_two_smul_dyad (Z₂.2 0) (Z₂.2 1)
  rw [h1, h2, ← smul_add, ← Matrix.transpose_add, ← Matrix.transpose_smul, Matrix.det_transpose]
  exact two_twistor_rest_mass_sq_eq_gram_det_outer Z₁ Z₂

/-- For $\Lambda \neq 0$, $I_{\alpha\beta}(\Lambda)$ has right inverse
$\frac{6}{\Lambda} I^{\alpha\beta}(\Lambda)$. -/
lemma infinity_lower_deformed_inv_right (Λ : ℂ) (hΛ : Λ ≠ 0) :
    infinityLowerDeformed Λ * ((6 / Λ) • infinityUpperDeformed Λ) = 1 := by
  rw [Matrix.mul_smul, infinity_lower_deformed_mul_upper, smul_smul]
  have hmul : (6 / Λ) * (Λ / 6) = 1 := by
    field_simp [hΛ]
  rw [hmul, one_smul]

/-- For $\Lambda \neq 0$, $I_{\alpha\beta}(\Lambda)$ has left inverse
$\frac{6}{\Lambda} I^{\alpha\beta}(\Lambda)$. -/
lemma infinity_lower_deformed_inv_left (Λ : ℂ) (hΛ : Λ ≠ 0) :
    ((6 / Λ) • infinityUpperDeformed Λ) * infinityLowerDeformed Λ = 1 := by
  rw [Matrix.smul_mul, infinity_upper_deformed_mul_lower, smul_smul]
  have hmul : (6 / Λ) * (Λ / 6) = 1 := by
    field_simp [hΛ]
  rw [hmul, one_smul]

/-- For $\Lambda \neq 0$, $\det I_{\alpha\beta}(\Lambda) \neq 0$. -/
lemma infinity_lower_deformed_det_ne_zero (Λ : ℂ) (hΛ : Λ ≠ 0) :
    (infinityLowerDeformed Λ).det ≠ 0 := by
  rw [infinity_lower_deformed_det]
  exact pow_ne_zero 2 (div_ne_zero hΛ (by norm_num))

/-- For $\Lambda \neq 0$, $I_{\alpha\beta}(\Lambda)$ is invertible in `Mat₄(ℂ)`. -/
lemma infinity_lower_deformed_is_unit (Λ : ℂ) (hΛ : Λ ≠ 0) :
    IsUnit (infinityLowerDeformed Λ) := by
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (infinity_lower_deformed_det_ne_zero Λ hΛ)

/-- For $\Lambda \neq 0$, $I_{\alpha\beta}(\Lambda)$ has trivial kernel. -/
lemma infinity_lower_deformed_ker_eq_bot (Λ : ℂ) (hΛ : Λ ≠ 0) :
    LinearMap.ker (Matrix.toLin' (infinityLowerDeformed Λ)) = ⊥ := by
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  have hv0 : infinityLowerDeformed Λ *ᵥ v = 0 := by
    simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv
  have hmul := congrArg (fun w => ((6 / Λ) • infinityUpperDeformed Λ) *ᵥ w) hv0
  rw [Matrix.mulVec_mulVec, infinity_lower_deformed_inv_left Λ hΛ,
    Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact hmul

end InfoGeometry.PureMath.TwistorTwinSpheresMajoranaInfinityBridge
