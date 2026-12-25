/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Clifford.FiniteRealFockExteriorDerivation
import InfoGeometry.Clifford.FockSpaceCAR
import InfoGeometry.Physics.NuclearSlaterSector
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge
import InfoGeometry.Physics.NuclearAngularMomentum
import InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation
import InfoGeometry.Physics.NuclearWignerSupermultipletSymmetry
import InfoGeometry.Physics.SplitAtomParticleHole
import InfoGeometry.Physics.NeutronStabilizationPauliBridge
import InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge
import InfoGeometry.Weyl.WeylDisplacement
import InfoGeometry.Algebraic.FiniteHeisenbergRepresentation
import InfoGeometry.Algebra.RealKreinCPTEquivariance
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Many-Nucleon Finite-Particle & Fock-Space Algebra

This module constructs the common single-nucleon state space
`Nucleon1Idx n_orb := Fin n_orb × Fin 2 × Fin 2` (orbital × spin × isospin),
its fixed-`A` antisymmetric finite-particle sectors `⋀[K]^A (Nucleon1Space K n_orb)`,
the exterior Fock algebra `FockAlgebra K n_orb`, functorial lifts (`finiteParticleLift`,
`fockDerivLift`, `fockGroupLift`), concrete real Fock CAR operators `fockRealCAR`,
reference-relative Bogoliubov particle–hole conjugation `phRefTransform`, and explicit
representation maps keeping CPT, shell-model particle–hole conjugation, spin
(`SU(2) → SO(3)` double cover and time reversal), isospin / Wigner `SU(4)`, and
Weyl / Wigner–Eckart / Heisenberg structures distinct.
-/

set_option autoImplicit false

namespace InfoGeometry.Nuclear.ManyNucleonFockAlgebra

noncomputable section

open scoped BigOperators
open Matrix ExteriorAlgebra

-- ============================================================================
-- Section 1: Common State Space & Finite-Particle Sectors
-- ============================================================================

section CommonStateSpace

/-- Typed single-nucleon index: `orbital (Fin n_orb) × spin (Fin 2) × isospin (Fin 2)`. -/
abbrev Nucleon1Idx (n_orb : ℕ) := Fin n_orb × Fin 2 × Fin 2

/-- Canonical indexing equivalence transporting `Nucleon1Idx n_orb` to `Fin (4 * n_orb)`
for direct alignment with `InfoGeometry.Physics.NuclearSlaterSector`. -/
def nucleon1Equiv (n_orb : ℕ) : Nucleon1Idx n_orb ≃ Fin (4 * n_orb) :=
  (Equiv.prodCongr (Equiv.refl (Fin n_orb)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (Nat.mul_comm n_orb 4)))

/-- Single-nucleon vector space over `K`. -/
abbrev Nucleon1Space (K : Type*) (n_orb : ℕ) := Nucleon1Idx n_orb → K

/-- Fixed-`A` antisymmetric finite-particle sector `⋀[K]^A (Nucleon1Space K n_orb)`. -/
abbrev FiniteParticleSector (K : Type*) [CommRing K] (n_orb A : ℕ) :=
  ⋀[K]^A (Nucleon1Space K n_orb)

/-- Full exterior Fock algebra over `Nucleon1Space K n_orb`. -/
abbrev FockAlgebra (K : Type*) [CommRing K] (n_orb : ℕ) :=
  ExteriorAlgebra K (Nucleon1Space K n_orb)

/-- Functorial single-particle lift to the `A`-particle antisymmetric sector. -/
def finiteParticleLift {K : Type*} [CommRing K] {n_orb : ℕ} (A : ℕ)
    (T : Module.End K (Nucleon1Space K n_orb)) :
    Module.End K (FiniteParticleSector K n_orb A) :=
  exteriorPower.map A T

theorem finiteParticleLift_one {K : Type*} [CommRing K] {n_orb : ℕ} (A : ℕ) :
    finiteParticleLift A (1 : Module.End K (Nucleon1Space K n_orb)) = 1 :=
  exteriorPower.map_id

theorem finiteParticleLift_comp {K : Type*} [CommRing K] {n_orb : ℕ} (A : ℕ)
    (T S : Module.End K (Nucleon1Space K n_orb)) :
    finiteParticleLift A (T.comp S) =
      (finiteParticleLift A T).comp (finiteParticleLift A S) :=
  exteriorPower.map_comp S T

/-- Real-to-complex embedding on the common single-nucleon state space. -/
def realToComplex1 (n_orb : ℕ) : Nucleon1Space ℝ n_orb →ₗ[ℝ] Nucleon1Space ℂ n_orb where
  toFun v i := (v i : ℂ)
  map_add' u v := by
    ext i
    simp
  map_smul' r v := by
    ext i
    simp

theorem realToComplex1_injective (n_orb : ℕ) : Function.Injective (realToComplex1 n_orb) := by
  intro u v huv
  ext i
  exact Complex.ofReal_injective (congrFun huv i)

/-- Algebra embedding of the real Fock carrier into the complex Fock algebra. -/
def fockRealToComplex (n_orb : ℕ) :
    InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb) →ₐ[ℝ]
      FockAlgebra ℂ n_orb :=
  ExteriorAlgebra.lift ℝ
    ⟨(ExteriorAlgebra.ι ℂ (M := Nucleon1Space ℂ n_orb)).restrictScalars ℝ ∘ₗ
        realToComplex1 n_orb,
      fun v => ExteriorAlgebra.ι_sq_zero (realToComplex1 n_orb v)⟩

@[simp] theorem fockRealToComplex_ι (n_orb : ℕ) (v : Nucleon1Space ℝ n_orb) :
    fockRealToComplex n_orb (ι ℝ v) = ι ℂ (realToComplex1 n_orb v) :=
  ExteriorAlgebra.lift_ι_apply _ _ _ _

/-- Exact finite-particle Hilbert/vector-space dimension `choose (4 * n_orb) A`. -/
theorem finiteParticleSector_finrank (K : Type*) [Field K] (n_orb A : ℕ) :
    Module.finrank K (FiniteParticleSector K n_orb A) = Nat.choose (4 * n_orb) A := by
  rw [exteriorPower.finrank_eq, Module.finrank_pi_fintype]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Dimension alignment with `InfoGeometry.Physics.NuclearSlaterSector.fixedParticleSector_finrank`. -/
theorem finiteParticleSector_finrank_eq_slater (n_orb A : ℕ) :
    Module.finrank ℝ (FiniteParticleSector ℝ n_orb A) =
      Module.finrank ℝ (⋀[ℝ]^A (Fin (4 * n_orb) → ℝ)) := by
  rw [finiteParticleSector_finrank,
    InfoGeometry.Physics.NuclearSlaterSector.fixedParticleSector_finrank]

end CommonStateSpace

-- ============================================================================
-- Section 2: Orbital, Spin, and Isospin Single-Particle Actions
-- ============================================================================

section SingleParticleActions

/-- Lift an orbital matrix on `Fin n_orb` to `Nucleon1Idx n_orb`. -/
def liftOrbitalAlg {K : Type*} [CommRing K] {n_orb : ℕ} :
    Matrix (Fin n_orb) (Fin n_orb) K →ₐ[K]
      Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K where
  toFun O := Matrix.of fun i j => if i.2 = j.2 then O i.1 j.1 else 0
  map_one' := by
    ext i j
    rcases i with ⟨i1, i2⟩
    rcases j with ⟨j1, j2⟩
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2
    · simp [Matrix.one_apply, h1, h2]
    · simp only [Matrix.of_apply, h2, ↓reduceIte, Matrix.one_apply, Prod.ext_iff, h1, true_and]
      have hne : ¬(i2.1 = j2.1 ∧ i2.2 = j2.2) := fun h => h2 (Prod.ext h.1 h.2)
      simp [hne]
    · simp [Matrix.one_apply, Prod.ext_iff, h1, h2]
    · simp [Matrix.one_apply, Prod.ext_iff, h1, h2]
  map_mul' A B := by
    ext i j
    rcases i with ⟨i1, i2⟩
    rcases j with ⟨j1, j2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply, ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i2]
    · by_cases h : i2 = j2 <;> simp [h, Matrix.mul_apply]
    · intro y _ hy
      apply Finset.sum_eq_zero
      intro x _
      simp [hy.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    by_cases h : i.2 = j.2 <;> simp [h]
  commutes' c := by
    ext i j
    rcases i with ⟨i1, i2⟩
    rcases j with ⟨j1, j2⟩
    by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2
    · simp [Algebra.algebraMap_eq_smul_one, h1, h2]
    · simp only [Matrix.of_apply, h2, ↓reduceIte, Algebra.algebraMap_eq_smul_one,
        Matrix.smul_apply, Matrix.one_apply, Prod.ext_iff, h1, true_and, smul_eq_mul]
      have hne : ¬(i2.1 = j2.1 ∧ i2.2 = j2.2) := fun h => h2 (Prod.ext h.1 h.2)
      simp [hne]
    · simp [Algebra.algebraMap_eq_smul_one, Prod.ext_iff, h1, h2]
    · simp [Algebra.algebraMap_eq_smul_one, Prod.ext_iff, h1, h2]

@[simp] theorem liftOrbitalAlg_apply {K : Type*} [CommRing K] {n_orb : ℕ}
    (O : Matrix (Fin n_orb) (Fin n_orb) K) (i j : Nucleon1Idx n_orb) :
    liftOrbitalAlg O i j = if i.2 = j.2 then O i.1 j.1 else 0 := rfl

/-- Lift a spin matrix on `Fin 2` to `Nucleon1Idx n_orb`. -/
def liftSpinAlg {K : Type*} [CommRing K] {n_orb : ℕ} :
    Matrix (Fin 2) (Fin 2) K →ₐ[K]
      Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K where
  toFun S := Matrix.of fun i j => if i.1 = j.1 ∧ i.2.2 = j.2.2 then S i.2.1 j.2.1 else 0
  map_one' := by
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    by_cases h1 : i1 = j1 <;> by_cases hs : is = js <;> by_cases ht : it = jt <;>
      simp [Matrix.one_apply, Prod.ext_iff, h1, hs, ht]
  map_mul' A B := by
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single it]
      · by_cases h : i1 = j1 ∧ it = jt
        · simp [h.1, h.2, Matrix.mul_apply]
        · simp [h]
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro x _
        simp [hy.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    by_cases h : i.1 = j.1 ∧ i.2.2 = j.2.2 <;> simp [h]
  commutes' c := by
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    by_cases h1 : i1 = j1 <;> by_cases hs : is = js <;> by_cases ht : it = jt <;>
      simp [Algebra.algebraMap_eq_smul_one, Prod.ext_iff, h1, hs, ht]

@[simp] theorem liftSpinAlg_apply {K : Type*} [CommRing K] {n_orb : ℕ}
    (S : Matrix (Fin 2) (Fin 2) K) (i j : Nucleon1Idx n_orb) :
    liftSpinAlg S i j = if i.1 = j.1 ∧ i.2.2 = j.2.2 then S i.2.1 j.2.1 else 0 := rfl

/-- Lift an isospin matrix on `Fin 2` to `Nucleon1Idx n_orb`. -/
def liftIsospinAlg {K : Type*} [CommRing K] {n_orb : ℕ} :
    Matrix (Fin 2) (Fin 2) K →ₐ[K]
      Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K where
  toFun T := Matrix.of fun i j => if i.1 = j.1 ∧ i.2.1 = j.2.1 then T i.2.2 j.2.2 else 0
  map_one' := by
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    by_cases h1 : i1 = j1 <;> by_cases hs : is = js <;> by_cases ht : it = jt <;>
      simp [Matrix.one_apply, Prod.ext_iff, h1, hs, ht]
  map_mul' A B := by
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.of_apply]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single i1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single is]
      · by_cases h : i1 = j1 ∧ is = js
        · simp [h.1, h.2, Matrix.mul_apply]
        · simp [h]
      · intro x _ hx
        apply Finset.sum_eq_zero
        intro y _
        simp [hx.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  map_zero' := by
    ext i j
    simp
  map_add' A B := by
    ext i j
    simp only [Matrix.add_apply, Matrix.of_apply]
    by_cases h : i.1 = j.1 ∧ i.2.1 = j.2.1 <;> simp [h]
  commutes' c := by
    ext i j
    rcases i with ⟨i1, is, it⟩
    rcases j with ⟨j1, js, jt⟩
    by_cases h1 : i1 = j1 <;> by_cases hs : is = js <;> by_cases ht : it = jt <;>
      simp [Algebra.algebraMap_eq_smul_one, Prod.ext_iff, h1, hs, ht]

@[simp] theorem liftIsospinAlg_apply {K : Type*} [CommRing K] {n_orb : ℕ}
    (T : Matrix (Fin 2) (Fin 2) K) (i j : Nucleon1Idx n_orb) :
    liftIsospinAlg T i j = if i.1 = j.1 ∧ i.2.1 = j.2.1 then T i.2.2 j.2.2 else 0 := rfl

/-- Algebra homomorphism converting a single-nucleon matrix to an endomorphism of
`Nucleon1Space K n_orb`. -/
def toEnd1 {K : Type*} [CommRing K] {n_orb : ℕ} :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K →ₐ[K]
      Module.End K (Nucleon1Space K n_orb) where
  toFun M := Matrix.toLin' M
  map_one' := Matrix.toLin'_one
  map_mul' A B := Matrix.toLin'_mul A B
  map_zero' := LinearEquiv.map_zero Matrix.toLin'
  map_add' A B := LinearEquiv.map_add Matrix.toLin' A B
  commutes' c := by
    ext v i
    simp [Algebra.algebraMap_eq_smul_one, Matrix.toLin'_one]

/-- Orbital and spin actions commute on `Nucleon1Idx n_orb`. -/
theorem liftOrbitalAlg_comm_liftSpinAlg {K : Type*} [CommRing K] {n_orb : ℕ}
    (O : Matrix (Fin n_orb) (Fin n_orb) K) (S : Matrix (Fin 2) (Fin 2) K) :
    liftOrbitalAlg O * liftSpinAlg S = liftSpinAlg S * liftOrbitalAlg O := by
  ext i j
  rcases i with ⟨i1, is, it⟩
  rcases j with ⟨j1, js, jt⟩
  let M1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K := liftOrbitalAlg O * liftSpinAlg S
  let M2 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K := liftSpinAlg S * liftOrbitalAlg O
  have hL : M1 (i1, is, it) (j1, js, jt) = if it = jt then O i1 j1 * S is js else 0 := by
    dsimp [M1]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [liftOrbitalAlg_apply, liftSpinAlg_apply]
    rw [Finset.sum_eq_single j1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single is]
      · rw [Finset.sum_eq_single jt]
        · by_cases h : it = jt <;> simp [h]
        · intro z _ hz
          simp [hz]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro z _
        simp [Prod.ext_iff, hy.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hR : M2 (i1, is, it) (j1, js, jt) = if it = jt then S is js * O i1 j1 else 0 := by
    dsimp [M2]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [liftOrbitalAlg_apply, liftSpinAlg_apply]
    rw [Finset.sum_eq_single i1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single js]
      · rw [Finset.sum_eq_single jt]
        · by_cases h : it = jt <;> simp [h]
        · intro z _ hz
          simp [Prod.ext_iff, hz]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro z _
        simp [Prod.ext_iff, hy]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  change M1 (i1, is, it) (j1, js, jt) = M2 (i1, is, it) (j1, js, jt)
  rw [hL, hR]
  by_cases h : it = jt <;> simp [h, mul_comm]

/-- Orbital and isospin actions commute on `Nucleon1Idx n_orb`. -/
theorem liftOrbitalAlg_comm_liftIsospinAlg {K : Type*} [CommRing K] {n_orb : ℕ}
    (O : Matrix (Fin n_orb) (Fin n_orb) K) (T : Matrix (Fin 2) (Fin 2) K) :
    liftOrbitalAlg O * liftIsospinAlg T = liftIsospinAlg T * liftOrbitalAlg O := by
  ext i j
  rcases i with ⟨i1, is, it⟩
  rcases j with ⟨j1, js, jt⟩
  let M1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K := liftOrbitalAlg O * liftIsospinAlg T
  let M2 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K := liftIsospinAlg T * liftOrbitalAlg O
  have hL : M1 (i1, is, it) (j1, js, jt) = if is = js then O i1 j1 * T it jt else 0 := by
    dsimp [M1]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [liftOrbitalAlg_apply, liftIsospinAlg_apply]
    rw [Finset.sum_eq_single j1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single js]
      · rw [Finset.sum_eq_single it]
        · by_cases h : is = js <;> simp [h]
        · intro z _ hz
          simp [Prod.ext_iff, hz.symm]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro z _
        simp [hy]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hR : M2 (i1, is, it) (j1, js, jt) = if is = js then T it jt * O i1 j1 else 0 := by
    dsimp [M2]
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [liftOrbitalAlg_apply, liftIsospinAlg_apply]
    rw [Finset.sum_eq_single i1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single js]
      · rw [Finset.sum_eq_single jt]
        · by_cases h : is = js <;> simp [h]
        · intro z _ hz
          simp [Prod.ext_iff, hz]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro z _
        simp [Prod.ext_iff, hy]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx.symm]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  change M1 (i1, is, it) (j1, js, jt) = M2 (i1, is, it) (j1, js, jt)
  rw [hL, hR]
  by_cases h : is = js <;> simp [h, mul_comm]

/-- Spin and isospin actions commute on `Nucleon1Idx n_orb`. -/
theorem liftSpinAlg_comm_liftIsospinAlg {K : Type*} [CommRing K] {n_orb : ℕ}
    (S T : Matrix (Fin 2) (Fin 2) K) :
    liftSpinAlg (n_orb := n_orb) S * liftIsospinAlg (n_orb := n_orb) T =
      liftIsospinAlg (n_orb := n_orb) T * liftSpinAlg (n_orb := n_orb) S := by
  ext i j
  rcases i with ⟨i1, is, it⟩
  rcases j with ⟨j1, js, jt⟩
  have hL :
      (liftSpinAlg (n_orb := n_orb) S * liftIsospinAlg (n_orb := n_orb) T)
          (i1, is, it) (j1, js, jt) =
        if i1 = j1 then S is js * T it jt else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [liftSpinAlg_apply, liftIsospinAlg_apply]
    rw [Finset.sum_eq_single j1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single js]
      · rw [Finset.sum_eq_single it]
        · by_cases h : i1 = j1 <;> simp [h]
        · intro z _ hz
          simp [hz.symm]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro z _
        simp [hy]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  have hR :
      (liftIsospinAlg (n_orb := n_orb) T * liftSpinAlg (n_orb := n_orb) S)
          (i1, is, it) (j1, js, jt) =
        if i1 = j1 then T it jt * S is js else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [liftSpinAlg_apply, liftIsospinAlg_apply]
    rw [Finset.sum_eq_single j1]
    · rw [Fintype.sum_prod_type]
      rw [Finset.sum_eq_single is]
      · rw [Finset.sum_eq_single jt]
        · by_cases h : i1 = j1 <;> simp [h]
        · intro z _ hz
          simp [hz]
        · intro hmem
          exact (hmem (Finset.mem_univ _)).elim
      · intro y _ hy
        apply Finset.sum_eq_zero
        intro z _
        simp [hy.symm]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    · intro x _ hx
      apply Finset.sum_eq_zero
      intro y _
      simp [hx]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hL, hR]
  by_cases h : i1 = j1 <;> simp [h, mul_comm]

/-- Proton sheet projector (`t = 0`) on `Nucleon1Idx n_orb`. -/
def protonProj1 (n_orb : ℕ) : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  liftIsospinAlg !![(1 : ℂ), 0; 0, 0]

/-- Neutron sheet projector (`t = 1`) on `Nucleon1Idx n_orb`. -/
def neutronProj1 (n_orb : ℕ) : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  liftIsospinAlg !![(0 : ℂ), 0; 0, 1]

theorem protonProj1_sq (n_orb : ℕ) :
    protonProj1 n_orb * protonProj1 n_orb = protonProj1 n_orb := by
  unfold protonProj1
  rw [← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem neutronProj1_sq (n_orb : ℕ) :
    neutronProj1 n_orb * neutronProj1 n_orb = neutronProj1 n_orb := by
  unfold neutronProj1
  rw [← map_mul]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem protonProj1_add_neutronProj1 (n_orb : ℕ) :
    protonProj1 n_orb + neutronProj1 n_orb = 1 := by
  unfold protonProj1 neutronProj1
  rw [← map_add]
  have h1 : (!![(1 : ℂ), 0; 0, 0] + !![(0 : ℂ), 0; 0, 1]) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [h1, map_one]

theorem protonProj1_mul_neutronProj1 (n_orb : ℕ) :
    protonProj1 n_orb * neutronProj1 n_orb = 0 := by
  unfold protonProj1 neutronProj1
  rw [← map_mul]
  have h0 : !![(1 : ℂ), 0; 0, 0] * !![(0 : ℂ), 0; 0, 1] = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [h0, map_zero]

/-- Isospin-breaking free nucleon mass operator `diag(m_p, m_n)` on `Nucleon1Idx n_orb`. -/
def freeMassOp1 {n_orb : ℕ} (mp mn : ℝ) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ :=
  liftIsospinAlg !![mp, 0; 0, mn]

/-- Explicit noncommutativity witness on `Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ`:
for `n_orb > 0` and `mp ≠ mn`, `freeMassOp1 mp mn` fails to commute with `τ₁`. -/
theorem isospin_broken_on_nucleon1 {n_orb : ℕ} (hn : 0 < n_orb) {mp mn : ℝ} (hne : mp ≠ mn) :
    freeMassOp1 (n_orb := n_orb) mp mn * liftIsospinAlg !![(0 : ℝ), 1; 1, 0] ≠
      liftIsospinAlg !![(0 : ℝ), 1; 1, 0] * freeMassOp1 (n_orb := n_orb) mp mn := by
  intro h
  let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
  let idx1 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 1)
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![mp, 0; 0, mn]
  let T1 : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), 1; 1, 0]
  have h01 := congrArg (fun X : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℝ => X idx0 idx1) h
  have hL : (liftIsospinAlg (n_orb := n_orb) M * liftIsospinAlg (n_orb := n_orb) T1)
      idx0 idx1 = mp := by
    rw [← map_mul liftIsospinAlg, liftIsospinAlg_apply]
    simp [M, T1, idx0, idx1, Matrix.mul_apply, Fin.sum_univ_two]
  have hR : (liftIsospinAlg (n_orb := n_orb) T1 * liftIsospinAlg (n_orb := n_orb) M)
      idx0 idx1 = mn := by
    rw [← map_mul liftIsospinAlg, liftIsospinAlg_apply]
    simp [M, T1, idx0, idx1, Matrix.mul_apply, Fin.sum_univ_two]
  change (liftIsospinAlg (n_orb := n_orb) M * liftIsospinAlg (n_orb := n_orb) T1)
      idx0 idx1 =
    (liftIsospinAlg (n_orb := n_orb) T1 * liftIsospinAlg (n_orb := n_orb) M)
      idx0 idx1 at h01
  rw [hL, hR] at h01
  exact hne h01

/-- Explicit noncommutativity witness on `Matrix (Fin 2) (Fin 2) K` for any nontrivial ring `K`. -/
theorem matrix_fin2_noncomm {K : Type*} [CommRing K] [Nontrivial K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A := by
  refine ⟨!![1, 0; 0, 0], !![0, 1; 1, 0], ?_⟩
  intro h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M 0 1) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

theorem matrix_fin2_real_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  matrix_fin2_noncomm

theorem matrix_fin2_complex_noncomm :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  matrix_fin2_noncomm

/-- Explicit noncommutativity witness on `Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ`. -/
theorem liftSpinAlg_noncomm {n_orb : ℕ} (hn : 0 < n_orb) :
    liftSpinAlg (n_orb := n_orb) !![(1 : ℂ), 0; 0, 0] *
        liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 1, 0] ≠
      liftSpinAlg (n_orb := n_orb) !![(0 : ℂ), 1; 1, 0] *
        liftSpinAlg (n_orb := n_orb) !![(1 : ℂ), 0; 0, 0] := by
  intro h
  let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
  let idx1 : Nucleon1Idx n_orb := (⟨0, hn⟩, 1, 0)
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, 0]
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![(0 : ℂ), 1; 1, 0]
  have h01 := congrArg (fun X : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ => X idx0 idx1) h
  change (liftSpinAlg (n_orb := n_orb) A * liftSpinAlg (n_orb := n_orb) B) idx0 idx1 =
    (liftSpinAlg (n_orb := n_orb) B * liftSpinAlg (n_orb := n_orb) A) idx0 idx1 at h01
  rw [← map_mul liftSpinAlg, ← map_mul liftSpinAlg, liftSpinAlg_apply, liftSpinAlg_apply] at h01
  simp [A, B, idx0, idx1, Matrix.mul_apply, Fin.sum_univ_two] at h01

end SingleParticleActions

-- ============================================================================
-- Section 3: Fock-Space Lifts (`dΓ` and `Γ`), Concrete Fock CAR, & Lie Law
-- ============================================================================

section FockLifts

/-- Differential Fock lift `dΓ(T)` of a single-particle endomorphism `T` via the native
exterior derivation `InfoGeometry.CliffordExteriorLift.exteriorLift`. -/
def fockDerivLift {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) : Module.End K (ExteriorAlgebra K V) :=
  InfoGeometry.CliffordExteriorLift.exteriorLift T

/-- Group/algebra Fock lift `Γ(U)` of a single-particle linear map `U`. -/
def fockGroupLift {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : V →ₗ[K] V) : ExteriorAlgebra K V →ₐ[K] ExteriorAlgebra K V :=
  ExteriorAlgebra.map U

/-- Dual coordinate projection onto single-nucleon mode `i`. -/
def fockProj (n_orb : ℕ) (i : Nucleon1Idx n_orb) :
    InfoGeometry.Clifford.Dual (Nucleon1Space ℝ n_orb) :=
  LinearMap.proj i

/-- Basis mode vector `Pi.single i 1` on `Nucleon1Space ℝ n_orb`. -/
def fockBasisVec (n_orb : ℕ) (i : Nucleon1Idx n_orb) :
    Nucleon1Space ℝ n_orb :=
  Pi.single i 1

private theorem fockRealCAR_aa (n_orb : ℕ) (i j : Nucleon1Idx n_orb) :
    InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb i) *
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb j) +
      InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb j) *
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb i) = 0 := by
  apply LinearMap.ext
  intro ψ
  exact InfoGeometry.Clifford.FockSpaceCAR.annihilation_anticommute
    (fockProj n_orb i) (fockProj n_orb j) ψ

private theorem fockRealCAR_dd (n_orb : ℕ) (i j : Nucleon1Idx n_orb) :
    InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb i) *
        InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb j) +
      InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb j) *
        InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb i) = 0 := by
  apply LinearMap.ext
  intro ψ
  exact InfoGeometry.Clifford.FockSpaceCAR.creation_anticommute
    (fockBasisVec n_orb i) (fockBasisVec n_orb j) ψ

private theorem fockRealCAR_ad (n_orb : ℕ) (i j : Nucleon1Idx n_orb) :
    InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb i) *
        InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb j) +
      InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb j) *
        InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb i) =
      if i = j then 1 else 0 := by
  apply LinearMap.ext
  intro ψ
  have hcar := InfoGeometry.Clifford.FockSpaceCAR.creation_annihilation_CAR
    (u := fockBasisVec n_orb j) (f := fockProj n_orb i) (ψ := ψ)
  have hev : fockProj n_orb i (fockBasisVec n_orb j) =
      if i = j then (1 : ℝ) else 0 := by
    by_cases h : i = j
    · subst h
      simp [fockProj, fockBasisVec]
    · simp [fockProj, fockBasisVec, h]
  rw [hev] at hcar
  simp only [LinearMap.add_apply, mul_apply_eq_comp]
  by_cases h : i = j
  · subst h
    simp only [↓reduceIte, one_smul] at hcar
    simp only [↓reduceIte, one_apply_eq_self]
    rw [add_comm]
    exact hcar
  · simp only [h, ↓reduceIte, zero_smul] at hcar
    simp only [h, ↓reduceIte, LinearMap.zero_apply]
    rw [add_comm]
    exact hcar

/-- Concrete fermionic CAR algebra on the real nucleon Fock space
`FockSpace (Nucleon1Space ℝ n_orb)`, instantiated directly from `FockSpaceCAR`. -/
def fockRealCAR (n_orb : ℕ) :
    InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR
      (Nucleon1Idx n_orb)
      (Module.End ℝ (InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb))) where
  a i := InfoGeometry.Clifford.FockSpaceCAR.annihilation (fockProj n_orb i)
  adag i := InfoGeometry.Clifford.FockSpaceCAR.creation (fockBasisVec n_orb i)
  anticomm_a_a := fockRealCAR_aa n_orb
  anticomm_adag_adag := fockRealCAR_dd n_orb
  anticomm_a_adag := fockRealCAR_ad n_orb

/-- Lie homomorphism law: `dΓ([T, S]) = [dΓ(T), dΓ(S)]` on the full exterior Fock algebra. -/
theorem fockDerivLift_comm {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T S : Module.End K V) :
    fockDerivLift (T.comp S - S.comp T) =
      fockDerivLift T * fockDerivLift S - fockDerivLift S * fockDerivLift T := by
  exact (InfoGeometry.CliffordExteriorLift.exteriorLift_commutator T S).symm

theorem fockDerivLift_add {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T S : Module.End K V) :
    fockDerivLift (T + S) = fockDerivLift T + fockDerivLift S := by
  symm
  apply InfoGeometry.CliffordExteriorLift.exteriorLift_eq_of_generator_recursion
  · intro r
    simp [fockDerivLift]
  · intro v x
    simp only [fockDerivLift, LinearMap.add_apply, map_add,
      InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
      InfoGeometry.CliffordExteriorLift.exteriorLift_ι]
    rw [add_mul, mul_add]
    abel

@[simp] theorem fockDerivLift_zero {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    fockDerivLift (0 : Module.End K V) = 0 := by
  symm
  apply InfoGeometry.CliffordExteriorLift.exteriorLift_eq_of_generator_recursion
  · intro r
    simp
  · intro v x
    simp

theorem fockDerivLift_smul {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (c : K) (T : Module.End K V) :
    fockDerivLift (c • T) = c • fockDerivLift T := by
  symm
  apply InfoGeometry.CliffordExteriorLift.exteriorLift_eq_of_generator_recursion
  · intro r
    simp [fockDerivLift]
  · intro v x
    simp only [fockDerivLift, LinearMap.smul_apply, map_smul,
      InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
      InfoGeometry.CliffordExteriorLift.exteriorLift_ι, smul_add, smul_mul_assoc, mul_smul_comm]

theorem fockGroupLift_one {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V] :
    fockGroupLift (LinearMap.id : V →ₗ[K] V) = AlgHom.id K (ExteriorAlgebra K V) :=
  ExteriorAlgebra.map_id

theorem fockGroupLift_comp {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U₁ U₂ : V →ₗ[K] V) :
    fockGroupLift (U₁.comp U₂) = (fockGroupLift U₁).comp (fockGroupLift U₂) :=
  (ExteriorAlgebra.map_comp_map U₂ U₁).symm

/-- Conjugation law `Γ(U) ∘ dΓ(T) = dΓ(U ∘ T ∘ U⁻¹) ∘ Γ(U)` for any linear equivalence `U`. -/
theorem fockGroupLift_conj_fockDerivLift {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (U : V ≃ₗ[K] V) (T : Module.End K V) :
    (fockGroupLift U.toLinearMap).toLinearMap.comp (fockDerivLift T) =
      (fockDerivLift (U.toLinearMap ∘ₗ T ∘ₗ U.symm.toLinearMap)).comp
        (fockGroupLift U.toLinearMap).toLinearMap := by
  have hUU : ∀ w : ExteriorAlgebra K V,
      ExteriorAlgebra.map U.toLinearMap (ExteriorAlgebra.map U.symm.toLinearMap w) = w := by
    intro w
    have hcomp : (ExteriorAlgebra.map U.toLinearMap).comp
        (ExteriorAlgebra.map U.symm.toLinearMap) = AlgHom.id K (ExteriorAlgebra K V) := by
      rw [ExteriorAlgebra.map_comp_map]
      have hlin : U.toLinearMap.comp U.symm.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        simp
      rw [hlin, ExteriorAlgebra.map_id]
    exact DFunLike.congr_fun hcomp w
  have hconj :
      ((fockGroupLift U.toLinearMap).toLinearMap.comp (fockDerivLift T)).comp
          (fockGroupLift U.symm.toLinearMap).toLinearMap =
        fockDerivLift (U.toLinearMap ∘ₗ T ∘ₗ U.symm.toLinearMap) := by
    apply InfoGeometry.CliffordExteriorLift.exteriorLift_eq_of_generator_recursion
    · intro r
      simp [fockGroupLift, fockDerivLift]
    · intro v x
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, fockGroupLift, fockDerivLift,
        map_mul, ExteriorAlgebra.map_apply_ι,
        InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
        InfoGeometry.CliffordExteriorLift.exteriorLift_ι, map_add]
      rw [hUU x]
      have huv : (U.toLinearMap) (U.symm.toLinearMap v) = v := U.apply_symm_apply v
      rw [huv]
  apply LinearMap.ext
  intro x
  have hsymm : ExteriorAlgebra.map U.symm.toLinearMap (ExteriorAlgebra.map U.toLinearMap x) = x := by
    have hcomp : (ExteriorAlgebra.map U.symm.toLinearMap).comp
        (ExteriorAlgebra.map U.toLinearMap) = AlgHom.id K (ExteriorAlgebra K V) := by
      rw [ExteriorAlgebra.map_comp_map]
      have hlin : U.symm.toLinearMap.comp U.toLinearMap = LinearMap.id := by
        apply LinearMap.ext
        intro z
        simp
      rw [hlin, ExteriorAlgebra.map_id]
    exact DFunLike.congr_fun hcomp x
  have hx := LinearMap.congr_fun hconj (ExteriorAlgebra.map U.toLinearMap x)
  simpa only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, fockGroupLift, hsymm] using hx

/-- Commutativity lifts from single-particle endomorphisms to `dΓ`. -/
theorem fockDerivLift_comm_of_comm {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {T S : Module.End K V} (h : T * S = S * T) :
    fockDerivLift T * fockDerivLift S = fockDerivLift S * fockDerivLift T := by
  have hsub : T.comp S - S.comp T = 0 := sub_eq_zero.mpr h
  have hcomm := fockDerivLift_comm T S
  rw [hsub, fockDerivLift_zero] at hcomm
  exact (sub_eq_zero.mp hcomm.symm)

theorem fockOrbital_comm_fockSpin {K : Type*} [CommRing K] {n_orb : ℕ}
    (O : Matrix (Fin n_orb) (Fin n_orb) K) (S : Matrix (Fin 2) (Fin 2) K) :
    fockDerivLift (toEnd1 (liftOrbitalAlg O)) * fockDerivLift (toEnd1 (liftSpinAlg S)) =
      fockDerivLift (toEnd1 (liftSpinAlg S)) * fockDerivLift (toEnd1 (liftOrbitalAlg O)) := by
  apply fockDerivLift_comm_of_comm
  change toEnd1 (liftOrbitalAlg O) * toEnd1 (liftSpinAlg S) =
    toEnd1 (liftSpinAlg S) * toEnd1 (liftOrbitalAlg O)
  rw [← map_mul, ← map_mul, liftOrbitalAlg_comm_liftSpinAlg]

theorem fockOrbital_comm_fockIsospin {K : Type*} [CommRing K] {n_orb : ℕ}
    (O : Matrix (Fin n_orb) (Fin n_orb) K) (T : Matrix (Fin 2) (Fin 2) K) :
    fockDerivLift (toEnd1 (liftOrbitalAlg O)) * fockDerivLift (toEnd1 (liftIsospinAlg T)) =
      fockDerivLift (toEnd1 (liftIsospinAlg T)) * fockDerivLift (toEnd1 (liftOrbitalAlg O)) := by
  apply fockDerivLift_comm_of_comm
  change toEnd1 (liftOrbitalAlg O) * toEnd1 (liftIsospinAlg T) =
    toEnd1 (liftIsospinAlg T) * toEnd1 (liftOrbitalAlg O)
  rw [← map_mul, ← map_mul, liftOrbitalAlg_comm_liftIsospinAlg]

theorem fockSpin_comm_fockIsospin {K : Type*} [CommRing K] {n_orb : ℕ}
    (S T : Matrix (Fin 2) (Fin 2) K) :
    fockDerivLift (toEnd1 (liftSpinAlg (n_orb := n_orb) S)) *
        fockDerivLift (toEnd1 (liftIsospinAlg (n_orb := n_orb) T)) =
      fockDerivLift (toEnd1 (liftIsospinAlg (n_orb := n_orb) T)) *
        fockDerivLift (toEnd1 (liftSpinAlg (n_orb := n_orb) S)) := by
  apply fockDerivLift_comm_of_comm
  change toEnd1 (liftSpinAlg (n_orb := n_orb) S) * toEnd1 (liftIsospinAlg (n_orb := n_orb) T) =
    toEnd1 (liftIsospinAlg (n_orb := n_orb) T) * toEnd1 (liftSpinAlg (n_orb := n_orb) S)
  rw [← map_mul, ← map_mul, liftSpinAlg_comm_liftIsospinAlg]

theorem fockNumberOp_wedge_single {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (v : V) :
    fockDerivLift (1 : Module.End K V) (ι K v) = ι K v := by
  simp [fockDerivLift]

/-- Total Fock number operator `dΓ(1)` acts by scalar `xs.length` on every `xs.length`-wedge
product of single-particle modes. -/
theorem fockNumberOp_prod_ι {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (xs : List V) :
    fockDerivLift (1 : Module.End K V) ((xs.map (ι K)).prod) =
      (xs.length : K) • (xs.map (ι K)).prod := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil, Nat.cast_zero, zero_smul]
      exact InfoGeometry.CliffordExteriorLift.exteriorLift_algebraMap (1 : Module.End K V) 1
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [fockDerivLift, InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
        InfoGeometry.CliffordExteriorLift.exteriorLift_ι]
      change ι K v * (vs.map (ι K)).prod +
          ι K v * fockDerivLift (1 : Module.End K V) (vs.map (ι K)).prod =
        ((vs.length : K) + 1) • (ι K v * (vs.map (ι K)).prod)
      rw [ih, mul_smul_comm, add_smul, one_smul, add_comm]

theorem fockNumberOp_ιMulti {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    {A : ℕ} (m : Fin A → V) :
    fockDerivLift (1 : Module.End K V) (ExteriorAlgebra.ιMulti K A m) =
      (A : K) • ExteriorAlgebra.ιMulti K A m := by
  rw [ExteriorAlgebra.ιMulti_apply]
  have hprod : (List.ofFn fun i => ι K (m i)) = (List.ofFn m).map (ι K) := by
    rw [List.map_ofFn]
    rfl
  rw [hprod]
  simpa [List.length_ofFn] using fockNumberOp_prod_ι (K := K) (List.ofFn m)

private theorem prod_ι_mem_exteriorPower
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (xs : List V) :
    (xs.map (ι K)).prod ∈ ⋀[K]^xs.length V := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      exact Submodule.mem_one.mpr ⟨1, rfl⟩
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have hpow : ⋀[K]^(vs.length + 1) V =
          LinearMap.range (ι K : V →ₗ[K] ExteriorAlgebra K V) * ⋀[K]^vs.length V :=
        pow_succ' _ _
      rw [hpow]
      exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ih

private theorem fockDerivLift_prod_mem_exteriorPower
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (xs : List V) :
    fockDerivLift T ((xs.map (ι K)).prod) ∈ ⋀[K]^xs.length V := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.prod_nil, List.length_nil]
      change InfoGeometry.CliffordExteriorLift.exteriorLift T
        (algebraMap K (ExteriorAlgebra K V) 1) ∈ ⋀[K]^0 V
      rw [InfoGeometry.CliffordExteriorLift.exteriorLift_algebraMap]
      exact Submodule.zero_mem _
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      rw [fockDerivLift, InfoGeometry.CliffordExteriorLift.exteriorLift_even_derivation,
        InfoGeometry.CliffordExteriorLift.exteriorLift_ι]
      change ι K (T v) * (vs.map (ι K)).prod +
          ι K v * fockDerivLift T (vs.map (ι K)).prod ∈ ⋀[K]^(vs.length + 1) V
      have hpow : ⋀[K]^(vs.length + 1) V =
          LinearMap.range (ι K : V →ₗ[K] ExteriorAlgebra K V) * ⋀[K]^vs.length V :=
        pow_succ' _ _
      rw [hpow]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ (T v))
          (prod_ι_mem_exteriorPower vs)
      · exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ v) ih

/-- Every differential Fock lift `dΓ(T)` preserves the fixed-`A` exterior power sector
`⋀[K]^A V ⊆ ExteriorAlgebra K V`. -/
theorem fockDerivLift_mem_exteriorPower
    {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (T : Module.End K V) (A : ℕ) {x : ExteriorAlgebra K V} (hx : x ∈ ⋀[K]^A V) :
    fockDerivLift T x ∈ ⋀[K]^A V := by
  rw [← ExteriorAlgebra.ιMulti_span_fixedDegree K A] at hx ⊢
  refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb => by
      rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun r _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) hx
  rintro _ ⟨m, rfl⟩
  rw [ExteriorAlgebra.ιMulti_apply]
  have hprod : (List.ofFn fun i => ι K (m i)) = (List.ofFn m).map (ι K) := by
    rw [List.map_ofFn]
    rfl
  rw [hprod]
  simpa [List.length_ofFn, ExteriorAlgebra.ιMulti_span_fixedDegree] using
    fockDerivLift_prod_mem_exteriorPower T (List.ofFn m)

/-- Total proton number plus total neutron number equals the total Fock number operator. -/
theorem fockProtonNumber_add_fockNeutronNumber (n_orb : ℕ) :
    fockDerivLift (toEnd1 (protonProj1 n_orb)) +
        fockDerivLift (toEnd1 (neutronProj1 n_orb)) =
      fockDerivLift (1 : Module.End ℂ (Nucleon1Space ℂ n_orb)) := by
  rw [← fockDerivLift_add, ← map_add, protonProj1_add_neutronProj1, map_one]

end FockLifts

-- ============================================================================
-- Section 4: Reference-Relative Particle–Hole Conjugation
-- ============================================================================

section ParticleHoleConjugation

/-- Diagonal filled-shell reference projector `P_ref` for a mode subset `S_ref`. -/
def refProjector {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K :=
  Matrix.diagonal fun i => if i ∈ S_ref then 1 else 0

theorem refProjector_sq {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    refProjector (K := K) S_ref * refProjector (K := K) S_ref =
      refProjector (K := K) S_ref := by
  unfold refProjector
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : i ∈ S_ref <;> simp [h]

/-- Reference-relative Bogoliubov particle–hole conjugation on any CAR algebra:
exchanges `a_i ↔ a_i†` for occupied reference modes `i ∈ S_ref` and leaves modes
`i ∉ S_ref` unchanged. -/
def phRefTransform {ι A : Type*} [DecidableEq ι] [Ring A]
    (S_ref : Finset ι)
    (car : InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR ι A) :
    InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR ι A where
  a i := if i ∈ S_ref then car.adag i else car.a i
  adag i := if i ∈ S_ref then car.a i else car.adag i
  anticomm_a_a i j := by
    by_cases hi : i ∈ S_ref <;> by_cases hj : j ∈ S_ref
    · simp only [hi, hj, ↓reduceIte, car.anticomm_adag_adag]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, ↓reduceIte]
      rw [add_comm, car.anticomm_a_adag j i]
      simp [hij.symm]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hj, ↓reduceIte, car.anticomm_a_adag, hij]
    · simp only [hi, hj, ↓reduceIte, car.anticomm_a_a]
  anticomm_adag_adag i j := by
    by_cases hi : i ∈ S_ref <;> by_cases hj : j ∈ S_ref
    · simp only [hi, hj, ↓reduceIte, car.anticomm_a_a]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, ↓reduceIte, car.anticomm_a_adag, hij]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hj, ↓reduceIte]
      rw [add_comm, car.anticomm_a_adag j i]
      simp [hij.symm]
    · simp only [hi, hj, ↓reduceIte, car.anticomm_adag_adag]
  anticomm_a_adag i j := by
    by_cases hi : i ∈ S_ref <;> by_cases hj : j ∈ S_ref
    · simp only [hi, hj, ↓reduceIte]
      rw [add_comm, car.anticomm_a_adag j i]
      by_cases h : i = j <;> simp [h, eq_comm]
    · have hij : i ≠ j := fun h => hj (h ▸ hi)
      simp only [hi, hj, ↓reduceIte, hij, car.anticomm_adag_adag]
    · have hij : i ≠ j := fun h => hi (h ▸ hj)
      simp only [hi, hj, ↓reduceIte, hij, car.anticomm_a_a]
    · simp only [hi, hj, ↓reduceIte, car.anticomm_a_adag]

theorem phRefTransform_involutive {ι A : Type*} [DecidableEq ι] [Ring A]
    (S_ref : Finset ι)
    (car : InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR ι A) :
    phRefTransform S_ref (phRefTransform S_ref car) = car := by
  cases car with
  | mk a adag haa hdd had =>
      simp only [phRefTransform]
      congr 1
      · ext i
        by_cases h : i ∈ S_ref <;> simp [h]
      · ext i
        by_cases h : i ∈ S_ref <;> simp [h]

theorem phRefTransform_numberOp_mem {ι A : Type*} [DecidableEq ι] [Ring A]
    (S_ref : Finset ι)
    (car : InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR ι A)
    {i : ι} (hi : i ∈ S_ref) :
    (phRefTransform S_ref car).numberOp i = 1 - car.numberOp i := by
  simp only [InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR.numberOp,
    phRefTransform, hi, ↓reduceIte]
  exact car.a_mul_adag_same i

theorem phRefTransform_numberOp_notMem {ι A : Type*} [DecidableEq ι] [Ring A]
    (S_ref : Finset ι)
    (car : InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR ι A)
    {i : ι} (hi : i ∉ S_ref) :
    (phRefTransform S_ref car).numberOp i = car.numberOp i := by
  simp only [InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR.numberOp,
    phRefTransform, hi, ↓reduceIte]

/-- Nontriviality of the reference choice: for any mode `i₀ ∈ S_ref`, particle–hole
conjugation relative to `S_ref` differs from the vacuum (`∅`) conjugation on `fockRealCAR`. -/
theorem phRefTransform_ref_nontrivial {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) {i₀ : Nucleon1Idx n_orb} (hi₀ : i₀ ∈ S_ref) :
    (phRefTransform S_ref (fockRealCAR n_orb)).numberOp i₀ ≠
        (phRefTransform ∅ (fockRealCAR n_orb)).numberOp i₀ ∧
      phRefTransform S_ref (fockRealCAR n_orb) ≠ phRefTransform ∅ (fockRealCAR n_orb) := by
  have hmem := phRefTransform_numberOp_mem S_ref (fockRealCAR n_orb) hi₀
  have hnot : (phRefTransform ∅ (fockRealCAR n_orb)).numberOp i₀ =
      (fockRealCAR n_orb).numberOp i₀ :=
    phRefTransform_numberOp_notMem ∅ (fockRealCAR n_orb) (Finset.notMem_empty i₀)
  have hvac : (fockRealCAR n_orb).numberOp i₀
      (1 : InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb)) = 0 := by
    change (fockRealCAR n_orb).adag i₀ ((fockRealCAR n_orb).a i₀ 1) = 0
    have ha : (fockRealCAR n_orb).a i₀ 1 = 0 :=
      InfoGeometry.Clifford.FockSpaceCAR.annihilation_vacuum (fockProj n_orb i₀)
    rw [ha, map_zero]
  have hne_op : (phRefTransform S_ref (fockRealCAR n_orb)).numberOp i₀ ≠
      (phRefTransform ∅ (fockRealCAR n_orb)).numberOp i₀ := by
    intro h
    rw [hmem, hnot] at h
    have h1 := LinearMap.congr_fun h
      (1 : InfoGeometry.Clifford.FockSpaceCAR.FockSpace (Nucleon1Space ℝ n_orb))
    simp only [LinearMap.sub_apply, one_apply_eq_self, hvac, sub_zero] at h1
    exact one_ne_zero h1
  refine ⟨hne_op, ?_⟩
  intro hcar
  apply hne_op
  rw [hcar]

end ParticleHoleConjugation

-- ============================================================================
-- Section 5: Explicit Representation Maps Keeping the 5 Structures Distinct
-- ============================================================================

section DistinctRepresentations

-- 5.1 CPT (explicitly deferred particle ⊕ antiparticle sector) vs. Shell-model PH

/-- Relativistic charge-conjugation / particle–antiparticle swap on the doubled carrier
`Fin 2 × Nucleon1Idx n_orb`. -/
def cptSwap1 (n_orb : ℕ) :
    Matrix (Fin 2 × Nucleon1Idx n_orb) (Fin 2 × Nucleon1Idx n_orb) ℝ :=
  fun i j => if i.1 ≠ j.1 ∧ i.2 = j.2 then 1 else 0

private lemma fin2_swap_mul (a b : Fin 2) :
    (∑ c : Fin 2, (if a ≠ c then (1 : ℝ) else 0) * (if c ≠ b then 1 else 0)) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]

theorem cptSwap1_sq (n_orb : ℕ) :
    cptSwap1 n_orb * cptSwap1 n_orb = 1 := by
  ext i j
  rcases i with ⟨i1, i2⟩
  rcases j with ⟨j1, j2⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [cptSwap1, Matrix.one_apply]
  have hinner : ∀ c : Fin 2,
      (∑ k : Nucleon1Idx n_orb,
        (if i1 ≠ c ∧ i2 = k then (1 : ℝ) else 0) *
          (if c ≠ j1 ∧ k = j2 then 1 else 0)) =
      (if i1 ≠ c then (1 : ℝ) else 0) * (if c ≠ j1 then 1 else 0) *
        (if i2 = j2 then 1 else 0) := by
    intro c
    rw [Finset.sum_eq_single i2]
    · by_cases h1 : i1 ≠ c <;> by_cases h2 : c ≠ j1 <;> by_cases h3 : i2 = j2 <;>
        simp [h1, h2, h3]
    · intro k _ hk
      have hne : ¬(i2 = k) := hk.symm
      simp [hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  simp_rw [hinner, ← Finset.sum_mul, fin2_swap_mul]
  by_cases h1 : i1 = j1 <;> by_cases h2 : i2 = j2 <;> simp [h1, h2]

/-- Doubled-real Krein CPT Zitterbewegung invariance witness, linked directly to
`InfoGeometry.Algebra.RealKreinCPTEquivariance`. -/
theorem cpt_zitterbewegung_invariant {A : Type*} [Ring A] [Algebra ℝ A]
    (Θ J H : A)
    (hanti_J : Θ * J = -(J * Θ))
    (hanti_H : Θ * H = -(H * Θ)) :
    Θ * (J * H) = (J * H) * Θ :=
  InfoGeometry.Algebra.RealKreinCPTEquivariance.real_coherent_JH_cpt_invariant Θ J H
    hanti_J hanti_H

/-- Concrete CPT Zitterbewegung twist witness on `Fin 2 × Fin 2` real matrices. -/
theorem cpt_concrete_twist_witness :
    let J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
    let Θ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
    J * J = -1 ∧ Θ * Θ = 1 ∧ Θ * J = -(J * Θ) ∧ Θ * (J * H) = (J * H) * Θ := by
  have hJ : InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.mat2 0 (-1) 1 0 =
      (!![(0 : ℝ), -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hΘ : InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.mat2 1 0 0 (-1) =
      (!![(1 : ℝ), 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hH : InfoGeometry.Algebra.NoncommutativeCliffordPrimitives.mat2 0 1 1 0 =
      (!![(0 : ℝ), 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hw := InfoGeometry.Algebra.RealKreinCPTEquivariance.concrete_real_cpt_twist_witness
  dsimp only at hw
  rw [hJ, hΘ, hH] at hw
  exact hw

-- 5.2 Shell-model particle–hole involution vs. antilinear `SplitAtomParticleHole`

/-- Shell-model reference-relative particle–hole involution `2 * P_ref - 1` on
`Nucleon1Idx n_orb`. -/
def phRefInvolution1 {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K :=
  2 * refProjector S_ref - 1

theorem phRefInvolution1_sq {K : Type*} [CommRing K] {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    phRefInvolution1 (K := K) S_ref * phRefInvolution1 (K := K) S_ref = 1 := by
  unfold phRefInvolution1
  have hP := refProjector_sq (K := K) S_ref
  calc
    (2 * refProjector S_ref - 1) * (2 * refProjector S_ref - 1)
        = (2 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K) *
            (refProjector S_ref * refProjector S_ref) * 2 -
            2 * refProjector S_ref - 2 * refProjector S_ref + 1 := by
          noncomm_ring
    _ = 2 * refProjector S_ref * 2 - 2 * refProjector S_ref - 2 * refProjector S_ref + 1 := by
          rw [hP]
    _ = 1 := by noncomm_ring

/-- `phRefInvolution1` is `ℂ`-linear on `Nucleon1Space ℂ n_orb`, whereas
`SplitAtomParticleHole.particleHole` on `ℂ²` is antilinear (`I • v ↦ -I • particleHole v`). -/
theorem phRefInvolution1_linear_vs_splitAtom_antilinear {n_orb : ℕ}
    (S_ref : Finset (Nucleon1Idx n_orb))
    (ψ : Nucleon1Space ℂ n_orb) (v : InfoGeometry.Physics.SplitAtomParticleHole.Spinor) :
    toEnd1 (phRefInvolution1 (K := ℂ) S_ref) (Complex.I • ψ) =
        Complex.I • toEnd1 (phRefInvolution1 (K := ℂ) S_ref) ψ ∧
      InfoGeometry.Physics.SplitAtomParticleHole.particleHole (Complex.I • v) =
        -Complex.I • InfoGeometry.Physics.SplitAtomParticleHole.particleHole v := by
  refine ⟨map_smul _ _ _, ?_⟩
  rw [InfoGeometry.Physics.SplitAtomParticleHole.particleHole_complex_smul]
  simp [neg_smul]

-- 5.3 Spin (`SU(2) → SO(3)` double cover & Time Reversal)

private def spinEnd {n_orb : ℕ} :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (Nucleon1Space ℂ n_orb) :=
  toEnd1.comp liftSpinAlg

/-- Fundamental `su(2)` spin representation on `Nucleon1Space ℂ n_orb`. -/
def spinSU2Rep (n_orb : ℕ) :
    InfoGeometry.Physics.NuclearAngularMomentum.SU2Rep ℂ (Nucleon1Space ℂ n_orb) where
  J_zero := toEnd1 (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_zero)
  J_plus := toEnd1 (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_plus)
  J_minus := toEnd1 (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_minus)
  comm_zero_plus := by
    change spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_zero *
        spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_plus -
      spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_plus *
        spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_zero =
      spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_plus
    rw [← map_mul spinEnd, ← map_mul spinEnd, ← map_sub spinEnd]
    exact congrArg (spinEnd (n_orb := n_orb))
      InfoGeometry.Algebra.FiniteSpin.comm_J_zero_J_plus
  comm_zero_minus := by
    change spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_zero *
        spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_minus -
      spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_minus *
        spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_zero =
      -spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_minus
    rw [← map_mul spinEnd, ← map_mul spinEnd, ← map_sub spinEnd, ← map_neg spinEnd]
    exact congrArg (spinEnd (n_orb := n_orb))
      InfoGeometry.Algebra.FiniteSpin.comm_J_zero_J_minus
  comm_plus_minus := by
    change spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_plus *
        spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_minus -
      spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_minus *
        spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_plus =
      (2 : ℂ) • spinEnd (n_orb := n_orb) InfoGeometry.Algebra.FiniteSpin.J_zero
    rw [← map_mul spinEnd, ← map_mul spinEnd, ← map_sub spinEnd, ← map_smul spinEnd]
    exact congrArg (spinEnd (n_orb := n_orb))
      InfoGeometry.Algebra.FiniteSpin.comm_J_plus_J_minus

/-- `SU(2) → SO(3)` double-cover map on `ℝ³` via `TwistedGeometriesSU2SpinorBridge`. -/
def spinDoubleCover (g : Matrix (Fin 2) (Fin 2) ℂ) : (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
  InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.su2AdjointVec g

/-- Explicit 2-to-1 kernel witness for `spinDoubleCover`: `-1 ∈ SU(2)` acts trivially on `ℝ³`
while acting as `-1 ≠ 1` on the spinor carrier `Nucleon1Space ℂ n_orb` (`n_orb > 0`). -/
theorem spinDoubleCover_kernel_pair (n_orb : ℕ) (hn : 0 < n_orb) :
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.IsSU2 (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      spinDoubleCover (-1 : Matrix (Fin 2) (Fin 2) ℂ) = spinDoubleCover 1 ∧
      (-1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 ∧
      toEnd1 (liftSpinAlg (n_orb := n_orb) (-1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 := by
  have hsu2 : InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.IsSU2
      (-1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine ⟨?_, ?_⟩
    · simp
    · simp [Matrix.det_fin_two]
  have hcov : spinDoubleCover (-1 : Matrix (Fin 2) (Fin 2) ℂ) = spinDoubleCover 1 := by
    funext v a
    simp [spinDoubleCover, InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.su2AdjointVec]
  have hmat_ne : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
    norm_num at h00
  have hend_ne : toEnd1 (liftSpinAlg (n_orb := n_orb) (-1 : Matrix (Fin 2) (Fin 2) ℂ)) ≠ 1 := by
    intro h
    let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
    have hv := LinearMap.congr_fun h (Pi.single idx0 (1 : ℂ))
    have hval := congrFun hv idx0
    simp only [one_apply_eq_self, map_neg, map_one, LinearMap.neg_apply, Pi.neg_apply,
      Pi.single_eq_same] at hval
    norm_num at hval
  exact ⟨hsu2, hcov, hmat_ne, hend_ne⟩

/-- Spin-`1/2` time-reversal lifted to `Nucleon1Space ℂ n_orb` via
`NeutronStabilizationPauliBridge.timeRev2` on the spin doublet slot. -/
def liftTimeRev (n_orb : ℕ) (ψ : Nucleon1Space ℂ n_orb) : Nucleon1Space ℂ n_orb :=
  fun i => InfoGeometry.Physics.NeutronStabilizationPauliBridge.timeRev2
    (fun s => ψ (i.1, s, i.2.2)) i.2.1

theorem liftTimeRev_add (n_orb : ℕ) (ψ φ : Nucleon1Space ℂ n_orb) :
    liftTimeRev n_orb (ψ + φ) = liftTimeRev n_orb ψ + liftTimeRev n_orb φ := by
  ext i
  rcases i with ⟨orb, s, iso⟩
  fin_cases s <;>
    simp [liftTimeRev, InfoGeometry.Physics.NeutronStabilizationPauliBridge.timeRev2, add_comm]

theorem liftTimeRev_complex_smul (n_orb : ℕ) (z : ℂ) (ψ : Nucleon1Space ℂ n_orb) :
    liftTimeRev n_orb (z • ψ) = star z • liftTimeRev n_orb ψ := by
  ext i
  rcases i with ⟨orb, s, iso⟩
  fin_cases s <;> simp [liftTimeRev,
    InfoGeometry.Physics.NeutronStabilizationPauliBridge.timeRev2]

theorem liftTimeRev_sq_eq_neg (n_orb : ℕ) (ψ : Nucleon1Space ℂ n_orb) :
    liftTimeRev n_orb (liftTimeRev n_orb ψ) = -ψ := by
  ext i
  rcases i with ⟨orb, s, iso⟩
  fin_cases s <;> simp [liftTimeRev,
    InfoGeometry.Physics.NeutronStabilizationPauliBridge.timeRev2]

/-- Time reversal (`T² = -1`) is distinct from every shell-model particle–hole involution
(`(2P - 1)² = +1`). -/
theorem liftTimeRev_ne_phRefInvolution {n_orb : ℕ} (hn : 0 < n_orb)
    (S_ref : Finset (Nucleon1Idx n_orb)) :
    liftTimeRev n_orb ≠ toEnd1 (phRefInvolution1 (K := ℂ) S_ref) := by
  intro h
  let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
  let ψ : Nucleon1Space ℂ n_orb := Pi.single idx0 1
  have h1 : liftTimeRev n_orb (liftTimeRev n_orb ψ) =
      toEnd1 (phRefInvolution1 (K := ℂ) S_ref)
        (toEnd1 (phRefInvolution1 (K := ℂ) S_ref) ψ) := by
    rw [h]
  rw [liftTimeRev_sq_eq_neg] at h1
  have hsq : toEnd1 (phRefInvolution1 (K := ℂ) S_ref)
      (toEnd1 (phRefInvolution1 (K := ℂ) S_ref) ψ) = ψ := by
    change (toEnd1 (phRefInvolution1 (K := ℂ) S_ref) *
      toEnd1 (phRefInvolution1 (K := ℂ) S_ref)) ψ = ψ
    rw [← map_mul, phRefInvolution1_sq, map_one, one_apply_eq_self]
  rw [hsq] at h1
  have h0 := congrFun h1 idx0
  simp only [Pi.neg_apply, ψ, Pi.single_eq_same] at h0
  norm_num at h0

/-- Spin-`1/2` time reversal and `SplitAtomParticleHole.particleHole` remain distinct. -/
theorem liftTimeRev_ne_splitAtomParticleHole :
    InfoGeometry.Physics.NeutronStabilizationPauliBridge.timeRev2 ≠
      InfoGeometry.Physics.SplitAtomParticleHole.particleHole :=
  InfoGeometry.Physics.NeutronStabilizationPauliBridge.timeRev2_ne_splitAtomParticleHole

-- 5.4 Isospin & Wigner SU(4)

/-- Fundamental `su(2)_T` isospin representation on `Nucleon1Space ℂ n_orb`. -/
private def isospinEnd {n_orb : ℕ} :
    Matrix (Fin 2) (Fin 2) ℂ →ₐ[ℂ] Module.End ℂ (Nucleon1Space ℂ n_orb) :=
  toEnd1.comp liftIsospinAlg

/-- Fundamental `su(2)_T` isospin representation on `Nucleon1Space ℂ n_orb`. -/
def isospinSU2Rep (n_orb : ℕ) :
    InfoGeometry.Physics.NuclearAngularMomentum.SU2Rep ℂ (Nucleon1Space ℂ n_orb) where
  J_zero := toEnd1 (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3)
  J_plus := toEnd1 (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus)
  J_minus := toEnd1 (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus)
  comm_zero_plus := by
    change isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 *
        isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus -
      isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus *
        isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 =
      isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus
    rw [← map_mul isospinEnd, ← map_mul isospinEnd, ← map_sub isospinEnd]
    exact congrArg (isospinEnd (n_orb := n_orb))
      InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_3_plus
  comm_zero_minus := by
    change isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 *
        isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus -
      isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus *
        isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3 =
      -isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus
    rw [← map_mul isospinEnd, ← map_mul isospinEnd, ← map_sub isospinEnd, ← map_neg isospinEnd]
    exact congrArg (isospinEnd (n_orb := n_orb))
      InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_3_minus
  comm_plus_minus := by
    change isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus *
        isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus -
      isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus *
        isospinEnd (n_orb := n_orb) InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinPlus =
      (2 : ℂ) • isospinEnd (n_orb := n_orb)
        InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin3
    rw [← map_mul isospinEnd, ← map_mul isospinEnd, ← map_sub isospinEnd, ← map_smul isospinEnd]
    exact congrArg (isospinEnd (n_orb := n_orb))
      InfoGeometry.Physics.NuclearWignerSupermultiplet.isospin_comm_plus_minus

/-- Spin–isospin tensor-product lift `S ⊗ T` on `Nucleon1Idx n_orb`. -/
def liftSpinIsospin {K : Type*} [CommRing K] {n_orb : ℕ}
    (S T : Matrix (Fin 2) (Fin 2) K) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) K :=
  liftSpinAlg S * liftIsospinAlg T

/-- Wigner `SU(4)` spin generator `S_a = (1/2) (σ_a ⊗ 1)` on `Nucleon1Idx n_orb`. -/
def wignerSU4Spin {n_orb : ℕ} (a : Fin 3) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  (1 / 2 : ℂ) • liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a)

/-- Wigner `SU(4)` isospin generator `T_b = (1/2) (1 ⊗ τ_b)` on `Nucleon1Idx n_orb`. -/
def wignerSU4Isospin {n_orb : ℕ} (b : Fin 3) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  (1 / 2 : ℂ) • liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)

/-- Wigner `SU(4)` Gamow–Teller generator `Y_{ab} = (1/2) (σ_a ⊗ τ_b)` on `Nucleon1Idx n_orb`. -/
def wignerSU4GamowTeller {n_orb : ℕ} (a b : Fin 3) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  (1 / 2 : ℂ) • liftSpinIsospin
    (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a)
    (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)

private theorem sigma_sq_one (a : Fin 3) :
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a = 1 := by
  fin_cases a
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1,
        Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2,
        Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3,
        Matrix.mul_apply, Fin.sum_univ_two]

private theorem sigma0_mul_sigma1 :
    InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 -
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 *
        InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 =
      (2 * Complex.I) • InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 2 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma1,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma2,
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma3,
      Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring

/-- Exact Wigner `SU(4)` quadratic Casimir `(15/4) • 1` on `Nucleon1Idx n_orb`. -/
theorem wignerSU4_casimir_nucleon1 (n_orb : ℕ) :
    (∑ a : Fin 3, wignerSU4Spin (n_orb := n_orb) a * wignerSU4Spin (n_orb := n_orb) a) +
      (∑ b : Fin 3, wignerSU4Isospin (n_orb := n_orb) b * wignerSU4Isospin (n_orb := n_orb) b) +
      (∑ a : Fin 3, ∑ b : Fin 3,
        wignerSU4GamowTeller (n_orb := n_orb) a b * wignerSU4GamowTeller (n_orb := n_orb) a b) =
      (15 / 4 : ℂ) • (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ) := by
  have hs (a : Fin 3) :
      wignerSU4Spin (n_orb := n_orb) a * wignerSU4Spin (n_orb := n_orb) a =
        (1 / 4 : ℂ) • (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ) := by
    unfold wignerSU4Spin
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, sigma_sq_one a, map_one]
    norm_num
  have ht (b : Fin 3) :
      wignerSU4Isospin (n_orb := n_orb) b * wignerSU4Isospin (n_orb := n_orb) b =
        (1 / 4 : ℂ) • (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ) := by
    unfold wignerSU4Isospin
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul, sigma_sq_one b, map_one]
    norm_num
  have hy (a b : Fin 3) :
      wignerSU4GamowTeller (n_orb := n_orb) a b * wignerSU4GamowTeller (n_orb := n_orb) a b =
        (1 / 4 : ℂ) • (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ) := by
    unfold wignerSU4GamowTeller liftSpinIsospin
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hmul :
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)) *
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)) = 1 := by
      calc
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)) *
          (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
            liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b))
            = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
                (liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b) *
                  liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a)) *
                liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b) := by
              noncomm_ring
        _ = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
                liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)) *
              liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b) := by
              rw [← liftSpinAlg_comm_liftIsospinAlg]
        _ = (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a) *
              liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma a)) *
            (liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b) *
              liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma b)) := by
              noncomm_ring
        _ = 1 := by
              rw [← map_mul, ← map_mul, sigma_sq_one a, sigma_sq_one b, map_one, map_one, mul_one]
    rw [hmul]
    norm_num
  simp only [hs, ht, hy, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← smul_assoc, ← add_smul]
  congr 1
  norm_num

/-- Noncommutativity obstruction on `Nucleon1Idx n_orb`: the Gamow–Teller commutator
`[Y_{0,0}, Y_{1,0}] = i S₂` generates spin from mixed spin–isospin transitions. -/
theorem wignerSU4_gt_obstruction (n_orb : ℕ) :
    wignerSU4GamowTeller (n_orb := n_orb) 0 0 * wignerSU4GamowTeller (n_orb := n_orb) 1 0 -
      wignerSU4GamowTeller (n_orb := n_orb) 1 0 * wignerSU4GamowTeller (n_orb := n_orb) 0 0 =
      Complex.I • wignerSU4Spin (n_orb := n_orb) 2 := by
  unfold wignerSU4GamowTeller wignerSU4Spin liftSpinIsospin
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  have hs0 : InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 *
      InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 = 1 := sigma_sq_one 0
  have hL :
      (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) =
      liftSpinAlg (n_orb := n_orb)
        (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 *
          InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) := by
    calc
      (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0))
          = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
              (liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
                liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1)) *
              liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) := by
            noncomm_ring
      _ = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
            (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
              liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
            liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) := by
            rw [← liftSpinAlg_comm_liftIsospinAlg]
      _ = (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
            liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1)) *
          (liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
            liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) := by
            noncomm_ring
      _ = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0 *
            InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) := by
            rw [← map_mul, ← map_mul, hs0, map_one, mul_one]
  have hR :
      (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) =
      liftSpinAlg (n_orb := n_orb)
        (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 *
          InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) := by
    calc
      (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
        (liftSpinAlg (n_orb := n_orb) (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
          liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0))
          = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
              (liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
                liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
              liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) := by
            noncomm_ring
      _ = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
            (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
              liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
            liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) := by
            rw [← liftSpinAlg_comm_liftIsospinAlg]
      _ = (liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1) *
            liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) *
          (liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) *
            liftIsospinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0)) := by
            noncomm_ring
      _ = liftSpinAlg (InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 1 *
            InfoGeometry.Twistor.TwistedGeometriesSU2SpinorBridge.sigma 0) := by
            rw [← map_mul, ← map_mul, hs0, map_one, mul_one]
  rw [hL, hR, ← smul_sub, smul_smul, ← map_sub liftSpinAlg, sigma0_mul_sigma1,
    map_smul liftSpinAlg, smul_smul, smul_smul]
  congr 1
  ring

/-- Separation of spin and isospin representations on `Nucleon1Space ℂ n_orb` (`n_orb > 0`):
`spinSU2Rep` commutes with `isospinSU2Rep`, whereas `spinSU2Rep.J_plus` does not commute
with `spinSU2Rep.J_minus`, hence `spinSU2Rep n_orb ≠ isospinSU2Rep n_orb`. -/
theorem spinSU2Rep_ne_isospinSU2Rep {n_orb : ℕ} (hn : 0 < n_orb) :
    (spinSU2Rep n_orb).J_plus * (isospinSU2Rep n_orb).J_minus =
        (isospinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus ∧
      (spinSU2Rep n_orb).J_plus * (spinSU2Rep n_orb).J_minus ≠
        (spinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus ∧
      spinSU2Rep n_orb ≠ isospinSU2Rep n_orb := by
  have hcomm : (spinSU2Rep n_orb).J_plus * (isospinSU2Rep n_orb).J_minus =
      (isospinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus := by
    change toEnd1 (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_plus) *
        toEnd1 (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus) =
      toEnd1 (liftIsospinAlg InfoGeometry.Physics.NuclearWignerSupermultiplet.isospinMinus) *
        toEnd1 (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_plus)
    rw [← map_mul, ← map_mul, liftSpinAlg_comm_liftIsospinAlg]
  have hnoncomm : (spinSU2Rep n_orb).J_plus * (spinSU2Rep n_orb).J_minus ≠
      (spinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus := by
    intro h
    have h1 : (spinSU2Rep n_orb).J_plus * (spinSU2Rep n_orb).J_minus -
        (spinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus = 0 := sub_eq_zero.mpr h
    rw [(spinSU2Rep n_orb).comm_plus_minus] at h1
    let idx0 : Nucleon1Idx n_orb := (⟨0, hn⟩, 0, 0)
    have hv := LinearMap.congr_fun h1 (Pi.single idx0 (1 : ℂ))
    have hval := congrFun hv idx0
    simp only [spinSU2Rep, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at hval
    have h0 : toEnd1 (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_zero)
        (Pi.single idx0 (1 : ℂ)) idx0 = (1 / 2 : ℂ) := by
      change (Matrix.toLin' (liftSpinAlg InfoGeometry.Algebra.FiniteSpin.J_zero)
        (Pi.single idx0 (1 : ℂ))) idx0 = (1 / 2 : ℂ)
      rw [Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [Finset.sum_eq_single idx0]
      · simp [idx0, InfoGeometry.Algebra.FiniteSpin.J_zero]
      · intro x _ hx
        simp [hx]
      · intro hmem
        exact (hmem (Finset.mem_univ _)).elim
    rw [h0] at hval
    norm_num at hval
  have hne : spinSU2Rep n_orb ≠ isospinSU2Rep n_orb := by
    intro heq
    apply hnoncomm
    calc
      (spinSU2Rep n_orb).J_plus * (spinSU2Rep n_orb).J_minus
          = (spinSU2Rep n_orb).J_plus * (isospinSU2Rep n_orb).J_minus := by rw [heq]
      _ = (isospinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus := hcomm
      _ = (spinSU2Rep n_orb).J_minus * (spinSU2Rep n_orb).J_plus := by rw [heq]
  exact ⟨hcomm, hnoncomm, hne⟩

-- 5.5 Weyl / Wigner–Eckart / Heisenberg

/-- Equivalence `ZMod n_orb ≃ Fin n_orb` for nonzero orbital count `n_orb`. -/
def zmodToFin (n_orb : ℕ) [NeZero n_orb] : ZMod n_orb ≃ Fin n_orb :=
  (ZMod.finEquiv n_orb).toEquiv.symm

/-- Reindex a `ZMod n_orb` matrix to `Fin n_orb` as a `ℂ`-algebra isomorphism. -/
def reindexZModMat {n_orb : ℕ} [NeZero n_orb] :
    Matrix (ZMod n_orb) (ZMod n_orb) ℂ ≃ₐ[ℂ] Matrix (Fin n_orb) (Fin n_orb) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (zmodToFin n_orb)

/-- Weyl displacement operator on the orbital factor lifted to `Nucleon1Idx n_orb`. -/
def weylOrbitalDisp {n_orb : ℕ} [NeZero n_orb]
    (shift clock : Matrix (ZMod n_orb) (ZMod n_orb) ℂ) (a b : ℕ) :
    Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  liftOrbitalAlg (reindexZModMat (InfoGeometry.Weyl.weylD shift clock a b))

theorem weylOrbitalDisp_mul {n_orb : ℕ} [NeZero n_orb]
    (shift clock : Matrix (ZMod n_orb) (ZMod n_orb) ℂ) (ω : ℂ)
    (hZX : clock * shift = ω • (shift * clock)) (a b c d : ℕ) :
    weylOrbitalDisp shift clock a b * weylOrbitalDisp shift clock c d =
      (ω ^ (b * c)) • weylOrbitalDisp shift clock (a + c) (b + d) := by
  unfold weylOrbitalDisp
  rw [← map_mul, ← map_mul, InfoGeometry.Weyl.weylD_mul shift clock ω hZX a b c d,
    map_smul, map_smul]

theorem weylOrbitalDisp_comm {n_orb : ℕ} [NeZero n_orb]
    (shift clock : Matrix (ZMod n_orb) (ZMod n_orb) ℂ) (ω : ℂ)
    (hZX : clock * shift = ω • (shift * clock)) (a b c d : ℕ) :
    (ω ^ (a * d)) • (weylOrbitalDisp shift clock a b * weylOrbitalDisp shift clock c d) =
      (ω ^ (b * c)) • (weylOrbitalDisp shift clock c d * weylOrbitalDisp shift clock a b) := by
  unfold weylOrbitalDisp
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, ← map_smul, ← map_smul, ← map_smul, ← map_smul,
    InfoGeometry.Weyl.weylD_comm shift clock ω hZX a b c d]

/-- Finite Heisenberg group representation on the orbital factor lifted to `Nucleon1Idx n_orb`. -/
def heisenbergOrbitalRep (n_orb : ℕ) [NeZero n_orb]
    {ω : ℂ} (hω : IsPrimitiveRoot ω n_orb) :
    InfoGeometry.Algebraic.FiniteHeisenbergRepresentation.Heis n_orb →*
      Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ :=
  (liftOrbitalAlg (K := ℂ) (n_orb := n_orb)).toMonoidHom.comp
    ((reindexZModMat (n_orb := n_orb)).toAlgHom.toMonoidHom.comp
      (InfoGeometry.Algebraic.FiniteHeisenbergRepresentation.repHom hω))

/-- Heisenberg group elements represent invertible displacements (`g * g⁻¹ = 1`, hence
`rep(g) * rep(g) ≠ 0`), contrasting with nilpotent fermionic CAR operators `aᵢ² = 0`. -/
theorem heisenberg_ne_fermionicCAR (n_orb : ℕ) [NeZero n_orb]
    {ω : ℂ} (hω : IsPrimitiveRoot ω n_orb)
    (g h : InfoGeometry.Algebraic.FiniteHeisenbergRepresentation.Heis n_orb)
    (i : Nucleon1Idx n_orb) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, g.x * h.z - h.x * g.z⟩ ∧
      heisenbergOrbitalRep n_orb hω g * heisenbergOrbitalRep n_orb hω g ≠ 0 ∧
      (fockRealCAR n_orb).a i * (fockRealCAR n_orb).a i = 0 := by
  refine ⟨InfoGeometry.Algebraic.FiniteHeisenbergRepresentation.Heis.commutator_eq g h, ?_, ?_⟩
  · intro hzero
    set A := heisenbergOrbitalRep n_orb hω g
    set B := heisenbergOrbitalRep n_orb hω g⁻¹
    have hinv : A * B = 1 := by
      dsimp [A, B]
      rw [← map_mul, mul_inv_cancel, map_one]
    have hA : A = 0 := by
      calc
        A = A * (A * B) := by rw [hinv, mul_one]
        _ = (A * A) * B := (mul_assoc A A B).symm
        _ = 0 := by rw [hzero, zero_mul]
    have h1 : (1 : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ) = 0 := by
      rw [← hinv, hA, zero_mul]
    have h00 := congrArg (fun M : Matrix (Nucleon1Idx n_orb) (Nucleon1Idx n_orb) ℂ =>
      M (0, 0, 0) (0, 0, 0)) h1
    norm_num at h00
  · exact (fockRealCAR n_orb).a_sq i

/-- Rank-1 spherical vector tensor operator on `Nucleon1Space ℂ n_orb` relative to `spinSU2Rep`. -/
def spinVectorTensor1 (n_orb : ℕ) :
    InfoGeometry.Physics.NuclearAngularMomentum.SphericalTensorOperator
      (spinSU2Rep n_orb) 1
      (InfoGeometry.Physics.NuclearAngularMomentum.racahPlus 1)
      (InfoGeometry.Physics.NuclearAngularMomentum.racahMinus 1) :=
  InfoGeometry.Physics.NuclearAngularMomentum.vectorTensorOperator (spinSU2Rep n_orb)

/-- Wigner–Eckart axial `K`-projection selection rule on `Nucleon1Space ℂ n_orb`. -/
theorem spinVectorTensor1_k_selection (n_orb : ℕ) (q : ℤ)
    (bra : Nucleon1Space ℂ n_orb →ₗ[ℂ] ℂ) (ket : Nucleon1Space ℂ n_orb)
    (twoKi twoKf : ℤ)
    (hket : (spinSU2Rep n_orb).J_zero ket = ((twoKi : ℂ) / 2) • ket)
    (hbra : ∀ v, bra ((spinSU2Rep n_orb).J_zero v) = ((twoKf : ℂ) / 2) * bra v)
    (hnonzero : bra ((spinVectorTensor1 n_orb).comp q ket) ≠ 0) :
    twoKf = twoKi + 2 * q ∧ |q| ≤ (1 : ℤ) ∧ |twoKf - twoKi| ≤ 2 := by
  simpa using InfoGeometry.Physics.NuclearAngularMomentum.k_projection_selection_rule
    (spinVectorTensor1 n_orb) q bra ket twoKi twoKf hket hbra hnonzero

#print axioms finiteParticleSector_finrank
#print axioms liftOrbitalAlg_comm_liftSpinAlg
#print axioms liftOrbitalAlg_comm_liftIsospinAlg
#print axioms liftSpinAlg_comm_liftIsospinAlg
#print axioms fockDerivLift_comm
#print axioms fockGroupLift_conj_fockDerivLift
#print axioms fockNumberOp_prod_ι
#print axioms fockDerivLift_mem_exteriorPower
#print axioms phRefTransform_involutive
#print axioms phRefTransform_ref_nontrivial
#print axioms spinDoubleCover_kernel_pair
#print axioms liftTimeRev_ne_phRefInvolution
#print axioms wignerSU4_casimir_nucleon1
#print axioms spinSU2Rep_ne_isospinSU2Rep
#print axioms heisenberg_ne_fermionicCAR
#print axioms spinVectorTensor1_k_selection

end DistinctRepresentations

end

end InfoGeometry.Nuclear.ManyNucleonFockAlgebra
