/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Algebraic.DrazinMoorePenrosePartitionBridge
import InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
import InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge
import InfoGeometry.Twistor.TwistorKinematicTensor
import InfoGeometry.Twistor.TwistorConstituentKinematics
import InfoGeometry.Twistor.TwoTwistorGramMass
import InfoGeometry.Twistor.InfinityTwistor
import InfoGeometry.Orthogonal.O55RelativisticSpinCliffordBridge
import InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
import InfoGeometry.Canonical.Cl55InfinityWittBoundary

set_option autoImplicit false

/-!
# Relativistic Bakamjian–Thomas Twistor Lift & $\mathfrak{su}(2,2) \hookrightarrow \mathrm{Cl}(5,5) \cong M_{32}(\mathbb{R})$

This module constructs the honest relativistic lift from a two-twistor frame
`Z : TwoTwistorGramMass.PairFrame` (`Fin 2 → Twistor4`) into the Bakamjian–Thomas
Poincaré algebra `CovariantSouriauBakamjianThomasBridge.BakamjianThomasAlgebra` on
the infinite-dimensional smooth carrier `SmoothRHBWavefunction` (`C^∞(ℝ³_P, ℂ⁴_RHB)`),
connects it to the Lorentz-invariant Souriau coadjoint pairing `⟨ζ, Q⟩` and Massieu
free energy, and embeds conformal symmetry `su(2,2) ≃ so(2,4) ⊂ so(5,5) ≃ spin(5,5)`
faithfully as a real Lie algebra homomorphism `su22Lie →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ`
inside `Cl(5,5) ≅ M₃₂(ℝ)` alongside the index-2 nilpotent infinity generator
`cl55EquivMat32 infinityClifford55`.
-/

noncomputable section

namespace InfoGeometry.Synthesis.BakamjianThomasTwistorLift

open scoped BigOperators Matrix
open InfoGeometry.Twistor.PenroseIncidence
open InfoGeometry.Twistor.TwistorKinematicTensor
open InfoGeometry.Twistor.TwistorConstituentKinematics
open InfoGeometry.Twistor.TwoTwistorGramMass
open InfoGeometry.Synthesis.ErlangenNuclearSpacetimeBridge
open InfoGeometry.Synthesis.GoldstoneThoulessValatinBakamjianBridge
open InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge
open InfoGeometry.Orthogonal.O55RelativisticSubalgebras
open InfoGeometry.Orthogonal.O55RelativisticSpinCliffordBridge
open InfoGeometry.Lie.Pin55NondegenerateKreinBridge
open InfoGeometry.Clifford.Cl55Matrix32SpinLieEquiv
open InfoGeometry.Clifford.Clifford55
open InfoGeometry.Canonical.Cl55InfinityWittBoundary
open InfoGeometry.Canonical.Drazin
open InfoGeometry.Canonical.SouriauLipschitzKosmannBKM

/-! ## Section 1: Twistor-to-`(M_inv, P^μ)` Extraction -/

/-- Squared invariant rest mass of a two-twistor system, extracted from the lower-spinor
    determinant `pairMassSq (Z 0) (Z 1) = ‖I_{αβ} Z₁^α Z₂^β‖²`. -/
def twistorRestMassSq (Z : PairFrame) : ℝ :=
  pairMassSq (Z 0) (Z 1)

theorem twistorRestMassSq_eq_infinity_normSq (Z : PairFrame) :
    twistorRestMassSq Z =
      Complex.normSq (InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1)) := by
  simp [twistorRestMassSq, pairMassSq, spinorMinor,
    InfoGeometry.Twistor.InfinityTwistor.infinityTwistor]

/-- Invariant rest mass `M_inv = √(twistorRestMassSq Z) ≥ 0`. -/
def twistorRestMass (Z : PairFrame) : ℝ :=
  Real.sqrt (twistorRestMassSq Z)

theorem twistorRestMass_nonneg (Z : PairFrame) : 0 ≤ twistorRestMass Z :=
  Real.sqrt_nonneg _

theorem twistorRestMass_pos (Z : PairFrame)
    (hZ : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1) ≠ 0) :
    0 < twistorRestMass Z := by
  rw [twistorRestMass, twistorRestMassSq_eq_infinity_normSq]
  exact Real.sqrt_pos.mpr (Complex.normSq_pos.mpr hZ)

theorem twistorRestMass_sq (Z : PairFrame) :
    twistorRestMass Z ^ 2 = twistorRestMassSq Z :=
  Real.sq_sqrt (pairMassSq_nonneg (Z 0) (Z 1))

/-- Total Hermitian momentum dyad sum `H = momentum (Z 0) + momentum (Z 1)`. -/
def twistorMomentumMatrix (Z : PairFrame) : ComplexSpacetime :=
  momentum (Z 0) + momentum (Z 1)

/-- Total 4-momentum `P^μ` extracted in Pauli coordinates from the Hermitian momentum dyad
    sum `H = momentum (Z 0) + momentum (Z 1)`. -/
def twistorTotalMomentum4 (Z : PairFrame) : Fin 4 → ℝ :=
  let H := twistorMomentumMatrix Z
  ![(H 0 0 + H 1 1).re / 2,
    (H 0 1 + H 1 0).re / 2,
    (H 1 0 - H 0 1).im / 2,
    (H 0 0 - H 1 1).re / 2]

/-- **Twistor 4-Momentum Norm-Squared & Future-Directedness**:
    `minkDot P P = (H.det).re = twistorRestMassSq Z = ‖I(Z₀, Z₁)‖²` and `0 ≤ P⁰`. -/
theorem twistorTotalMomentum4_normSq (Z : PairFrame) :
    let H := momentum (Z 0) + momentum (Z 1)
    let P := twistorTotalMomentum4 Z
    minkDot P P = (H.det).re ∧
    minkDot P P = twistorRestMassSq Z ∧
    minkDot P P =
      Complex.normSq (InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1)) ∧
    0 ≤ P 0 := by
  intro H P
  have hH_eq : twistorMomentumMatrix Z = H := rfl
  have hH : Hᴴ = H := by
    dsimp [H]
    rw [Matrix.conjTranspose_add, momentum_hermitian, momentum_hermitian]
  have h00_im : (H 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 0) 0)
    simp [Matrix.conjTranspose_apply] at h
    linarith
  have h11_im : (H 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun hH 1) 1)
    simp [Matrix.conjTranspose_apply] at h
    linarith
  have h10 : H 1 0 = star (H 0 1) := by
    have h := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hdet : (H.det).re = (H 0 0).re * (H 1 1).re -
      ((H 0 1).re * (H 0 1).re + (H 0 1).im * (H 0 1).im) := by
    rw [Matrix.det_fin_two, h10]
    simp [Complex.sub_re, Complex.mul_re, h00_im, h11_im]
  have hmink : minkDot P P = (H.det).re := by
    rw [hdet]
    dsimp [P, twistorTotalMomentum4, minkDot]
    rw [hH_eq, h10]
    simp only [Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  have hmass : (H.det).re = twistorRestMassSq Z := by
    have hdetC := pairMomentum_determinant (Z 0) (Z 1)
    have hdetR := congrArg Complex.re hdetC
    simpa [H, twistorRestMassSq] using hdetR
  have hc : ∀ z : ℂ, 0 ≤ (star z * z).re := fun z => by
    have h1 : (star z * z).re = z.re * z.re + z.im * z.im := by
      simp
    rw [h1]
    exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have h0_nn : 0 ≤ P 0 := by
    change 0 ≤ ((twistorMomentumMatrix Z 0 0 + twistorMomentumMatrix Z 1 1).re) / 2
    dsimp [twistorMomentumMatrix, momentum]
    simp only [Matrix.vecMulVec_apply, Pi.star_apply]
    have ha0 := hc ((Z 0).2 0)
    have ha1 := hc ((Z 0).2 1)
    have hb0 := hc ((Z 1).2 0)
    have hb1 := hc ((Z 1).2 1)
    linarith
  refine ⟨hmink, hmink.trans hmass, (hmink.trans hmass).trans (twistorRestMassSq_eq_infinity_normSq Z),
    h0_nn⟩

/-! ## Section 2: Bakamjian–Thomas Lift on `SmoothRHBWavefunction` -/

/-- Honest relativistic Bakamjian–Thomas generator package on `SmoothRHBWavefunction`
    with invariant mass `twistorRestMass Z > 0`, reusing `smoothBakamjianThomasAlgebra`. -/
def twistorLiftedBakamjianThomas (Z : PairFrame)
    (hZ : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1) ≠ 0) :
    BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction) :=
  smoothBakamjianThomasAlgebra (twistorRestMass Z) (twistorRestMass Z)
    (twistorRestMass_pos Z hZ) (twistorRestMass_pos Z hZ)

/-- The twistor-lifted Bakamjian–Thomas algebra satisfies full `iso(3,1)` closure,
    identifies `M_inv = twistorRestMass Z • 1`, and satisfies exact Casimirs
    `P² = M_inv²`, `W · P = 0`, and `W² = -M_inv² J²`. -/
theorem twistorLiftedBT_casimirs (Z : PairFrame)
    (hZ : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1) ≠ 0) :
    let bt := twistorLiftedBakamjianThomas Z hZ
    bt.M_inv = (twistorRestMass Z : ℝ) • (1 : Module.End ℂ SmoothRHBWavefunction) ∧
    (bt.P0 * bt.P0 - (bt.P 0 * bt.P 0 + bt.P 1 * bt.P 1 + bt.P 2 * bt.P 2) =
        bt.M_inv * bt.M_inv ∧
      bt.W0 * bt.P0 - bt.W1 * bt.P 0 - bt.W2 * bt.P 1 - bt.W3 * bt.P 2 = 0 ∧
      bt.W0 * bt.W0 - (bt.W1 * bt.W1 + bt.W2 * bt.W2 + bt.W3 * bt.W3) =
        -(bt.M_inv * bt.M_inv * (bt.J 0 * bt.J 0 + bt.J 1 * bt.J 1 + bt.J 2 * bt.J 2))) ∧
    ((∀ i, bt.P0 * bt.P i - bt.P i * bt.P0 = 0) ∧
      (∀ i j, bt.P i * bt.P j - bt.P j * bt.P i = 0) ∧
      (bt.totalJ 0 * bt.totalJ 1 - bt.totalJ 1 * bt.totalJ 0 = Complex.I • bt.totalJ 2) ∧
      (bt.totalJ 1 * bt.totalJ 2 - bt.totalJ 2 * bt.totalJ 1 = Complex.I • bt.totalJ 0) ∧
      (bt.totalJ 2 * bt.totalJ 0 - bt.totalJ 0 * bt.totalJ 2 = Complex.I • bt.totalJ 1) ∧
      (∀ i, bt.totalJ i * bt.P0 - bt.P0 * bt.totalJ i = 0) ∧
      (bt.totalJ 0 * bt.P 1 - bt.P 1 * bt.totalJ 0 = Complex.I • bt.P 2) ∧
      (bt.totalJ 1 * bt.P 2 - bt.P 2 * bt.totalJ 1 = Complex.I • bt.P 0) ∧
      (bt.totalJ 2 * bt.P 0 - bt.P 0 * bt.totalJ 2 = Complex.I • bt.P 1) ∧
      (∀ i, bt.btBoost i * bt.P0 - bt.P0 * bt.btBoost i = Complex.I • bt.P i) ∧
      (∀ i j, bt.btBoost i * bt.P j - bt.P j * bt.btBoost i =
        if i = j then Complex.I • bt.P0 else 0) ∧
      (bt.totalJ 0 * bt.btBoost 1 - bt.btBoost 1 * bt.totalJ 0 = Complex.I • bt.btBoost 2) ∧
      (bt.totalJ 1 * bt.btBoost 2 - bt.btBoost 2 * bt.totalJ 1 = Complex.I • bt.btBoost 0) ∧
      (bt.totalJ 2 * bt.btBoost 0 - bt.btBoost 0 * bt.totalJ 2 = Complex.I • bt.btBoost 1) ∧
      (bt.btBoost 0 * bt.btBoost 1 - bt.btBoost 1 * bt.btBoost 0 = -(Complex.I • bt.totalJ 2)) ∧
      (bt.btBoost 1 * bt.btBoost 2 - bt.btBoost 2 * bt.btBoost 1 = -(Complex.I • bt.totalJ 0)) ∧
      (bt.btBoost 2 * bt.btBoost 0 - bt.btBoost 0 * bt.btBoost 2 = -(Complex.I • bt.totalJ 1))) := by
  intro bt
  have hMinv : bt.M_inv = (twistorRestMass Z : ℝ) • (1 : Module.End ℂ SmoothRHBWavefunction) := by
    ext ψ q a
    dsimp [bt, twistorLiftedBakamjianThomas, smoothBakamjianThomasAlgebra, smoothDiagOp, rhbMassVec]
    fin_cases a <;> rfl
  exact ⟨hMinv, bt.bakamjianThomas_casimirs, bt.bakamjianThomas_poincare_algebra⟩

/-- Connects `twistorRestMass Z` and `twistorTotalMomentum4 Z` to both the c-number
    Bakamjian–Thomas Casimir theorems (`bakamjianThomas_covariant_casimirs`) and the
    Erlangen Pauli–Lubanski dispersion bridge (`bakamjianThomas_erlangen_pauliLubanski_bridge`). -/
theorem btCasimir_from_twistorPair (Z : PairFrame)
    (hZ : InfoGeometry.Twistor.InfinityTwistor.infinityTwistor (Z 0) (Z 1) ≠ 0)
    (x Jval : Fin 3 → ℝ) :
    let m := twistorRestMass Z
    let P4 := twistorTotalMomentum4 Z
    let p : Fin 3 → ℝ := ![P4 1, P4 2, P4 3]
    P4 0 ^ 2 - btMomentumSquared p = m ^ 2 ∧
    (btEnergy m p ^ 2 - btMomentumSquared p = m ^ 2 ∧
      btPauliLubanskiTime p Jval * btEnergy m p -
        (∑ i : Fin 3, btPauliLubanskiSpace m p Jval i * p i) = 0 ∧
      btPauliLubanskiTime p Jval ^ 2 -
        (∑ i : Fin 3, (btPauliLubanskiSpace m p Jval i) ^ 2) =
          -(m ^ 2 * btSpinSquared Jval)) ∧
    (let L : Fin 3 → ℝ :=
      ![x 1 * p 2 - x 2 * p 1, x 2 * p 0 - x 0 * p 2, x 0 * p 1 - x 1 * p 0]
    let Jtot : Fin 3 → ℝ := fun i => L i + Jval i
    let pCrossJ : Fin 3 → ℝ :=
      ![p 1 * Jval 2 - p 2 * Jval 1, p 2 * Jval 0 - p 0 * Jval 2, p 0 * Jval 1 - p 1 * Jval 0]
    let Kbt : Fin 3 → ℝ := fun i => Real.sqrt (m ^ 2 + dot3 p p) * x i + pCrossJ i / (m + Real.sqrt (m ^ 2 + dot3 p p))
    let W := pauliLubanski Jtot (fun i => -Kbt i) ![Real.sqrt (m ^ 2 + dot3 p p), p 0, p 1, p 2]
    minkDot W ![Real.sqrt (m ^ 2 + dot3 p p), p 0, p 1, p 2] = 0 ∧
    minkDot W W = -(m ^ 2 * dot3 Jval Jval)) := by
  intro m P4 p
  have hm_pos : 0 < m := twistorRestMass_pos Z hZ
  have hnorm := twistorTotalMomentum4_normSq Z
  have hmink_eq : minkDot P4 P4 = m ^ 2 := by
    rw [hnorm.2.1, ← twistorRestMass_sq Z]
  have hshell : P4 0 ^ 2 - btMomentumSquared p = m ^ 2 := by
    have h1 : P4 0 ^ 2 - btMomentumSquared p = minkDot P4 P4 := by
      dsimp [btMomentumSquared, minkDot, p]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    exact h1.trans hmink_eq
  have hcov := bakamjianThomas_covariant_casimirs m hm_pos p Jval
  have herl := bakamjianThomas_erlangen_pauliLubanski_bridge m hm_pos p x Jval
  exact ⟨hshell, hcov, herl.2.2.1, herl.2.2.2.1⟩

/-! ## Section 3: Souriau Coadjoint Orbit `⟨ζ, Q⟩` -/

/-- Poincaré momentum/angular-momentum charge built from the twistor total 4-momentum
    `twistorTotalMomentum4 Z` and total angular momentum / boost `(L + J_spin, -K_bt)`. -/
def twistorLiftedPoincareCharge (Z : PairFrame) (L J_spin K_bt : Fin 3 → ℝ) : PoincareCharge where
  P := twistorTotalMomentum4 Z
  M := lorentzBivectorOfJK (fun i => L i + J_spin i) (fun i => -K_bt i)
  M_antisymm := lorentzBivectorOfJK_antisymm _ _

/-- Lorentz invariance of the covariant `iso(3,1)` Souriau pairing for `twistorLiftedPoincareCharge`. -/
theorem twistorLifted_souriau_lorentz_invariant
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsLorentzMatrix Λ)
    (ζ : PoincareThermalElement) (Z : PairFrame) (L J_spin K_bt : Fin 3 → ℝ) :
    covariantSouriauPairing (lorentzTransformThermal Λ ζ)
        (lorentzTransformCharge Λ (twistorLiftedPoincareCharge Z L J_spin K_bt)) =
      covariantSouriauPairing ζ (twistorLiftedPoincareCharge Z L J_spin K_bt) :=
  covariantSouriauPairing_lorentz_invariant Λ hΛ ζ _

/-- In the rest frame (`P = (twistorRestMass Z, 0, 0, 0)`), the covariant nuclear Souriau
    pairing reduces to `(twistorRestMass Z - ω · (L + J_spin) - μp Z_num - μn N_num) / T`
    and satisfies the Lorentz-invariant Massieu free-energy identity. -/
theorem twistorLifted_souriau_rest_frame_and_massieu
    (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hΛ : IsLorentzMatrix Λ)
    (T S : ℝ) (hT : T ≠ 0) (Z : PairFrame)
    (μp μn Z_num N_num : ℝ) (ω L J_spin K_bt : Fin 3 → ℝ) :
    let ζ : PoincareThermalElement :=
      ⟨fourTempOfVelocity restVelocity T, restThermalVorticity T 0 ω,
        restThermalVorticity_antisymm T 0 ω⟩
    let Q : PoincareCharge :=
      ⟨![twistorRestMass Z, 0, 0, 0],
        lorentzBivectorOfJK (fun i => L i + J_spin i) (fun i => -K_bt i),
        lorentzBivectorOfJK_antisymm _ _⟩
    covariantNuclearSouriauPairing ζ Q (-μp / T) (-μn / T) Z_num N_num =
      (twistorRestMass Z - dot3 ω (fun i => L i + J_spin i) - μp * Z_num - μn * N_num) / T ∧
    T * (covariantNuclearSouriauPairing
        (lorentzTransformThermal Λ ζ) (lorentzTransformCharge Λ Q)
        (-μp / T) (-μn / T) Z_num N_num - S) =
      twistorRestMass Z - T * S - dot3 ω (fun i => L i + J_spin i) - μp * Z_num - μn * N_num :=
  ⟨(covariantNuclearSouriauPairing_rest_eq_grand_potential
      T (twistorRestMass Z) 0 0 0 μp μn Z_num N_num ω
      (fun i => L i + J_spin i) (fun i => -K_bt i)).2,
   covariantNuclearSouriau_massieu_free_energy Λ hΛ T S hT (twistorRestMass Z)
      0 0 0 μp μn Z_num N_num ω (fun i => L i + J_spin i) (fun i => -K_bt i)⟩

/-! ## Section 4: Faithful Lie Algebra Embedding `su(2,2) →ₗ⁅ℝ⁆ M₃₂(ℝ)` inside `Cl(5,5)` -/

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- Faithful Lie algebra embedding `su22Lie →ₗ⁅ℝ⁆ so55KreinLieSubalgebra` via
    `su22EquivSo24` and `so24Subalgebra_le_so55`. -/
def su22ToSo55Krein : su22Lie →ₗ⁅ℝ⁆ so55KreinLieSubalgebra :=
  (LieSubalgebra.inclusion so24Subalgebra_le_so55).comp su22EquivSo24.toLieHom

/-- Faithful Lie algebra embedding `su22Lie →ₗ⁅ℝ⁆ BivectorLie Q55` via
    `spinLieEquivKrein.symm`. -/
def su22ToSpinLie : su22Lie →ₗ⁅ℝ⁆ BivectorLie Q55 :=
  spinLieEquivKrein.symm.toLieHom.comp su22ToSo55Krein

/-- Faithful real Lie algebra embedding `su22Lie →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ`
    inside `Cl(5,5) ≅ M₃₂(ℝ)`. -/
def su22ToMat32 : su22Lie →ₗ⁅ℝ⁆ Matrix (Fin 32) (Fin 32) ℝ :=
  spinLieToMat32.comp su22ToSpinLie

theorem su22ToSpinLie_injective : Function.Injective su22ToSpinLie :=
  spinLieEquivKrein.symm.injective.comp
    ((LieSubalgebra.inclusion_injective so24Subalgebra_le_so55).comp su22EquivSo24.injective)

theorem su22ToMat32_injective : Function.Injective su22ToMat32 :=
  spinLieToMat32_injective.comp su22ToSpinLie_injective

/-- The faithful Lie algebra image of `su(2,2)` inside `M₃₂(ℝ)` has exact dimension `15`. -/
theorem su22ToMat32_range_finrank :
    Module.finrank ℝ (LieHom.range su22ToMat32) = 15 := by
  have e : su22Lie ≃ₗ[ℝ] LieHom.range su22ToMat32 :=
    { toFun := fun x => ⟨su22ToMat32 x, x, rfl⟩
      invFun := fun y => Classical.choose y.2
      left_inv := fun x => su22ToMat32_injective (Classical.choose_spec (⟨x, rfl⟩ :
        su22ToMat32 x ∈ LieHom.range su22ToMat32))
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2)
      map_add' := fun x y => Subtype.ext (map_add su22ToMat32 x y)
      map_smul' := fun r x => Subtype.ext (map_smul su22ToMat32 r x) }
  rw [← e.finrank_eq, finrank_su22Lie]

/-- Inside the same `Cl(5,5) ≅ M₃₂(ℝ)` ambient algebra, the image of `infinityClifford55`
    is nonzero and index-2 nilpotent (`X² = 0 ∧ X ≠ 0`, `IsDrazinInverse X 0 2`). -/
theorem cl55_infinity_mat32_index2 :
    let I32 := cl55EquivMat32 infinityClifford55
    I32 * I32 = 0 ∧ I32 ≠ 0 ∧ IsDrazinInverse I32 0 2 := by
  intro I32
  have hsq : I32 * I32 = 0 := by
    dsimp [I32]
    rw [← map_mul, infinityClifford55_sq_zero, map_zero]
  have hne : I32 ≠ 0 := by
    intro h
    have hinf : infinityClifford55 = 0 :=
      cl55EquivMat32.injective (h.trans (map_zero cl55EquivMat32).symm)
    have hcar := infinity_origin_CAR_clifford
    rw [hinf, zero_mul, mul_zero, add_zero] at hcar
    exact zero_ne_one hcar
  refine ⟨hsq, hne, IsDrazinInverse.mk (by simp) (by simp) ?_⟩
  rw [show (2 + 1 : ℕ) = 3 by norm_num, pow_succ, pow_two, hsq]
  simp

/-! ## Section 5: Trap T16 Non-Commutativity Witnesses -/

/-- Trap T16 non-commutativity witness for `Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ`. -/
theorem su22_carrier_noncomm :
    ∃ A B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ, A * B ≠ B * A := by
  let A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks !![0, 1; 0, 0] 0 0 0
  let B : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ :=
    Matrix.fromBlocks !![0, 0; 1, 0] 0 0 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 := congrFun (congrFun h (Sum.inl 0)) (Sum.inl 0)
  simp [A, B, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Trap T16 non-commutativity witness for `Matrix (Fin 32) (Fin 32) ℝ`. -/
theorem mat32_real_noncomm :
    ∃ A B : Matrix (Fin 32) (Fin 32) ℝ, A * B ≠ B * A :=
  ⟨cl55EquivMat32 (ι55 (e_pos 0)), cl55EquivMat32 (ι55 (e_pos 1)), mat32_noncomm_witness⟩

/-- Trap T16 non-commutativity witness for `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem mat4_real_noncomm :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A :=
  ⟨InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge.mat4E01,
   InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge.mat4E10,
   InfoGeometry.Synthesis.CovariantSouriauBakamjianThomasBridge.mat4R_noncomm_witness⟩

/-- Trap T16 non-commutativity witness for `Module.End ℂ SmoothRHBWavefunction`. -/
theorem smoothRHB_end_noncomm :
    ∃ A B : Module.End ℂ SmoothRHBWavefunction, A * B ≠ B * A :=
  ⟨(default : BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction)).X 0,
   (default : BakamjianThomasAlgebra (Module.End ℂ SmoothRHBWavefunction)).P 0,
   smooth_XP_noncomm_witness⟩

#print axioms twistorRestMassSq_eq_infinity_normSq
#print axioms twistorRestMass_pos
#print axioms twistorTotalMomentum4_normSq
#print axioms twistorLiftedBakamjianThomas
#print axioms twistorLiftedBT_casimirs
#print axioms btCasimir_from_twistorPair
#print axioms twistorLifted_souriau_lorentz_invariant
#print axioms twistorLifted_souriau_rest_frame_and_massieu
#print axioms su22ToSpinLie
#print axioms su22ToMat32
#print axioms su22ToMat32_injective
#print axioms su22ToMat32_range_finrank
#print axioms cl55_infinity_mat32_index2
#print axioms su22_carrier_noncomm
#print axioms mat32_real_noncomm
#print axioms mat4_real_noncomm
#print axioms smoothRHB_end_noncomm

end InfoGeometry.Synthesis.BakamjianThomasTwistorLift

end noncomputable section
