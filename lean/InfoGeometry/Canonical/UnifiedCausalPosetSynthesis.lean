/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import InfoGeometry.Algebraic.CoadjointBivectorMetriplectic
import InfoGeometry.Algebraic.QLambdaTwistorZornBridge
import InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic
import InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube
import InfoGeometry.Algebraic.AtiyahDedekindSignatureCocycle
import InfoGeometry.Canonical.AtiyahDedekindFourierCocycle
import InfoGeometry.Algebraic.DedekindReciprocityAtiyahBridge
import InfoGeometry.Algebraic.StabilizerCodeNarainLattice
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.ModularForms.OperatorSiegelModularForms
import InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar
import InfoGeometry.Algebra.MoebiusDiagonalPolar
import InfoGeometry.Topology.WallpaperMoebiusKMS
import InfoGeometry.Categorical.ModularDoubledRealHopfTransport
import InfoGeometry.Categorical.SplitQuaternionDoubledHopf
import InfoGeometry.Twistor.CayleyPenroseUnitaryHopf
import InfoGeometry.Twistor.CayleyPenroseCompactification
import InfoGeometry.Algebra.SplitOctonionDerivationAutomorphism
import InfoGeometry.Algebra.SplitOctonionicJordanCayleyBoundary
import InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT
import InfoGeometry.Algebra.Clifford.HestenesBivectorSpinLift
import InfoGeometry.Canonical.HestenesLoxodromicRotor
import InfoGeometry.Algebra.IwasawaOperatorTwinLoxodromic
import InfoGeometry.Canonical.ParaKahlerDikinKMS
import InfoGeometry.Algebra.ChiralDoubledRealBlock

set_option autoImplicit false

/-!
# Unified 7-Tier Causal Poset Synthesis, Atiyah Coincidence, Narain II_{5,5}, OG(5,10)^+ BRST & Talmi–Moshinsky BCH–NS

Capstone synthesis formalizing the remaining components and wiring the 7-tier causal poset
across all 24 preexisting owner modules and the 5 new causal-poset modules:

1. **Atiyah (1987) Coincidence Bridge (E12):**
   Connects `AtiyahDedekind.meyerPhi`, `rademacherPsi`, explicit `rademacherPsiExplicit`,
   `shimizuForm`, elliptic/parabolic/hyperbolic evaluations, `AtiyahDedekindFourierCocycle`,
   and the exact `φ(A) = -(1/3) ψ(A)` coincidence confirming `+ realSign (c * (a + d))`.
2. **Narain `II_{n,n}` Lattice & `(5,5)` Worldsheet Uniqueness (`chunk_310` §§1, 4):**
   Data-only `NarainVec n` (`+ Inhabited`), T-duality twisted group-algebra cocycle
   isomorphism, bridge to `StabilizerCodeNarainLattice.SplitCharge` / `pauliTotalCommSign`,
   and `2n - 2^n + 2 + n(n - 1) = 0 ↔ n = 5` (`n ≥ 1`).
3. **`OG(5,10)^+` `SL(5)` (`1 ⊕ 10 ⊕ 5`) Pure-Spinor & Explicit 16×16 BRST (`chunk_310` §§2–3):**
   Data-only `Spinor16SL5 R` (`+ Inhabited`), 4×4 Pfaffian `pfVec`, open-Bruhat and global
   homogeneous pure-spinor equations, explicit 16×16 `gammaSL5Int` / `gammaSL5Mat` (with
   closed T16 non-commutativity witness), and `og510_explicit_brst_nilpotent` (`Q * Q + Q * Q = 0`).
4. **Talmi–Moshinsky, Index-3 Nilpotent BCH & Range-Projected Newton–Schulz (`chunk_313` §§1–3):**
   Zero-wrapper 2-body HO separation, exact index-3 nilpotent (`N³ = 0`) finite BCH / IMSRG
   conjugation, and range-projected Newton–Schulz hyperpower reusing
   `NewtonSchulzClineDrazinBridge.nsStep` / `nsIter`.
5. **Formal Acyclic 7-Tier Causal Poset (`CausalTierNode`):**
   `CausalTierNode` (`+ Inhabited`), `causalTier : CausalTierNode → Fin 7`, strict
   tier-increasing DAG `causalEdge`, `PartialOrder CausalTierNode`, acyclicity, and anchor
   theorems referencing all 24 preexisting owner modules + 5 new modules across Tiers 0–6.
-/

noncomputable section

namespace InfoGeometry.Canonical.UnifiedCausalPosetSynthesis

open scoped BigOperators Matrix
open InfoGeometry.Algebraic.BraidRademacherObstruction
open InfoGeometry.Algebraic.AtiyahDedekind
open InfoGeometry.Algebraic.DedekindReciprocityAtiyahBridge
open InfoGeometry.Canonical.AtiyahDedekindFourierCocycle
open InfoGeometry.Algebraic.Split
open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge

/-! ## Section 1: Atiyah (1987) Coincidence Bridge & E12 Sign Verification -/

section AtiyahCoincidenceBridge

/-- Explicit Rademacher class function `ψ(A)` from Atiyah (1987) Eq. (1.4):
`(a + d) / c - 12 * sgn(c) * s(a, |c|) - 3 * sgn(c * (a + d))` for `c ≠ 0`, and `a * b` for `c = 0`. -/
def rademacherPsiExplicit (A : SL2Z) : ℝ :=
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  if c = 0 then
    ((a * b : ℤ) : ℝ)
  else
    ((a + d : ℤ) : ℝ) / (c : ℝ) -
      12 * realSign c * dedekindSum a c.natAbs -
      3 * realSign (c * (a + d))

/-- Exact algebraic coincidence between Atiyah Eq. (1.4) `rademacherPsiExplicit` and
`AtiyahDedekind.rademacherPsi = -3 * meyerPhi` on all of `SL(2, ℤ)`. -/
theorem rademacherPsiExplicit_eq_rademacherPsi (A : SL2Z) :
    rademacherPsiExplicit A = rademacherPsi A := by
  dsimp only [rademacherPsiExplicit, rademacherPsi, meyerPhi]
  by_cases hc : A.1 1 0 = 0
  · simp only [hc, ↓reduceIte]
    ring
  · simp only [hc, ↓reduceIte]
    have hcR : (A.1 1 0 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc
    field_simp [hcR]
    ring

/-- **Atiyah (1987) Coincidence `φ(A) = -(1/3) ψ(A)` (Eq. 1.6):**
holds identically for all `A ∈ SL(2, ℤ)`, confirming the `+ realSign (c * (a + d))` sign. -/
theorem meyerPhi_eq_neg_one_third_rademacherPsiExplicit (A : SL2Z) :
    meyerPhi A = -(1 / 3 : ℝ) * rademacherPsiExplicit A := by
  rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi]
  ring

/-- Counter-model `meyerPhiWrongSign` reproducing the typographical minus sign
`- realSign (c * (a + d))` from Atiyah Eq. (6.17) p. 378 (`E12` audit). -/
def meyerPhiWrongSign (A : SL2Z) : ℝ :=
  let a := A.1 0 0
  let b := A.1 0 1
  let c := A.1 1 0
  let d := A.1 1 1
  if c = 0 then
    -((a * b : ℤ) : ℝ) / 3
  else
    -((a + d : ℤ) : ℝ) / (3 * (c : ℝ)) +
      4 * realSign c * dedekindSum a c.natAbs -
      realSign (c * (a + d))

/-- **E12 Sign Verification & Refutation:**
Flipping `+ realSign (c * (a + d))` to `-` breaks both `ψ = -3φ` on `S * T` and `witnessA`
and breaks the Meyer cocycle value `c(S, T) = +1` (producing `-1` instead). -/
theorem atiyah_6_17_sign_verification :
    rademacherPsiExplicit (S * T) = -3 * meyerPhi (S * T) ∧
      rademacherPsiExplicit witnessA = -3 * meyerPhi witnessA ∧
      meyerCocycle S T = 1 ∧
      rademacherPsiExplicit (S * T) ≠ -3 * meyerPhiWrongSign (S * T) ∧
      meyerPhiWrongSign (S * T) - meyerPhiWrongSign S - meyerPhiWrongSign T = -1 := by
  have hST_00 : (S * T).1 0 0 = 0 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hST_10 : (S * T).1 1 0 = 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hST_11 : (S * T).1 1 1 = 1 := by
    simp [Matrix.SpecialLinearGroup.coe_mul, S, T, Matrix.mul_apply, Fin.sum_univ_two]
  have hWrongST : meyerPhiWrongSign (S * T) = -4 / 3 := by
    dsimp only [meyerPhiWrongSign]
    rw [hST_00, hST_10, hST_11]
    norm_num [dedekindSum_one, realSign]
  have hWrongS : meyerPhiWrongSign S = 0 := by
    have ha : S.1 0 0 = 0 := rfl
    have hc : S.1 1 0 = 1 := rfl
    have hd : S.1 1 1 = 0 := rfl
    dsimp only [meyerPhiWrongSign]
    rw [ha, hc, hd]
    norm_num [dedekindSum_one, realSign]
  have hWrongT : meyerPhiWrongSign T = -1 / 3 := by
    have ha : T.1 0 0 = 1 := rfl
    have hb : T.1 0 1 = 1 := rfl
    have hc : T.1 1 0 = 0 := rfl
    dsimp only [meyerPhiWrongSign]
    rw [ha, hb, hc]
    norm_num
  have hPsiST : rademacherPsiExplicit (S * T) = -2 := by
    rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi, meyerPhi_ST]
    norm_num
  refine ⟨?_, ?_, meyerCocycle_S_T, ?_, ?_⟩
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi]
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi]
  · rw [hPsiST, hWrongST]
    norm_num
  · rw [hWrongST, hWrongS, hWrongT]
    norm_num

/-- Hyperbolic `SL(2, ℤ)` element `catMap211 = !![2, 1; 1, 1]` (`Tr = 3`, discriminant `5 > 0`). -/
def catMap211 : SL2Z :=
  Matrix.SpecialLinearGroup.mk !![2, 1; 1, 1] (by rw [Matrix.det_fin_two]; norm_num)

/-- Elliptic, parabolic, and hyperbolic Atiyah–Meyer–Rademacher–Shimizu evaluations:
1. Elliptic `S` (`Tr = 0`, `disc = -4 < 0`) and `E₃` (`Tr = -1`, `disc = -3 < 0`).
2. Parabolic `T^n` (`Tr = 2`, `disc = 0`, `ψ(T^n) = n`).
3. Hyperbolic `catMap211` (`Tr = 3`, `disc = 5 > 0`, `φ = 0`, `ψ = 0`), `witnessA` (`ψ = 1`),
   `witnessB` (`ψ = -1`), and Shimizu `SL(2, ℤ)` invariance + SU(1,1) Cayley coincidence. -/
theorem atiyah_elliptic_parabolic_hyperbolic_coincidence (n : ℤ) (Y X : ℤ) :
    (shimizuForm S 0 0 = 0 ∧ (S.1 0 0 + S.1 1 1) ^ 2 - 4 = -4 ∧
      meyerPhi S = 0 ∧ rademacherPsiExplicit S = 0) ∧
    ((E3.1 0 0 + E3.1 1 1) ^ 2 - 4 = -3 ∧
      meyerPhi E3 = -2 / 3 ∧ rademacherPsiExplicit E3 = 2) ∧
    ((T.1 0 0 + T.1 1 1) ^ 2 - 4 = 0 ∧
      meyerPhi (T ^ n) = -(n : ℝ) / 3 ∧ rademacherPsiExplicit (T ^ n) = (n : ℝ)) ∧
    ((catMap211.1 0 0 + catMap211.1 1 1) ^ 2 - 4 = 5 ∧
      meyerPhi catMap211 = 0 ∧ rademacherPsiExplicit catMap211 = 0 ∧
      rademacherPsiExplicit witnessA = 1 ∧ rademacherPsiExplicit witnessB = -1 ∧
      shimizuForm catMap211 (catMap211.1 0 0 * Y + catMap211.1 0 1 * X)
        (catMap211.1 1 0 * Y + catMap211.1 1 1 * X) = shimizuForm catMap211 Y X) ∧
    atiyahU1Cocycle (cayleySU11 S) (cayleySU11 T) =
      Complex.exp (2 * Real.pi * Complex.I * (meyerCocycle S T : ℂ)) := by
  have hCatPhi : meyerPhi catMap211 = 0 := by
    have ha : catMap211.1 0 0 = 2 := rfl
    have hc : catMap211.1 1 0 = 1 := rfl
    have hd : catMap211.1 1 1 = 1 := rfl
    dsimp only [meyerPhi]
    rw [ha, hc, hd]
    norm_num [dedekindSum_one, realSign]
  have hCatPsi : rademacherPsiExplicit catMap211 = 0 := by
    rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi, hCatPhi, mul_zero]
  refine ⟨⟨rfl, rfl, meyerPhi_S, ?_⟩, ⟨rfl, meyerPhi_E3, ?_⟩, ⟨rfl, meyerPhi_T_zpow n, ?_⟩,
    ⟨rfl, hCatPhi, hCatPsi, ?_, ?_, shimizuForm_invariant catMap211 Y X⟩,
    atiyahU1Cocycle_cayley_S_T_eq_exp_meyer⟩
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi_S]
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi_E3]
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi, meyerPhi_T_zpow]
    ring
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi_witnessA]
  · rw [rademacherPsiExplicit_eq_rademacherPsi, rademacherPsi_witnessB]

end AtiyahCoincidenceBridge

/-! ## Section 2: Narain `II_{n,n}` Lattice, T-Duality Cocycle & `(5,5)` Uniqueness -/

section NarainWeylHeisenberg

/-- Data-only integral momentum-winding lattice vector `(k, w) ∈ ℤ^n × ℤ^n` in `II_{n,n}`. -/
structure NarainVec (n : ℕ) where
  k : Fin n → ℤ
  w : Fin n → ℤ

instance (n : ℕ) : Inhabited (NarainVec n) :=
  ⟨⟨0, 0⟩⟩

/-- Constructive zero-dimensional `NarainVec` witness (Trap T17). -/
def zeroNarainVec0 : NarainVec 0 :=
  ⟨0, 0⟩

def narainAdd {n : ℕ} (α β : NarainVec n) : NarainVec n :=
  ⟨fun i => α.k i + β.k i, fun i => α.w i + β.w i⟩

def narainPairing {n : ℕ} (α β : NarainVec n) : ℤ :=
  ∑ i : Fin n, (α.k i * β.w i + α.w i * β.k i)

def narainTDuality {n : ℕ} (α : NarainVec n) : NarainVec n :=
  ⟨α.w, α.k⟩

def cocycleExponent {n : ℕ} (α β : NarainVec n) : ℤ :=
  ∑ i : Fin n, α.k i * β.w i

def signOfInt (R : Type*) [Ring R] (z : ℤ) : R :=
  if Even z then 1 else -1

def latticeCocycle (R : Type*) [Ring R] {n : ℕ} (α β : NarainVec n) : R :=
  signOfInt R (cocycleExponent α β)

/-- Quadratic refinement `σ(α) = (-1)^{∑ kᵢ wᵢ}` mediating the T-duality isomorphism. -/
def tDualityRefinement (R : Type*) [Ring R] {n : ℕ} (α : NarainVec n) : R :=
  signOfInt R (cocycleExponent α α)

theorem signOfInt_add (R : Type*) [Ring R] (a b : ℤ) :
    signOfInt R (a + b) = signOfInt R a * signOfInt R b := by
  unfold signOfInt
  by_cases ha : Even a <;> by_cases hb : Even b
  · have hab : Even (a + b) := Int.even_add.mpr (iff_of_true ha hb)
    simp [ha, hb, hab]
  · have hab : ¬ Even (a + b) := by
      rw [Int.even_add]
      exact fun h => hb (h.mp ha)
    simp [ha, hb, hab]
  · have hab : ¬ Even (a + b) := by
      rw [Int.even_add]
      exact fun h => ha (h.mpr hb)
    simp [ha, hb, hab]
  · have hab : Even (a + b) := Int.even_add.mpr (iff_of_false ha hb)
    simp [ha, hb, hab]

lemma signOfInt_sq (R : Type*) [Ring R] (a : ℤ) :
    signOfInt R a * signOfInt R a = 1 := by
  unfold signOfInt
  by_cases ha : Even a <;> simp [ha]

theorem narain_lattice_even {n : ℕ} (α : NarainVec n) :
    Even (narainPairing α α) := by
  refine ⟨∑ i : Fin n, α.k i * α.w i, ?_⟩
  dsimp [narainPairing]
  calc ∑ i : Fin n, (α.k i * α.w i + α.w i * α.k i)
      = ∑ i : Fin n, (α.k i * α.w i + α.k i * α.w i) := by
        apply Finset.sum_congr rfl; intro i _; ring
    _ = (∑ i : Fin n, α.k i * α.w i) + (∑ i : Fin n, α.k i * α.w i) :=
        Finset.sum_add_distrib

theorem narain_t_duality_invariant {n : ℕ} (α β : NarainVec n) :
    narainPairing (narainTDuality α) (narainTDuality β) = narainPairing α β := by
  dsimp [narainPairing, narainTDuality]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cocycleExponent_add_left {n : ℕ} (α β γ : NarainVec n) :
    cocycleExponent (narainAdd α β) γ = cocycleExponent α γ + cocycleExponent β γ := by
  dsimp [cocycleExponent, narainAdd]
  calc ∑ i : Fin n, (α.k i + β.k i) * γ.w i
      = ∑ i : Fin n, (α.k i * γ.w i + β.k i * γ.w i) := by
        apply Finset.sum_congr rfl; intro i _; ring
    _ = (∑ i : Fin n, α.k i * γ.w i) + (∑ i : Fin n, β.k i * γ.w i) :=
        Finset.sum_add_distrib

theorem cocycleExponent_add_right {n : ℕ} (α β γ : NarainVec n) :
    cocycleExponent α (narainAdd β γ) = cocycleExponent α β + cocycleExponent α γ := by
  dsimp [cocycleExponent, narainAdd]
  calc ∑ i : Fin n, α.k i * (β.w i + γ.w i)
      = ∑ i : Fin n, (α.k i * β.w i + α.k i * γ.w i) := by
        apply Finset.sum_congr rfl; intro i _; ring
    _ = (∑ i : Fin n, α.k i * β.w i) + (∑ i : Fin n, α.k i * γ.w i) :=
        Finset.sum_add_distrib

theorem weyl_heisenberg_lattice_cocycle_law (R : Type*) [Ring R] {n : ℕ}
    (α β γ : NarainVec n) :
    latticeCocycle R α β * latticeCocycle R (narainAdd α β) γ =
    latticeCocycle R α (narainAdd β γ) * latticeCocycle R β γ := by
  dsimp [latticeCocycle]
  rw [← signOfInt_add, ← signOfInt_add]
  rw [cocycleExponent_add_left, cocycleExponent_add_right]
  ring_nf

theorem weyl_heisenberg_lattice_commutator_sign (R : Type*) [Ring R] {n : ℕ}
    (α β : NarainVec n) :
    latticeCocycle R α β * latticeCocycle R β α = signOfInt R (narainPairing α β) := by
  dsimp [latticeCocycle]
  rw [← signOfInt_add]
  congr 1
  dsimp [cocycleExponent, narainPairing]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem narain_self_cocycle_even_sign (R : Type*) [Ring R] {n : ℕ} (α : NarainVec n) :
    latticeCocycle R α α * latticeCocycle R α α = 1 := by
  rw [weyl_heisenberg_lattice_commutator_sign]
  simp [signOfInt, narain_lattice_even α]

/-- Quadratic refinement coboundary law: `σ(α + β) = σ(α) σ(β) (-1)^{B(α, β)}`. -/
theorem tDualityRefinement_add (R : Type*) [Ring R] {n : ℕ} (α β : NarainVec n) :
    tDualityRefinement R (narainAdd α β) =
      tDualityRefinement R α * tDualityRefinement R β *
      signOfInt R (narainPairing α β) := by
  unfold tDualityRefinement
  have hexp : cocycleExponent (narainAdd α β) (narainAdd α β) =
      cocycleExponent α α + cocycleExponent β β + narainPairing α β := by
    rw [cocycleExponent_add_left, cocycleExponent_add_right, cocycleExponent_add_right]
    have hpair : cocycleExponent α β + cocycleExponent β α = narainPairing α β := by
      dsimp [cocycleExponent, narainPairing]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    linarith
  rw [hexp, signOfInt_add, signOfInt_add]

/-- **Exact T-Duality Twisted Group Algebra Isomorphism:**
`W(α) ↦ σ(α) W(T α)` is an exact ring isomorphism of the `II_{n,n}` Weyl–Heisenberg algebra:
`σ(α) σ(β) ε(T α, T β) = σ(α + β) ε(α, β)`. -/
theorem t_duality_cocycle_coboundary_iso (R : Type*) [CommRing R] {n : ℕ} (α β : NarainVec n) :
    tDualityRefinement R α * tDualityRefinement R β *
      latticeCocycle R (narainTDuality α) (narainTDuality β) =
    tDualityRefinement R (narainAdd α β) * latticeCocycle R α β := by
  have hT : latticeCocycle R (narainTDuality α) (narainTDuality β) = latticeCocycle R β α := by
    dsimp [latticeCocycle, cocycleExponent, narainTDuality]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hT, tDualityRefinement_add, ← weyl_heisenberg_lattice_commutator_sign]
  unfold tDualityRefinement
  calc signOfInt R (cocycleExponent α α) * signOfInt R (cocycleExponent β β) *
        latticeCocycle R β α
      = signOfInt R (cocycleExponent α α) * signOfInt R (cocycleExponent β β) *
        (latticeCocycle R α β * latticeCocycle R α β) * latticeCocycle R β α := by
          have hsq : latticeCocycle R α β * latticeCocycle R α β = 1 :=
            signOfInt_sq R (cocycleExponent α β)
          rw [hsq, mul_one]
    _ = signOfInt R (cocycleExponent α α) * signOfInt R (cocycleExponent β β) *
        (latticeCocycle R α β * latticeCocycle R β α) * latticeCocycle R α β := by ring

/-- Bridge from `NarainVec n` to existing `SplitChargeLattice.SplitCharge n`. -/
def narainToSplitCharge {n : ℕ} (α : NarainVec n) : SplitCharge n :=
  (α.k, α.w)

theorem narainToSplitCharge_pairing {n : ℕ} (α β : NarainVec n) :
    SplitCharge.hyperbolicPair (narainToSplitCharge α) (narainToSplitCharge β) =
      narainPairing α β :=
  rfl

theorem narainToSplitCharge_tDuality {n : ℕ} (α : NarainVec n) :
    narainToSplitCharge (narainTDuality α) =
      chargeSwapLinearEquiv n (narainToSplitCharge α) :=
  rfl

/-- Bridge to `StabilizerCodeNarainLattice.pauliTotalCommSign`:
the Weyl–Heisenberg lattice commutator sign `ε(α, β) ε(β, α)` in `ℤ` equals the
multi-qubit Pauli commutation sign of the mod-2 projections. -/
theorem narain_commutator_eq_pauliTotalCommSign {n : ℕ} (α β : NarainVec n) :
    latticeCocycle ℤ α β * latticeCocycle ℤ β α =
      pauliTotalCommSign (modTwoProj n (narainToSplitCharge α))
        (modTwoProj n (narainToSplitCharge β)) := by
  rw [weyl_heisenberg_lattice_commutator_sign, pauliTotalCommSign_eq]
  have hdvd : (2 : ℤ) ∣ narainPairing α β ↔
      binaryHyperbolicPair (modTwoProj n (narainToSplitCharge α))
        (modTwoProj n (narainToSplitCharge β)) = 0 :=
    hyperbolicPair_two_dvd_iff (narainToSplitCharge α) (narainToSplitCharge β)
  have h2 : (2 : ℤ) ∣ narainPairing α β ↔ Even (narainPairing α β) := by
    constructor
    · rintro ⟨m, hm⟩
      exact ⟨m, by omega⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, by omega⟩
  unfold signOfInt
  split_ifs with he hb hb
  · rfl
  · exact absurd (hdvd.mp (h2.mpr he)) hb
  · exact absurd (h2.mp (hdvd.mpr hb)) he
  · rfl

def pureSpinorCentralCharge (dimX dimSpinor dimPureCone : ℤ) : ℤ :=
  dimX - 2 * dimSpinor + 2 * dimPureCone

theorem split55_pure_spinor_central_charge_zero :
    pureSpinorCentralCharge (5 + 5) (2 ^ 4) (2 ^ 4 - 5) = 0 := by
  unfold pureSpinorCentralCharge
  norm_num

private lemma pow_two_gt_quad_add_two : ∀ n : ℕ, 6 ≤ n → n ^ 2 + n + 2 < 2 ^ n := by
  intro n hn
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 5
      · subst hk; norm_num
      · have hk6 : 6 ≤ k := by omega
        have hih := ih hk6
        have hlin : 2 * k + 2 < k ^ 2 + k + 2 := by nlinarith
        calc (k + 1) ^ 2 + (k + 1) + 2 = (k ^ 2 + k + 2) + (2 * k + 2) := by ring
          _ < (k ^ 2 + k + 2) + (k ^ 2 + k + 2) := by linarith
          _ < 2 ^ k + 2 ^ k := by linarith
          _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- **Unique `(5, 5)` Pure-Spinor Anomaly-Cancellation Theorem:**
Across all split dimensions `2n` (`n ≥ 1`, spinor `2^{n-1}`, `OG(n, 2n)^+` cone `1 + n(n-1)/2`),
worldsheet central-charge cancellation `2n - 2^n + 2 + n(n - 1) = 0` holds **iff** `n = 5`. -/
theorem pureSpinor_centralCharge_zero_iff_five (n : ℕ) (hn : 1 ≤ n) :
    (2 * (n : ℤ) - (2 : ℤ) ^ n + 2 + (n : ℤ) * ((n : ℤ) - 1) = 0) ↔ n = 5 := by
  constructor
  · intro hzero
    by_cases hlt : n < 6
    · have h1 : 1 ≤ n := hn
      have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl
      · norm_num at hzero
      · norm_num at hzero
      · norm_num at hzero
      · norm_num at hzero
      · rfl
    · have h6 : 6 ≤ n := by omega
      have hgt := pow_two_gt_quad_add_two n h6
      have hgtZ : (n : ℤ) ^ 2 + (n : ℤ) + 2 < (2 : ℤ) ^ n := by exact_mod_cast hgt
      have hstep : 2 * (n : ℤ) - (2 : ℤ) ^ n + 2 + (n : ℤ) * ((n : ℤ) - 1) =
          ((n : ℤ) ^ 2 + (n : ℤ) + 2) - (2 : ℤ) ^ n := by ring
      linarith
  · rintro rfl
    norm_num

end NarainWeylHeisenberg

/-! ## Section 3: `OG(5,10)^+` `SL(5)` Pure-Spinor (`1 ⊕ 10 ⊕ 5`) & Explicit 16×16 BRST -/

section PureSpinorOG510

variable {R : Type*} [CommRing R]

def sum5 (f : Fin 5 → R) : R :=
  f 0 + f 1 + f 2 + f 3 + f 4

def pf4 (M : Fin 5 → Fin 5 → R) (a b c d : Fin 5) : R :=
  M a b * M c d - M a c * M b d + M a d * M b c

def pfVec (M : Fin 5 → Fin 5 → R) : Fin 5 → R
  | 0 => pf4 M 1 2 3 4
  | 1 => -pf4 M 0 2 3 4
  | 2 => pf4 M 0 1 3 4
  | 3 => -pf4 M 0 1 2 4
  | 4 => pf4 M 0 1 2 3

/-- Data-only `16`-component `SL(5)` (`1 ⊕ 10 ⊕ 5`) spinor representation. -/
structure Spinor16SL5 (R : Type*) where
  lam0 : R
  lam2 : Fin 5 → Fin 5 → R
  lam4 : Fin 5 → R

instance {R : Type*} [Zero R] : Inhabited (Spinor16SL5 R) :=
  ⟨⟨0, fun _ _ => 0, fun _ => 0⟩⟩

/-- Constructive `ℤ`-valued `Spinor16SL5` witness (Trap T17). -/
def zeroSpinor16SL5Int : Spinor16SL5 ℤ :=
  ⟨0, fun _ _ => 0, fun _ => 0⟩

def pureSpinorPlusEq (S : Spinor16SL5 R) (a : Fin 5) : R :=
  S.lam0 * S.lam4 a - pfVec S.lam2 a

def pureSpinorMinusEq (S : Spinor16SL5 R) (a : Fin 5) : R :=
  sum5 (fun b => S.lam2 a b * S.lam4 b)

private lemma fin5_cases (a : Fin 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by
  rcases a with ⟨k, hk⟩
  interval_cases k <;> simp

theorem og510_skew_pfaffian_kernel (M : Fin 5 → Fin 5 → R)
    (h_diag : ∀ i, M i i = 0)
    (h_skew : ∀ i j, M j i = -M i j)
    (a : Fin 5) :
    sum5 (fun b => M a b * pfVec M b) = 0 := by
  have h00 := h_diag 0
  have h11 := h_diag 1
  have h22 := h_diag 2
  have h33 := h_diag 3
  have h44 := h_diag 4
  have h10 := h_skew 0 1
  have h20 := h_skew 0 2
  have h21 := h_skew 1 2
  have h30 := h_skew 0 3
  have h31 := h_skew 1 3
  have h32 := h_skew 2 3
  have h40 := h_skew 0 4
  have h41 := h_skew 1 4
  have h42 := h_skew 2 4
  have h43 := h_skew 3 4
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
  · dsimp [sum5, pfVec, pf4]
    simp only [h00, h11, h22, h33, h44, h10, h20, h21, h30, h31, h32, h40, h41, h42, h43]
    ring

def og510OpenBruhatSpinor (M : Fin 5 → Fin 5 → R) : Spinor16SL5 R :=
  ⟨1, M, pfVec M⟩

theorem og510_open_bruhat_satisfies_all_ten_pure_spinor_eqs
    (M : Fin 5 → Fin 5 → R)
    (h_diag : ∀ i, M i i = 0)
    (h_skew : ∀ i j, M j i = -M i j) :
    ∀ a : Fin 5,
      pureSpinorPlusEq (og510OpenBruhatSpinor M) a = 0 ∧
      pureSpinorMinusEq (og510OpenBruhatSpinor M) a = 0 := by
  intro a
  constructor
  · dsimp [pureSpinorPlusEq, og510OpenBruhatSpinor]
    ring
  · dsimp [pureSpinorMinusEq, og510OpenBruhatSpinor]
    exact og510_skew_pfaffian_kernel M h_diag h_skew a

/-- Global quadratic homogeneity law for `S = ⟨s, M, v⟩` (`s * v = pfVec M`). -/
theorem og510_homogeneous_pure_spinor
    (s : R) (M : Fin 5 → Fin 5 → R) (v : Fin 5 → R)
    (h_diag : ∀ i, M i i = 0)
    (h_skew : ∀ i j, M j i = -M i j)
    (h_plus : ∀ a, s * v a = pfVec M a) :
    ∀ a : Fin 5,
      pureSpinorPlusEq ⟨s, M, v⟩ a = 0 ∧
      s * pureSpinorMinusEq ⟨s, M, v⟩ a = 0 := by
  intro a
  constructor
  · dsimp [pureSpinorPlusEq]
    rw [h_plus a, sub_self]
  · dsimp [pureSpinorMinusEq, sum5]
    have hs : s * (M a 0 * v 0 + M a 1 * v 1 + M a 2 * v 2 + M a 3 * v 3 + M a 4 * v 4) =
        M a 0 * (s * v 0) + M a 1 * (s * v 1) + M a 2 * (s * v 2) +
        M a 3 * (s * v 3) + M a 4 * (s * v 4) := by ring
    rw [hs, h_plus 0, h_plus 1, h_plus 2, h_plus 3, h_plus 4]
    exact og510_skew_pfaffian_kernel M h_diag h_skew a

end PureSpinorOG510

section PureSpinorBRST

theorem brst_nilpotent_of_pure_spinor
    {A ι κ : Type*} [Ring A] [Fintype ι] [Fintype κ]
    (lam d : ι → A) (γ : κ → ι → ι → A) (Pi : κ → A)
    (h_lam_d : ∀ α β, d α * lam β = lam β * d α)
    (h_lam_lam : ∀ α β, lam α * lam β = lam β * lam α)
    (h_lam_γ : ∀ m α β γ_idx, lam γ_idx * γ m α β = γ m α β * lam γ_idx)
    (h_ope : ∀ α β, d α * d β + d β * d α = ∑ m : κ, γ m α β * Pi m)
    (h_pure : ∀ m : κ, (∑ α : ι, ∑ β : ι, lam α * γ m α β * lam β) = 0) :
    let Q := ∑ α : ι, lam α * d α
    Q * Q + Q * Q = 0 := by
  intro Q
  have hQQ : Q * Q = ∑ α : ι, ∑ β : ι, (lam α * lam β) * (d α * d β) := by
    dsimp [Q]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro α _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro β _
    calc (lam α * d α) * (lam β * d β)
        = lam α * (d α * lam β) * d β := by noncomm_ring
      _ = lam α * (lam β * d α) * d β := by rw [h_lam_d]
      _ = (lam α * lam β) * (d α * d β) := by noncomm_ring
  have hQQ_swap : Q * Q = ∑ α : ι, ∑ β : ι, (lam α * lam β) * (d β * d α) := by
    rw [hQQ, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro α _
    apply Finset.sum_congr rfl
    intro β _
    rw [h_lam_lam β α]
  have h2QQ : Q * Q + Q * Q =
      ∑ α : ι, ∑ β : ι, (lam α * lam β) * (d α * d β + d β * d α) := by
    calc Q * Q + Q * Q
        = (∑ α : ι, ∑ β : ι, (lam α * lam β) * (d α * d β)) +
          (∑ α : ι, ∑ β : ι, (lam α * lam β) * (d β * d α)) :=
            congrArg₂ (· + ·) hQQ hQQ_swap
      _ = ∑ α : ι, ((∑ β : ι, (lam α * lam β) * (d α * d β)) +
                    (∑ β : ι, (lam α * lam β) * (d β * d α))) := by
            rw [← Finset.sum_add_distrib]
      _ = ∑ α : ι, ∑ β : ι, (lam α * lam β) * (d α * d β + d β * d α) := by
            apply Finset.sum_congr rfl; intro α _
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro β _
            rw [← mul_add]
  calc Q * Q + Q * Q
      = ∑ α : ι, ∑ β : ι, (lam α * lam β) * (∑ m : κ, γ m α β * Pi m) := by
          rw [h2QQ]
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          rw [h_ope]
    _ = ∑ α : ι, ∑ β : ι, ∑ m : κ, (lam α * γ m α β * lam β) * Pi m := by
          apply Finset.sum_congr rfl; intro α _
          apply Finset.sum_congr rfl; intro β _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro m _
          calc (lam α * lam β) * (γ m α β * Pi m)
              = lam α * (lam β * γ m α β) * Pi m := by noncomm_ring
            _ = lam α * (γ m α β * lam β) * Pi m := by rw [h_lam_γ]
            _ = (lam α * γ m α β * lam β) * Pi m := by noncomm_ring
    _ = ∑ α : ι, ∑ m : κ, ∑ β : ι, (lam α * γ m α β * lam β) * Pi m := by
          apply Finset.sum_congr rfl; intro α _
          exact Finset.sum_comm
    _ = ∑ m : κ, ∑ α : ι, ∑ β : ι, (lam α * γ m α β * lam β) * Pi m := Finset.sum_comm
    _ = ∑ m : κ, (∑ α : ι, ∑ β : ι, lam α * γ m α β * lam β) * Pi m := by
          apply Finset.sum_congr rfl; intro m _
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro α _
          rw [Finset.sum_mul]
    _ = ∑ m : κ, 0 * Pi m := by
          apply Finset.sum_congr rfl; intro m _
          rw [h_pure m]
    _ = 0 := by simp

/-- Explicit 16-component `SL(5)` index (`1 ⊕ 10 ⊕ 5`). -/
abbrev Spinor16Idx := Unit ⊕ Fin 10 ⊕ Fin 5

theorem card_spinor16Idx : Fintype.card Spinor16Idx = 16 := by
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]

def skewOfFin10 {R : Type*} [CommRing R] (v : Fin 10 → R) : Fin 5 → Fin 5 → R
  | 0, 1 => v 0 | 1, 0 => -v 0
  | 0, 2 => v 1 | 2, 0 => -v 1
  | 0, 3 => v 2 | 3, 0 => -v 2
  | 0, 4 => v 3 | 4, 0 => -v 3
  | 1, 2 => v 4 | 2, 1 => -v 4
  | 1, 3 => v 5 | 3, 1 => -v 5
  | 1, 4 => v 6 | 4, 1 => -v 6
  | 2, 3 => v 7 | 3, 2 => -v 7
  | 2, 4 => v 8 | 4, 2 => -v 8
  | 3, 4 => v 9 | 4, 3 => -v 9
  | _, _ => 0

lemma skewOfFin10_diag {R : Type*} [CommRing R] (v : Fin 10 → R) (i : Fin 5) :
    skewOfFin10 v i i = 0 := by
  fin_cases i <;> rfl

lemma skewOfFin10_skew {R : Type*} [CommRing R] (v : Fin 10 → R) (i j : Fin 5) :
    skewOfFin10 v j i = -skewOfFin10 v i j := by
  fin_cases i <;> fin_cases j <;> simp [skewOfFin10]

private def kDelta5_10 (b0 : Fin 5) (k0 : Fin 10) (b : Fin 5) (k : Fin 10) : ℤ :=
  if b = b0 then if k = k0 then 1 else 0 else 0

def pairCoeff (a b : Fin 5) (k : Fin 10) : ℤ :=
  match a with
  | 0 => kDelta5_10 1 0 b k + kDelta5_10 2 1 b k + kDelta5_10 3 2 b k + kDelta5_10 4 3 b k
  | 1 => -kDelta5_10 0 0 b k + kDelta5_10 2 4 b k + kDelta5_10 3 5 b k + kDelta5_10 4 6 b k
  | 2 => -kDelta5_10 0 1 b k - kDelta5_10 1 4 b k + kDelta5_10 3 7 b k + kDelta5_10 4 8 b k
  | 3 => -kDelta5_10 0 2 b k - kDelta5_10 1 5 b k - kDelta5_10 2 7 b k + kDelta5_10 4 9 b k
  | 4 => -kDelta5_10 0 3 b k - kDelta5_10 1 6 b k - kDelta5_10 2 8 b k - kDelta5_10 3 9 b k

private def kDelta10 (p q i j : Fin 10) : ℤ :=
  if i = p then if j = q then 1 else 0 else 0

def pfGamma10Pair (a : Fin 5) (i j : Fin 10) : ℤ :=
  match a with
  | 0 => -kDelta10 4 9 i j - kDelta10 9 4 i j + kDelta10 5 8 i j + kDelta10 8 5 i j -
      kDelta10 6 7 i j - kDelta10 7 6 i j
  | 1 => kDelta10 1 9 i j + kDelta10 9 1 i j - kDelta10 2 8 i j - kDelta10 8 2 i j +
      kDelta10 3 7 i j + kDelta10 7 3 i j
  | 2 => -kDelta10 0 9 i j - kDelta10 9 0 i j + kDelta10 2 6 i j + kDelta10 6 2 i j -
      kDelta10 3 5 i j - kDelta10 5 3 i j
  | 3 => kDelta10 0 8 i j + kDelta10 8 0 i j - kDelta10 1 6 i j - kDelta10 6 1 i j +
      kDelta10 3 4 i j + kDelta10 4 3 i j
  | 4 => -kDelta10 0 7 i j - kDelta10 7 0 i j + kDelta10 1 5 i j + kDelta10 5 1 i j -
      kDelta10 2 4 i j - kDelta10 4 2 i j

/-- Exact symmetric `16 × 16` `SL(5)` gamma matrix coefficients for `m : Fin 5 ⊕ Fin 5`. -/
def gammaSL5Int : (Fin 5 ⊕ Fin 5) → Spinor16Idx → Spinor16Idx → ℤ
  | Sum.inl a, Sum.inl (), Sum.inr (Sum.inr b) => if a = b then 1 else 0
  | Sum.inl a, Sum.inr (Sum.inr b), Sum.inl () => if a = b then 1 else 0
  | Sum.inl a, Sum.inr (Sum.inl i), Sum.inr (Sum.inl j) => pfGamma10Pair a i j
  | Sum.inr a, Sum.inr (Sum.inl k), Sum.inr (Sum.inr b) => pairCoeff a b k
  | Sum.inr a, Sum.inr (Sum.inr b), Sum.inr (Sum.inl k) => pairCoeff a b k
  | _, _, _ => 0

/-- Explicit `16 × 16` matrix realization of the `SL(5)` gamma matrices over `ℤ`. -/
def gammaSL5Mat (m : Fin 5 ⊕ Fin 5) : Matrix Spinor16Idx Spinor16Idx ℤ :=
  Matrix.of (gammaSL5Int m)

/-- **Trap T16 Closed Non-Commutativity Witness on `16 × 16` `SL(5)` Gamma Matrices:**
`gammaSL5Mat (Sum.inl 0) * gammaSL5Mat (Sum.inr 1) ≠ gammaSL5Mat (Sum.inr 1) * gammaSL5Mat (Sum.inl 0)`. -/
theorem gammaSL5Mat_noncomm_witness :
    gammaSL5Mat (Sum.inl 0) * gammaSL5Mat (Sum.inr 1) ≠
      gammaSL5Mat (Sum.inr 1) * gammaSL5Mat (Sum.inl 0) := by
  intro h
  have hEntry := congr_arg
    (fun M : Matrix Spinor16Idx Spinor16Idx ℤ => M (Sum.inl ()) (Sum.inr (Sum.inl 0))) h
  simp only [gammaSL5Mat, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Fin.sum_univ_succ, gammaSL5Int, pairCoeff, kDelta5_10] at hEntry
  norm_num at hEntry

/-- **Trap T16 Closed Non-Commutativity Witness on `M₂(ℝ)`:**
Shear generators `[[1, 1], [0, 1]]` and `[[1, 0], [1, 1]]` in `SL(2, ℝ)` do not commute. -/
theorem sl2_shear_mat2_noncomm_witness :
    (!![(1 : ℝ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ) * !![1, 0; 1, 1] ≠
      !![1, 0; 1, 1] * !![1, 1; 0, 1] := by
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- **Trap T16 Closed Non-Commutativity Witness on `M₂(ℂ)`:**
Shear generators in `SL(2, ℂ)` do not commute. -/
theorem sl2_shear_mat2C_noncomm_witness :
    (!![(1 : ℂ), 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * !![1, 0; 1, 1] ≠
      !![1, 0; 1, 1] * !![1, 1; 0, 1] := by
  intro h
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h00

def spinor16OfOpenBruhat {R : Type*} [CommRing R] (v : Fin 10 → R) : Spinor16Idx → R
  | Sum.inl () => 1
  | Sum.inr (Sum.inl k) => v k
  | Sum.inr (Sum.inr b) => pfVec (skewOfFin10 v) b

private lemma sum10_kDelta10 {R : Type*} [CommRing R] (v : Fin 10 → R) (p q : Fin 10) :
    (∑ i : Fin 10, ∑ j : Fin 10, v i * (kDelta10 p q i j : R) * v j) = v p * v q := by
  have h : ∀ i j : Fin 10, v i * (kDelta10 p q i j : R) * v j =
      if i = p then if j = q then v p * v q else 0 else 0 := by
    intro i j
    by_cases hi : i = p <;> by_cases hj : j = q <;> simp [kDelta10, hi, hj]
  simp_rw [h]
  simp

private lemma sum5_10_kDelta {R : Type*} [CommRing R] (v : Fin 10 → R) (b0 : Fin 5) (k0 : Fin 10) :
    (∑ k : Fin 10, ∑ b : Fin 5, v k * (kDelta5_10 b0 k0 b k : R) * pfVec (skewOfFin10 v) b) =
      v k0 * pfVec (skewOfFin10 v) b0 := by
  have h : ∀ k : Fin 10, ∀ b : Fin 5,
      v k * (kDelta5_10 b0 k0 b k : R) * pfVec (skewOfFin10 v) b =
        if k = k0 then if b = b0 then v k0 * pfVec (skewOfFin10 v) b0 else 0 else 0 := by
    intro k b
    by_cases hk : k = k0 <;> by_cases hb : b = b0 <;> simp [kDelta5_10, hk, hb]
  simp_rw [h]
  simp

private lemma sum_spinor16_sum {R : Type*} [AddCommMonoid R] (f : Spinor16Idx → R) :
    (∑ α : Spinor16Idx, f α) =
      f (Sum.inl ()) + (∑ i : Fin 10, f (Sum.inr (Sum.inl i))) +
        (∑ b : Fin 5, f (Sum.inr (Sum.inr b))) := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, add_assoc]

private lemma pfGamma10Pair_bilinear {R : Type*} [CommRing R] (v : Fin 10 → R) (a : Fin 5) :
    (∑ i : Fin 10, ∑ j : Fin 10, v i * (pfGamma10Pair a i j : R) * v j) =
      -2 * pfVec (skewOfFin10 v) a := by
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [pfGamma10Pair]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum10_kDelta10]
    dsimp only [pfVec, pf4, skewOfFin10]
    ring

lemma gammaSL5_bilinear_plus {R : Type*} [CommRing R] (v : Fin 10 → R) (a : Fin 5) :
    (∑ α : Spinor16Idx, ∑ β : Spinor16Idx,
      spinor16OfOpenBruhat v α * (gammaSL5Int (Sum.inl a) α β : R) * spinor16OfOpenBruhat v β) =
    2 * pureSpinorPlusEq (og510OpenBruhatSpinor (skewOfFin10 v)) a := by
  simp only [sum_spinor16_sum, Finset.sum_add_distrib, gammaSL5Int, spinor16OfOpenBruhat,
    Int.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, one_mul, mul_one,
    Int.cast_ite, Int.cast_one]
  have h1 : (∑ b : Fin 5, (if a = b then (1 : R) else 0) * pfVec (skewOfFin10 v) b) =
      pfVec (skewOfFin10 v) a := by
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;> simp
  have h2 : (∑ b : Fin 5, pfVec (skewOfFin10 v) b * (if a = b then (1 : R) else 0)) =
      pfVec (skewOfFin10 v) a := by
    rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;> simp
  have h3 : (∑ i : Fin 10, ∑ j : Fin 10, v i * (pfGamma10Pair a i j : R) * v j) =
      -2 * pfVec (skewOfFin10 v) a := pfGamma10Pair_bilinear v a
  rw [h1, h2, h3]
  dsimp [pureSpinorPlusEq, og510OpenBruhatSpinor]
  ring

private lemma pairCoeff_bilinear {R : Type*} [CommRing R] (v : Fin 10 → R) (a : Fin 5) :
    (∑ k : Fin 10, ∑ b : Fin 5, v k * (pairCoeff a b k : R) * pfVec (skewOfFin10 v) b) =
      pureSpinorMinusEq (og510OpenBruhatSpinor (skewOfFin10 v)) a := by
  rcases fin5_cases a with rfl | rfl | rfl | rfl | rfl <;>
  · dsimp only [pairCoeff]
    simp only [Int.cast_add, Int.cast_sub, Int.cast_neg, mul_add, add_mul, mul_sub, sub_mul,
      mul_neg, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
      sum5_10_kDelta]
    dsimp only [pureSpinorMinusEq, og510OpenBruhatSpinor, sum5, skewOfFin10]
    simp only [zero_mul, zero_add, add_zero, neg_mul, sub_eq_add_neg]

private lemma pairCoeff_bilinear_symm {R : Type*} [CommRing R] (v : Fin 10 → R) (a : Fin 5) :
    (∑ b : Fin 5, ∑ k : Fin 10, pfVec (skewOfFin10 v) b * (pairCoeff a b k : R) * v k) =
      pureSpinorMinusEq (og510OpenBruhatSpinor (skewOfFin10 v)) a := by
  rw [Finset.sum_comm]
  rw [← pairCoeff_bilinear v a]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma gammaSL5_bilinear_minus {R : Type*} [CommRing R] (v : Fin 10 → R) (a : Fin 5) :
    (∑ α : Spinor16Idx, ∑ β : Spinor16Idx,
      spinor16OfOpenBruhat v α * (gammaSL5Int (Sum.inr a) α β : R) * spinor16OfOpenBruhat v β) =
    2 * pureSpinorMinusEq (og510OpenBruhatSpinor (skewOfFin10 v)) a := by
  simp only [sum_spinor16_sum, Finset.sum_add_distrib, gammaSL5Int, spinor16OfOpenBruhat,
    Int.cast_zero, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [pairCoeff_bilinear v a, pairCoeff_bilinear_symm v a]
  ring

/-- **Concrete 16-Component `OG(5, 10)^+` Pure-Spinor BRST Nilpotency Theorem:**
Directly wires `og510OpenBruhatSpinor` (`1 ⊕ 10 ⊕ 5 = 16`) into `brst_nilpotent_of_pure_spinor`
using the explicit `16 × 16` symmetric `SL(5)` gamma matrices `gammaSL5Int`. -/
theorem og510_explicit_brst_nilpotent
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (v : Fin 10 → R) (d : Spinor16Idx → A) (Pi : Fin 5 ⊕ Fin 5 → A)
    (h_d_ope : ∀ α β,
      d α * d β + d β * d α = ∑ m : Fin 5 ⊕ Fin 5, ((gammaSL5Int m α β : ℤ) : A) * Pi m) :
    let lam : Spinor16Idx → A := fun α => algebraMap R A (spinor16OfOpenBruhat v α)
    let Q := ∑ α : Spinor16Idx, lam α * d α
    Q * Q + Q * Q = 0 := by
  intro lam Q
  refine brst_nilpotent_of_pure_spinor lam d (fun m α β => ((gammaSL5Int m α β : ℤ) : A)) Pi
    ?_ ?_ ?_ h_d_ope ?_
  · intro α β
    exact (Algebra.commutes (spinor16OfOpenBruhat v β) (d α)).symm
  · intro α β
    dsimp [lam]
    rw [← map_mul, ← map_mul, mul_comm]
  · intro m α β γ_idx
    dsimp [lam]
    exact ((Int.cast_comm (gammaSL5Int m α β) (algebraMap R A (spinor16OfOpenBruhat v γ_idx))).symm)
  · intro m
    have h0 := og510_open_bruhat_satisfies_all_ten_pure_spinor_eqs
      (skewOfFin10 v) (skewOfFin10_diag v) (skewOfFin10_skew v)
    have hlift : (∑ α : Spinor16Idx, ∑ β : Spinor16Idx,
        lam α * ((gammaSL5Int m α β : ℤ) : A) * lam β) =
        algebraMap R A (∑ α : Spinor16Idx, ∑ β : Spinor16Idx,
          spinor16OfOpenBruhat v α * (gammaSL5Int m α β : R) * spinor16OfOpenBruhat v β) := by
      simp only [lam, map_sum, map_mul, map_intCast]
    rw [hlift]
    rcases m with a | a
    · rw [gammaSL5_bilinear_plus v a, (h0 a).1, mul_zero, map_zero]
    · rw [gammaSL5_bilinear_minus v a, (h0 a).2, mul_zero, map_zero]

end PureSpinorBRST

/-! ## Section 4: Talmi–Moshinsky Separation, Index-3 BCH & Range-Projected Newton–Schulz -/

section TalmiMoshinsky2Body

variable {A : Type*} [Ring A]

/-- Unnormalized center-of-mass (`A₊ = a₁ + a₂`) and relative (`A₋ = a₁ - a₂`) ladders. -/
def aCM (a1 a2 : A) : A := a1 + a2
def aCMd (a1d a2d : A) : A := a1d + a2d
def aRel (a1 a2 : A) : A := a1 - a2
def aReld (a1d a2d : A) : A := a1d - a2d

/-- **Talmi–Moshinsky Center-of-Mass / Relative Orthogonality:**
All cross-sector commutators between `(A₊, A₊†)` and `(A₋, A₋†)` vanish identically. -/
theorem cm_rel_orthogonal_comm (a1 a1d a2 a2d : A)
    (h_ccr1 : a1 * a1d - a1d * a1 = 1)
    (h_ccr2 : a2 * a2d - a2d * a2 = 1)
    (h_12_a : a1 * a2 = a2 * a1)
    (h_12_d : a1d * a2d = a2d * a1d)
    (h_1_2d : a1 * a2d = a2d * a1)
    (h_2_1d : a2 * a1d = a1d * a2) :
    aCM a1 a2 * aReld a1d a2d - aReld a1d a2d * aCM a1 a2 = 0 ∧
    aRel a1 a2 * aCMd a1d a2d - aCMd a1d a2d * aRel a1 a2 = 0 ∧
    aCM a1 a2 * aRel a1 a2 - aRel a1 a2 * aCM a1 a2 = 0 ∧
    aCMd a1d a2d * aReld a1d a2d - aReld a1d a2d * aCMd a1d a2d = 0 := by
  unfold aCM aCMd aRel aReld
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (a1 + a2) * (a1d - a2d) - (a1d - a2d) * (a1 + a2)
        = (a1 * a1d - a1d * a1) - (a2 * a2d - a2d * a2) -
          (a1 * a2d - a2d * a1) + (a2 * a1d - a1d * a2) := by noncomm_ring
      _ = 0 := by
          rw [h_ccr1, h_ccr2, h_1_2d, h_2_1d]
          abel
  · calc (a1 - a2) * (a1d + a2d) - (a1d + a2d) * (a1 - a2)
        = (a1 * a1d - a1d * a1) - (a2 * a2d - a2d * a2) +
          (a1 * a2d - a2d * a1) - (a2 * a1d - a1d * a2) := by noncomm_ring
      _ = 0 := by
          rw [h_ccr1, h_ccr2, h_1_2d, h_2_1d]
          abel
  · calc (a1 + a2) * (a1 - a2) - (a1 - a2) * (a1 + a2)
        = 2 * (a2 * a1 - a1 * a2) := by noncomm_ring
      _ = 0 := by rw [h_12_a, sub_self, mul_zero]
  · calc (a1d + a2d) * (a1d - a2d) - (a1d - a2d) * (a1d + a2d)
        = 2 * (a2d * a1d - a1d * a2d) := by noncomm_ring
      _ = 0 := by rw [h_12_d, sub_self, mul_zero]

theorem cm_rel_ccr_scaled (a1 a1d a2 a2d : A)
    (h_ccr1 : a1 * a1d - a1d * a1 = 1)
    (h_ccr2 : a2 * a2d - a2d * a2 = 1)
    (h_1_2d : a1 * a2d = a2d * a1)
    (h_2_1d : a2 * a1d = a1d * a2) :
    aCM a1 a2 * aCMd a1d a2d - aCMd a1d a2d * aCM a1 a2 = 2 ∧
    aRel a1 a2 * aReld a1d a2d - aReld a1d a2d * aRel a1 a2 = 2 := by
  unfold aCM aCMd aRel aReld
  constructor
  · calc (a1 + a2) * (a1d + a2d) - (a1d + a2d) * (a1 + a2)
        = (a1 * a1d - a1d * a1) + (a2 * a2d - a2d * a2) +
          (a1 * a2d - a2d * a1) + (a2 * a1d - a1d * a2) := by noncomm_ring
      _ = 1 + 1 + 0 + 0 := by
          rw [h_ccr1, h_ccr2, h_1_2d, h_2_1d, sub_self, sub_self]
      _ = 2 := by norm_num
  · calc (a1 - a2) * (a1d - a2d) - (a1d - a2d) * (a1 - a2)
        = (a1 * a1d - a1d * a1) + (a2 * a2d - a2d * a2) -
          (a1 * a2d - a2d * a1) - (a2 * a1d - a1d * a2) := by noncomm_ring
      _ = 1 + 1 - 0 - 0 := by
          rw [h_ccr1, h_ccr2, h_1_2d, h_2_1d, sub_self, sub_self]
      _ = 2 := by norm_num

/-- **Talmi–Moshinsky Total Quanta Conservation:**
`2(a₁† a₁ + a₂† a₂) = A₊† A₊ + A₋† A₋`. -/
theorem total_quanta_conserved (a1 a1d a2 a2d : A) :
    2 * (a1d * a1 + a2d * a2) =
      aCMd a1d a2d * aCM a1 a2 + aReld a1d a2d * aRel a1 a2 := by
  unfold aCM aCMd aRel aReld
  noncomm_ring

/-- Exact relative-coordinate decoupling from the center-of-mass number operator `N_CM`. -/
theorem rel_ladders_comm_cm_quanta (a1 a1d a2 a2d : A)
    (h_ccr1 : a1 * a1d - a1d * a1 = 1)
    (h_ccr2 : a2 * a2d - a2d * a2 = 1)
    (h_12_a : a1 * a2 = a2 * a1)
    (h_12_d : a1d * a2d = a2d * a1d)
    (h_1_2d : a1 * a2d = a2d * a1)
    (h_2_1d : a2 * a1d = a1d * a2) :
    aRel a1 a2 * (aCMd a1d a2d * aCM a1 a2) =
      (aCMd a1d a2d * aCM a1 a2) * aRel a1 a2 ∧
    aReld a1d a2d * (aCMd a1d a2d * aCM a1 a2) =
      (aCMd a1d a2d * aCM a1 a2) * aReld a1d a2d := by
  have h := cm_rel_orthogonal_comm a1 a1d a2 a2d h_ccr1 h_ccr2 h_12_a h_12_d h_1_2d h_2_1d
  have h1 : aRel a1 a2 * aCMd a1d a2d = aCMd a1d a2d * aRel a1 a2 := sub_eq_zero.mp h.2.1
  have h2 : aRel a1 a2 * aCM a1 a2 = aCM a1 a2 * aRel a1 a2 := (sub_eq_zero.mp h.2.2.1).symm
  have h3 : aReld a1d a2d * aCMd a1d a2d = aCMd a1d a2d * aReld a1d a2d :=
    (sub_eq_zero.mp h.2.2.2).symm
  have h4 : aReld a1d a2d * aCM a1 a2 = aCM a1 a2 * aReld a1d a2d := (sub_eq_zero.mp h.1).symm
  constructor
  · calc aRel a1 a2 * (aCMd a1d a2d * aCM a1 a2)
        = (aRel a1 a2 * aCMd a1d a2d) * aCM a1 a2 := by noncomm_ring
      _ = aCMd a1d a2d * (aRel a1 a2 * aCM a1 a2) := by rw [h1]; noncomm_ring
      _ = (aCMd a1d a2d * aCM a1 a2) * aRel a1 a2 := by rw [h2]; noncomm_ring
  · calc aReld a1d a2d * (aCMd a1d a2d * aCM a1 a2)
        = (aReld a1d a2d * aCMd a1d a2d) * aCM a1 a2 := by noncomm_ring
      _ = aCMd a1d a2d * (aReld a1d a2d * aCM a1 a2) := by rw [h3]; noncomm_ring
      _ = (aCMd a1d a2d * aCM a1 a2) * aReld a1d a2d := by rw [h4]; noncomm_ring

/-- Exact Moshinsky creation transformation:
`(2 a₁†)^p (2 a₂†)^q = (A₊† + A₋†)^p (A₊† - A₋†)^q`. -/
theorem moshinsky_creation_transform (a1d a2d : A) (p q : ℕ) :
    (2 * a1d) ^ p * (2 * a2d) ^ q =
      (aCMd a1d a2d + aReld a1d a2d) ^ p * (aCMd a1d a2d - aReld a1d a2d) ^ q := by
  have h1 : 2 * a1d = aCMd a1d a2d + aReld a1d a2d := by unfold aCMd aReld; noncomm_ring
  have h2 : 2 * a2d = aCMd a1d a2d - aReld a1d a2d := by unfold aCMd aReld; noncomm_ring
  rw [h1, h2]

end TalmiMoshinsky2Body

section Nilpotent3ExponentialBCH

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Exact finite exponential on an index-3 nilpotent sector (`X³ = 0`): `exp₃(X) = 1 + X + ½ X²`. -/
def exp3 (inv2 : R) (X : A) : A :=
  1 + X + inv2 • (X * X)

/-- Exact 1-parameter exponential group law for `N³ = 0`:
`exp₃(a N) exp₃(b N) = exp₃((a + b) N)`. -/
theorem exp3_one_param_mul {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    {N : A} (hN3 : N * N * N = 0) (a b : R) :
    exp3 inv2 (a • N) * exp3 inv2 (b • N) = exp3 inv2 ((a + b) • N) := by
  have hN3R : N * (N * N) = 0 := by
    calc N * (N * N) = N * N * N := (mul_assoc N N N).symm
      _ = 0 := hN3
  have hN4R : N * (N * (N * N)) = 0 := by
    rw [hN3R, mul_zero]
  have hcoeff : inv2 * (a * a) + a * b + inv2 * (b * b) = inv2 * ((a + b) * (a + b)) := by
    have h1 : (2 : R) * (inv2 * (a * a) + a * b + inv2 * (b * b)) =
        (2 : R) * (inv2 * ((a + b) * (a + b))) := by
      calc (2 : R) * (inv2 * (a * a) + a * b + inv2 * (b * b))
          = ((2 : R) * inv2) * (a * a) + 2 * a * b + ((2 : R) * inv2) * (b * b) := by ring
        _ = (a + b) * (a + b) := by rw [h2]; ring
        _ = ((2 : R) * inv2) * ((a + b) * (a + b)) := by rw [h2, one_mul]
        _ = (2 : R) * (inv2 * ((a + b) * (a + b))) := by ring
    calc inv2 * (a * a) + a * b + inv2 * (b * b)
        = (2 * inv2) * (inv2 * (a * a) + a * b + inv2 * (b * b)) := by rw [h2, one_mul]
      _ = inv2 * ((2 : R) * (inv2 * (a * a) + a * b + inv2 * (b * b))) := by ring
      _ = inv2 * ((2 : R) * (inv2 * ((a + b) * (a + b)))) := by rw [h1]
      _ = (2 * inv2) * (inv2 * ((a + b) * (a + b))) := by ring
      _ = inv2 * ((a + b) * (a + b)) := by rw [h2, one_mul]
  unfold exp3
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, mul_assoc]
  rw [hN4R, hN3R]
  simp only [smul_zero, add_zero]
  have s1 : a • N + b • N = (a + b) • N := (add_smul a b N).symm
  have s2 : (inv2 * (a * a)) • (N * N) + (a * b) • (N * N) + (inv2 * (b * b)) • (N * N) =
      (inv2 * (a * a) + inv2 * (b * a) + (inv2 * (a * b) + inv2 * (b * b))) • (N * N) := by
    have hr : inv2 * (a * a) + a * b + inv2 * (b * b) =
        inv2 * (a * a) + inv2 * (b * a) + (inv2 * (a * b) + inv2 * (b * b)) := by
      calc inv2 * (a * a) + a * b + inv2 * (b * b)
          = inv2 * (a * a) + ((2 : R) * inv2) * (a * b) + inv2 * (b * b) := by rw [h2, one_mul]
        _ = inv2 * (a * a) + inv2 * (b * a) + (inv2 * (a * b) + inv2 * (b * b)) := by ring
    rw [← add_smul, ← add_smul, hr]
  calc 1 + a • N + (inv2 * (a * a)) • (N * N) +
      (b • N + (b * a) • (N * N)) + (inv2 * (b * b)) • (N * N)
      = 1 + (a • N + b • N) +
        ((inv2 * (a * a)) • (N * N) + (a * b) • (N * N) + (inv2 * (b * b)) • (N * N)) := by
          rw [mul_comm b a]; abel
    _ = 1 + (a + b) • N +
        (inv2 * (a * a) + inv2 * (b * a) + (inv2 * (a * b) + inv2 * (b * b))) • (N * N) := by
          rw [s1, s2]

theorem exp3_one_param_inv {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    {N : A} (hN3 : N * N * N = 0) (a : R) :
    exp3 inv2 (a • N) * exp3 inv2 ((-a) • N) = 1 := by
  rw [exp3_one_param_mul h2 hN3 a (-a), add_neg_cancel, zero_smul]
  simp [exp3]

/-- **Exact Finite Baker–Campbell–Hausdorff Theorem for 2-Step Nilpotent Ideals (`I³ = 0`):**
`exp₃(X) * exp₃(Y) = exp₃(X + Y + ½ [X, Y])` holds with zero truncation error whenever
every triple product in `{X, Y}` vanishes. -/
theorem exp3_bch_exact {inv2 : R} (h2 : (2 : R) * inv2 = 1) {X Y : A}
    (hXYY : X * Y * Y = 0) (hXXY : X * X * Y = 0)
    (hXYX : X * Y * X = 0) (hYXY : Y * X * Y = 0)
    (hYXX : Y * X * X = 0) (hYYX : Y * Y * X = 0) :
    exp3 inv2 X * exp3 inv2 Y = exp3 inv2 (X + Y + inv2 • (X * Y - Y * X)) := by
  set C := X * Y - Y * X
  set Z := X + Y + inv2 • C
  have hXC : X * C = 0 := by
    calc X * (X * Y - Y * X) = X * X * Y - X * Y * X := by noncomm_ring
      _ = 0 := by rw [hXXY, hXYX, sub_self]
  have hCX : C * X = 0 := by
    calc (X * Y - Y * X) * X = X * Y * X - Y * X * X := by noncomm_ring
      _ = 0 := by rw [hXYX, hYXX, sub_self]
  have hYC : Y * C = 0 := by
    calc Y * (X * Y - Y * X) = Y * X * Y - Y * Y * X := by noncomm_ring
      _ = 0 := by rw [hYXY, hYYX, sub_self]
  have hCY : C * Y = 0 := by
    calc (X * Y - Y * X) * Y = X * Y * Y - Y * X * Y := by noncomm_ring
      _ = 0 := by rw [hXYY, hYXY, sub_self]
  have hCC : C * C = 0 := by
    calc (X * Y - Y * X) * C = X * (Y * C) - Y * (X * C) := by noncomm_ring
      _ = 0 := by rw [hYC, hXC]; simp
  have hXXYY : (X * X) * (Y * Y) = 0 := by
    calc (X * X) * (Y * Y) = (X * X * Y) * Y := by noncomm_ring
      _ = 0 := by rw [hXXY, zero_mul]
  have hZZ : Z * Z = X * X + X * Y + Y * X + Y * Y := by
    dsimp [Z]
    calc (X + Y + inv2 • C) * (X + Y + inv2 • C)
        = (X + Y) * (X + Y) + inv2 • (X * C + Y * C + C * X + C * Y) +
          (inv2 * inv2) • (C * C) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
          abel
      _ = X * X + X * Y + Y * X + Y * Y := by
          rw [hXC, hYC, hCX, hCY, hCC]; simp only [add_zero, smul_zero]; noncomm_ring
  have hhalf : inv2 • (X * Y + Y * X) + inv2 • (X * Y - Y * X) = X * Y := by
    have hsum : (X * Y + Y * X) + (X * Y - Y * X) = (2 : R) • (X * Y) := by
      rw [two_smul]; noncomm_ring
    calc inv2 • (X * Y + Y * X) + inv2 • (X * Y - Y * X)
        = inv2 • ((X * Y + Y * X) + (X * Y - Y * X)) := (smul_add _ _ _).symm
      _ = (inv2 * (2 : R)) • (X * Y) := by rw [hsum, smul_smul]
      _ = (1 : R) • (X * Y) := by rw [mul_comm, h2]
      _ = X * Y := one_smul _ _
  have hLHS : exp3 inv2 X * exp3 inv2 Y = 1 + X + Y + X * Y + inv2 • (X * X) + inv2 • (Y * Y) := by
    unfold exp3
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
      smul_smul, mul_assoc]
    have a1 : X * (Y * Y) = 0 := by rw [← mul_assoc, hXYY]
    have a2 : X * (X * Y) = 0 := by rw [← mul_assoc, hXXY]
    have a3 : X * (X * (Y * Y)) = 0 := by rw [a1, mul_zero]
    rw [a3, a1, a2]
    simp only [smul_zero, add_zero]
    abel
  have hRHS : exp3 inv2 Z = 1 + X + Y + X * Y + inv2 • (X * X) + inv2 • (Y * Y) := by
    unfold exp3
    rw [hZZ]
    dsimp [Z, C]
    calc 1 + (X + Y + inv2 • (X * Y - Y * X)) + inv2 • (X * X + X * Y + Y * X + Y * Y)
        = 1 + X + Y + (inv2 • (X * Y + Y * X) + inv2 • (X * Y - Y * X)) +
          inv2 • (X * X) + inv2 • (Y * Y) := by
          have : X * X + X * Y + Y * X + Y * Y = X * X + (X * Y + Y * X) + Y * Y := by abel
          rw [this, smul_add, smul_add]; abel
      _ = 1 + X + Y + X * Y + inv2 • (X * X) + inv2 • (Y * Y) := by rw [hhalf]
  exact hLHS.trans hRHS.symm

/-- **Exact Finite IMSRG / Magnus Similarity Conjugation (`X³ = 0`):**
`exp₃(X) H exp₃(-X) = H + [X, H] + ½ [X, [X, H]]` holds identically when `X² H X = 0`,
`X H X² = 0`, and `X² H X² = 0`. -/
theorem exp3_similarity_conjugation_exact {inv2 : R} (h2 : (2 : R) * inv2 = 1)
    {X H : A}
    (h1 : X * X * H * X = 0) (h2' : X * H * X * X = 0) (h3 : X * X * H * X * X = 0) :
    exp3 inv2 X * H * exp3 inv2 (-X) =
      H + (X * H - H * X) + inv2 • (X * (X * H - H * X) - (X * H - H * X) * X) := by
  have hsq : (-X) * (-X) = X * X := by noncomm_ring
  have hinv2_two : ∀ z : A, inv2 • ((2 : R) • z) = z := by
    intro z
    rw [smul_smul, mul_comm, h2, one_smul]
  have hhalf_XHX : inv2 • ((2 : R) • (X * H * X)) = X * H * X := hinv2_two (X * H * X)
  have hsub : X * X * H + H * (X * X) - (2 : R) • (X * H * X) =
      X * (X * H - H * X) - (X * H - H * X) * X := by
    rw [two_smul]
    noncomm_ring
  unfold exp3
  rw [hsq]
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, mul_neg, mul_assoc]
  have a1 : X * (H * (X * X)) = 0 := by
    calc X * (H * (X * X)) = X * H * X * X := by noncomm_ring
      _ = 0 := h2'
  have a2 : X * (X * (H * (X * X))) = 0 := by
    calc X * (X * (H * (X * X))) = X * X * H * X * X := by noncomm_ring
      _ = 0 := h3
  have a3 : X * (X * (H * X)) = 0 := by
    calc X * (X * (H * X)) = X * X * H * X := by noncomm_ring
      _ = 0 := h1
  rw [a2, a1, a3]
  simp only [smul_zero, add_zero]
  have hmul : H * (X * X) = H * X * X := (mul_assoc H X X).symm
  have hXHX : X * (H * X) = X * H * X := (mul_assoc X H X).symm
  have hXXH : X * (X * H) = X * X * H := (mul_assoc X X H).symm
  rw [hmul, hXHX, hXXH]
  calc H + X * H + inv2 • (X * X * H) + -(H * X + X * H * X) + inv2 • (H * X * X)
      = H + (X * H - H * X) + inv2 • (X * X * H + H * (X * X)) - X * H * X := by
          rw [smul_add, ← mul_assoc H X X]; abel
    _ = H + (X * H - H * X) + inv2 • (X * X * H + H * (X * X)) -
          inv2 • ((2 : R) • (X * H * X)) := by rw [hhalf_XHX]
    _ = H + (X * H - H * X) +
          inv2 • (X * X * H + H * (X * X) - (2 : R) • (X * H * X)) := by
          rw [smul_sub]; abel
    _ = H + (X * H - H * X) + inv2 • (X * (X * H - H * X) - (X * H - H * X) * X) := by
          rw [hsub]

end Nilpotent3ExponentialBCH

section RangeProjectedNewtonSchulz

variable {A : Type*} [Ring A]

/-- Range-projected Newton–Schulz sequence reusing `NewtonSchulzClineDrazinBridge.nsIter`
(which iterates `NewtonSchulzClineDrazinBridge.nsStep`). -/
abbrev nsSeq (Aop X₀ : A) : ℕ → A :=
  nsIter Aop X₀

/-- **Range-Projected Subspace Invariance:**
If `X₀` lies in `P_R A P_L` (`P_R * X₀ = X₀`, `X₀ * P_L = X₀`), then EVERY Newton–Schulz
iterate `nsSeq Aop X₀ m` remains strictly inside `P_R A P_L`. -/
theorem nsSeq_subspace_invariant {Aop P_L P_R X₀ : A}
    (hPR_X0 : P_R * X₀ = X₀) (hX0_PL : X₀ * P_L = X₀) (m : ℕ) :
    P_R * nsSeq Aop X₀ m = nsSeq Aop X₀ m ∧ nsSeq Aop X₀ m * P_L = nsSeq Aop X₀ m := by
  induction m with
  | zero => exact ⟨hPR_X0, hX0_PL⟩
  | succ k ih =>
      rcases ih with ⟨hL, hR⟩
      change P_R * nsStep Aop (nsSeq Aop X₀ k) = nsStep Aop (nsSeq Aop X₀ k) ∧
        nsStep Aop (nsSeq Aop X₀ k) * P_L = nsStep Aop (nsSeq Aop X₀ k)
      unfold nsStep
      constructor
      · calc P_R * (nsSeq Aop X₀ k * (2 - Aop * nsSeq Aop X₀ k))
            = (P_R * nsSeq Aop X₀ k) * (2 - Aop * nsSeq Aop X₀ k) := by noncomm_ring
          _ = nsSeq Aop X₀ k * (2 - Aop * nsSeq Aop X₀ k) := by rw [hL]
      · calc (nsSeq Aop X₀ k * (2 - Aop * nsSeq Aop X₀ k)) * P_L
            = 2 * (nsSeq Aop X₀ k * P_L) - nsSeq Aop X₀ k * Aop * (nsSeq Aop X₀ k * P_L) := by
                noncomm_ring
          _ = 2 * nsSeq Aop X₀ k - nsSeq Aop X₀ k * Aop * nsSeq Aop X₀ k := by rw [hR]
          _ = nsSeq Aop X₀ k * (2 - Aop * nsSeq Aop X₀ k) := by noncomm_ring

/-- **Exact Quadratic Contraction on `Ran(A)` (`R_{m+1} = R_m²`):**
The range-projected residual `R_m := P_L - Aop * X_m` squares identically at every step,
even when `Aop` is rank-deficient (`P_L ≠ 1`). -/
theorem nsSeq_range_quadratic_contraction {Aop P_L P_R X₀ : A}
    (hPL_idem : P_L * P_L = P_L) (hPL_A : P_L * Aop = Aop)
    (hPR_X0 : P_R * X₀ = X₀) (hX0_PL : X₀ * P_L = X₀) (m : ℕ) :
    P_L - Aop * nsSeq Aop X₀ (m + 1) =
      (P_L - Aop * nsSeq Aop X₀ m) * (P_L - Aop * nsSeq Aop X₀ m) := by
  have hXm_PL : nsSeq Aop X₀ m * P_L = nsSeq Aop X₀ m :=
    (nsSeq_subspace_invariant hPR_X0 hX0_PL m).2
  change P_L - Aop * nsStep Aop (nsSeq Aop X₀ m) =
    (P_L - Aop * nsSeq Aop X₀ m) * (P_L - Aop * nsSeq Aop X₀ m)
  unfold nsStep
  calc P_L - Aop * (nsSeq Aop X₀ m * (2 - Aop * nsSeq Aop X₀ m))
      = P_L - 2 * (Aop * nsSeq Aop X₀ m) + Aop * nsSeq Aop X₀ m * Aop * nsSeq Aop X₀ m := by
          noncomm_ring
    _ = P_L * P_L - (P_L * Aop) * nsSeq Aop X₀ m - Aop * (nsSeq Aop X₀ m * P_L) +
          Aop * nsSeq Aop X₀ m * Aop * nsSeq Aop X₀ m := by
          rw [hPL_idem, hPL_A, hXm_PL]; noncomm_ring
    _ = (P_L - Aop * nsSeq Aop X₀ m) * (P_L - Aop * nsSeq Aop X₀ m) := by noncomm_ring

/-- Exact closed-form power-`2^n` range-projected Newton–Schulz residual law:
`P_L - Aop * X_n = (P_L - Aop * X₀) ^ (2 ^ n)`. -/
theorem nsSeq_range_residual_pow_two_pow {Aop P_L P_R X₀ : A}
    (hPL_idem : P_L * P_L = P_L) (hPL_A : P_L * Aop = Aop)
    (hPR_X0 : P_R * X₀ = X₀) (hX0_PL : X₀ * P_L = X₀) (n : ℕ) :
    P_L - Aop * nsSeq Aop X₀ n = (P_L - Aop * X₀) ^ (2 ^ n) := by
  induction n with
  | zero => simp [nsSeq, nsIter]
  | succ k ih =>
      rw [nsSeq_range_quadratic_contraction hPL_idem hPL_A hPR_X0 hX0_PL k, ih,
          pow_succ, pow_mul, sq]

/-- Exact Penrose axioms 1 & 2 at the range-projected fixed point `P_L - Aop * X_m = 0`. -/
theorem nsSeq_penrose_at_range_limit {Aop P_L P_R X₀ : A}
    (hPL_A : P_L * Aop = Aop) (hPR_X0 : P_R * X₀ = X₀) (hX0_PL : X₀ * P_L = X₀)
    (m : ℕ) (hlimit : P_L - Aop * nsSeq Aop X₀ m = 0) :
    Aop * nsSeq Aop X₀ m * Aop = Aop ∧
    nsSeq Aop X₀ m * Aop * nsSeq Aop X₀ m = nsSeq Aop X₀ m := by
  have hAX : Aop * nsSeq Aop X₀ m = P_L := (sub_eq_zero.mp hlimit).symm
  have hXPL : nsSeq Aop X₀ m * P_L = nsSeq Aop X₀ m :=
    (nsSeq_subspace_invariant hPR_X0 hX0_PL m).2
  constructor
  · rw [hAX, hPL_A]
  · rw [mul_assoc, hAX, hXPL]

/-- Cross-bridge to `NewtonSchulzClineDrazinBridge.clineDrazin`: when the spectral projector
`P_D := drazinProj Aop d` satisfies `P_D * Aop = Aop` (index ≤ 1) and `X₀` lies in `P_D A P_D`,
the range-projected Newton–Schulz sequence preserves `P_D` and reduces at the range limit to
Penrose axioms 1 & 2 alongside `drazinProj_idem` and `nsIter_residual_pow`. -/
theorem clineDrazin_range_ns_bridge {Aop d X₀ : A}
    (hd_outer : d * Aop * d = d)
    (hPD_A : drazinProj Aop d * Aop = Aop)
    (hPD_X0L : drazinProj Aop d * X₀ = X₀)
    (hX0_PDR : X₀ * drazinProj Aop d = X₀)
    (m : ℕ) :
    drazinProj Aop d * drazinProj Aop d = drazinProj Aop d ∧
    (drazinProj Aop d - Aop * nsSeq Aop X₀ (m + 1) =
      (drazinProj Aop d - Aop * nsSeq Aop X₀ m) * (drazinProj Aop d - Aop * nsSeq Aop X₀ m)) ∧
    (1 - Aop * nsSeq Aop X₀ m = (1 - Aop * X₀) ^ (2 ^ m)) :=
  ⟨drazinProj_idem hd_outer,
   nsSeq_range_quadratic_contraction (drazinProj_idem hd_outer) hPD_A hPD_X0L hX0_PDR m,
   nsIter_residual_pow Aop X₀ m⟩

end RangeProjectedNewtonSchulz

/-! ## Section 5: Formal Acyclic 7-Tier Causal Poset & 24+5 Owner Synthesis -/

section CausalPoset7Tier

/-- The 21 archetype nodes of the unified 7-tier causal poset (`P0.0` through `P6.2`). -/
inductive CausalTierNode : Type
  | p0_0_proofVsProse
  | p0_1_peirceTwoIdempotent
  | p0_2_quonFallingFactorial
  | p1_0_hestenesKreinSL2
  | p1_1_bivectorRotors
  | p1_2_splitOctonionZorn
  | p2_0_cayleyBiZP
  | p2_1_loxodromicPGJulia
  | p2_2_cayleyPenroseZornKlein
  | p3_0_twistedSplitHopf
  | p3_1_realHestenesTube
  | p3_2_paraKahlerDikin
  | p4_0_iwasawaKAN
  | p4_1_coadjointPlucker
  | p4_2_talmiBCHRangeNS
  | p5_0_tomitaModularGroup
  | p5_1_longoCuttingGapASS
  | p5_2_derezinskiGassLivsic
  | p6_0_siegelModularForms
  | p6_1_atiyahSignatureCocycle
  | p6_2_masterSynthesis
  deriving DecidableEq

instance : Inhabited CausalTierNode :=
  ⟨.p0_0_proofVsProse⟩

/-- Tier assignment `P0..P6` in `Fin 7`. -/
def causalTier : CausalTierNode → Fin 7
  | .p0_0_proofVsProse          => 0
  | .p0_1_peirceTwoIdempotent   => 0
  | .p0_2_quonFallingFactorial  => 0
  | .p1_0_hestenesKreinSL2      => 1
  | .p1_1_bivectorRotors        => 1
  | .p1_2_splitOctonionZorn     => 1
  | .p2_0_cayleyBiZP            => 2
  | .p2_1_loxodromicPGJulia     => 2
  | .p2_2_cayleyPenroseZornKlein => 2
  | .p3_0_twistedSplitHopf      => 3
  | .p3_1_realHestenesTube      => 3
  | .p3_2_paraKahlerDikin       => 3
  | .p4_0_iwasawaKAN            => 4
  | .p4_1_coadjointPlucker      => 4
  | .p4_2_talmiBCHRangeNS       => 4
  | .p5_0_tomitaModularGroup    => 5
  | .p5_1_longoCuttingGapASS    => 5
  | .p5_2_derezinskiGassLivsic  => 5
  | .p6_0_siegelModularForms    => 6
  | .p6_1_atiyahSignatureCocycle => 6
  | .p6_2_masterSynthesis       => 6

/-- Direct causal dependency edges (all strictly tier-increasing except intra-tier synthesis
into `p6_2_masterSynthesis`, ensuring strict DAG acyclicity). -/
inductive causalEdge : CausalTierNode → CausalTierNode → Prop
  -- Tier 0 -> Tier 1
  | e00_10 : causalEdge .p0_0_proofVsProse .p1_0_hestenesKreinSL2
  | e01_10 : causalEdge .p0_1_peirceTwoIdempotent .p1_0_hestenesKreinSL2
  | e01_11 : causalEdge .p0_1_peirceTwoIdempotent .p1_1_bivectorRotors
  | e02_12 : causalEdge .p0_2_quonFallingFactorial .p1_2_splitOctonionZorn
  -- Tier 1 -> Tier 2
  | e10_20 : causalEdge .p1_0_hestenesKreinSL2 .p2_0_cayleyBiZP
  | e11_21 : causalEdge .p1_1_bivectorRotors .p2_1_loxodromicPGJulia
  | e12_22 : causalEdge .p1_2_splitOctonionZorn .p2_2_cayleyPenroseZornKlein
  -- Tier 2 -> Tier 3
  | e20_30 : causalEdge .p2_0_cayleyBiZP .p3_0_twistedSplitHopf
  | e21_31 : causalEdge .p2_1_loxodromicPGJulia .p3_1_realHestenesTube
  | e22_31 : causalEdge .p2_2_cayleyPenroseZornKlein .p3_1_realHestenesTube
  | e22_32 : causalEdge .p2_2_cayleyPenroseZornKlein .p3_2_paraKahlerDikin
  -- Tier 3 -> Tier 4
  | e30_40 : causalEdge .p3_0_twistedSplitHopf .p4_0_iwasawaKAN
  | e31_40 : causalEdge .p3_1_realHestenesTube .p4_0_iwasawaKAN
  | e32_41 : causalEdge .p3_2_paraKahlerDikin .p4_1_coadjointPlucker
  | e32_42 : causalEdge .p3_2_paraKahlerDikin .p4_2_talmiBCHRangeNS
  -- Tier 4 -> Tier 5
  | e40_50 : causalEdge .p4_0_iwasawaKAN .p5_0_tomitaModularGroup
  | e41_50 : causalEdge .p4_1_coadjointPlucker .p5_0_tomitaModularGroup
  | e41_51 : causalEdge .p4_1_coadjointPlucker .p5_1_longoCuttingGapASS
  | e42_52 : causalEdge .p4_2_talmiBCHRangeNS .p5_2_derezinskiGassLivsic
  -- Tier 5 -> Tier 6
  | e50_60 : causalEdge .p5_0_tomitaModularGroup .p6_0_siegelModularForms
  | e51_61 : causalEdge .p5_1_longoCuttingGapASS .p6_1_atiyahSignatureCocycle
  | e52_61 : causalEdge .p5_2_derezinskiGassLivsic .p6_1_atiyahSignatureCocycle
  -- Intra-Tier-6 convergence into P6.2 Master Synthesis
  | e60_62 : causalEdge .p6_0_siegelModularForms .p6_2_masterSynthesis
  | e61_62 : causalEdge .p6_1_atiyahSignatureCocycle .p6_2_masterSynthesis

/-- Reflexive-transitive causal order `u ≼ v` on `CausalTierNode`. -/
def causalLe (u v : CausalTierNode) : Prop :=
  Relation.ReflTransGen causalEdge u v

/-- Strict causal rank: `tierRank u < tierRank v` along every edge (`0..6`, with `P6.2` at `7`). -/
def causalRank : CausalTierNode → ℕ
  | .p6_2_masterSynthesis => 7
  | u => (causalTier u).val

theorem causalEdge_rank_lt {u v : CausalTierNode} (h : causalEdge u v) :
    causalRank u < causalRank v := by
  cases h <;> decide

theorem causalLe_rank_le {u v : CausalTierNode} (h : causalLe u v) :
    causalRank u ≤ causalRank v := by
  induction h with
  | refl => exact le_rfl
  | tail _ hstep ih => exact le_trans ih (le_of_lt (causalEdge_rank_lt hstep))

theorem causalLe_rank_lt_of_ne {u v : CausalTierNode} (h : causalLe u v) (hne : u ≠ v) :
    causalRank u < causalRank v := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail b c _ hstep _ =>
      have hbc : causalRank b < causalRank c := causalEdge_rank_lt hstep
      have hub : causalRank u ≤ causalRank b := causalLe_rank_le (by assumption)
      exact lt_of_le_of_lt hub hbc

theorem causalPoset_antisymm {u v : CausalTierNode} (huv : causalLe u v) (hvu : causalLe v u) :
    u = v := by
  by_contra hne
  have h1 : causalRank u < causalRank v := causalLe_rank_lt_of_ne huv hne
  have h2 : causalRank v ≤ causalRank u := causalLe_rank_le hvu
  omega

private theorem causalTrans_rank_lt {u v : CausalTierNode}
    (h : Relation.TransGen causalEdge u v) :
    causalRank u < causalRank v := by
  induction h with
  | single he => exact causalEdge_rank_lt he
  | tail _ hstep ih => exact lt_trans ih (causalEdge_rank_lt hstep)

/-- Strict DAG acyclicity: no node has a non-empty causal cycle back to itself. -/
theorem causalPoset_acyclic (u : CausalTierNode) :
    ¬ Relation.TransGen causalEdge u u := by
  intro hcyc
  exact absurd (causalTrans_rank_lt hcyc) (lt_irrefl _)

instance instPartialOrderCausalTierNode : PartialOrder CausalTierNode where
  le := causalLe
  le_refl := fun _ => Relation.ReflTransGen.refl
  le_trans := fun _ _ _ h1 h2 => Relation.ReflTransGen.trans h1 h2
  le_antisymm := fun _ _ h1 h2 => causalPoset_antisymm h1 h2

/-- Every node in the 7-tier poset lies below the unique top synthesis node `P6.2`. -/
theorem causalPoset_all_below_master (u : CausalTierNode) :
    u ≤ CausalTierNode.p6_2_masterSynthesis := by
  have h40_62 : causalLe .p4_0_iwasawaKAN .p6_2_masterSynthesis :=
    Relation.ReflTransGen.single .e40_50 |>.tail .e50_60 |>.tail .e60_62
  have h41_62 : causalLe .p4_1_coadjointPlucker .p6_2_masterSynthesis :=
    Relation.ReflTransGen.single .e41_50 |>.tail .e50_60 |>.tail .e60_62
  have h42_62 : causalLe .p4_2_talmiBCHRangeNS .p6_2_masterSynthesis :=
    Relation.ReflTransGen.single .e42_52 |>.tail .e52_61 |>.tail .e61_62
  have h30_62 : causalLe .p3_0_twistedSplitHopf .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e30_40) h40_62
  have h31_62 : causalLe .p3_1_realHestenesTube .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e31_40) h40_62
  have h32_62 : causalLe .p3_2_paraKahlerDikin .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e32_41) h41_62
  have h20_62 : causalLe .p2_0_cayleyBiZP .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e20_30) h30_62
  have h21_62 : causalLe .p2_1_loxodromicPGJulia .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e21_31) h31_62
  have h22_62 : causalLe .p2_2_cayleyPenroseZornKlein .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e22_31) h31_62
  have h10_62 : causalLe .p1_0_hestenesKreinSL2 .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e10_20) h20_62
  have h11_62 : causalLe .p1_1_bivectorRotors .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e11_21) h21_62
  have h12_62 : causalLe .p1_2_splitOctonionZorn .p6_2_masterSynthesis :=
    Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e12_22) h22_62
  cases u with
  | p0_0_proofVsProse =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e00_10) h10_62
  | p0_1_peirceTwoIdempotent =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e01_10) h10_62
  | p0_2_quonFallingFactorial =>
      exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single .e02_12) h12_62
  | p1_0_hestenesKreinSL2 => exact h10_62
  | p1_1_bivectorRotors => exact h11_62
  | p1_2_splitOctonionZorn => exact h12_62
  | p2_0_cayleyBiZP => exact h20_62
  | p2_1_loxodromicPGJulia => exact h21_62
  | p2_2_cayleyPenroseZornKlein => exact h22_62
  | p3_0_twistedSplitHopf => exact h30_62
  | p3_1_realHestenesTube => exact h31_62
  | p3_2_paraKahlerDikin => exact h32_62
  | p4_0_iwasawaKAN => exact h40_62
  | p4_1_coadjointPlucker => exact h41_62
  | p4_2_talmiBCHRangeNS => exact h42_62
  | p5_0_tomitaModularGroup =>
      exact Relation.ReflTransGen.single .e50_60 |>.tail .e60_62
  | p5_1_longoCuttingGapASS =>
      exact Relation.ReflTransGen.single .e51_61 |>.tail .e61_62
  | p5_2_derezinskiGassLivsic =>
      exact Relation.ReflTransGen.single .e52_61 |>.tail .e61_62
  | p6_0_siegelModularForms => exact Relation.ReflTransGen.single .e60_62
  | p6_1_atiyahSignatureCocycle => exact Relation.ReflTransGen.single .e61_62
  | p6_2_masterSynthesis => exact Relation.ReflTransGen.refl

/-! ### Tier-by-Tier Principal Ideal Anchor Theorems (24 Preexisting + 5 New Modules) -/

/-- **Tier 0 Anchor (`P0.0`–`P0.2`):**
Peirce/two-idempotent dihedral core (`KreinTwoProjectionAlgebra`), mode-indexed `(q, λᵢ)`
falling-factorial law (`QLambdaTwistorZornBridge`), and Palatial `Λ`-infinity Zorn bridge. -/
theorem tier0_anchor_realization
    {ι R A : Type*} [DecidableEq ι] [CommRing R] [Ring A] [Algebra R A]
    (a b : ι → A) (q : R) (lam : ι → R)
    (hrel : ∀ i j : ι, a i * b j - q • (b j * a i) = if i = j then (lam i) • (1 : A) else 0)
    (i : ι) (k : ℕ) (Λ : ℝ) :
    CausalTierNode.p0_0_proofVsProse ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p0_1_peirceTwoIdempotent ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p0_2_quonFallingFactorial ≤ CausalTierNode.p6_2_masterSynthesis ∧
    q ^ (k * (k - 1) / 2) • (b i ^ k * a i ^ k) =
      InfoGeometry.Algebraic.QLambdaTwistorZornBridge.orderedRangeProd
        (fun m => InfoGeometry.Algebraic.QLambdaTwistorZornBridge.modeOp b a i -
          (InfoGeometry.Algebraic.QLambdaTwistorZornBridge.qInteger q m * lam i) • (1 : A)) k ∧
    InfoGeometry.Canonical.ZornVectorMatrixExplicit.zornMul
      (InfoGeometry.Algebraic.QLambdaTwistorZornBridge.zornInfinityTwistor Λ)
      (InfoGeometry.Algebraic.QLambdaTwistorZornBridge.zornInfinityTwistor Λ) =
      InfoGeometry.Canonical.ZornVectorMatrixExplicit.scalarZorn (Λ / 6) :=
  ⟨causalPoset_all_below_master .p0_0_proofVsProse,
   causalPoset_all_below_master .p0_1_peirceTwoIdempotent,
   causalPoset_all_below_master .p0_2_quonFallingFactorial,
   InfoGeometry.Algebraic.QLambdaTwistorZornBridge.quon_falling_factorial a b q lam hrel i k,
   InfoGeometry.Algebraic.QLambdaTwistorZornBridge.zornInfinityTwistor_sq Λ⟩

/-- **Tier 1 Anchor (`P1.0`–`P1.2`):**
Hestenes–Krein `{J, G, I}`, `HestenesBivectorSpinLift`, `ChiralDoubledRealBlock`,
`ChiralRealHyperbolicRotor`, `HestenesLoxodromicRotor`/`Casimirs`, `SplitOctonionHopfNullCone`,
`SplitOctonionDerivationAutomorphism`, `SplitOctonionicJordanCayleyBoundary`, and
`HypercomplexLoxodromicOctonionKKT`. -/
theorem tier1_anchor_realization
    {H : Type*} [AddCommGroup H] [Module ℝ H]
    (B_spin : Module.End ℝ H) (hB_spin : InfoGeometry.Algebra.Clifford.IsChiralBivector B_spin)
    (K_lox I_lox : H →ₗ[ℝ] H) (v_lox : H)
    (X : InfoGeometry.Canonical.SplitOctonionHopfNullCone.HermitianCoordinates)
    (g : InfoGeometry.Algebra.SplitOctonionDerivationAutomorphism.SplitOctonionAutomorphism)
    (hg : ∀ Y, InfoGeometry.Algebra.SplitOctonionZorn.SplitOctonion.conj (g.toLinearEquiv Y) =
      g.toLinearEquiv (InfoGeometry.Algebra.SplitOctonionZorn.SplitOctonion.conj Y))
    (Y : InfoGeometry.Algebra.SplitOctonionZorn.SplitOctonion)
    (K A_alg : Type*) [Ring K] [NonAssocSemiring A_alg] [SMul K A_alg]
    [InfoGeometry.Algebra.SplitJordanSpinor.SplitCompositionAlgebra K A_alg]
    (B_oct : InfoGeometry.Algebra.SplitOctonionicJordanCayleyBoundary.SplitOctonionicBoundary K A_alg)
    (η θ : ℝ) :
    CausalTierNode.p1_0_hestenesKreinSL2 ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p1_1_bivectorRotors ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p1_2_splitOctonionZorn ≤ CausalTierNode.p6_2_masterSynthesis ∧
    InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenesJ2 *
        InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenesG2 ≠
      InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenesG2 *
        InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenesJ2 ∧
    B_spin ^ 4 = 1 ∧
    (InfoGeometry.Algebra.doubledSwap (H := H)).toLinearMap.comp
      ((InfoGeometry.Algebra.doubledKreinEta (H := H)).comp
        (InfoGeometry.Algebra.doubledSwap (H := H)).symm.toLinearMap) =
      -(InfoGeometry.Algebra.doubledKreinEta (H := H)) ∧
    InfoGeometry.Canonical.realLoxodromicAction K_lox I_lox η θ v_lox =
      (Real.cosh η * Real.cos θ) • v_lox +
        (Real.sinh η * Real.cos θ) • K_lox v_lox +
        (Real.cosh η * Real.sin θ) • I_lox v_lox +
        (Real.sinh η * Real.sin θ) • K_lox (I_lox v_lox) ∧
    InfoGeometry.Canonical.loxodromicScalarInvariant η θ ^ 2 +
      InfoGeometry.Canonical.loxodromicPseudoscalarInvariant η θ ^ 2 =
      InfoGeometry.Canonical.loxodromicNormSquare η θ ^ 2 ∧
    InfoGeometry.Canonical.SplitOctonionHopfNullCone.realSplit55
      (InfoGeometry.Canonical.SplitOctonionHopfNullCone.toDiagonal X) =
      InfoGeometry.Canonical.SplitOctonionHopfNullCone.determinant X ∧
    InfoGeometry.Algebra.SplitOctonionZorn.SplitOctonion.zornDet (g.toLinearEquiv Y) =
      InfoGeometry.Algebra.SplitOctonionZorn.SplitOctonion.zornDet Y ∧
    InfoGeometry.Algebra.SplitJordanSpinor.SplitCompositionAlgebra.q
      (K := K) (A := A_alg) + 2 = 10 ∧
    InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT.loxK4 *
      InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT.loxK4 = 1 :=
  ⟨causalPoset_all_below_master .p1_0_hestenesKreinSL2,
   causalPoset_all_below_master .p1_1_bivectorRotors,
   causalPoset_all_below_master .p1_2_splitOctonionZorn,
   InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenes_mat2_noncomm,
   InfoGeometry.Algebra.Clifford.bivector_pow_four B_spin hB_spin,
   InfoGeometry.Algebra.doubledSwap_conjugates_eta,
   InfoGeometry.Canonical.realLoxodromicAction_four_channel K_lox I_lox η θ v_lox,
   InfoGeometry.Canonical.loxodromic_invariant_pythagorean η θ,
   InfoGeometry.Canonical.SplitOctonionHopfNullCone.realSplit55_toDiagonal X,
   g.preserves_zornDet hg Y,
   B_oct.ambient_dimension_eq_ten,
   InfoGeometry.Algebra.HypercomplexLoxodromicOctonionKKT.loxK4_sq⟩

/-- **Tier 2 Anchor (`P2.0`–`P2.2`):**
Unilateral shift PG guard (`KreinAnalyticUniformAndLivsic`), `PeircePotapovGinzburgCayley`,
`CayleyPenroseUnitaryHopf` / `CayleyPenroseCompactification`, and Zorn–Klein `Λ`-infinity twistor. -/
theorem tier2_anchor_realization
    (X : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime)
    (hX : Xᴴ = X)
    (Y : InfoGeometry.Twistor.PenroseIncidence.ComplexSpacetime)
    (hY : Y.IsHermitian)
    (φ : ℝ) :
    CausalTierNode.p2_0_cayleyBiZP ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p2_1_loxodromicPGJulia ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p2_2_cayleyPenroseZornKlein ≤ CausalTierNode.p6_2_masterSynthesis ∧
    ¬ IsUnit (InfoGeometry.Algebra.PotapovGinzburg.denominator
      InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic.P_shift
      InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic.W_shift) ∧
    (InfoGeometry.Twistor.CayleyPenroseUnitaryHopf.cayleyPenrose X)ᴴ *
      InfoGeometry.Twistor.CayleyPenroseUnitaryHopf.cayleyPenrose X = 1 ∧
    InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose Y ∈
      Matrix.unitaryGroup (Fin 2) ℂ ∧
    InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.splitHopfProj
      InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenesJ2
      (InfoGeometry.Algebraic.PeircePotapovGinzburg.boostMatrix φ) *
      InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.splitHopfProj
        InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.hestenesJ2
        (InfoGeometry.Algebraic.PeircePotapovGinzburg.boostMatrix φ) = 1 :=
  ⟨causalPoset_all_below_master .p2_0_cayleyBiZP,
   causalPoset_all_below_master .p2_1_loxodromicPGJulia,
   causalPoset_all_below_master .p2_2_cayleyPenroseZornKlein,
   InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic.W_shift_denominator_not_isUnit,
   (InfoGeometry.Twistor.CayleyPenroseUnitaryHopf.cayleyPenrose_unitary X hX).1,
   InfoGeometry.Twistor.CayleyPenroseCompactification.cayleyPenrose_mem_unitaryGroup hY,
   (InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.splitHopfProj_boostMatrix_krein φ).1⟩

/-- **Tier 3 Anchor (`P3.0`–`P3.2`):**
Twisted Split Hopf (`ModularDoubledRealHopfFibration`/`Transport`/`SplitQuaternionDoubledHopf`),
Real Hestenes Tube (`RealBicomplexTwistedTubeKrein`, `ForwardTubeCoherentPacket`), and
Para-Kähler / Dikin KMS (`KreinParaKahlerTwinWaveBridge`, `ParaKahlerDikinKMS`,
`CayleyHestenesKreinSplitQuaternionBridge`). -/
theorem tier3_anchor_realization
    {X_t : Type*} (G : InfoGeometry.Categorical.ModularDoubledRealHopfTransport.V4Grading X_t)
    (x y : Fin 4 → ℝ)
    (u : InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge.PairState) :
    CausalTierNode.p3_0_twistedSplitHopf ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p3_1_realHestenesTube ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p3_2_paraKahlerDikin ≤ CausalTierNode.p6_2_masterSynthesis ∧
    Function.Involutive G.gradeAB ∧
    InfoGeometry.Categorical.SplitQuaternionDoubledHopf.doubledHopf.baseTwist
      (InfoGeometry.Projective.SplitQuaternionHopf.hopf
        InfoGeometry.Projective.SplitQuaternionHopf.northPole) ≠
      InfoGeometry.Projective.SplitQuaternionHopf.hopf
        InfoGeometry.Projective.SplitQuaternionHopf.northPole ∧
    InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.omega4 *
      InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.omega4 = -1 ∧
    (2 • (-(InfoGeometry.Canonical.ForwardTubeCoherentPacket.RealRotor.rotorJ •
      (1 : InfoGeometry.Canonical.ForwardTubeCoherentPacket.M2R))) *
      (InfoGeometry.Canonical.ForwardTubeCoherentPacket.tubePlus x y -
        InfoGeometry.Canonical.ForwardTubeCoherentPacket.revDag
          (InfoGeometry.Canonical.ForwardTubeCoherentPacket.tubePlus x y)) =
      4 • InfoGeometry.Canonical.ForwardTubeCoherentPacket.pauliRotor4Vec y) ∧
    InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge.symplecticComplex
      (InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge.paraSwap u) =
      InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge.kreinSign u ∧
    InfoGeometry.Canonical.SplitComplex.mul InfoGeometry.Canonical.SplitComplex.e_plus
      InfoGeometry.Canonical.SplitComplex.e_plus = InfoGeometry.Canonical.SplitComplex.e_plus ∧
    InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge.cayleyHestenesK *
      InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge.cayleyKreinEta =
      -(InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge.cayleyKreinEta *
        InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge.cayleyHestenesK) :=
  ⟨causalPoset_all_below_master .p3_0_twistedSplitHopf,
   causalPoset_all_below_master .p3_1_realHestenesTube,
   causalPoset_all_below_master .p3_2_paraKahlerDikin,
   InfoGeometry.Categorical.ModularDoubledRealHopfTransport.V4Grading.gradeAB_involutive G,
   InfoGeometry.Categorical.SplitQuaternionDoubledHopf.baseTwist_nontrivial,
   InfoGeometry.Canonical.RealBicomplexTwistedTubeKrein.omega4_sq,
   (InfoGeometry.Canonical.HestenesKreinHopfLoxodromicTube.forwardTube_packet_cayley_bridge x y).1,
   InfoGeometry.Canonical.KreinParaKahlerTwinWaveBridge.symplecticComplex_paraSwap u,
   InfoGeometry.Canonical.SplitComplex.idempotent_plus,
   InfoGeometry.Canonical.CayleyHestenesKreinSplitQuaternionBridge.cayleyHestenesK_eta_anticommute⟩

/-- **Tier 4 Anchor (`P4.0`–`P4.2`):**
`ThermodynamicSL2MobiusFlow`, `ComplexSL2IwasawaAndHyperbolicPolar`, `MoebiusDiagonalPolar`,
`IwasawaOperatorTwinLoxodromic`, `CoadjointBivectorMetriplectic`, and Talmi–Moshinsky +
index-3 BCH + range-projected Newton–Schulz (`NewtonSchulzClineDrazinBridge`). -/
theorem tier4_anchor_realization
    (translation dilation specialConformal : ℝ) (t : ℂ) (parameter : ℂ)
    (c1 s1 c2 s2 : ℂ) :
    CausalTierNode.p4_0_iwasawaKAN ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p4_1_coadjointPlucker ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p4_2_talmiBCHRangeNS ≤ CausalTierNode.p6_2_masterSynthesis ∧
    Matrix.det (InfoGeometry.Topology.ThermodynamicSL2MobiusFlow.thermodynamicSL2MatrixFlow
      translation dilation specialConformal t) = 1 ∧
    (∃ M N : Matrix (Fin 2) (Fin 2) ℂ, M * N ≠ N * M) ∧
    Matrix.trace (InfoGeometry.Algebra.MoebiusTraceInvariant.diagonalRepresentative parameter) ^ 2 -
      4 * (InfoGeometry.Algebra.MoebiusTraceInvariant.diagonalRepresentative parameter).det =
      (parameter - parameter⁻¹) ^ 2 ∧
    InfoGeometry.Algebra.IwasawaOperatorTwinLoxodromic.rotor Complex.I c1 s1 *
        InfoGeometry.Algebra.IwasawaOperatorTwinLoxodromic.rotor Complex.I c2 s2 =
      InfoGeometry.Algebra.IwasawaOperatorTwinLoxodromic.rotor Complex.I
        (c1 * c2 - s1 * s2) (s1 * c2 + c1 * s2) ∧
    InfoGeometry.Algebra.FiniteSpin.J_plus * InfoGeometry.Algebra.FiniteSpin.J_minus ≠
      InfoGeometry.Algebra.FiniteSpin.J_minus * InfoGeometry.Algebra.FiniteSpin.J_plus ∧
    (InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic.P_mat :
        Matrix (Fin 2) (Fin 2) ℝ) *
        InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic.F_mat ≠
      InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic.F_mat *
        InfoGeometry.SuperMetriplectic.CoadjointPluckerMetriplectic.P_mat :=
  ⟨causalPoset_all_below_master .p4_0_iwasawaKAN,
   causalPoset_all_below_master .p4_1_coadjointPlucker,
   causalPoset_all_below_master .p4_2_talmiBCHRangeNS,
   InfoGeometry.Topology.ThermodynamicSL2MobiusFlow.thermodynamicSL2MatrixFlow_det
     translation dilation specialConformal t,
   InfoGeometry.Algebra.ComplexSL2IwasawaAndHyperbolicPolar.matrix_carrier_Complex_noncommutative,
   InfoGeometry.Algebra.MoebiusDiagonalPolar.diagonal_discriminant_factorization parameter,
   InfoGeometry.Algebra.IwasawaOperatorTwinLoxodromic.rotor_mul
     Complex.I Complex.I_mul_I c1 s1 c2 s2,
   InfoGeometry.Algebra.IwasawaOperatorTwinLoxodromic.iwasawa_spin_carrier_noncomm,
   InfoGeometry.Algebraic.CoadjointBivectorMetriplectic.coadjoint_mat2_noncomm_witness⟩

/-- **Tier 5 Anchor (`P5.0`–`P5.2`):**
`WallpaperMoebiusKMS`, `tomita_reciprocal_spectral_unbounded`, Longo cutting & spectral-gap
separation & Avron–Seiler–Simon & `dS_d` Scarf / Livšic (`KreinAnalyticUniformAndLivsic`). -/
theorem tier5_anchor_realization
    (stripe : InfoGeometry.Topology.ThermalStripe) (p : InfoGeometry.Topology.StripePoint)
    (lam t : ℝ) (hlam : 1 < lam) (ht : 0 < t) (l d : ℕ) :
    CausalTierNode.p5_0_tomitaModularGroup ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p5_1_longoCuttingGapASS ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p5_2_derezinskiGassLivsic ≤ CausalTierNode.p6_2_masterSynthesis ∧
    (InfoGeometry.Topology.canonical_tt_map stripe).Delta_half
      ((InfoGeometry.Topology.canonical_tt_map stripe).J p) =
      InfoGeometry.Topology.moebius_glide stripe p ∧
    1 < (lam⁻¹) ^ (-t) ∧
    (Real.cos (Real.pi * ((l : ℝ) + ((d : ℝ) - 2) / 2)) = 0 ↔ Odd d) :=
  ⟨causalPoset_all_below_master .p5_0_tomitaModularGroup,
   causalPoset_all_below_master .p5_1_longoCuttingGapASS,
   causalPoset_all_below_master .p5_2_derezinskiGassLivsic,
   InfoGeometry.Topology.tomita_is_moebius_glide stripe p,
   InfoGeometry.Algebraic.CoadjointBivectorMetriplectic.tomita_reciprocal_spectral_unbounded
     lam t hlam ht,
   InfoGeometry.OperatorAlgebra.KreinAnalyticUniformAndLivsic.deSitter_scarf_reflectionless_iff_odd
     l d⟩

/-- **Tier 6 Anchor (`P6.0`–`P6.2`):**
`OperatorSiegelModularForms`, Narain `II_{5,5}` uniqueness, `OG(5,10)^+` `SL(5)` pure-spinor
BRST nilpotency, Atiyah (1987) `φ = -(1/3)ψ` coincidence, and top causal synthesis `P6.2`. -/
theorem tier6_anchor_realization
    {B : Type*} [Ring B] [StarRing B]
    (M : InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2 B)
    (A : SL2Z) (n : ℕ) (hn : 1 ≤ n) :
    CausalTierNode.p6_0_siegelModularForms ≤ CausalTierNode.p6_2_masterSynthesis ∧
    CausalTierNode.p6_1_atiyahSignatureCocycle ≤ CausalTierNode.p6_2_masterSynthesis ∧
    InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2.comp M
      (InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2.inv M) =
      InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2.one ∧
    ((2 * (n : ℤ) - (2 : ℤ) ^ n + 2 + (n : ℤ) * ((n : ℤ) - 1) = 0) ↔ n = 5) ∧
    meyerPhi A = -(1 / 3 : ℝ) * rademacherPsiExplicit A ∧
    (∀ u : CausalTierNode, ¬ Relation.TransGen causalEdge u u) :=
  ⟨causalPoset_all_below_master .p6_0_siegelModularForms,
   causalPoset_all_below_master .p6_1_atiyahSignatureCocycle,
   InfoGeometry.ModularForms.OperatorSiegel.SymplecticBlock2.comp_inv_eq_one M,
   pureSpinor_centralCharge_zero_iff_five n hn,
   meyerPhi_eq_neg_one_third_rademacherPsiExplicit A,
   causalPoset_acyclic⟩

end CausalPoset7Tier

end InfoGeometry.Canonical.UnifiedCausalPosetSynthesis
