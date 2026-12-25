/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.MajoranaGaudinArnoldBridge
import InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
import InfoGeometry.Nuclear.PairContactOperator
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega

/-!
# Logarithmic residues, exact one-pair Richardson states, and Majorana data

This module reuses the existing KZ/Gaudin/Richardson and Majorana polynomial owners,
and connects their scalar root equation to an explicit finite reduced-pairing
operator. It establishes:

* the scalar coefficient in a Gaudin summand is the logarithmic derivative of the
  puncture difference, and its cross derivative is the rational kernel;
* a non-colliding stationary Richardson root gives an explicit eigenvector of
  the reduced pairing Hamiltonian in its exact one-pair sector; repeated shell
  energies encode orbital degeneracies;
* for one explicit spin-`5/2` Dicke vector, the arithmetic mean of its five
  stereographic Majorana stars vanishes while its `J_z` weight moment does not.

The latter uses the repository's convention `n_z = (1 - |z|²)/(1 + |z|²)`.
It is the unweighted Euclidean average of the stars, and is distinguished from
the spin-state Cartan moment. The imported owners supply the algebraic KZ
flatness, abstract Gaudin commutativity, and finite-coupling Richardson root
derivative used below.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge

open scoped BigOperators
open InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
open InfoGeometry.Canonical.MajoranaGaudinArnoldBridge
open InfoGeometry.Canonical.ArnoldKZFlatnessBridge
open InfoGeometry.Nuclear.PairContactOperator

/-! ## The projective logarithmic residue used by Gaudin operators -/

/-- Away from the diagonal, the logarithmic differential of the puncture
difference `z - w` has coefficient `(z - w)⁻¹`. This is stated via `logDeriv`
so it does not choose a global branch of the complex logarithm. -/
theorem punctureDifference_logDeriv {z w : ℂ} :
    logDeriv (fun x : ℂ => x - w) z = (z - w)⁻¹ := by
  rw [logDeriv_apply]
  simp

/-- Differentiating the logarithmic-residue coefficient in the second puncture
gives the invariant rational kernel `(z - w)⁻²`. -/
theorem punctureDifference_mixedKernel {z w : ℂ} (hzw : z ≠ w) :
    HasDerivAt (fun w' : ℂ => logDeriv (fun x : ℂ => x - w') z)
      ((z - w) ^ 2)⁻¹ w := by
  have hcoef : (fun w' : ℂ => logDeriv (fun x : ℂ => x - w') z) =
      fun w' => (z - w')⁻¹ := by
    funext w'
    rw [punctureDifference_logDeriv]
  rw [hcoef]
  have hlinear : HasDerivAt (fun w' : ℂ => z - w') (-1) w := by
    simpa using (hasDerivAt_id w).const_sub z
  convert hlinear.inv (sub_ne_zero.mpr hzw) using 1
  · ring

/-- The coefficient in each Gaudin summand is exactly the local logarithmic
residue coefficient. Injectivity of the puncture configuration supplies the
off-diagonal noncollision hypotheses. -/
theorem gaudinHamiltonian_as_logResidues {n : ℕ} {A : Type*}
    [Ring A] [Algebra ℂ A]
    (z : Fin n → ℂ) (hz : Function.Injective z)
    (R : InfinitesimalBraidResidues n A) (a : Fin n) :
    gaudinHamiltonian z R a =
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => b ≠ a),
        logDeriv (fun x : ℂ => x - z b) (z a) • R.residue a b := by
  unfold gaudinHamiltonian
  refine Finset.sum_congr rfl ?_
  intro b hb
  have hba : z a ≠ z b := fun h => (Finset.mem_filter.mp hb).2 (hz h).symm
  rw [punctureDifference_logDeriv]

/-! ## Exact reduced pairing operator in the one-pair sector -/

/-- The canonical identification of a one-pair configuration with its
occupied orbital. This is the basis map from `Fin Ω` to the repository's
`PairConfig Ω 1` carrier. -/
def onePairConfigPoint {Ω : ℕ} (i : Fin Ω) : PairConfig Ω 1 :=
  ⟨{i}, by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.singleton_subset_iff.mpr (Finset.mem_univ i), by simp⟩⟩

/-- One-pair configurations and single orbital labels are bijective. -/
noncomputable def onePairConfigEquiv (Ω : ℕ) : Fin Ω ≃ PairConfig Ω 1 :=
  Equiv.ofBijective onePairConfigPoint (by
    constructor
    · intro i j hij
      have hset : ({i} : Finset (Fin Ω)) = {j} := congrArg Subtype.val hij
      exact Finset.singleton_inj.mp hset
    · intro S
      have hcard : S.1.card = 1 := (Finset.mem_powersetCard.mp S.2).2
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      refine ⟨i, ?_⟩
      apply PairConfig.ext
      exact hi.symm)

/-- The reduced BCS Hamiltonian on its one-pair basis.  The basis index labels
one time-reversed pair orbital; repeated values of `energies` represent
degenerate orbitals.  The signed coupling convention is
`H = diag(2 εᵢ) + G · 1`, i.e. the matrix of
`Σᵢ 2 εᵢ Nᵢ + G Σᵢⱼ Pᵢ† Pⱼ` on the one-pair sector. -/
def onePairReducedPairingHamiltonian {n : ℕ}
    (energies : Fin n → ℂ) (G : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (if i = j then 2 * energies i else 0) + G

/-- The existing degenerate nuclear pairing operator on `PairConfig Ω 1`
has the rank-one attractive one-pair matrix after the singleton basis map.
This is an entrywise representation equality, with real coupling `g` and
Hamiltonian coefficient `-g`. -/
theorem pairContact_onePair_reindex (Ω : ℕ) (g : ℝ) :
    Matrix.reindex (onePairConfigEquiv Ω).symm (onePairConfigEquiv Ω).symm
        ((pairingHamiltonian Ω 1 g).map (fun x : ℝ => (x : ℂ))) =
      onePairReducedPairingHamiltonian (fun _ : Fin Ω => 0) (-(g : ℂ)) := by
  ext i j
  change ((pairingHamiltonian Ω 1 g
      (onePairConfigPoint i) (onePairConfigPoint j) : ℝ) : ℂ) = _
  rw [pairingHamiltonian]
  by_cases hij : i = j
  · subst j
    simp [onePairConfigPoint, pairAdjacency, onePairReducedPairingHamiltonian]
  · have hleft : ({i} : Finset (Fin Ω)) \ {j} = {i} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hki, _⟩
        exact hki
      · intro hki
        subst k
        exact ⟨rfl, hij⟩
    have hright : ({j} : Finset (Fin Ω)) \ {i} = {j} := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro ⟨hkj, _⟩
        exact hkj
      · intro hkj
        subst k
        exact ⟨rfl, fun hji => hij hji.symm⟩
    simp [onePairConfigPoint, pairAdjacency, onePairReducedPairingHamiltonian,
      hij, hleft, hright]

/-- One-pair Richardson Bethe vector with pair energy `2t`. -/
def onePairRichardsonVector {n : ℕ}
    (energies : Fin n → ℂ) (t : ℂ) : Fin n → ℂ :=
  fun i => (2 * energies i - 2 * t)⁻¹

/-- The rank-one secular equation for the one-pair reduced pairing operator.
It is exactly the finite-coupling Richardson residual with one simple root and
one unit-degeneracy entry per pair orbital. -/
def onePairRichardsonResidual {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ) : ℂ :=
  1 / G + ∑ i : Fin n, onePairRichardsonVector energies t i

private theorem onePair_denominator_ne_zero {n : ℕ}
    (energies : Fin n → ℂ) (t : ℂ)
    (havoid : ∀ i, t ≠ energies i) (i : Fin n) :
    2 * energies i - 2 * t ≠ 0 := by
  have hdiff : energies i - t ≠ 0 := sub_ne_zero.mpr (Ne.symm (havoid i))
  have hmul : (2 : ℂ) * (energies i - t) ≠ 0 :=
    mul_ne_zero (by norm_num) hdiff
  convert hmul using 1
  ring

/-- Rewriting the owner Richardson residual on a one-root configuration gives
the secular equation for the explicit one-pair Hamiltonian. -/
theorem onePairRichardsonResidual_eq_owner {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ)
    (havoid : ∀ i, t ≠ energies i) :
    onePairRichardsonResidual G energies t =
      richardsonBetheResidual G energies (fun _ => 1)
        (fun _ : Fin 1 => t) 0 t := by
  have hcoeff (i : Fin n) :
      ((1 : ℂ) / 2) / (t - energies i) =
        -onePairRichardsonVector energies t i := by
    have ht : t - energies i ≠ 0 := sub_ne_zero.mpr (havoid i)
    calc
      ((1 : ℂ) / 2) / (t - energies i) =
          (2 * (t - energies i))⁻¹ := by
            field_simp [ht]
      _ = -onePairRichardsonVector energies t i := by
        rw [onePairRichardsonVector,
          show 2 * energies i - 2 * t = -(2 * (t - energies i)) by ring,
          inv_neg]
        ring
  have hsum :
      (∑ i : Fin n, ((1 : ℂ) / 2) / (t - energies i)) =
        -(∑ i : Fin n, onePairRichardsonVector energies t i) := by
    calc
      (∑ i : Fin n, ((1 : ℂ) / 2) / (t - energies i)) =
          ∑ i : Fin n, -onePairRichardsonVector energies t i :=
            Finset.sum_congr rfl (fun i _ => hcoeff i)
      _ = -(∑ i : Fin n, onePairRichardsonVector energies t i) :=
            by simp
  have howner :
      richardsonBetheResidual G energies (fun _ => 1)
          (fun _ : Fin 1 => t) 0 t =
        1 / G - ∑ i : Fin n, ((1 : ℂ) / 2) / (t - energies i) := by
    simp [richardsonBetheResidual]
  rw [onePairRichardsonResidual, howner, hsum]
  ring

/-- The one-pair Hamiltonian acts by the one-body energy plus the collective
pair-scattering rank-one term. -/
theorem onePairReducedPairingHamiltonian_mulVec_apply {n : ℕ}
    (energies : Fin n → ℂ) (G : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (onePairReducedPairingHamiltonian energies G).mulVec v i =
      2 * energies i * v i + G * ∑ j : Fin n, v j := by
  change (∑ j : Fin n,
      ((if i = j then 2 * energies i else 0) + G) * v j) = _
  have hdiag :
      (∑ j : Fin n, if i = j then (2 * energies i) * v j else 0) =
        2 * energies i * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  calc
    (∑ j : Fin n,
        ((if i = j then 2 * energies i else 0) + G) * v j) =
      ∑ j : Fin n,
        ((if i = j then (2 * energies i) * v j else 0) + G * v j) := by
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j
          · subst j
            simp
            ring
          · simp [hij]
    _ = (∑ j : Fin n, if i = j then (2 * energies i) * v j else 0) +
        G * ∑ j : Fin n, v j := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = 2 * energies i * v i + G * ∑ j : Fin n, v j := by rw [hdiag]

/-- Exact eigenvector theorem for the finite one-pair reduced pairing operator.
The eigenvalue is twice the Richardson root `t`; root non-collision makes the
Bethe vector well-defined, and the stationary equation supplies its secular
normalization. -/
theorem onePairRichardsonVector_eigenpair {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ)
    (hG : G ≠ 0) (havoid : ∀ i, t ≠ energies i)
    (hstationary : onePairRichardsonResidual G energies t = 0) :
    (onePairReducedPairingHamiltonian energies G).mulVec
        (onePairRichardsonVector energies t) =
      (2 * t) • onePairRichardsonVector energies t := by
  have hsum : G * (∑ i : Fin n, onePairRichardsonVector energies t i) = -1 := by
    have hmul := congrArg (fun x : ℂ => G * x) hstationary
    unfold onePairRichardsonResidual at hmul
    rw [mul_add, mul_div_cancel₀ 1 hG, mul_zero] at hmul
    exact eq_neg_of_add_eq_zero_right hmul
  ext i
  rw [onePairReducedPairingHamiltonian_mulVec_apply]
  have hden := onePair_denominator_ne_zero energies t havoid i
  have hinv : (2 * energies i - 2 * t) *
      onePairRichardsonVector energies t i = 1 :=
    mul_inv_cancel₀ hden
  calc
    2 * energies i * onePairRichardsonVector energies t i +
        G * ∑ j : Fin n, onePairRichardsonVector energies t j =
      (2 * t) * onePairRichardsonVector energies t i +
        ((2 * energies i - 2 * t) *
          onePairRichardsonVector energies t i +
          G * ∑ j : Fin n, onePairRichardsonVector energies t j) := by ring
    _ = (2 * t) * onePairRichardsonVector energies t i + (1 + -1) := by
      rw [hinv, hsum]
    _ = (2 * t) * onePairRichardsonVector energies t i := by ring

/-- Every eigenvector away from the free pair energies is proportional to the
Richardson vector. The proportionality coefficient is the collective pair
scattering amplitude `-G ∑ᵢ vᵢ`. -/
theorem onePairEigenvector_scalar_multiple {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ)
    (havoid : ∀ i, t ≠ energies i) (v : Fin n → ℂ)
    (heigen : (onePairReducedPairingHamiltonian energies G).mulVec v =
      (2 * t) • v) :
    v = (-(G * ∑ i : Fin n, v i)) •
      onePairRichardsonVector energies t := by
  ext i
  change v i = (-(G * ∑ j : Fin n, v j)) *
    onePairRichardsonVector energies t i
  have hrow :
      2 * energies i * v i + G * ∑ j : Fin n, v j =
        (2 * t) * v i := by
    have hi := congrFun heigen i
    rw [onePairReducedPairingHamiltonian_mulVec_apply] at hi
    simpa [Pi.smul_apply, smul_eq_mul] using hi
  have hden := onePair_denominator_ne_zero energies t havoid i
  have hcomponent :
      (2 * energies i - 2 * t) * v i = -(G * ∑ j : Fin n, v j) := by
    calc
      (2 * energies i - 2 * t) * v i =
          2 * energies i * v i - (2 * t) * v i := by ring
      _ = -(G * ∑ j : Fin n, v j) := by rw [← hrow]; ring
  calc
    v i = v i * ((2 * energies i - 2 * t) *
        (2 * energies i - 2 * t)⁻¹) := by
          rw [mul_inv_cancel₀ hden, mul_one]
    _ = ((2 * energies i - 2 * t) * v i) *
        (2 * energies i - 2 * t)⁻¹ := by ring
    _ = (-(G * ∑ j : Fin n, v j)) *
        onePairRichardsonVector energies t i := by
          rw [hcomponent, onePairRichardsonVector]

/-- The Bethe vector is nonzero on a nonempty pair-orbital space when the
Richardson root avoids all shell energies. -/
theorem onePairRichardsonVector_ne_zero {n : ℕ}
    (energies : Fin n → ℂ) (t : ℂ) (hn : 0 < n)
    (havoid : ∀ i, t ≠ energies i) :
    onePairRichardsonVector energies t ≠ 0 := by
  intro hzero
  let i : Fin n := ⟨0, hn⟩
  have hcomponent : onePairRichardsonVector energies t i = 0 := by
    simpa using congrFun hzero i
  have hnonzero : onePairRichardsonVector energies t i ≠ 0 := by
    simp [onePairRichardsonVector,
      onePair_denominator_ne_zero energies t havoid i]
  exact hnonzero hcomponent

/-- With real shell energies and real coupling, the reduced pairing matrix is
Hermitian. -/
theorem onePairReducedPairingHamiltonian_hermitian {n : ℕ}
    (energies : Fin n → ℂ) (G : ℂ)
    (hG : star G = G) (henergy : ∀ i, star (energies i) = energies i) :
    (onePairReducedPairingHamiltonian energies G).conjTranspose =
      onePairReducedPairingHamiltonian energies G := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [onePairReducedPairingHamiltonian, hG, henergy]
  · simp [onePairReducedPairingHamiltonian, hG, hij, eq_comm]

/-- A stationary root factor of the repository's finite-coupling Richardson
master function produces the explicit one-pair eigenstate. -/
theorem richardsonStationarity_gives_onePair_eigenpair {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ)
    (hG : G ≠ 0) (havoid : ∀ i, t ≠ energies i)
    (hstationary :
      logDeriv
        (richardsonRootFactor G energies (fun _ => 1)
          (fun _ : Fin 1 => t) 0) t = 0) :
    (onePairReducedPairingHamiltonian energies G).mulVec
        (onePairRichardsonVector energies t) =
      (2 * t) • onePairRichardsonVector energies t := by
  have hother : ∀ j : Fin 1, j ≠ 0 → t ≠ (fun _ : Fin 1 => t) j := by
    intro j hj
    fin_cases j
    exact (hj rfl).elim
  have hroot := (richardsonRootFactor_stationary_iff G energies (fun _ => 1)
      (fun _ : Fin 1 => t) 0 t havoid hother).mp hstationary
  rw [← onePairRichardsonResidual_eq_owner G energies t havoid] at hroot
  exact onePairRichardsonVector_eigenpair G energies t hG havoid hroot

/-- A non-colliding stationary Richardson root gives a nonzero eigenvector of
the finite one-pair reduced pairing Hamiltonian. -/
theorem richardsonStationarity_gives_nonzero_onePair_eigenpair {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ) (hn : 0 < n)
    (hG : G ≠ 0) (havoid : ∀ i, t ≠ energies i)
    (hstationary :
      logDeriv
        (richardsonRootFactor G energies (fun _ => 1)
          (fun _ : Fin 1 => t) 0) t = 0) :
    onePairRichardsonVector energies t ≠ 0 ∧
      (onePairReducedPairingHamiltonian energies G).mulVec
        (onePairRichardsonVector energies t) =
          (2 * t) • onePairRichardsonVector energies t := by
  exact ⟨onePairRichardsonVector_ne_zero energies t hn havoid,
    richardsonStationarity_gives_onePair_eigenpair
      G energies t hG havoid hstationary⟩

/-- In the non-collision region, the finite-coupling one-pair Richardson
equation is equivalent to existence of a nonzero eigenstate at energy `2t`.
This characterizes the full one-pair eigenspace away from the free shell poles. -/
theorem onePairRichardsonResidual_iff_eigenpair {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ)
    (hn : 0 < n) (hG : G ≠ 0) (havoid : ∀ i, t ≠ energies i) :
    onePairRichardsonResidual G energies t = 0 ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧
        (onePairReducedPairingHamiltonian energies G).mulVec v =
          (2 * t) • v := by
  constructor
  · intro hroot
    exact ⟨onePairRichardsonVector energies t,
      onePairRichardsonVector_ne_zero energies t hn havoid,
      onePairRichardsonVector_eigenpair G energies t hG havoid hroot⟩
  · rintro ⟨v, hvne, heigen⟩
    let c : ℂ := -(G * ∑ i : Fin n, v i)
    let S : ℂ := ∑ i : Fin n, onePairRichardsonVector energies t i
    have hvform := onePairEigenvector_scalar_multiple G energies t havoid v heigen
    have hc : c ≠ 0 := by
      intro hczero
      apply hvne
      calc
        v = c • onePairRichardsonVector energies t := by simpa [c] using hvform
        _ = 0 := by rw [hczero]; simp
    have hsum : (∑ i : Fin n, v i) = c * S := by
      calc
        (∑ i : Fin n, v i) =
            ∑ i : Fin n, c * onePairRichardsonVector energies t i := by
              apply Finset.sum_congr rfl
              intro i _
              simpa [c, Pi.smul_apply, smul_eq_mul] using congrFun hvform i
        _ = c * S := by
              dsimp [S]
              rw [← Finset.mul_sum]
    have hfixed : c = -(G * (c * S)) := by
      calc
        c = -(G * ∑ i : Fin n, v i) := rfl
        _ = -(G * (c * S)) := by rw [hsum]
    have hproduct : c * (1 + G * S) = 0 := by
      calc
        c * (1 + G * S) = c + G * (c * S) := by ring
        _ = -(G * (c * S)) + G * (c * S) := by
          exact congrArg (fun x : ℂ => x + G * (c * S)) hfixed
        _ = 0 := by ring
    have hsecular : 1 + G * S = 0 := (mul_eq_zero.mp hproduct).resolve_left hc
    change 1 / G + S = 0
    have hcancel : (1 / G) * G = 1 := by field_simp [hG]
    calc
      1 / G + S = 1 / G + ((1 / G) * G) * S := by
        rw [hcancel, one_mul]
      _ = (1 / G) * (1 + G * S) := by
        ring
      _ = 0 := by rw [hsecular, mul_zero]

/-- For a non-colliding one-pair root, stationarity of the existing confluent
Richardson root factor is equivalent to a nonzero eigenstate of the explicit
reduced pairing matrix. -/
theorem richardsonRootFactor_stationary_iff_onePair_eigenpair {n : ℕ}
    (G : ℂ) (energies : Fin n → ℂ) (t : ℂ)
    (hn : 0 < n) (hG : G ≠ 0) (havoid : ∀ i, t ≠ energies i) :
    logDeriv
        (richardsonRootFactor G energies (fun _ => 1)
          (fun _ : Fin 1 => t) 0) t = 0 ↔
      ∃ v : Fin n → ℂ, v ≠ 0 ∧
        (onePairReducedPairingHamiltonian energies G).mulVec v =
          (2 * t) • v := by
  have hother : ∀ j : Fin 1, j ≠ 0 → t ≠ (fun _ : Fin 1 => t) j := by
    intro j hj
    fin_cases j
    exact (hj rfl).elim
  have hstationary := richardsonRootFactor_stationary_iff G energies
    (fun _ => 1) (fun _ : Fin 1 => t) 0 t havoid hother
  have hresidual :
      richardsonBetheResidual G energies (fun _ => 1)
          (fun _ : Fin 1 => t) 0 t = 0 ↔
        onePairRichardsonResidual G energies t = 0 := by
    constructor
    · intro h
      rw [← onePairRichardsonResidual_eq_owner G energies t havoid] at h
      exact h
    · intro h
      rw [onePairRichardsonResidual_eq_owner G energies t havoid] at h
      exact h
  exact hstationary.trans (hresidual.trans
    (onePairRichardsonResidual_iff_eigenpair G energies t hn hG havoid))

/-- Direct exact bridge to the repository's degenerate pairing owner:
after the canonical singleton reindexing, its attractive one-pair Hamiltonian
has a nonzero eigenstate at `2t` exactly when the existing finite-coupling
Richardson root factor is stationary. The owner uses positive strength `g`
with Hamiltonian coefficient `-g`, hence the signed Richardson parameter is
`G = -g`. -/
theorem pairContact_onePair_richardson_iff {Ω : ℕ} (g : ℝ) (t : ℂ)
    (hΩ : 0 < Ω) (hg : 0 < g) (ht : t ≠ 0) :
    logDeriv
        (richardsonRootFactor (-(g : ℂ)) (fun _ : Fin Ω => 0)
          (fun _ => 1) (fun _ : Fin 1 => t) 0) t = 0 ↔
      ∃ v : Fin Ω → ℂ, v ≠ 0 ∧
        (Matrix.reindex (onePairConfigEquiv Ω).symm
            (onePairConfigEquiv Ω).symm
            ((pairingHamiltonian Ω 1 g).map (fun x : ℝ => (x : ℂ)))).mulVec v =
          (2 * t) • v := by
  rw [pairContact_onePair_reindex]
  exact richardsonRootFactor_stationary_iff_onePair_eigenpair
    (-(g : ℂ)) (fun _ : Fin Ω => 0) t hΩ
    (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (ne_of_gt hg)))
    (fun _ => ht)

/-! ## A concrete Majorana/Kempf--Ness Cartan-moment comparison -/

/-- The nonzero Dicke amplitude in the spin-`5/2` example. -/
def j52Amplitude : ℝ := 5 * Real.sqrt 5 / Real.sqrt 10

private theorem sqrt5_sq : (Real.sqrt 5) ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private theorem sqrt15_sq : (Real.sqrt 15) ^ 2 = 15 :=
  Real.sq_sqrt (by norm_num)

private theorem sqrt10_ne_zero : Real.sqrt 10 ≠ 0 :=
  (Real.sqrt_pos.mpr (by norm_num)).ne'

private theorem j52Amplitude_sq : j52Amplitude ^ 2 = 25 / 2 := by
  unfold j52Amplitude
  field_simp [sqrt10_ne_zero]
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10)]
  ring

private theorem sqrt10_mul_j52Amplitude :
    Real.sqrt 10 * j52Amplitude = 5 * Real.sqrt 5 := by
  unfold j52Amplitude
  field_simp [sqrt10_ne_zero]

private theorem sqrt10_mul_j52Amplitude_complex :
    (Real.sqrt 10 : ℂ) * (j52Amplitude : ℂ) =
      (5 * Real.sqrt 5 : ℝ) := by
  exact_mod_cast sqrt10_mul_j52Amplitude

/-- The unnormalized spin-`5/2` state with Dicke components `ψ₀ = 1`,
`ψ₃ = 5√5/√10`, and all other components zero. -/
def j52DickeKet (k : Fin 6) : ℂ :=
  if k.val = 0 then 1 else if k.val = 3 then (j52Amplitude : ℂ) else 0

/-- The standard `J_z` weight on the Dicke basis `k = 0,…,5`, with magnetic
weight `j-k` for `j=5/2`. -/
def j52DickeWeight (k : Fin 6) : ℝ := (5 : ℝ) / 2 - k.val

/-- Projective `J_z` moment of a nonzero spin-`5/2` vector, computed from the
standard Dicke weights and squared Hilbert amplitudes. -/
def j52JzMoment (ψ : Fin 6 → ℂ) : ℝ :=
  (∑ k : Fin 6, j52DickeWeight k * Complex.normSq (ψ k)) /
    ∑ k : Fin 6, Complex.normSq (ψ k)

/-- Its norm is nonzero, so the projective moment is defined without a zero
denominator in this example. -/
theorem j52DickeKet_normSq :
    (∑ k : Fin 6, Complex.normSq (j52DickeKet k)) = 27 / 2 := by
  simp [j52DickeKet, j52Amplitude, Complex.normSq_ofReal,
    Fin.sum_univ_succ]
  field_simp [sqrt10_ne_zero]
  norm_num

/-- Exact `J_z` moment of the same vector: `-5/18`. -/
theorem j52DickeKet_jzMoment : j52JzMoment j52DickeKet = -(5 : ℝ) / 18 := by
  unfold j52JzMoment
  simp [j52DickeKet, j52DickeWeight, j52Amplitude, Complex.normSq_ofReal,
    Fin.sum_univ_succ]
  field_simp [sqrt10_ne_zero]
  norm_num

/-- The two non-real vertices of the equilateral latitude triple. -/
private def j52LatitudeRootOne : ℂ :=
  (-(Real.sqrt 5) / 2 : ℝ) + Complex.I * ((Real.sqrt 15 / 2 : ℝ))

private def j52LatitudeRootTwo : ℂ :=
  (-(Real.sqrt 5) / 2 : ℝ) - Complex.I * ((Real.sqrt 15 / 2 : ℝ))

/-- Three cube roots of `5√5`, expressed in a real stereographic chart. -/
def j52LatitudeStar (i : Fin 3) : ℂ :=
  if i.val = 0 then (Real.sqrt 5 : ℝ)
  else if i.val = 1 then j52LatitudeRootOne else j52LatitudeRootTwo

private theorem j52LatitudeStar_normSq (i : Fin 3) :
    Complex.normSq (j52LatitudeStar i) = 5 := by
  fin_cases i
  · simp [j52LatitudeStar, Complex.normSq_ofReal]
  · simp [j52LatitudeStar, j52LatitudeRootOne, Complex.normSq_apply,
      Complex.I_re, Complex.I_im]
    nlinarith [sqrt5_sq, sqrt15_sq]
  · simp [j52LatitudeStar, j52LatitudeRootTwo, Complex.normSq_apply,
      Complex.I_re, Complex.I_im]
    nlinarith [sqrt5_sq, sqrt15_sq]

private theorem j52LatitudeRootTwo_eq_star :
    j52LatitudeRootTwo = star j52LatitudeRootOne := by
  apply Complex.ext <;> simp [j52LatitudeRootOne, j52LatitudeRootTwo]

private theorem j52LatitudeRoots_sum :
    j52LatitudeRootOne + j52LatitudeRootTwo = -(Real.sqrt 5 : ℂ) := by
  apply Complex.ext <;> simp [j52LatitudeRootOne, j52LatitudeRootTwo]

private theorem j52LatitudeRoots_product :
    j52LatitudeRootOne * j52LatitudeRootTwo = 5 := by
  have hnorm : Complex.normSq j52LatitudeRootOne = 5 := by
    simpa [j52LatitudeStar, j52LatitudeRootOne] using
      j52LatitudeStar_normSq (⟨1, by omega⟩ : Fin 3)
  calc
    j52LatitudeRootOne * j52LatitudeRootTwo =
        j52LatitudeRootOne * star j52LatitudeRootOne := by
          rw [j52LatitudeRootTwo_eq_star]
    _ = Complex.normSq j52LatitudeRootOne := Complex.mul_conj _
    _ = 5 := by exact_mod_cast hnorm

private theorem j52LatitudeRoots_pair_factor (z : ℂ) :
    (z - j52LatitudeRootOne) * (z - j52LatitudeRootTwo) =
      z ^ 2 + (Real.sqrt 5 : ℂ) * z + 5 := by
  calc
    (z - j52LatitudeRootOne) * (z - j52LatitudeRootTwo) =
        z ^ 2 - (j52LatitudeRootOne + j52LatitudeRootTwo) * z +
          j52LatitudeRootOne * j52LatitudeRootTwo := by ring
    _ = z ^ 2 + (Real.sqrt 5 : ℂ) * z + 5 := by
      rw [j52LatitudeRoots_sum, j52LatitudeRoots_product]
      ring

/-- The five Majorana roots: two at `0` and three on `|z|² = 5`. -/
def j52Stars (i : Fin 5) : ℂ :=
  if i.val < 2 then 0 else j52LatitudeStar ⟨i.val - 2, by omega⟩

/-- The Majorana polynomial of `j52DickeKet` factors over the displayed five
roots. This ties the state vector to its constellation in the repository's
`majoranaPoly` convention. -/
theorem j52MajoranaPolynomial_factorization (z : ℂ) :
    majoranaPoly 5 j52DickeKet z = ∏ i : Fin 5, (z - j52Stars i) := by
  have hpoly : majoranaPoly 5 j52DickeKet z =
      z ^ 2 * (z ^ 3 - (5 * Real.sqrt 5 : ℝ)) := by
    simp [majoranaPoly, j52DickeKet, Fin.sum_univ_succ,
      Nat.choose, Complex.ofReal_mul]
    norm_num
    rw [sqrt10_mul_j52Amplitude_complex]
    rw [Complex.ofReal_mul]
    push_cast
    ring
  have hroots : (∏ i : Fin 5, (z - j52Stars i)) =
      z ^ 2 * (z ^ 3 - (5 * Real.sqrt 5 : ℝ)) := by
    simp [j52Stars, j52LatitudeStar, Fin.prod_univ_succ]
    rw [j52LatitudeRoots_pair_factor]
    have hq : (Real.sqrt 5 : ℂ) ^ 2 = 5 := by exact_mod_cast sqrt5_sq
    rw [← hq]
    ring
  rw [hpoly, hroots]

/-- Arithmetic mean of the five unit vectors obtained from the five roots by
the existing stereographic chart. -/
def j52EuclideanStarBarycenter : ℝ × ℝ × ℝ :=
  ((∑ i : Fin 5, (stereoS2 (j52Stars i)).1) / 5,
   (∑ i : Fin 5, (stereoS2 (j52Stars i)).2.1) / 5,
   (∑ i : Fin 5, (stereoS2 (j52Stars i)).2.2) / 5)

/-- This constellation has zero unweighted Euclidean star average. -/
theorem j52EuclideanStarBarycenter_eq_zero :
    j52EuclideanStarBarycenter = (0, 0, 0) := by
  simp [j52EuclideanStarBarycenter, j52Stars, j52LatitudeStar, stereoS2,
    j52LatitudeRootOne, j52LatitudeRootTwo, Complex.normSq_apply,
    Fin.sum_univ_succ, Complex.I_re, Complex.I_im]
  have hden : 1 + ((-(Real.sqrt 5) / 2) * (-(Real.sqrt 5) / 2) +
      (Real.sqrt 15 / 2) * (Real.sqrt 15 / 2)) = 6 := by
    nlinarith [sqrt5_sq, sqrt15_sq]
  have hrad : (-(Real.sqrt 5) / 2) * (-(Real.sqrt 5) / 2) +
      (Real.sqrt 15 / 2) * (Real.sqrt 15 / 2) = 5 := by
    nlinarith [sqrt5_sq, sqrt15_sq]
  rw [hden]
  rw [hrad]
  ring_nf
  norm_num

/-- For this actual Dicke vector and its factored Majorana constellation, the
Euclidean star average is zero but the spin `J_z` moment is nonzero. Thus the
two moment constructions must not be identified by name alone. -/
theorem j52_star_average_does_not_determine_jz_moment :
    j52EuclideanStarBarycenter = (0, 0, 0) ∧
      j52JzMoment j52DickeKet ≠ 0 := by
  constructor
  · exact j52EuclideanStarBarycenter_eq_zero
  · rw [j52DickeKet_jzMoment]
    norm_num

end InfoGeometry.Synthesis.KZGaudinRichardsonMajoranaBridge
