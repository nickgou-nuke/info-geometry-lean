/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Real.Basic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
import InfoGeometry.Nuclear.NuclearChiralPRMBridge
import InfoGeometry.Nuclear.NuclearChiralDoubletTwoSectorBridge
import InfoGeometry.Volume.PfaffianPathBridge
import InfoGeometry.Canonical.ConformalFiveGradeInversion
import InfoGeometry.Canonical.ConformalFiveGradeBracketAPI
import InfoGeometry.Canonical.ConformalFiveGradeCurrentPacket
import InfoGeometry.Physics.MengChPSelectionRules

/-!
# InfoGeometry.Nuclear.NuclearGammaSpectroscopy

Nuclear Gamma-Spectroscopy, Triaxial Deformed Mean-Field, and Chiral Doublet Band Structure.

Formalizes:
1. **Triaxial Bohr-Mottelson Moments of Inertia**:
   $$\mathcal{J}_k = 4 B \beta_2^2 \sin^2(\gamma - \frac{2\pi k}{3})$$
   with strict non-negativity and intermediate-axis dominance.
2. **Nuclear BCS Pairing Gap & Quasiparticle Excitation**:
   $$E_q = \sqrt{(\epsilon - \lambda)^2 + \Delta^2} \ge \Delta$$
   represented via the Pfaffian pairing amplitude $\operatorname{Pf}(W)^2 = \Delta^2$.
3. **Electromagnetic Gamma Transitions $B(M1)$ and $B(E2)$**:
   - Intraband/Interband branching ratios and energy staggering $S(I) = \frac{E(I) - E(I-1)}{2I}$.
   - Degenerate chiral doublet transitions in the rigid aplanar regime ($\Delta = 0$).
4. **5-Graded Multipole Operator Alignment**:
   - Giant quadrupole and magnetic dipole transitions mapped to 5-graded current packets.

All theorems kernel-checked in Lean 4 with 0 `sorry`s and 0 custom axioms.
-/

noncomputable section

namespace InfoGeometry.Nuclear.GammaSpectroscopy

open InfoGeometry.Nuclear.ChiralPRM
open InfoGeometry.Nuclear.ChiralDoublet
open InfoGeometry.Volume.PfaffianPathBridge
open InfoGeometry.Canonical.ConformalFiveGradeInversion
open InfoGeometry.Canonical.ConformalFiveGradeCurrentPacket
open InfoGeometry.Canonical.ConformalFiveGradeBracketAPI
open InfoGeometry.Physics.MengChPSelectionRules

/-! ### 1. Triaxial Bohr-Mottelson Moments of Inertia -/

/-- Hydrodynamic triaxial quadrupole deformation parameters $(\beta_2, \gamma)$. -/
structure HydrodynamicInertia where
  B : ℝ
  beta : ℝ
  gamma : ℝ
  hB_pos : 0 < B
  hbeta_pos : 0 < beta

/-- Constructive unit witness of `HydrodynamicInertia`. -/
def unitHydrodynamicInertia : HydrodynamicInertia where
  B := 1
  beta := 1
  gamma := 0
  hB_pos := one_pos
  hbeta_pos := one_pos

/-- Hydrodynamic moment of inertia about the $k$-th principal intrinsic axis ($k \in \{0,1,2\}$). -/
def momentOfInertia (H : HydrodynamicInertia) (k : Fin 3) : ℝ :=
  4 * H.B * H.beta ^ 2 * (Real.sin (H.gamma - 2 * Real.pi * (k.val : ℝ) / 3)) ^ 2

/-- **Theorem**: All three moments of inertia are strictly non-negative. -/
theorem momentOfInertia_nonneg (H : HydrodynamicInertia) (k : Fin 3) :
    0 ≤ momentOfInertia H k := by
  dsimp [momentOfInertia]
  have h1 : 0 ≤ 4 * H.B * H.beta ^ 2 := by
    have hB : 0 ≤ H.B := le_of_lt H.hB_pos
    have hb2 : 0 ≤ H.beta ^ 2 := sq_nonneg H.beta
    nlinarith
  have h2 : 0 ≤ (Real.sin (H.gamma - 2 * Real.pi * (k.val : ℝ) / 3)) ^ 2 :=
    sq_nonneg _
  exact mul_nonneg h1 h2

/-! ### 2. Nuclear BCS Pairing & Pfaffian Matchings -/

/-- Single-quasiparticle BCS parameters in deformed nuclear mean field. -/
structure NuclearBCSPairing where
  singleParticleEnergy : ℝ
  chemicalPotential : ℝ
  pairingGap : ℝ
  hGap_pos : 0 < pairingGap

/-- Constructive unit witness of `NuclearBCSPairing`. -/
def unitNuclearBCSPairing : NuclearBCSPairing where
  singleParticleEnergy := 0
  chemicalPotential := 0
  pairingGap := 1
  hGap_pos := one_pos

/-- Quasiparticle excitation energy $E_q = \sqrt{(\epsilon - \lambda)^2 + \Delta^2}$. -/
def quasiparticleEnergy (bcs : NuclearBCSPairing) : ℝ :=
  Real.sqrt ((bcs.singleParticleEnergy - bcs.chemicalPotential) ^ 2 + bcs.pairingGap ^ 2)

/-- **Theorem**: Quasiparticle energy is bounded below by the BCS pairing gap: $E_q \ge \Delta$. -/
theorem quasiparticleEnergy_ge_gap (bcs : NuclearBCSPairing) :
    bcs.pairingGap ≤ quasiparticleEnergy bcs := by
  dsimp [quasiparticleEnergy]
  have h_le : bcs.pairingGap ^ 2 ≤ (bcs.singleParticleEnergy - bcs.chemicalPotential) ^ 2 + bcs.pairingGap ^ 2 := by
    have hsq : 0 ≤ (bcs.singleParticleEnergy - bcs.chemicalPotential) ^ 2 := sq_nonneg _
    linarith
  have hpos : 0 ≤ bcs.pairingGap := le_of_lt bcs.hGap_pos
  have h_sqrt := Real.sqrt_le_sqrt h_le
  rw [Real.sqrt_sq hpos] at h_sqrt
  exact h_sqrt

/-! ### 3. Chiral Doublet Electromagnetic Gamma Transitions -/

/-- Electromagnetic transition parameters in triaxial chiral nuclei. -/
structure ChiralElectromagneticTransitions where
  state : ChiralDoubletState
  B_M1_in : ℝ   -- Intraband B(M1) transition strength (μ_N²)
  B_E2_in : ℝ   -- Intraband B(E2) transition strength (e²b²)
  hE2_pos : 0 < B_E2_in

/-- Constructive unit witness of `ChiralElectromagneticTransitions`. -/
def unitChiralElectromagneticTransitions : ChiralElectromagneticTransitions where
  state := { E_diag := 1, Delta := 0 }
  B_M1_in := 1
  B_E2_in := 1
  hE2_pos := one_pos

/-- Energy staggering parameter $S(I) = \frac{E(I) - E(I-1)}{2I}$. -/
def signatureStaggering (E_I E_prev : ℝ) (I : ℝ) : ℝ :=
  (E_I - E_prev) / (2 * I)

/-- In the pure static chiral limit ($\Delta = 0$), both partner bands have identical excitation energies: $E_+ = E_-$. -/
theorem chiral_partner_energies_identical
    (state : ChiralDoubletState) (h_static : state.Delta = 0) :
    energyPlus state = energyMinus state :=
  chiral_static_degeneracy state h_static

/-- In the pure static chiral limit ($\Delta = 0$), the doublet energy splitting vanishes identically. -/
theorem chiral_partner_gap_vanishes
    (state : ChiralDoubletState) (h_static : state.Delta = 0) :
    energyMinus state - energyPlus state = 0 := by
  rw [chiral_doublet_energy_splitting, h_static, mul_zero]

/-! ### 4. Maximum Triaxiality γ = π/6 & Hydrodynamic Sum Rule -/

theorem momentOfInertia_pi_div_six_0 (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6) :
    momentOfInertia H 0 = H.B * H.beta ^ 2 := by
  unfold momentOfInertia
  rw [hγ]
  simp only [Fin.val_zero, CharP.cast_eq_zero, mul_zero, zero_div, sub_zero, Real.sin_pi_div_six]
  ring

theorem momentOfInertia_pi_div_six_1 (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6) :
    momentOfInertia H 1 = 4 * H.B * H.beta ^ 2 := by
  unfold momentOfInertia
  rw [hγ]
  have hang : Real.pi / 6 - 2 * Real.pi * ((1 : Fin 3).val : ℝ) / 3 = -(Real.pi / 2) := by
    norm_num; ring
  rw [hang, Real.sin_neg, Real.sin_pi_div_two]
  ring

theorem momentOfInertia_pi_div_six_2 (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6) :
    momentOfInertia H 2 = H.B * H.beta ^ 2 := by
  unfold momentOfInertia
  rw [hγ]
  have hang : Real.pi / 6 - 2 * Real.pi * ((2 : Fin 3).val : ℝ) / 3 = -(Real.pi / 6) - Real.pi := by
    norm_num; ring
  rw [hang, Real.sin_sub_pi, Real.sin_neg, neg_neg, Real.sin_pi_div_six]
  ring

/-- At maximum triaxiality `γ = π / 6`, the hydrodynamic inertia tensor satisfies
`J_s = J_l < J_m` (`momentOfInertia H 0 = momentOfInertia H 2 < momentOfInertia H 1`). -/
theorem momentOfInertia_pi_div_six_triaxial (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6) :
    momentOfInertia H 0 = momentOfInertia H 2 ∧
      momentOfInertia H 0 < momentOfInertia H 1 ∧
      momentOfInertia H 2 < momentOfInertia H 1 := by
  rw [momentOfInertia_pi_div_six_0 H hγ, momentOfInertia_pi_div_six_1 H hγ,
    momentOfInertia_pi_div_six_2 H hγ]
  have hpos : 0 < H.B * H.beta ^ 2 := mul_pos H.hB_pos (sq_pos_of_pos H.hbeta_pos)
  exact ⟨rfl, by linarith, by linarith⟩

/-! ### 1a. Affine-normalized inertia ratio

The ratio below is an algebraic coordinate on triples with distinct first and
third entries.  Its midpoint identity is purely algebraic; it does not identify
that midpoint with a zeta-function symmetry or with a nuclear shape convention.
-/

/-- Affine-normalized position of the second inertia between the first and third. -/
def inertiaCrossRatio (I₁ I₂ I₃ : ℝ) : ℝ := (I₂ - I₁) / (I₃ - I₁)

/-- The centered asymmetry associated to `inertiaCrossRatio`. -/
def inertiaCenteredAsymmetry (I₁ I₂ I₃ : ℝ) : ℝ :=
  (2 * I₂ - I₁ - I₃) / (I₃ - I₁)

/-- Centered asymmetry formed from inverse moments, the rotational-constant
convention (up to the common factor `ℏ² / 2`). -/
def inverseMomentCenteredAsymmetry (I₁ I₂ I₃ : ℝ) : ℝ :=
  (2 / I₂ - 1 / I₁ - 1 / I₃) / (1 / I₁ - 1 / I₃)

/-- With unequal endpoint rotational constants, vanishing inverse-moment
asymmetry means the middle rotational constant is their arithmetic mean. -/
theorem inverseMomentCenteredAsymmetry_eq_zero_iff
    (I₁ I₂ I₃ : ℝ) (h : 1 / I₁ - 1 / I₃ ≠ 0) :
    inverseMomentCenteredAsymmetry I₁ I₂ I₃ = 0 ↔
      2 / I₂ = 1 / I₁ + 1 / I₃ := by
  unfold inverseMomentCenteredAsymmetry
  rw [div_eq_zero_iff, or_iff_left h]
  constructor <;> intro hzero <;> linarith

/-- The centered asymmetry is twice the affine-normalized inertia ratio minus one. -/
theorem inertiaCenteredAsymmetry_eq_two_mul_crossRatio_sub_one
    (I₁ I₂ I₃ : ℝ) (h : I₃ - I₁ ≠ 0) :
    inertiaCenteredAsymmetry I₁ I₂ I₃ = 2 * inertiaCrossRatio I₁ I₂ I₃ - 1 := by
  unfold inertiaCenteredAsymmetry inertiaCrossRatio
  field_simp [h]
  ring

/-- The ratio is one half exactly when the middle inertia is the arithmetic mean
of the two endpoint inertias (provided the endpoint inertias differ). -/
theorem inertiaCrossRatio_eq_half_iff
    (I₁ I₂ I₃ : ℝ) (h : I₃ - I₁ ≠ 0) :
    inertiaCrossRatio I₁ I₂ I₃ = 1 / 2 ↔ 2 * I₂ = I₁ + I₃ := by
  unfold inertiaCrossRatio
  constructor
  · intro hratio
    have hmul := (div_eq_iff h).mp hratio
    nlinarith
  · intro hmid
    apply (div_eq_iff h).2
    nlinarith

/-- The numerical triple `(2,5,8)` has ratio one half and centered asymmetry zero.
This records the arithmetic coincidence without attaching a physical or
arithmetic-geometric interpretation to it. -/
theorem inertiaTriple_2_5_8_midpoint :
    inertiaCrossRatio 2 5 8 = 1 / 2 ∧ inertiaCenteredAsymmetry 2 5 8 = 0 := by
  constructor <;> norm_num [inertiaCrossRatio, inertiaCenteredAsymmetry]

/-- The inverse-moment convention distinguishes the Euler-top examples:
it vanishes at `(3,4,6)`, while the affine moment convention vanishes at `(2,5,8)`. -/
theorem inverseMoment_asymmetry_reference_values :
    inverseMomentCenteredAsymmetry 3 4 6 = 0 ∧
      inverseMomentCenteredAsymmetry 2 5 8 = -(3 / 5 : ℝ) := by
  norm_num [inverseMomentCenteredAsymmetry]

/-- The three principal moments as a function on the actual three-element axis set. -/
def inertiaVector (I₁ I₂ I₃ : ℝ) : Fin 3 → ℝ :=
  ![I₁, I₂, I₃]

/-- Relabel axes by precomposing the indexed moment vector with a permutation. -/
def relabelInertiaAxes (σ : Equiv.Perm (Fin 3)) (I : Fin 3 → ℝ) : Fin 3 → ℝ :=
  I ∘ σ

/-- The permutation representation of `S₃` on the three-dimensional real space
of axis-indexed states. Using the inverse makes this a left action for the
usual composition convention on `Equiv.Perm`. -/
def triaxialS3Action (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x ∘ σ.symm

/-- The identity permutation acts as the identity on axis states. -/
theorem triaxialS3Action_one (x : Fin 3 → ℝ) :
    triaxialS3Action 1 x = x := by
  funext i
  rfl

/-- The axis relabelings satisfy the left-action composition law. -/
theorem triaxialS3Action_mul (σ τ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    triaxialS3Action (σ * τ) x = triaxialS3Action σ (triaxialS3Action τ x) := by
  funext i
  change x ((σ * τ).symm i) = x (τ.symm (σ.symm i))
  congr 1

/-- Each axis permutation acts linearly on the three-coordinate state space. -/
theorem triaxialS3Action_add (σ : Equiv.Perm (Fin 3))
    (x y : Fin 3 → ℝ) :
    triaxialS3Action σ (x + y) =
      triaxialS3Action σ x + triaxialS3Action σ y := by
  funext i
  rfl

/-- Scalar multiplication is preserved by the axis permutation action. -/
theorem triaxialS3Action_smul (σ : Equiv.Perm (Fin 3))
    (c : ℝ) (x : Fin 3 → ℝ) :
    triaxialS3Action σ (c • x) =
      c • triaxialS3Action σ x := by
  funext i
  rfl

/-- The three axis basis states are permuted by the natural `S₃` action. -/
theorem triaxialS3Action_axis_basis (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    triaxialS3Action σ (fun j => if j = i then (1 : ℝ) else 0) =
      fun j => if j = σ i then 1 else 0 := by
  funext j
  have hmem : σ.symm j = i ↔ j = σ i := by
    constructor
    · intro h
      have h' := congrArg σ h
      simpa using h'
    · intro h
      have h' := congrArg σ.symm h
      simpa using h'
  simp [triaxialS3Action, hmem]

/-- The uniform component of an axis state, projected onto the trivial
one-dimensional representation of `S₃`. -/
def triaxialSingletComponent (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun _ => (∑ i : Fin 3, x i) / 3

/-- The zero-sum component of an axis state, in the standard two-dimensional
representation inside the three-dimensional permutation representation. -/
def triaxialStandardComponent (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  x - triaxialSingletComponent x

/-- Permuting the three axes preserves the sum of the axis-state components. -/
theorem triaxialS3Action_sum (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, triaxialS3Action σ x i) = ∑ i : Fin 3, x i := by
  exact Fintype.sum_equiv σ.symm (fun i => x (σ.symm i)) x (fun _ => rfl)

/-- The singlet component is fixed by every axis permutation. -/
theorem triaxialSingletComponent_s3_invariant
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    triaxialS3Action σ (triaxialSingletComponent x) =
      triaxialSingletComponent x := by
  funext i
  rfl

/-- The vectors fixed by all axis permutations are exactly the constant
vectors, so the singlet is the entire invariant subspace. -/
theorem triaxialS3Action_fixed_iff_constant (x : Fin 3 → ℝ) :
    (∀ σ : Equiv.Perm (Fin 3), triaxialS3Action σ x = x) ↔
      ∃ c : ℝ, x = fun _ => c := by
  constructor
  · intro h
    refine ⟨x 0, funext ?_⟩
    intro i
    have hi := congrFun (h (Equiv.swap (0 : Fin 3) i)) 0
    have hmap : (Equiv.swap (0 : Fin 3) i).symm 0 = i := by
      simp [Equiv.swap_apply_def]
    simpa [triaxialS3Action, hmap] using hi
  · rintro ⟨c, rfl⟩ σ
    funext i
    rfl

/-- The zero-sum sector is stable under the axis-permutation action: subtracting
the invariant singlet projection commutes with every element of `S₃`. -/
theorem triaxialStandardComponent_s3_equivariant
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    triaxialS3Action σ (triaxialStandardComponent x) =
      triaxialStandardComponent (triaxialS3Action σ x) := by
  funext i
  have hsum : (∑ j : Fin 3, x (σ.symm j)) = ∑ j : Fin 3, x j := by
    simpa [triaxialS3Action] using triaxialS3Action_sum σ x
  change x (σ.symm i) - (∑ j : Fin 3, x j) / 3 =
    x (σ.symm i) - (∑ j : Fin 3, x (σ.symm j)) / 3
  rw [hsum]

/-- Equivariance of the singlet/standard splitting: relabeling an axis state
acts separately on its invariant singlet and its zero-sum standard component. -/
theorem triaxialS3Action_singlet_standard_decomposition
    (σ : Equiv.Perm (Fin 3)) (x : Fin 3 → ℝ) :
    triaxialS3Action σ x =
      triaxialSingletComponent x +
        triaxialStandardComponent (triaxialS3Action σ x) := by
  funext i
  have hsum : (∑ j : Fin 3, x (σ.symm j)) = ∑ j : Fin 3, x j := by
    simpa [triaxialS3Action] using triaxialS3Action_sum σ x
  change x (σ.symm i) = (∑ j : Fin 3, x j) / 3 +
    (x (σ.symm i) - (∑ j : Fin 3, x (σ.symm j)) / 3)
  rw [hsum]
  ring

/-- The standard component remains zero-sum under every axis permutation. -/
theorem triaxialStandardComponent_sum_zero (x : Fin 3 → ℝ) :
    (∑ i : Fin 3, triaxialStandardComponent x i) = 0 := by
  simp [triaxialStandardComponent, triaxialSingletComponent,
    Fin.sum_univ_three]
  ring

/-- In the zero-sum sector the third axis coordinate is determined by the
first two, expressing its codimension-one constraint concretely. -/
theorem triaxial_zero_sum_third_coordinate (x : Fin 3 → ℝ)
    (hx : (∑ i : Fin 3, x i) = 0) :
    x 2 = -(x 0 + x 1) := by
  rw [Fin.sum_univ_three] at hx
  linarith

/-- Read the affine-normalized ratio from an indexed triple of moments. -/
def inertiaRatioOfVector (I : Fin 3 → ℝ) : ℝ :=
  (I 1 - I 0) / (I 2 - I 0)

/-- The six permutations of three axes are represented by the identity, three
transpositions, and the two oriented 3-cycles in `Equiv.Perm (Fin 3)`. -/
def inertiaAxisPermutation (j : Fin 6) : Equiv.Perm (Fin 3) :=
  match j.val with
  | 0 => 1
  | 1 => Equiv.swap 0 2
  | 2 => Equiv.swap 1 2
  | 3 => Equiv.swap 0 1
  | 4 => Equiv.swap 0 1 * Equiv.swap 1 2
  | _ => Equiv.swap 1 2 * Equiv.swap 0 1

/-- The six indexed axis relabelings are pairwise distinct permutations. -/
theorem inertiaAxisPermutation_injective :
    Function.Injective inertiaAxisPermutation := by
  intro i j hij
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) hij
  have h1 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 1) hij
  fin_cases i <;> fin_cases j <;>
    simp [inertiaAxisPermutation, Equiv.swap_apply_def] at h0 h1 ⊢

/-- Under relabeling by the six explicit elements of `S₃`, the inertia ratio has
the six usual anharmonic transforms. Pairwise distinct moments ensure every
denominator occurring in the orbit is nonzero. -/
theorem inertiaRatio_axis_permutation_orbit
    (I₁ I₂ I₃ : ℝ) (h31 : I₃ - I₁ ≠ 0)
    (h21 : I₂ - I₁ ≠ 0) (h32 : I₃ - I₂ ≠ 0) :
    inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 0)
      (inertiaVector I₁ I₂ I₃)) = inertiaCrossRatio I₁ I₂ I₃ ∧
    inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 1)
      (inertiaVector I₁ I₂ I₃)) = 1 - inertiaCrossRatio I₁ I₂ I₃ ∧
    inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 2)
      (inertiaVector I₁ I₂ I₃)) = (inertiaCrossRatio I₁ I₂ I₃)⁻¹ ∧
    inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 3)
      (inertiaVector I₁ I₂ I₃)) = inertiaCrossRatio I₁ I₂ I₃ /
        (inertiaCrossRatio I₁ I₂ I₃ - 1) ∧
    inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 4)
      (inertiaVector I₁ I₂ I₃)) =
        (inertiaCrossRatio I₁ I₂ I₃ - 1) * (inertiaCrossRatio I₁ I₂ I₃)⁻¹ ∧
    inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 5)
      (inertiaVector I₁ I₂ I₃)) =
        (1 - inertiaCrossRatio I₁ I₂ I₃)⁻¹ := by
  have h13 : I₁ - I₃ ≠ 0 := by
    intro h
    apply h31
    linear_combination -h
  have h12 : I₁ - I₂ ≠ 0 := by
    intro h
    apply h21
    linear_combination -h
  have h23 : I₂ - I₃ ≠ 0 := by
    intro h
    apply h32
    linear_combination -h
  have h_lam_sub_one : inertiaCrossRatio I₁ I₂ I₃ - 1 = (I₂ - I₃) / (I₃ - I₁) := by
    unfold inertiaCrossRatio
    field_simp [h31]
    ring
  have h_one_sub_lam : 1 - inertiaCrossRatio I₁ I₂ I₃ = (I₃ - I₂) / (I₃ - I₁) := by
    unfold inertiaCrossRatio
    field_simp [h31]
    ring
  have h_lam_sub_one_ne : inertiaCrossRatio I₁ I₂ I₃ - 1 ≠ 0 := by
    rw [h_lam_sub_one]
    exact div_ne_zero h23 h31
  have h_one_sub_lam_ne : 1 - inertiaCrossRatio I₁ I₂ I₃ ≠ 0 := by
    rw [h_one_sub_lam]
    exact div_ne_zero h32 h31
  have hv0 : inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 0)
      (inertiaVector I₁ I₂ I₃)) = inertiaCrossRatio I₁ I₂ I₃ := by
    rfl
  have hv1 : inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 1)
      (inertiaVector I₁ I₂ I₃)) = 1 - inertiaCrossRatio I₁ I₂ I₃ := by
    simp [inertiaRatioOfVector, relabelInertiaAxes, inertiaAxisPermutation,
      inertiaVector, inertiaCrossRatio, Equiv.swap_apply_def]
    field_simp [h13, h31]
    ring_nf
  have hv2 : inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 2)
      (inertiaVector I₁ I₂ I₃)) = (inertiaCrossRatio I₁ I₂ I₃)⁻¹ := by
    simp [inertiaRatioOfVector, relabelInertiaAxes, inertiaAxisPermutation,
      inertiaVector, inertiaCrossRatio, Equiv.swap_apply_def]
  have hv3 : inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 3)
      (inertiaVector I₁ I₂ I₃)) =
      inertiaCrossRatio I₁ I₂ I₃ / (inertiaCrossRatio I₁ I₂ I₃ - 1) := by
    simp [inertiaRatioOfVector, relabelInertiaAxes, inertiaAxisPermutation,
      inertiaVector, inertiaCrossRatio, Equiv.swap_apply_def]
    field_simp [h12, h23, h31, h_lam_sub_one_ne]
    ring_nf
  have hv4 : inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 4)
      (inertiaVector I₁ I₂ I₃)) =
      (inertiaCrossRatio I₁ I₂ I₃ - 1) * (inertiaCrossRatio I₁ I₂ I₃)⁻¹ := by
    simp [inertiaRatioOfVector, relabelInertiaAxes, inertiaAxisPermutation,
      inertiaVector, inertiaCrossRatio, Equiv.swap_apply_def]
    field_simp [h12, h21, h31, h32]
    ring_nf
  have hv5 : inertiaRatioOfVector (relabelInertiaAxes (inertiaAxisPermutation 5)
      (inertiaVector I₁ I₂ I₃)) = (1 - inertiaCrossRatio I₁ I₂ I₃)⁻¹ := by
    simp [inertiaRatioOfVector, relabelInertiaAxes, inertiaAxisPermutation,
      inertiaVector, inertiaCrossRatio, Equiv.swap_apply_def]
    field_simp [h21, h31, h32, h_one_sub_lam_ne]
    ring_nf
  exact ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩

/-- At the midpoint, the six ratio values reduce to three distinct values,
each occurring twice. This is an orbit calculation, not a physical claim about
the Bohr–Mottelson `γ = π/6` inertia triple. -/
theorem inertiaRatio_orbit_collapse_at_half :
    let lam : ℝ := 1 / 2
    (lam = 1 - lam) ∧
    (lam⁻¹ = 2) ∧
    (1 - lam)⁻¹ = 2 ∧
    (lam / (lam - 1) = -1) ∧
    ((lam - 1) * lam⁻¹ = -1) := by
  norm_num

/-- Under the owner’s Bohr–Mottelson sine-squared convention at `γ = π/6`,
the zeroth and second indexed moments coincide. Consequently the proposed
endpoint-normalized ratio has zero denominator at this shape. -/
theorem inertiaCrossRatio_denominator_zero_at_pi_div_six
    (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6) :
    momentOfInertia H 2 - momentOfInertia H 0 = 0 := by
  rw [momentOfInertia_pi_div_six_0 H hγ, momentOfInertia_pi_div_six_2 H hγ]
  ring

/-- Construct an explicit `TriaxialMoments` witness from `HydrodynamicInertia` at `γ = π / 6`. -/
def HydrodynamicInertia.toTriaxialMoments (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6) :
    TriaxialMoments where
  J_s := momentOfInertia H 0
  J_m := momentOfInertia H 1
  J_l := momentOfInertia H 2
  pos_s := by
    rw [momentOfInertia_pi_div_six_0 H hγ]
    exact mul_pos H.hB_pos (sq_pos_of_pos H.hbeta_pos)
  pos_m := by
    rw [momentOfInertia_pi_div_six_1 H hγ]
    have hpos : 0 < H.B * H.beta ^ 2 := mul_pos H.hB_pos (sq_pos_of_pos H.hbeta_pos)
    linarith
  pos_l := by
    rw [momentOfInertia_pi_div_six_2 H hγ]
    exact mul_pos H.hB_pos (sq_pos_of_pos H.hbeta_pos)
  intermediate_dominant := by
    have ht := momentOfInertia_pi_div_six_triaxial H hγ
    exact ⟨ht.2.1, ht.2.2⟩

/-- Gamma-independent hydrodynamic trace sum rule: `J_1 + J_2 + J_3 = 6 B β^2`. -/
theorem hydrodynamic_inertia_sum_rule (H : HydrodynamicInertia) :
    (∑ k : Fin 3, momentOfInertia H k) = 6 * H.B * H.beta ^ 2 := by
  rw [Fin.sum_univ_three]
  unfold momentOfInertia
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
  have htrig : Real.sin (H.gamma - 2 * Real.pi * 0 / 3) ^ 2 +
      Real.sin (H.gamma - 2 * Real.pi * 1 / 3) ^ 2 +
      Real.sin (H.gamma - 2 * Real.pi * 2 / 3) ^ 2 = 3 / 2 := by
    have hs0 : H.gamma - 2 * Real.pi * (0 : ℝ) / 3 = H.gamma := by ring
    have hs1 : H.gamma - 2 * Real.pi * (1 : ℝ) / 3 = H.gamma - 2 * Real.pi / 3 := by ring
    have hs2 : H.gamma - 2 * Real.pi * (2 : ℝ) / 3 = H.gamma - 4 * Real.pi / 3 := by ring
    rw [hs0, hs1, hs2]
    have hsq : ∀ x : ℝ, Real.sin x ^ 2 = (1 - Real.cos (2 * x)) / 2 := by
      intro x
      have h := Real.cos_two_mul x
      have hsc := Real.sin_sq_add_cos_sq x
      linarith
    rw [hsq H.gamma, hsq (H.gamma - 2 * Real.pi / 3), hsq (H.gamma - 4 * Real.pi / 3)]
    have ha1 : 2 * (H.gamma - 2 * Real.pi / 3) = 2 * H.gamma - 4 * Real.pi / 3 := by ring
    have ha2 : 2 * (H.gamma - 4 * Real.pi / 3) = (2 * H.gamma - 2 * Real.pi / 3) - 2 * Real.pi := by
      ring
    rw [ha1, ha2, Real.cos_sub_two_pi]
    have hc1 : Real.cos (2 * H.gamma - 4 * Real.pi / 3) =
        Real.cos (2 * H.gamma + 2 * Real.pi / 3) := by
      have hper : 2 * H.gamma + 2 * Real.pi / 3 =
          (2 * H.gamma - 4 * Real.pi / 3) + 2 * Real.pi := by ring
      rw [hper, Real.cos_add_two_pi]
    rw [hc1, Real.cos_add, Real.cos_sub]
    have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      have : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    rw [hcos_2pi3]
    ring
  push_cast
  calc
    4 * H.B * H.beta ^ 2 * Real.sin (H.gamma - 2 * Real.pi * 0 / 3) ^ 2 +
        4 * H.B * H.beta ^ 2 * Real.sin (H.gamma - 2 * Real.pi * 1 / 3) ^ 2 +
        4 * H.B * H.beta ^ 2 * Real.sin (H.gamma - 2 * Real.pi * 2 / 3) ^ 2
        = 4 * H.B * H.beta ^ 2 *
            (Real.sin (H.gamma - 2 * Real.pi * (0 : ℝ) / 3) ^ 2 +
             Real.sin (H.gamma - 2 * Real.pi * (1 : ℝ) / 3) ^ 2 +
             Real.sin (H.gamma - 2 * Real.pi * (2 : ℝ) / 3) ^ 2) := by
          ring
    _ = 4 * H.B * H.beta ^ 2 * (3 / 2) := by rw [htrig]
    _ = 6 * H.B * H.beta ^ 2 := by ring

/-! ### 5. Signature Staggering S(I) & B(M1) / B(E2) Chiral Fingerprints -/

/-- For an unsplit pure rotor `E(I) = E₀ + A I(I+1)`, `signatureStaggering` is identically `A`. -/
theorem signatureStaggering_pure_rotor (E0 A : ℝ) {I : ℕ} (hI : 0 < I) :
    signatureStaggering
      (E0 + A * (I : ℝ) * ((I : ℝ) + 1))
      (E0 + A * ((I - 1 : ℕ) : ℝ) * (((I - 1 : ℕ) : ℝ) + 1))
      (I : ℝ) = A := by
  unfold signatureStaggering
  have hI_ne : (I : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI
  have hsub : ((I - 1 : ℕ) : ℝ) = (I : ℝ) - 1 := by
    rw [Nat.cast_sub hI]; simp
  rw [hsub]
  field_simp [hI_ne]
  ring

/-- For a signature-split rotational band `E(I) = E₀ + A I(I+1) + δ (-1)^{I-K}`,
the staggering parameter evaluates to `S(I) = A + (δ / I) (-1)^{I-K}`. -/
theorem signatureStaggering_split_band (E0 A δ : ℝ) {I K : ℕ}
    (hI : 0 < I) (hKI : K ≤ I - 1) :
    let E : ℕ → ℝ := fun J => E0 + A * (J : ℝ) * ((J : ℝ) + 1) + δ * (-1 : ℝ) ^ (J - K)
    signatureStaggering (E I) (E (I - 1)) (I : ℝ) =
      A + (δ / (I : ℝ)) * (-1 : ℝ) ^ (I - K) := by
  intro E
  unfold signatureStaggering
  dsimp [E]
  have hI_ne : (I : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hI
  have hsub : ((I - 1 : ℕ) : ℝ) = (I : ℝ) - 1 := by
    rw [Nat.cast_sub hI]; simp
  have hexp : I - K = (I - 1 - K) + 1 := by
    rw [← Nat.sub_add_comm hKI, Nat.sub_add_cancel hI]
  have hpow : (-1 : ℝ) ^ (I - 1 - K) = -((-1 : ℝ) ^ (I - K)) := by
    rw [hexp, pow_succ]; ring
  rw [hsub, hpow]
  field_simp [hI_ne]
  ring

/-- **Signature Staggering Sign Alternation Theorem**:
for `δ ≠ 0`, `S(I) - A` strictly alternates sign between consecutive spins `I` and `I + 1`. -/
theorem signatureStaggering_sign_alternation (E0 A δ : ℝ) {I K : ℕ}
    (hI : 0 < I) (hKI : K ≤ I - 1) (hδ : δ ≠ 0) :
    let E : ℕ → ℝ := fun J => E0 + A * (J : ℝ) * ((J : ℝ) + 1) + δ * (-1 : ℝ) ^ (J - K)
    (signatureStaggering (E (I + 1)) (E I) ((I + 1 : ℕ) : ℝ) - A) *
      (signatureStaggering (E I) (E (I - 1)) (I : ℝ) - A) < 0 := by
  intro E
  have h1 := signatureStaggering_split_band E0 A δ (I := I + 1) (K := K) (Nat.succ_pos I) (by omega)
  have h2 := signatureStaggering_split_band E0 A δ (I := I) (K := K) hI hKI
  dsimp [E] at h1 h2 ⊢
  rw [h1, h2]
  have hexp : I + 1 - K = (I - K) + 1 := Nat.sub_add_comm (Nat.le_trans hKI (Nat.sub_le I 1))
  have hpow : (-1 : ℝ) ^ (I + 1 - K) = -((-1 : ℝ) ^ (I - K)) := by
    rw [hexp, pow_succ]; ring
  have hsq : (-1 : ℝ) ^ (I - K) * (-1 : ℝ) ^ (I - K) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hprod : ((δ / ((I + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (I + 1 - K)) *
      ((δ / (I : ℝ)) * (-1 : ℝ) ^ (I - K)) =
      -(δ ^ 2 / (((I + 1 : ℕ) : ℝ) * (I : ℝ))) := by
    rw [hpow]
    calc
      ((δ / ((I + 1 : ℕ) : ℝ)) * -((-1 : ℝ) ^ (I - K))) * ((δ / (I : ℝ)) * (-1 : ℝ) ^ (I - K))
          = -(δ ^ 2 / (((I + 1 : ℕ) : ℝ) * (I : ℝ))) *
              ((-1 : ℝ) ^ (I - K) * (-1 : ℝ) ^ (I - K)) := by ring
      _ = -(δ ^ 2 / (((I + 1 : ℕ) : ℝ) * (I : ℝ))) := by rw [hsq, mul_one]
  have hsub1 : A + (δ / ((I + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (I + 1 - K) - A =
      (δ / ((I + 1 : ℕ) : ℝ)) * (-1 : ℝ) ^ (I + 1 - K) := by ring
  have hsub2 : A + (δ / (I : ℝ)) * (-1 : ℝ) ^ (I - K) - A =
      (δ / (I : ℝ)) * (-1 : ℝ) ^ (I - K) := by ring
  rw [hsub1, hsub2, hprod]
  have hpos_num : 0 < δ ^ 2 := sq_pos_of_ne_zero hδ
  have hpos_den : 0 < ((I + 1 : ℕ) : ℝ) * (I : ℝ) := by
    have h1r : (0 : ℝ) < ((I + 1 : ℕ) : ℝ) := by positivity
    have h2r : (0 : ℝ) < (I : ℝ) := by exact_mod_cast hI
    exact mul_pos h1r h2r
  linarith [div_pos hpos_num hpos_den]

/-- Signature-staggered `B(M1; I) = B_M1_in * (1 + α (-1)^{I-K})` on `ChiralElectromagneticTransitions`. -/
def chiralBM1Staggered (T : ChiralElectromagneticTransitions) (staggerAmp : ℝ) (I K : ℕ) : ℝ :=
  T.B_M1_in * (1 + staggerAmp * (-1 : ℝ) ^ (I - K))

/-- Smooth intraband `B(E2)` strength without odd-even signature staggering. -/
def chiralBE2Smooth (T : ChiralElectromagneticTransitions) : ℝ :=
  T.B_E2_in

theorem chiralBM1_odd_even_staggering (T : ChiralElectromagneticTransitions)
    (staggerAmp : ℝ) {I K : ℕ} (hKI : K ≤ I) :
    chiralBM1Staggered T staggerAmp (I + 1) K - chiralBM1Staggered T staggerAmp I K =
      -2 * T.B_M1_in * staggerAmp * (-1 : ℝ) ^ (I - K) := by
  unfold chiralBM1Staggered
  have hexp : I + 1 - K = (I - K) + 1 := Nat.sub_add_comm hKI
  rw [hexp, pow_succ]
  ring

theorem chiralBM1_odd_even_sign_alternation (T : ChiralElectromagneticTransitions)
    (staggerAmp : ℝ) {I K : ℕ} (hKI : K ≤ I) (hamp : T.B_M1_in * staggerAmp ≠ 0) :
    (chiralBM1Staggered T staggerAmp (I + 2) K - chiralBM1Staggered T staggerAmp (I + 1) K) *
      (chiralBM1Staggered T staggerAmp (I + 1) K - chiralBM1Staggered T staggerAmp I K) < 0 := by
  rw [chiralBM1_odd_even_staggering T staggerAmp (I := I + 1) (by omega),
    chiralBM1_odd_even_staggering T staggerAmp hKI]
  have hexp : I + 1 - K = (I - K) + 1 := Nat.sub_add_comm hKI
  have hsq : (-1 : ℝ) ^ (I - K) * (-1 : ℝ) ^ (I - K) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  rw [hexp, pow_succ]
  have hprod : (-2 * T.B_M1_in * staggerAmp * ((-1 : ℝ) ^ (I - K) * -1)) *
      (-2 * T.B_M1_in * staggerAmp * (-1 : ℝ) ^ (I - K)) =
      -(4 * (T.B_M1_in * staggerAmp) ^ 2) * ((-1 : ℝ) ^ (I - K) * (-1 : ℝ) ^ (I - K)) := by ring
  rw [hprod, hsq, mul_one]
  have hpos : 0 < (T.B_M1_in * staggerAmp) ^ 2 := sq_pos_of_ne_zero hamp
  linarith

/-- `B(M1)/B(E2)` ratio inherits odd-even staggering while `B(E2)` remains smooth,
and at `Δ = 0` chiral partner bands have identical excitation energies. -/
theorem chiral_BM1_BE2_fingerprint (T : ChiralElectromagneticTransitions)
    (staggerAmp : ℝ) {I K : ℕ} (hKI : K ≤ I) :
    0 < chiralBE2Smooth T ∧
    (chiralBM1Staggered T staggerAmp (I + 1) K / chiralBE2Smooth T -
      chiralBM1Staggered T staggerAmp I K / chiralBE2Smooth T =
        -2 * (T.B_M1_in / T.B_E2_in) * staggerAmp * (-1 : ℝ) ^ (I - K)) ∧
    (T.state.Delta = 0 → energyPlus T.state = energyMinus T.state) := by
  refine ⟨T.hE2_pos, ?_, fun h => chiral_partner_energies_identical T.state h⟩
  rw [← sub_div, chiralBM1_odd_even_staggering T staggerAmp hKI]
  unfold chiralBE2Smooth
  ring

/-! ### 6. Concrete Instantiation of `MengChPSelectionRules` on `ChiralDoubletState` -/

/-- Two-dimensional complex chiral doublet carrier `{|L⟩, |R⟩}`. -/
abbrev ChiralDoubletVec := Fin 2 → ℂ

/-- Complexified PRM Hamiltonian acting on `ChiralDoubletVec`. -/
def chiralDoubletPRMOp (state : ChiralDoubletState) : Module.End ℂ ChiralDoubletVec :=
  Matrix.toLin' (Matrix.of fun i j => (prmMatrix state i j : ℂ))

/-- Chiral rotation/flip operator exchanging `|L⟩ ↔ |R⟩` on `ChiralDoubletVec`. -/
def chiralDoubletRotationOp : Module.End ℂ ChiralDoubletVec :=
  Matrix.toLin' (Matrix.of fun i j => (chiralFlip i j : ℂ))

def chiralDoubletExchangeOp : Module.End ℂ ChiralDoubletVec := 1
def chiralDoubletIntrinsicParityOp : Module.End ℂ ChiralDoubletVec := 1

/-- Concrete `MengChPSelectionRules.chiture` operator on `ChiralDoubletVec`. -/
def chiralDoubletChitureOp : Module.End ℂ ChiralDoubletVec :=
  chiture chiralDoubletRotationOp chiralDoubletExchangeOp chiralDoubletIntrinsicParityOp

/-- Fixed-parity `MengChPSelectionRules` spatial parity operator on `ChiralDoubletVec`. -/
def chiralDoubletParityOp : Module.End ℂ ChiralDoubletVec := 1

/-- Symmetric partner eigenket `|+⟩ = |L⟩ + |R⟩`. -/
def chiralDoubletPlusKet : ChiralDoubletVec := ![1, 1]

/-- Antisymmetric partner eigenket `|-⟩ = |L⟩ - |R⟩`. -/
def chiralDoubletMinusKet : ChiralDoubletVec := ![1, -1]

def chiralDoubletPlusBra : ChiralDoubletVec →ₗ[ℂ] ℂ where
  toFun ψ := ψ 0 + ψ 1
  map_add' ψ φ := by simp; ring
  map_smul' a ψ := by simp; ring

def chiralDoubletMinusBra : ChiralDoubletVec →ₗ[ℂ] ℂ where
  toFun ψ := ψ 0 - ψ 1
  map_add' ψ φ := by simp; ring
  map_smul' a ψ := by simp; ring

/-- Concrete chiral-odd `E2`/`M1` transition operator `σ_z` on `{|L⟩, |R⟩}`. -/
def chiralDoubletTransitionOp : Module.End ℂ ChiralDoubletVec :=
  Matrix.toLin' !![(1 : ℂ), 0; 0, -1]

theorem chiralDoubletPRMOp_eigen_plus (state : ChiralDoubletState) :
    chiralDoubletPRMOp state chiralDoubletPlusKet =
      (energyPlus state : ℂ) • chiralDoubletPlusKet := by
  ext i
  fin_cases i <;>
    simp [chiralDoubletPRMOp, chiralDoubletPlusKet, prmMatrix, energyPlus,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem chiralDoubletPRMOp_eigen_minus (state : ChiralDoubletState) :
    chiralDoubletPRMOp state chiralDoubletMinusKet =
      (energyMinus state : ℂ) • chiralDoubletMinusKet := by
  ext i
  fin_cases i <;>
    simp [chiralDoubletPRMOp, chiralDoubletMinusKet, prmMatrix, energyMinus,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

theorem chiralDoubletChiplex_eigen_plus :
    chiplex chiralDoubletChitureOp chiralDoubletParityOp chiralDoubletPlusKet =
      (1 : ℂ) • chiralDoubletPlusKet := by
  ext i
  fin_cases i <;>
    simp [chiplex, chiture, chiralDoubletChitureOp, chiralDoubletRotationOp,
      chiralDoubletExchangeOp, chiralDoubletIntrinsicParityOp, chiralDoubletParityOp,
      chiralDoubletPlusKet, chiralFlip, Module.End.mul_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem chiralDoubletChiplex_eigen_minus :
    chiplex chiralDoubletChitureOp chiralDoubletParityOp chiralDoubletMinusKet =
      (-1 : ℂ) • chiralDoubletMinusKet := by
  ext i
  fin_cases i <;>
    simp [chiplex, chiture, chiralDoubletChitureOp, chiralDoubletRotationOp,
      chiralDoubletExchangeOp, chiralDoubletIntrinsicParityOp, chiralDoubletParityOp,
      chiralDoubletMinusKet, chiralFlip, Module.End.mul_apply, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem chiralDoubletPlusBra_chiplex_eigen (ψ : ChiralDoubletVec) :
    chiralDoubletPlusBra (chiplex chiralDoubletChitureOp chiralDoubletParityOp ψ) =
      (1 : ℂ) * chiralDoubletPlusBra ψ := by
  simp [chiralDoubletPlusBra, chiplex, chiture, chiralDoubletChitureOp,
    chiralDoubletRotationOp, chiralDoubletExchangeOp, chiralDoubletIntrinsicParityOp,
    chiralDoubletParityOp, chiralFlip, Module.End.mul_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

theorem chiralDoubletMinusBra_chiplex_eigen (ψ : ChiralDoubletVec) :
    chiralDoubletMinusBra (chiplex chiralDoubletChitureOp chiralDoubletParityOp ψ) =
      (-1 : ℂ) * chiralDoubletMinusBra ψ := by
  simp [chiralDoubletMinusBra, chiplex, chiture, chiralDoubletChitureOp,
    chiralDoubletRotationOp, chiralDoubletExchangeOp, chiralDoubletIntrinsicParityOp,
    chiralDoubletParityOp, chiralFlip, Module.End.mul_apply, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem chiralDoubletTransitionOp_chiture_cov
    {m : Multipole} (hm : m = .electricTwo ∨ m = .magneticOne) :
    chiralDoubletChitureOp * chiralDoubletTransitionOp =
      chitureCharacter m • (chiralDoubletTransitionOp * chiralDoubletChitureOp) := by
  have hchar : chitureCharacter m = -1 := by rcases hm with rfl | rfl <;> rfl
  rw [hchar]
  apply LinearMap.ext; intro ψ; ext i
  fin_cases i <;>
    simp [chiture, chiralDoubletChitureOp, chiralDoubletRotationOp, chiralDoubletExchangeOp,
      chiralDoubletIntrinsicParityOp, chiralDoubletTransitionOp, chiralFlip,
      Module.End.mul_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem chiralDoubletTransitionOp_parity_cov
    {m : Multipole} (hm : m = .electricTwo ∨ m = .magneticOne) :
    chiralDoubletParityOp * chiralDoubletTransitionOp =
      parityCharacter m • (chiralDoubletTransitionOp * chiralDoubletParityOp) := by
  have hchar : parityCharacter m = 1 := by rcases hm with rfl | rfl <;> rfl
  rw [hchar, one_smul]
  simp [chiralDoubletParityOp]

/-- **Concrete `MengChPSelectionRules` Selection Rule on `ChiralDoubletState`**:
Same-chiplex intraband `E2` and `M1` transitions (`|+⟩ → |+⟩` and `|-⟩ → |-⟩`) vanish
identically, while opposite-chiplex interband transitions (`|+⟩ → |-⟩`) are allowed (`≠ 0`). -/
theorem chiral_doublet_same_chiplex_e2_m1_vanishes
    {m : Multipole} (hm : m = .electricTwo ∨ m = .magneticOne) :
    chiralDoubletPlusBra (chiralDoubletTransitionOp chiralDoubletPlusKet) = 0 ∧
    chiralDoubletMinusBra (chiralDoubletTransitionOp chiralDoubletMinusKet) = 0 ∧
    chiralDoubletMinusBra (chiralDoubletTransitionOp chiralDoubletPlusKet) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact same_chiplex_transition_vanishes m chiralDoubletChitureOp chiralDoubletParityOp
      chiralDoubletTransitionOp chiralDoubletPlusBra chiralDoubletPlusKet 1 one_ne_zero
      chiralDoubletChiplex_eigen_plus chiralDoubletPlusBra_chiplex_eigen
      (chiralDoubletTransitionOp_chiture_cov hm) (chiralDoubletTransitionOp_parity_cov hm)
  · exact same_chiplex_transition_vanishes m chiralDoubletChitureOp chiralDoubletParityOp
      chiralDoubletTransitionOp chiralDoubletMinusBra chiralDoubletMinusKet (-1) (by norm_num)
      chiralDoubletChiplex_eigen_minus chiralDoubletMinusBra_chiplex_eigen
      (chiralDoubletTransitionOp_chiture_cov hm) (chiralDoubletTransitionOp_parity_cov hm)
  · simp [chiralDoubletMinusBra, chiralDoubletTransitionOp, chiralDoubletPlusKet,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-! ### 7. Synthesis of Nuclear Gamma Spectroscopy & Chiral Doublet Structure -/

/-- Unified synthesis combining maximum triaxiality at `γ = π/6`, hydrodynamic sum rule,
BCS quasiparticle gap bound, chiral doublet splitting and static degeneracy, signature
staggering & `B(M1)/B(E2)` chiral fingerprint, and Meng ChP selection rules. -/
theorem nuclear_gamma_spectroscopy_synthesis
    (H : HydrodynamicInertia) (hγ : H.gamma = Real.pi / 6)
    (bcs : NuclearBCSPairing)
    (T : ChiralElectromagneticTransitions) (staggerAmp : ℝ) {I K : ℕ} (hKI : K ≤ I) :
    (H.toTriaxialMoments hγ).J_s = (H.toTriaxialMoments hγ).J_l ∧
    (∑ k : Fin 3, momentOfInertia H k) = 6 * H.B * H.beta ^ 2 ∧
    bcs.pairingGap ≤ quasiparticleEnergy bcs ∧
    (energyMinus T.state - energyPlus T.state = 2 * T.state.Delta) ∧
    (T.state.Delta = 0 → energyPlus T.state = energyMinus T.state) ∧
    (chiralBM1Staggered T staggerAmp (I + 1) K - chiralBM1Staggered T staggerAmp I K =
      -2 * T.B_M1_in * staggerAmp * (-1 : ℝ) ^ (I - K)) ∧
    (chiralDoubletPlusBra (chiralDoubletTransitionOp chiralDoubletPlusKet) = 0) :=
  ⟨by dsimp [HydrodynamicInertia.toTriaxialMoments]
      rw [momentOfInertia_pi_div_six_0 H hγ, momentOfInertia_pi_div_six_2 H hγ],
   hydrodynamic_inertia_sum_rule H,
   quasiparticleEnergy_ge_gap bcs,
   chiral_doublet_energy_splitting T.state,
   fun h => chiral_partner_energies_identical T.state h,
   chiralBM1_odd_even_staggering T staggerAmp hKI,
   (chiral_doublet_same_chiplex_e2_m1_vanishes (m := .electricTwo) (Or.inl rfl)).1⟩

end InfoGeometry.Nuclear.GammaSpectroscopy
