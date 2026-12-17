/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.NuclearShellModel
import InfoGeometry.Physics.NuclearSymmetrySectors
import InfoGeometry.Physics.NuclearPairCAR
import InfoGeometry.Physics.NuclearEffectiveObservables
import InfoGeometry.LinearAlgebra.PositiveRadicalQuotient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel

/-!
# ⁶⁴Ge JUN45 Valence CAR Hamiltonian, Overlap Eigenproblem, and Collective Pair Algebra

This module instantiates the isotope-specific valence representation for ⁶⁴Ge in the
`p_{3/2} f_{5/2} p_{1/2} g_{9/2}` (`jun45`) model space outside a ⁵⁶Ni core (`Z_val = 4`,
`N_val = 4`) and bridges it to the common microscopic fermionic CAR algebra and overlap-aware
collective generalized eigenproblem:

1. **⁶⁴Ge JUN45 Valence Space & Determinant Sector**:
   - Defines `JUN45Subshell` (`p3_2`, `f5_2`, `p1_2`, `g9_2`), single-particle energies
     `(-9.82800, -8.70870, -7.83880, -6.26170)` MeV, subshell capacities `(4, 6, 2, 10)`,
     the 22-state per-species count, and the 44-mode combined `JUN45SingleParticleState` carrier.
   - Proves `toHalfIntegerOrbital_isValid`, `ge64_jun45_unconstrained_dim` (`53,509,225`),
     even fermion parity on the `4p + 4n` sector (`ge64_valence_fermionParity_even`), and
     explicit positive- and negative-spatial-parity `4p + 4n` `M = 0` witnesses separating
     spatial parity from fermion parity.
2. **Five-Graded CAR Hamiltonian, `dGamma`, & Collective Pair Commutator**:
   - Expresses `[a_i, a_j†]` via `centeredScatteringOp` (`-2 E_{ji}`), proves `dGamma_comm`
     (`[dΓ(M), dΓ(N)] = dΓ([M, N])`), encodes JUN45 mass scaling `(A/58)^(-0.3)`, proves
     `microscopicCARHamiltonian_eq_scattering_quadratic`, and proves the full collective
     antisymmetric-pair commutator `[B_μ, B_ν†] = (1/2) tr(F_μᴴ F_ν) · 1 - ∑ (F_ν F_μᴴ)_{ij} D_{ij}`.
3. **Overlap-Aware Generalized Eigenproblem & Radical Quotient**:
   - Proves `ker (normMetric B) = ker B`, equips `M ⧸ LinearMap.ker B` with
     `PositiveRadicalQuotient.innerProductCore`, proves equivalence between `H_conf y_tilde = E G y_tilde`
     and the whitened eigenproblem `X† H_conf X y = E y` (under spanning whitening `B(X R) = B(M)`),
     and specializes `NuclearEffectiveObservables` to effective proton/neutron transition operators.

No `sorry`, `admit`, `native_decide`, or custom axioms are used.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian

open scoped BigOperators Matrix
open InfoGeometry.Physics.NuclearShellModel
open InfoGeometry.Physics.NuclearQuasiparticleCAR
open InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR
open InfoGeometry.Physics.NuclearEffectiveObservables
open InfoGeometry.LinearAlgebra.PositiveRadicalQuotient

/-! ## Section 1: ⁶⁴Ge JUN45 Valence Space (`⁵⁶Ni` core, `p_{3/2} f_{5/2} p_{1/2} g_{9/2}`) -/

section JUN45ValenceSpace

/-- The four active valence subshells of the JUN45 `f5pg9` interaction outside a `⁵⁶Ni` core. -/
inductive JUN45Subshell : Type
  | p3_2
  | f5_2
  | p1_2
  | g9_2
  deriving DecidableEq, Repr

instance : Fintype JUN45Subshell where
  elems := {.p3_2, .f5_2, .p1_2, .g9_2}
  complete s := by cases s <;> simp

/-- Proton or neutron species label in the `Z_val = 4, N_val = 4` valence space. -/
inductive NucleonSpecies : Type
  | proton
  | neutron
  deriving DecidableEq, Repr

instance : Fintype NucleonSpecies where
  elems := {.proton, .neutron}
  complete τ := by cases τ <;> simp

namespace JUN45Subshell

/-- Harmonic-oscillator radial node quantum number `n`. -/
def n : JUN45Subshell → ℕ
  | .p3_2 => 1
  | .f5_2 => 0
  | .p1_2 => 1
  | .g9_2 => 0

/-- Orbital angular momentum quantum number `l`. -/
def l : JUN45Subshell → ℕ
  | .p3_2 => 1
  | .f5_2 => 3
  | .p1_2 => 1
  | .g9_2 => 4

/-- Doubled total single-particle angular momentum `2j`. -/
def twoJ : JUN45Subshell → ℕ
  | .p3_2 => 3
  | .f5_2 => 5
  | .p1_2 => 1
  | .g9_2 => 9

/-- Magnetic degeneracy `2j + 1` of each JUN45 subshell. -/
def capacity (s : JUN45Subshell) : ℕ :=
  halfIntegerCapacity s.twoJ

/-- Exact rational JUN45 single-particle energies in MeV (`-9.82800, -8.70870, -7.83880, -6.26170`). -/
def speQ : JUN45Subshell → ℚ
  | .p3_2 => -9828 / 1000
  | .f5_2 => -87087 / 10000
  | .p1_2 => -78388 / 10000
  | .g9_2 => -62617 / 10000

/-- Real JUN45 single-particle energies in MeV. -/
def speR (s : JUN45Subshell) : ℝ :=
  (s.speQ : ℝ)

/-- Complexified JUN45 single-particle energies in MeV. -/
def speC (s : JUN45Subshell) : ℂ :=
  (s.speR : ℂ)

theorem twoJ_odd (s : JUN45Subshell) : s.twoJ % 2 = 1 := by
  cases s <;> decide

theorem capacity_values :
    JUN45Subshell.p3_2.capacity = 4 ∧
      JUN45Subshell.f5_2.capacity = 6 ∧
      JUN45Subshell.p1_2.capacity = 2 ∧
      JUN45Subshell.g9_2.capacity = 10 := by
  decide

end JUN45Subshell

/-- Total number of `m`-scheme substates per nucleon species in JUN45 is `22`. -/
theorem jun45_species_capacity :
    (∑ s : JUN45Subshell, s.capacity) = 22 := by
  decide

/-- Total number of combined proton + neutron fermionic modes in the JUN45 valence space is `44`. -/
theorem jun45_total_fermion_modes :
    2 * (∑ s : JUN45Subshell, s.capacity) = 44 := by
  decide

/-- Unconstrained `4p + 4n` Slater determinant count `C(22, 4) * C(22, 4) = 53,509,225`
before fixing total magnetic projection `M` and spatial parity `π`. -/
theorem ge64_jun45_unconstrained_dim :
    Nat.choose 22 4 * Nat.choose 22 4 = 53509225 := by
  decide

/-- A single-particle `m`-scheme orbital state in the 44-mode ⁶⁴Ge JUN45 valence basis. -/
structure JUN45SingleParticleState : Type where
  species : NucleonSpecies
  subshell : JUN45Subshell
  mIdx : Fin subshell.capacity
  deriving DecidableEq, Repr

namespace JUN45SingleParticleState

/-- Doubled magnetic projection `2m_j = -2j + 2 * mIdx ∈ {-2j, -2j+2, ..., 2j}`. -/
def twoM (o : JUN45SingleParticleState) : ℤ :=
  -(o.subshell.twoJ : ℤ) + 2 * (o.mIdx : ℤ)

/-- Map into the canonical `HalfIntegerOrbital` structure from `NuclearShellModel`. -/
def toHalfIntegerOrbital (o : JUN45SingleParticleState) : HalfIntegerOrbital :=
  ⟨o.subshell.n, o.subshell.l, o.subshell.twoJ, o.twoM⟩

/-- Every `JUN45SingleParticleState` projects to a valid `HalfIntegerOrbital`. -/
theorem toHalfIntegerOrbital_isValid (o : JUN45SingleParticleState) :
    o.toHalfIntegerOrbital.IsValid := by
  unfold HalfIntegerOrbital.IsValid toHalfIntegerOrbital twoM
  have hodd : o.subshell.twoJ % 2 = 1 := o.subshell.twoJ_odd
  have hm : (o.mIdx : ℕ) < o.subshell.twoJ + 1 := o.mIdx.isLt
  have hle : |-(o.subshell.twoJ : ℤ) + 2 * (o.mIdx : ℤ)| ≤ (o.subshell.twoJ : ℤ) := by
    rw [abs_le]
    omega
  refine ⟨hodd, hle, ?_⟩
  have hdiff :
      (o.subshell.twoJ : ℤ) - (-(o.subshell.twoJ : ℤ) + 2 * (o.mIdx : ℤ)) =
        2 * ((o.subshell.twoJ : ℤ) - (o.mIdx : ℤ)) := by
    ring
  rw [hdiff]
  omega

/-- Bijection between `JUN45SingleParticleState` and the sigma-product over species and subshells. -/
def equivProdSigma :
    JUN45SingleParticleState ≃
      NucleonSpecies × Sigma (fun s : JUN45Subshell => Fin s.capacity) where
  toFun o := (o.species, ⟨o.subshell, o.mIdx⟩)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv o := by
    cases o
    rfl
  right_inv p := by
    rcases p with ⟨τ, ⟨s, k⟩⟩
    rfl

end JUN45SingleParticleState

instance : Fintype JUN45SingleParticleState :=
  Fintype.ofEquiv _ JUN45SingleParticleState.equivProdSigma.symm

/-- Exact cardinality proof that the JUN45 valence space has `44` fermion modes. -/
theorem card_jun45SingleParticleState :
    Fintype.card JUN45SingleParticleState = 44 := by
  rw [Fintype.card_congr JUN45SingleParticleState.equivProdSigma]
  decide

/-- Number of valence protons in a Slater determinant bitmask / finite set `d`. -/
def protonCount (d : Finset JUN45SingleParticleState) : ℕ :=
  (d.filter (fun o => o.species = .proton)).card

/-- Number of valence neutrons in a Slater determinant `d`. -/
def neutronCount (d : Finset JUN45SingleParticleState) : ℕ :=
  (d.filter (fun o => o.species = .neutron)).card

/-- Total doubled magnetic projection `2M` of a determinant `d`. -/
def totalTwoM (d : Finset JUN45SingleParticleState) : ℤ :=
  ∑ o ∈ d, o.twoM

/-- Total spatial parity `π = (-1)^{∑ l_i}` of a determinant `d`. -/
def totalSpatialParity (d : Finset JUN45SingleParticleState) : ℤ :=
  (-1 : ℤ) ^ (∑ o ∈ d, o.subshell.l)

/-- Fermion number parity `(-1)^N` of a determinant `d`. -/
def fermionParity (d : Finset JUN45SingleParticleState) : ℤ :=
  (-1 : ℤ) ^ d.card

theorem protonCount_add_neutronCount (d : Finset JUN45SingleParticleState) :
    protonCount d + neutronCount d = d.card := by
  unfold protonCount neutronCount
  have hpart :
      (d.filter (fun o : JUN45SingleParticleState => ¬(o.species = NucleonSpecies.proton))) =
        d.filter (fun o : JUN45SingleParticleState => o.species = NucleonSpecies.neutron) := by
    ext o
    cases hsp : o.species <;> simp [hsp]
  rw [← hpart]
  exact Finset.card_filter_add_card_filter_not (s := d)
    (fun o : JUN45SingleParticleState => o.species = NucleonSpecies.proton)

/-- Every `4p + 4n` valence state of ⁶⁴Ge has fixed particle number `8` and even fermion parity
`(-1)^8 = +1`, independently of its spatial parity `π`. -/
theorem ge64_valence_fermionParity_even (d : Finset JUN45SingleParticleState)
    (hp : protonCount d = 4) (hn : neutronCount d = 4) :
    d.card = 8 ∧ fermionParity d = 1 := by
  have hcard : d.card = 8 := by
    rw [← protonCount_add_neutronCount d, hp, hn]
  refine ⟨hcard, ?_⟩
  simp [fermionParity, hcard]

private def pOrb (s : JUN45Subshell) (k : Fin s.capacity) : JUN45SingleParticleState :=
  ⟨.proton, s, k⟩

private def nOrb (s : JUN45Subshell) (k : Fin s.capacity) : JUN45SingleParticleState :=
  ⟨.neutron, s, k⟩

/-- Explicit `4p + 4n`, `M = 0`, positive spatial parity (`π = +1`) determinant witness
(`p_{3/2}^4` protons and `p_{3/2}^4` neutrons). -/
def detPosParity : Finset JUN45SingleParticleState :=
  { pOrb .p3_2 ⟨0, by decide⟩, pOrb .p3_2 ⟨1, by decide⟩,
    pOrb .p3_2 ⟨2, by decide⟩, pOrb .p3_2 ⟨3, by decide⟩,
    nOrb .p3_2 ⟨0, by decide⟩, nOrb .p3_2 ⟨1, by decide⟩,
    nOrb .p3_2 ⟨2, by decide⟩, nOrb .p3_2 ⟨3, by decide⟩ }

/-- Explicit `4p + 4n`, `M = 0`, negative spatial parity (`π = -1`) determinant witness
(`p_{3/2}^3` with `2m = -3, -1, +3` and `g_{9/2}^1` with `2m = +1`, plus `p_{3/2}^4` neutrons). -/
def detNegParity : Finset JUN45SingleParticleState :=
  { pOrb .p3_2 ⟨0, by decide⟩, pOrb .p3_2 ⟨1, by decide⟩,
    pOrb .p3_2 ⟨3, by decide⟩, pOrb .g9_2 ⟨5, by decide⟩,
    nOrb .p3_2 ⟨0, by decide⟩, nOrb .p3_2 ⟨1, by decide⟩,
    nOrb .p3_2 ⟨2, by decide⟩, nOrb .p3_2 ⟨3, by decide⟩ }

/-- Fermion parity does not determine spatial parity: both `detPosParity` and `detNegParity`
lie in the `4p + 4n, M = 0` sector with `fermionParity = +1`, yet have `totalSpatialParity = +1`
and `-1` respectively. -/
theorem spatialParity_separated_from_fermionParity :
    (protonCount detPosParity = 4 ∧ neutronCount detPosParity = 4 ∧
      totalTwoM detPosParity = 0 ∧ fermionParity detPosParity = 1 ∧
      totalSpatialParity detPosParity = 1) ∧
    (protonCount detNegParity = 4 ∧ neutronCount detNegParity = 4 ∧
      totalTwoM detNegParity = 0 ∧ fermionParity detNegParity = 1 ∧
      totalSpatialParity detNegParity = -1) := by
  decide

end JUN45ValenceSpace

/-! ## Section 2: Microscopic Five-Graded CAR Hamiltonian, `dGamma`, & Collective Pauli Commutator -/

section MicroscopicCARHamiltonian

variable {Index AlgebraType : Type*} [DecidableEq Index] [Fintype Index]
variable [Ring AlgebraType] [Algebra ℂ AlgebraType]

/-- Centered one-body scattering generator `E_{ij} = a_i† a_j - (1/2) δ_{ij} I` from the
grade-`0` piece of the five-graded CAR Lie algebra. -/
def centeredScatteringOp (car : QuasiparticleCAR Index AlgebraType)
    (i j : Index) : AlgebraType :=
  car.scatteringOp i j - (if i = j then (1 / 2 : ℂ) else 0) • (1 : AlgebraType)

omit [Fintype Index] in
/-- Exact commutator `[a_i, a_j†] = -2 E_{ji}` expressing creation/annihilation brackets in the
centered degree-`0` generators. -/
theorem comm_a_adag_eq_neg_two_centeredScattering
    (car : QuasiparticleCAR Index AlgebraType) (i j : Index) :
    QuasiparticleCAR.comm (car.a i) (car.adag j) =
      (-2 : ℂ) • centeredScatteringOp car j i := by
  have hadag : car.a i * car.adag j =
      (if i = j then (1 : AlgebraType) else 0) - car.adag j * car.a i :=
    eq_sub_of_add_eq (car.anticomm_a_adag i j)
  dsimp [QuasiparticleCAR.comm, centeredScatteringOp, QuasiparticleCAR.scatteringOp]
  rw [hadag, smul_sub, smul_smul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hcoeff : (-2 : ℂ) * (1 / 2 : ℂ) = (-1 : ℂ) := by norm_num
    rw [hcoeff]
    module
  · have hji : j ≠ i := fun h => hij h.symm
    simp only [hij, hji, ↓reduceIte, mul_zero, zero_smul, sub_zero]
    module

/-- Second quantization `dΓ(M) = ∑_{i, j} M_{i j} a_i† a_j` of a one-body operator `M`. -/
def dGamma (car : QuasiparticleCAR Index AlgebraType)
    (M : Matrix Index Index ℂ) : AlgebraType :=
  ∑ i : Index, ∑ j : Index, M i j • car.scatteringOp i j

omit [Algebra ℂ AlgebraType] in
private theorem comm_sum_left {ι : Type*} (s : Finset ι) (f : ι → AlgebraType) (y : AlgebraType) :
    QuasiparticleCAR.comm (∑ i ∈ s, f i) y = ∑ i ∈ s, QuasiparticleCAR.comm (f i) y := by
  unfold QuasiparticleCAR.comm
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]

omit [Algebra ℂ AlgebraType] in
private theorem comm_sum_right {ι : Type*} (s : Finset ι) (x : AlgebraType) (g : ι → AlgebraType) :
    QuasiparticleCAR.comm x (∑ j ∈ s, g j) = ∑ j ∈ s, QuasiparticleCAR.comm x (g j) := by
  unfold QuasiparticleCAR.comm
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]

omit [DecidableEq Index] [Algebra ℂ AlgebraType] in
/-- Bilinear helper for commutators in a complex algebra. -/
private theorem comm_sum_sum
    (f g : Index → Index → AlgebraType) :
    QuasiparticleCAR.comm (∑ i : Index, ∑ j : Index, f i j)
        (∑ k : Index, ∑ l : Index, g k l) =
      ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        QuasiparticleCAR.comm (f i j) (g k l) := by
  rw [comm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comm_sum_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [comm_sum_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comm_sum_right]

private theorem comm_smul_smul (c d : ℂ) (x y : AlgebraType) :
    QuasiparticleCAR.comm (c • x) (d • y) = (c * d) • QuasiparticleCAR.comm x y := by
  unfold QuasiparticleCAR.comm
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm c d, smul_sub]

/-- Exact Lie-algebra homomorphism `[dΓ(M), dΓ(N)] = dΓ([M, N])`. -/
theorem dGamma_comm (car : QuasiparticleCAR Index AlgebraType)
    (M N : Matrix Index Index ℂ) :
    QuasiparticleCAR.comm (dGamma car M) (dGamma car N) = dGamma car (M * N - N * M) := by
  dsimp [dGamma]
  rw [comm_sum_sum (Index := Index) (AlgebraType := AlgebraType)
    (f := fun i j => M i j • car.scatteringOp i j)
    (g := fun k l => N k l • car.scatteringOp k l)]
  have hstep :
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        QuasiparticleCAR.comm (M i j • car.scatteringOp i j) (N k l • car.scatteringOp k l)) =
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        ((M i j * N k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp i l -
         (N k l * M i j * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [comm_smul_smul, car.comm_scatteringOp_scatteringOp i j k l]
    by_cases hjk : j = k <;> by_cases hil : i = l
    · simp only [hjk, hil, ↓reduceIte, mul_one, one_mul, smul_sub]
      module
    · simp only [hjk, hil, ↓reduceIte, mul_one, one_mul, zero_mul, mul_zero, sub_zero, zero_smul]
    · simp only [hjk, hil, ↓reduceIte, zero_mul, mul_zero, one_mul, zero_sub, smul_neg, zero_smul]
      rw [mul_one, mul_comm]
    · simp only [hjk, hil, ↓reduceIte, zero_mul, mul_zero, sub_self, smul_zero, zero_smul]
  have hsplit :
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        ((M i j * N k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp i l -
         (N k l * M i j * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j)) =
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (M i j * N k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp i l) -
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (N k l * M i j * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j) := by
    simp only [Finset.sum_sub_distrib]
  have h1 :
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (M i j * N k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp i l) =
      ∑ i : Index, ∑ l : Index, (M * N) i l • car.scatteringOp i l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (∑ j : Index, ∑ k : Index, ∑ l : Index,
        (M i j * N k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp i l)
          = ∑ j : Index, ∑ l : Index, (M i j * N j l) • car.scatteringOp i l := by
            refine Finset.sum_congr rfl fun j _ => ?_
            calc
              (∑ k : Index, ∑ l : Index,
                (M i j * N k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp i l)
                  = ∑ k : Index, if j = k then
                      ∑ l : Index, (M i j * N k l) • car.scatteringOp i l else 0 := by
                    refine Finset.sum_congr rfl fun k _ => ?_
                    by_cases h : j = k <;> simp [h]
              _ = ∑ l : Index, (M i j * N j l) • car.scatteringOp i l := by simp
      _ = ∑ l : Index, ∑ j : Index, (M i j * N j l) • car.scatteringOp i l := Finset.sum_comm
      _ = ∑ l : Index, (M * N) i l • car.scatteringOp i l := by
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Matrix.mul_apply, Finset.sum_smul]
  have h2 :
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        (N k l * M i j * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j) =
      ∑ k : Index, ∑ j : Index, (N * M) k j • car.scatteringOp k j := by
    have hswap1 :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (N k l * M i j * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j) =
        ∑ i : Index, ∑ k : Index, ∑ j : Index,
          (N k i * M i j) • car.scatteringOp k j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ l : Index,
          (N k l * M i j * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j =
            if i = l then (N k l * M i j) • car.scatteringOp k j else 0 := fun l => by
        by_cases h : i = l <;> simp [h]
      simp_rw [hterm]
      simp
    rw [hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_smul]
  rw [hstep, hsplit, h1, h2]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sub_smul]

/-- Mass-scaling factor `(A / 58)^{-0.3}` from the KSHELL `jun45.snt` convention. -/
def jun45MassScale (A_mass : ℝ) : ℝ :=
  (A_mass / 58 : ℝ) ^ (-(3 / 10 : ℝ))

theorem jun45MassScale_58 : jun45MassScale 58 = 1 := by
  unfold jun45MassScale
  norm_num

theorem jun45MassScale_64_pos : 0 < jun45MassScale 64 := by
  unfold jun45MassScale
  exact Real.rpow_pos_of_pos (by norm_num) _

/-- Finite microscopic two-body fermionic Hamiltonian:
`H = E_core • 1 + ∑_{i,j} t_{ij} a_i† a_j + (1/4) ∑_{i,j,k,l} V_{ijkl} a_i† a_j† a_l a_k`. -/
def microscopicCARHamiltonian (car : QuasiparticleCAR Index AlgebraType)
    (E_core : ℂ) (t : Matrix Index Index ℂ)
    (V : Index → Index → Index → Index → ℂ) : AlgebraType :=
  E_core • (1 : AlgebraType) + dGamma car t +
    (1 / 4 : ℂ) • ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
      V i j k l • (car.adag i * car.adag j * car.a l * car.a k)

omit [Fintype Index] [Algebra ℂ AlgebraType] in
/-- Exact rewriting of the four-fermion interaction term `a_i† a_j† a_l a_k` as a quadratic
expression in one-body scattering operators minus its Kronecker contraction. -/
theorem normal_ordered_four_fermion_eq_scattering
    (car : QuasiparticleCAR Index AlgebraType) (i j k l : Index) :
    car.adag i * car.adag j * car.a l * car.a k =
      car.scatteringOp i k * car.scatteringOp j l -
        (if k = j then (1 : AlgebraType) else 0) * car.scatteringOp i l := by
  have h := car.scattering_product_eq_contraction_add_normal_ordered i j k l
  dsimp [QuasiparticleCAR.scatteringOp] at h ⊢
  rw [eq_sub_iff_add_eq]
  rw [add_comm]
  exact h.symm

/-- Every two-body nuclear CAR Hamiltonian reduces identically to a quadratic polynomial in the
grade-`0` scattering operators `car.scatteringOp` with exact contraction terms retained. -/
theorem microscopicCARHamiltonian_eq_scattering_quadratic
    (car : QuasiparticleCAR Index AlgebraType)
    (E_core : ℂ) (t : Matrix Index Index ℂ)
    (V : Index → Index → Index → Index → ℂ) :
    microscopicCARHamiltonian car E_core t V =
      E_core • (1 : AlgebraType) + dGamma car t +
        (1 / 4 : ℂ) • ∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          V i j k l • (car.scatteringOp i k * car.scatteringOp j l -
            (if k = j then (1 : AlgebraType) else 0) * car.scatteringOp i l) := by
  unfold microscopicCARHamiltonian
  congr 2
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [normal_ordered_four_fermion_eq_scattering]

/-- Collective antisymmetric pair creation operator
`B_F† = (1/2) ∑_{i, j} F_{ij} a_i† a_j†`. -/
def collectivePairCreation (car : QuasiparticleCAR Index AlgebraType)
    (F : Matrix Index Index ℂ) : AlgebraType :=
  (1 / 2 : ℂ) • ∑ i : Index, ∑ j : Index, F i j • (car.adag i * car.adag j)

/-- Collective antisymmetric pair annihilation operator
`B_F = (1/2) ∑_{i, j} F_{ij}^* a_j a_i`. -/
def collectivePairAnnihilation (car : QuasiparticleCAR Index AlgebraType)
    (F : Matrix Index Index ℂ) : AlgebraType :=
  (1 / 2 : ℂ) • ∑ i : Index, ∑ j : Index, star (F i j) • (car.a j * car.a i)

omit [Fintype Index] in
private theorem collectivePair_comm_term
    (car : QuasiparticleCAR Index AlgebraType)
    (a b : ℂ) (i j k l : Index) :
    QuasiparticleCAR.comm (a • (car.a j * car.a i)) (b • (car.adag k * car.adag l)) =
      ((a * b * ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0) -
        (if j = k then 1 else 0) * (if i = l then 1 else 0))) • (1 : AlgebraType)) -
      (((a * b * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j -
        (a * b * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i -
        (a * b * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j +
        (a * b * (if j = l then (1 : ℂ) else 0)) • car.scatteringOp k i)) := by
  rw [comm_smul_smul, car.pair_commutator_normal_order i j k l]
  dsimp [QuasiparticleCAR.scatteringOp]
  split_ifs <;>
    simp only [one_mul, zero_mul, mul_one, mul_zero, sub_zero, zero_sub, add_zero, zero_add,
      sub_self, zero_smul] <;>
    module

/-- **Collective Pauli Commutator Formula**:
For any antisymmetric pair-amplitude matrices `Fμᵀ = -Fμ` and `Fνᵀ = -Fν`,
`[B_μ, B_ν†] = (1/2) tr(F_μᴴ F_ν) • 1 - ∑_{i, j} (F_ν F_μᴴ)_{ij} a_i† a_j`. -/
theorem collectivePair_commutator (car : QuasiparticleCAR Index AlgebraType)
    (Fμ Fν : Matrix Index Index ℂ)
    (hFμ : Fμᵀ = -Fμ) (hFν : Fνᵀ = -Fν) :
    QuasiparticleCAR.comm (collectivePairAnnihilation car Fμ) (collectivePairCreation car Fν) =
      ((1 / 2 : ℂ) * Matrix.trace (Fμᴴ * Fν)) • (1 : AlgebraType) -
        ∑ i : Index, ∑ j : Index, (Fν * Fμᴴ) i j • car.scatteringOp i j := by
  have hμ_entry : ∀ a b : Index, Fμ a b = -Fμ b a := fun a b => by
    have h := congrArg (fun M : Matrix Index Index ℂ => M b a) hFμ
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hν_entry : ∀ a b : Index, Fν a b = -Fν b a := fun a b => by
    have h := congrArg (fun M : Matrix Index Index ℂ => M b a) hFν
    simpa [Matrix.transpose_apply, Matrix.neg_apply] using h
  have hμ_star : ∀ a b : Index, star (Fμ a b) = -star (Fμ b a) := fun a b => by
    rw [hμ_entry a b, star_neg]
  unfold collectivePairAnnihilation collectivePairCreation
  rw [comm_smul_smul, comm_sum_sum]
  have hfour :
      (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
        QuasiparticleCAR.comm (star (Fμ i j) • (car.a j * car.a i))
          (Fν k l • (car.adag k * car.adag l))) =
      ((2 : ℂ) * Matrix.trace (Fμᴴ * Fν)) • (1 : AlgebraType) -
        (4 : ℂ) • ∑ a : Index, ∑ b : Index, (Fν * Fμᴴ) a b • car.scatteringOp a b := by
    have hexpand :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          QuasiparticleCAR.comm (star (Fμ i j) • (car.a j * car.a i))
            (Fν k l • (car.adag k * car.adag l))) =
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l *
            ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0) -
             (if j = k then 1 else 0) * (if i = l then 1 else 0))) • (1 : AlgebraType)) -
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          ((star (Fμ i j) * Fν k l * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j -
           (star (Fμ i j) * Fν k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i -
           (star (Fμ i j) * Fν k l * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j +
           (star (Fμ i j) * Fν k l * (if j = l then (1 : ℂ) else 0)) • car.scatteringOp k i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      exact collectivePair_comm_term car (star (Fμ i j)) (Fν k l) i j k l
    have hscalar :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l *
            ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0) -
             (if j = k then 1 else 0) * (if i = l then 1 else 0))) • (1 : AlgebraType)) =
        ((2 : ℂ) * Matrix.trace (Fμᴴ * Fν)) • (1 : AlgebraType) := by
      simp_rw [← Finset.sum_smul]
      congr 1
      have hinner : ∀ i j : Index,
          (∑ k : Index, ∑ l : Index,
            star (Fμ i j) * Fν k l *
              ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0) -
               (if j = k then 1 else 0) * (if i = l then 1 else 0))) =
            star (Fμ i j) * Fν i j - star (Fμ i j) * Fν j i := by
        intro i j
        have hsub :
            (∑ k : Index, ∑ l : Index,
              star (Fμ i j) * Fν k l *
                ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0) -
                 (if j = k then 1 else 0) * (if i = l then 1 else 0))) =
            (∑ k : Index, ∑ l : Index,
              if i = k then (if j = l then star (Fμ i j) * Fν k l else 0) else 0) -
            (∑ k : Index, ∑ l : Index,
              if j = k then (if i = l then star (Fμ i j) * Fν k l else 0) else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          split_ifs <;> ring
        rw [hsub]
        simp
      calc
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          star (Fμ i j) * Fν k l *
            ((if i = k then (1 : ℂ) else 0) * (if j = l then 1 else 0) -
             (if j = k then 1 else 0) * (if i = l then 1 else 0)))
            = ∑ i : Index, ∑ j : Index, (star (Fμ i j) * Fν i j - star (Fμ i j) * Fν j i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hinner i j
        _ = ∑ i : Index, ∑ j : Index, (2 : ℂ) * (star (Fμ i j) * Fν i j) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [hν_entry j i]
              ring
        _ = (2 : ℂ) * ∑ j : Index, ∑ i : Index, (Fμᴴ) j i * Fν i j := by
              simp_rw [← Finset.mul_sum]
              congr 1
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              simp [Matrix.conjTranspose_apply]
        _ = (2 : ℂ) * Matrix.trace (Fμᴴ * Fν) := by
              congr 1
    let S : AlgebraType := ∑ a : Index, ∑ b : Index, (Fν * Fμᴴ) a b • car.scatteringOp a b
    have hsplit :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          ((star (Fμ i j) * Fν k l * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j -
           (star (Fμ i j) * Fν k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i -
           (star (Fμ i j) * Fν k l * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j +
           (star (Fμ i j) * Fν k l * (if j = l then (1 : ℂ) else 0)) • car.scatteringOp k i)) =
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j) -
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i) -
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j) +
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if j = l then (1 : ℂ) else 0)) • car.scatteringOp k i) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j) = S := by
      have hcollapse :
          (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
            (star (Fμ i j) * Fν k l * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j) =
          ∑ i : Index, ∑ j : Index, ∑ l : Index,
            (star (Fμ i j) * Fν i l) • car.scatteringOp l j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc
          (∑ k : Index, ∑ l : Index,
            (star (Fμ i j) * Fν k l * (if i = k then (1 : ℂ) else 0)) • car.scatteringOp l j)
              = ∑ k : Index, if i = k then
                  ∑ l : Index, (star (Fμ i j) * Fν k l) • car.scatteringOp l j else 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases h : i = k <;> simp [h]
          _ = ∑ l : Index, (star (Fμ i j) * Fν i l) • car.scatteringOp l j := by
                simp
      rw [hcollapse]
      dsimp [S]
      rw [Finset.sum_comm]
      calc
        (∑ j : Index, ∑ i : Index, ∑ l : Index,
          (star (Fμ i j) * Fν i l) • car.scatteringOp l j)
            = ∑ j : Index, ∑ l : Index, ∑ i : Index,
                (star (Fμ i j) * Fν i l) • car.scatteringOp l j := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ l : Index, ∑ j : Index, ∑ i : Index,
              (star (Fμ i j) * Fν i l) • car.scatteringOp l j := Finset.sum_comm
        _ = ∑ l : Index, ∑ j : Index, (Fν * Fμᴴ) l j • car.scatteringOp l j := by
              refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_smul]
              congr 1
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hμ_star i j, hν_entry i l]
              simp [Matrix.conjTranspose_apply, mul_comm]
    have ht2 :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i) = -S := by
      have hcollapse :
          (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
            (star (Fμ i j) * Fν k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i) =
          ∑ i : Index, ∑ j : Index, ∑ l : Index,
            (star (Fμ i j) * Fν j l) • car.scatteringOp l i := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        calc
          (∑ k : Index, ∑ l : Index,
            (star (Fμ i j) * Fν k l * (if j = k then (1 : ℂ) else 0)) • car.scatteringOp l i)
              = ∑ k : Index, if j = k then
                  ∑ l : Index, (star (Fμ i j) * Fν k l) • car.scatteringOp l i else 0 := by
                refine Finset.sum_congr rfl fun k _ => ?_
                by_cases h : j = k <;> simp [h]
          _ = ∑ l : Index, (star (Fμ i j) * Fν j l) • car.scatteringOp l i := by
                simp
      rw [hcollapse]
      dsimp [S]
      rw [← neg_one_smul ℂ, Finset.smul_sum]
      calc
        (∑ i : Index, ∑ j : Index, ∑ l : Index,
          (star (Fμ i j) * Fν j l) • car.scatteringOp l i)
            = ∑ i : Index, ∑ l : Index, ∑ j : Index,
                (star (Fμ i j) * Fν j l) • car.scatteringOp l i := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ l : Index, ∑ i : Index, ∑ j : Index,
              (star (Fμ i j) * Fν j l) • car.scatteringOp l i := Finset.sum_comm
        _ = ∑ l : Index, (-1 : ℂ) • ∑ i : Index, (Fν * Fμᴴ) l i • car.scatteringOp l i := by
              refine Finset.sum_congr rfl fun l _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_smul, ← smul_assoc]
              congr 1
              rw [Matrix.mul_apply, neg_one_smul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [hν_entry j l]
              simp only [Matrix.conjTranspose_apply]
              ring
    have ht3 :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j) = -S := by
      have hcollapse :
          (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
            (star (Fμ i j) * Fν k l * (if i = l then (1 : ℂ) else 0)) • car.scatteringOp k j) =
          ∑ i : Index, ∑ j : Index, ∑ k : Index,
            (star (Fμ i j) * Fν k i) • car.scatteringOp k j := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hcollapse]
      dsimp [S]
      rw [← neg_one_smul ℂ, Finset.smul_sum]
      rw [Finset.sum_comm]
      calc
        (∑ j : Index, ∑ i : Index, ∑ k : Index,
          (star (Fμ i j) * Fν k i) • car.scatteringOp k j)
            = ∑ j : Index, ∑ k : Index, ∑ i : Index,
                (star (Fμ i j) * Fν k i) • car.scatteringOp k j := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_comm
        _ = ∑ k : Index, ∑ j : Index, ∑ i : Index,
              (star (Fμ i j) * Fν k i) • car.scatteringOp k j := Finset.sum_comm
        _ = ∑ k : Index, (-1 : ℂ) • ∑ j : Index, (Fν * Fμᴴ) k j • car.scatteringOp k j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_smul, ← smul_assoc]
              congr 1
              rw [Matrix.mul_apply, neg_one_smul, ← Finset.sum_neg_distrib]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [hμ_star i j]
              simp only [Matrix.conjTranspose_apply]
              ring
    have ht4 :
        (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
          (star (Fμ i j) * Fν k l * (if j = l then (1 : ℂ) else 0)) • car.scatteringOp k i) = S := by
      have hcollapse :
          (∑ i : Index, ∑ j : Index, ∑ k : Index, ∑ l : Index,
            (star (Fμ i j) * Fν k l * (if j = l then (1 : ℂ) else 0)) • car.scatteringOp k i) =
          ∑ i : Index, ∑ j : Index, ∑ k : Index,
            (star (Fμ i j) * Fν k j) • car.scatteringOp k i := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => ?_
        simp
      rw [hcollapse]
      dsimp [S]
      calc
        (∑ i : Index, ∑ j : Index, ∑ k : Index,
          (star (Fμ i j) * Fν k j) • car.scatteringOp k i)
            = ∑ i : Index, ∑ k : Index, ∑ j : Index,
                (star (Fμ i j) * Fν k j) • car.scatteringOp k i := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ k : Index, ∑ i : Index, ∑ j : Index,
              (star (Fμ i j) * Fν k j) • car.scatteringOp k i := Finset.sum_comm
        _ = ∑ k : Index, ∑ i : Index, (Fν * Fμᴴ) k i • car.scatteringOp k i := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_smul]
              congr 1
              rw [Matrix.mul_apply]
              refine Finset.sum_congr rfl fun j _ => ?_
              simp [Matrix.conjTranspose_apply, mul_comm]
    rw [hexpand, hscalar, hsplit, ht1, ht2, ht3, ht4]
    have h4S : S - (-S) - (-S) + S = (4 : ℂ) • S := by
      have hfour : (4 : ℂ) • S = S + S + S + S := by
        rw [show (4 : ℂ) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
      rw [hfour]
      abel
    rw [h4S]
  rw [hfour, smul_sub, smul_smul, smul_smul]
  have hc1 : (1 / 2 : ℂ) * (1 / 2 : ℂ) * ((2 : ℂ) * Matrix.trace (Fμᴴ * Fν)) =
      (1 / 2 : ℂ) * Matrix.trace (Fμᴴ * Fν) := by ring
  have hc2 : (1 / 2 : ℂ) * (1 / 2 : ℂ) * (4 : ℂ) = 1 := by ring
  rw [hc1, hc2, one_smul]

end MicroscopicCARHamiltonian

/-! ## Section 3: Overlap-Aware Collective Generalized Eigenproblem & Radical Quotient -/

section OverlapEigenproblem

variable {M H R Mf Hf : Type*}
variable [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable [NormedAddCommGroup R] [InnerProductSpace ℝ R] [CompleteSpace R]
variable [NormedAddCommGroup Mf] [InnerProductSpace ℝ Mf] [CompleteSpace Mf]
variable [NormedAddCommGroup Hf] [InnerProductSpace ℝ Hf] [CompleteSpace Hf]

local notation "⟪" x ", " y "⟫ℝ" => inner ℝ x y

/-- Zero-overlap vectors coincide identically with the kernel of the configuration map `B`:
`ker (B† B) = ker B`. -/
theorem ker_normMetric_eq_ker (B : M →L[ℝ] H) :
    LinearMap.ker (normMetric B).toLinearMap = LinearMap.ker B.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hnorm : ‖B x‖ ^ 2 = 0 := by
      rw [← metricWeight_eq_norm_sq B x, metricWeight, hx, inner_zero_right, RCLike.zero_re]
    have hzero : ‖B x‖ = 0 := by
      exact sq_eq_zero_iff.mp hnorm
    exact norm_eq_zero.mp hzero
  · intro hx
    apply ext_inner_left ℝ
    intro y
    rw [inner_normMetric B y x, hx, inner_zero_right, inner_zero_right]

/-- Symmetric positive semidefinite bilinear overlap form `⟨B x, B y⟩` on the collective
configuration coordinate space `M`. -/
def overlapBilinForm (B : M →L[ℝ] H) : LinearMap.BilinForm ℝ M :=
  LinearMap.mk₂ ℝ (fun x y => ⟪B x, B y⟫ℝ)
    (fun x₁ x₂ y => by simp only [map_add, inner_add_left])
    (fun c x y => by simp [map_smul, inner_smul_left])
    (fun x y₁ y₂ => by simp only [map_add, inner_add_right])
    (fun c x y => by simp [map_smul, inner_smul_right])

omit [CompleteSpace M] [CompleteSpace H] in
@[simp] theorem overlapBilinForm_apply (B : M →L[ℝ] H) (x y : M) :
    overlapBilinForm B x y = ⟪B x, B y⟫ℝ :=
  rfl

omit [CompleteSpace M] [CompleteSpace H] in
theorem overlapBilinForm_isSymm (B : M →L[ℝ] H) :
    LinearMap.IsSymm (overlapBilinForm B) :=
  ⟨fun x y => real_inner_comm (B y) (B x)⟩

omit [CompleteSpace M] [CompleteSpace H] in
theorem overlapBilinForm_nonneg (B : M →L[ℝ] H) (x : M) :
    0 ≤ overlapBilinForm B x x :=
  real_inner_self_nonneg

omit [CompleteSpace M] [CompleteSpace H] in
theorem ker_overlapBilinForm_eq_ker_B (B : M →L[ℝ] H) :
    LinearMap.ker (overlapBilinForm B) = LinearMap.ker B.toLinearMap := by
  ext x
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
  constructor
  · intro hx
    have hxx : ⟪B x, B x⟫ℝ = 0 := LinearMap.congr_fun hx x
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by rw [← real_inner_self_eq_norm_sq]; exact hxx))
  · intro hx
    apply LinearMap.ext
    intro y
    simp only [overlapBilinForm_apply, hx, inner_zero_left, LinearMap.zero_apply]

/-- Native inner-product core on the physical radical quotient `M ⧸ LinearMap.ker G`
induced via `PositiveRadicalQuotient.innerProductCore`. -/
@[instance_reducible]
def overlapQuotientInnerProductCore (B : M →L[ℝ] H) :
    InnerProductSpace.Core ℝ (M ⧸ LinearMap.ker (overlapBilinForm B)) :=
  innerProductCore (overlapBilinForm B)
    (overlapBilinForm_isSymm B) (overlapBilinForm_nonneg B)

/-- **Generalized → Whitened Eigenproblem Reduction**:
If `X : R →L[ℝ] M` satisfies the whitening condition `X† G X = I` (`G = B† B`), then any
generalized eigenvector `H_conf (X y) = E • G (X y)` solves the standard Hermitian/symmetric
eigenproblem `(B ∘ X)† H (B ∘ X) y = E • y`. -/
theorem whitened_eigenproblem_of_generalized
    (B : M →L[ℝ] H) (H_op : H →L[ℝ] H) (X : R →L[ℝ] M) (E : ℝ) (y : R)
    (hX : X.adjoint.comp ((normMetric B).comp X) = ContinuousLinearMap.id ℝ R)
    (hgen : effectiveOperator B B H_op (X y) = E • normMetric B (X y)) :
    effectiveOperator (B.comp X) (B.comp X) H_op y = E • y := by
  have heff : effectiveOperator (B.comp X) (B.comp X) H_op =
      X.adjoint.comp ((effectiveOperator B B H_op).comp X) := by
    simp only [effectiveOperator, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]
  rw [heff, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hgen]
  rw [map_smul]
  have hid : X.adjoint (normMetric B (X y)) = y := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : R →L[ℝ] R => T y) hX
  rw [hid]

/-- **Whitened → Generalized Eigenproblem Lift**:
When `X : R →L[ℝ] M` spans the range of `B` (`∀ v, ∃ z, B v = B (X z)`) and satisfies
`X† G X = I`, every whitened eigenvector `(B ∘ X)† H (B ∘ X) y = E • y` lifts back to a solution
of the full generalized collective eigenproblem `H_conf (X y) = E • G (X y)`. -/
theorem generalized_eigenproblem_of_whitened
    (B : M →L[ℝ] H) (H_op : H →L[ℝ] H) (X : R →L[ℝ] M) (E : ℝ) (y : R)
    (hX : X.adjoint.comp ((normMetric B).comp X) = ContinuousLinearMap.id ℝ R)
    (hspan : ∀ v : M, ∃ z : R, B v = B (X z))
    (hwhite : effectiveOperator (B.comp X) (B.comp X) H_op y = E • y) :
    effectiveOperator B B H_op (X y) = E • normMetric B (X y) := by
  apply ext_inner_left ℝ
  intro v
  rcases hspan v with ⟨z, hz⟩
  have heff :
      ⟪v, effectiveOperator B B H_op (X y)⟫ℝ =
        ⟪z, effectiveOperator (B.comp X) (B.comp X) H_op y⟫ℝ := by
    calc
      ⟪v, effectiveOperator B B H_op (X y)⟫ℝ = ⟪B v, H_op (B (X y))⟫ℝ :=
        inner_effectiveOperator B B H_op (X y) v
      _ = ⟪B (X z), H_op (B (X y))⟫ℝ := by rw [hz]
      _ = ⟪z, effectiveOperator (B.comp X) (B.comp X) H_op y⟫ℝ :=
        (inner_effectiveOperator (B.comp X) (B.comp X) H_op y z).symm
  have hnorm : ⟪v, E • normMetric B (X y)⟫ℝ = ⟪z, E • y⟫ℝ := by
    have hid : X.adjoint (normMetric B (X y)) = y := by
      simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : R →L[ℝ] R => T y) hX
    calc
      ⟪v, E • normMetric B (X y)⟫ℝ = E * ⟪v, normMetric B (X y)⟫ℝ :=
        inner_smul_right _ _ _
      _ = E * ⟪B v, B (X y)⟫ℝ := by rw [inner_normMetric]
      _ = E * ⟪B (X z), B (X y)⟫ℝ := by rw [hz]
      _ = E * ⟪X z, normMetric B (X y)⟫ℝ := by rw [inner_normMetric]
      _ = E * ⟪z, X.adjoint (normMetric B (X y))⟫ℝ := by
        rw [← ContinuousLinearMap.adjoint_inner_right]
      _ = E * ⟪z, y⟫ℝ := by rw [hid]
      _ = ⟪z, E • y⟫ℝ := (inner_smul_right _ _ _).symm
  rw [heff, hwhite, hnorm]

/-- Exact Hill–Wheeler whitening-residual contract (without assuming exact whitening):
pulling the full coordinate residual `r(y) = H_c (X y) - E G (X y)` back along `X†` equals
the whitened residual `H̃ y - E y` minus `E` times the whitening defect `X† G X y - y`. -/
theorem projected_residual_eq_whitened_residual_sub_defect
    (B : M →L[ℝ] H) (H_op : H →L[ℝ] H) (X : R →L[ℝ] M) (E : ℝ) (y : R) :
    X.adjoint (effectiveOperator B B H_op (X y) - E • normMetric B (X y)) =
      (effectiveOperator (B.comp X) (B.comp X) H_op y - E • y) -
        E • (X.adjoint (normMetric B (X y)) - y) := by
  have heff : effectiveOperator (B.comp X) (B.comp X) H_op y =
      X.adjoint (effectiveOperator B B H_op (X y)) := by
    simp only [effectiveOperator, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  rw [heff, map_sub, map_smul, smul_sub]
  abel

/-- Under exact whitening `X† G X = I`, the pulled-back full coordinate residual equals the
whitened residual identically. -/
theorem projected_residual_eq_whitened_residual
    (B : M →L[ℝ] H) (H_op : H →L[ℝ] H) (X : R →L[ℝ] M) (E : ℝ) (y : R)
    (hX : X.adjoint.comp ((normMetric B).comp X) = ContinuousLinearMap.id ℝ R) :
    X.adjoint (effectiveOperator B B H_op (X y) - E • normMetric B (X y)) =
      effectiveOperator (B.comp X) (B.comp X) H_op y - E • y := by
  have hid : X.adjoint (normMetric B (X y)) = y := by
    simpa [ContinuousLinearMap.comp_apply] using congrArg (fun T : R →L[ℝ] R => T y) hX
  rw [projected_residual_eq_whitened_residual_sub_defect, hid, sub_self, smul_zero, sub_zero]

/-- Under exact whitening `X† G X = I`, `(E, y)` solves the whitened eigenproblem iff the full
coordinate residual pulled back to retained coordinates vanishes. -/
theorem whitened_eigenproblem_iff_projected_residual_zero
    (B : M →L[ℝ] H) (H_op : H →L[ℝ] H) (X : R →L[ℝ] M) (E : ℝ) (y : R)
    (hX : X.adjoint.comp ((normMetric B).comp X) = ContinuousLinearMap.id ℝ R) :
    effectiveOperator (B.comp X) (B.comp X) H_op y = E • y ↔
      X.adjoint (effectiveOperator B B H_op (X y) - E • normMetric B (X y)) = 0 := by
  rw [projected_residual_eq_whitened_residual B H_op X E y hX, sub_eq_zero]

omit [CompleteSpace M] [CompleteSpace H] in
/-- Linearity of effective transition operators under proton/neutron effective charges
`O = e_p O_p + e_n O_n`. -/
theorem effective_transition_with_charges
    (Ωᵢ : M →L[ℝ] H) (Ωf : Mf →L[ℝ] Hf) (e_p e_n : ℝ) (O_p O_n : H →L[ℝ] Hf) :
    effectiveOperator Ωᵢ Ωf (e_p • O_p + e_n • O_n) =
      e_p • effectiveOperator Ωᵢ Ωf O_p + e_n • effectiveOperator Ωᵢ Ωf O_n := by
  ext x
  simp [effectiveOperator, ContinuousLinearMap.comp_apply]

/-- Normalized physical transition amplitude combining effective proton/neutron charges and both
induced initial/final state norms. -/
theorem normalized_transition_amplitude_with_charges
    (Ωᵢ : M →L[ℝ] H) (Ωf : Mf →L[ℝ] Hf)
    (e_p e_n : ℝ) (O_p O_n : H →L[ℝ] Hf) (xᵢ : M) (xf : Mf) :
    ⟪normalizedState Ωf xf, (e_p • O_p + e_n • O_n) (normalizedState Ωᵢ xᵢ)⟫ℝ =
      (e_p * ⟪xf, effectiveOperator Ωᵢ Ωf O_p xᵢ⟫ℝ +
        e_n * ⟪xf, effectiveOperator Ωᵢ Ωf O_n xᵢ⟫ℝ) /
        (Real.sqrt (metricWeight Ωf xf) * Real.sqrt (metricWeight Ωᵢ xᵢ)) := by
  rw [normalized_transition_amplitude Ωᵢ Ωf (e_p • O_p + e_n • O_n) xᵢ xf,
    effective_transition_with_charges]
  simp only [add_apply, smul_apply, inner_add_right, inner_smul_right, RCLike.ofReal_real_eq_id,
    id_eq]

end OverlapEigenproblem

end InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
