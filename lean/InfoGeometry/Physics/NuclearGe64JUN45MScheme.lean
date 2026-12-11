/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib
import InfoGeometry.Physics.NuclearGe64JUN45InteractionData
import InfoGeometry.Canonical.SU2DiscreteMagneticBasis
set_option autoImplicit false

/-!
# JUN45 m-scheme recoupling on the 44-mode ⁶⁴Ge carrier

The source table is in the proton-then-neutron `Fin 8` orbit order and stores
one normalized, antisymmetrized J-coupled representative per pair-exchange
class. This file transports those exact source rationals to the existing
`JUN45SingleParticleState` carrier. Its magnetic index is ascending in `2m`,
whereas the Julia reference enumerates descending `2m`; the coefficient below
uses the physical `2m` labels and is therefore invariant under that basis
permutation.

The recoupling convention is the Julia implementation's: internal pair swaps
carry `(-1)^((2j_a+2j_b-2J)/2+1)`, pair-equal normalization is `1/sqrt(2)`,
and the `.snt` mass factor multiplies TBMEs. The exact-real CG coefficients
come from `SU2DiscreteMagneticBasis.clebschGordanRacah`.
-/

noncomputable section

namespace InfoGeometry.Physics.NuclearGe64JUN45MScheme

open scoped BigOperators
open InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian
open InfoGeometry.Physics.NuclearQuasiparticleCAR
open InfoGeometry.Physics.NuclearQuasiparticleCAR.QuasiparticleCAR
open InfoGeometry.Physics.NuclearGe64JUN45InteractionData
open InfoGeometry.Physics.NuclearSymmetrySectors
open InfoGeometry.Canonical.SU2DiscreteMagneticBasis

local notation "Orbit" => Fin 8
local notation "Mode" => JUN45SingleParticleState

/-- Source orbit index: proton subshells 0–3, neutron subshells 4–7. -/
def sourceOrbit (x : Mode) : Orbit :=
  ⟨(if x.species = .proton then 0 else 4) +
    (match x.subshell with
     | .p3_2 => 0 | .f5_2 => 1 | .p1_2 => 2 | .g9_2 => 3), by
       cases x.species <;> cases x.subshell <;> decide⟩

theorem sourceOrbit_twoJ (x : Mode) : jun45SourceTwoJ (sourceOrbit x) = x.subshell.twoJ := by
  cases x with
  | mk species subshell mIdx => cases species <;> cases subshell <;> rfl

theorem sourceOrbit_l (x : Mode) : jun45SourceL (sourceOrbit x) = x.subshell.l := by
  cases x with
  | mk species subshell mIdx => cases species <;> cases subshell <;> rfl

/-- Exchange phase from the normalized antisymmetric two-particle convention
used by the Julia recoupler. The numerator is always even for these
half-integer orbits; the modulo-four test records the parity of the exponent. -/
def pairExchangePhase (a b : Orbit) (J : ℕ) : ℝ :=
  if ((jun45SourceTwoJ a : ℤ) + jun45SourceTwoJ b - 2 * (J : ℤ)) % 4 = 0
  then -1 else 1

/-- Restore the four within-pair orientations omitted by the `.snt` table.
Pair-exchange Hermiticity is inherited from `jun45SourceJME`. -/
def canonicalWithinPair (a b : Orbit) : Orbit × Orbit :=
  if a.val ≤ b.val then (a, b) else (b, a)

/-- Canonical within-pair ordering does not change the pair's spatial parity. -/
theorem canonicalWithinPair_parity (a b : Orbit) :
    (jun45SourceL a + jun45SourceL b) % 2 =
      (jun45SourceL (canonicalWithinPair a b).1 +
        jun45SourceL (canonicalWithinPair a b).2) % 2 := by
  by_cases h : a.val ≤ b.val
  · simp [canonicalWithinPair, h]
  · simp [canonicalWithinPair, h, Nat.add_comm]

def withinPairPhase (a b : Orbit) (J : ℕ) : ℝ :=
  if a.val ≤ b.val then 1 else pairExchangePhase a b J

def jun45AntisymJME (a b c d : Orbit) (J : ℕ) : ℝ :=
  withinPairPhase a b J * withinPairPhase c d J *
    jun45SourceJME (canonicalWithinPair a b).1 (canonicalWithinPair a b).2
      (canonicalWithinPair c d).1 (canonicalWithinPair c d).2 J

/-- Pair-exchange symmetry of the real J-coupled source table survives the
within-pair phase reconstruction, because its two pair factors commute. -/
theorem jun45AntisymJME_pairExchange (a b c d : Orbit) (J : ℕ) :
    jun45AntisymJME a b c d J = jun45AntisymJME c d a b J := by
  unfold jun45AntisymJME
  rw [jun45SourceJME_pairExchange]
  ring

/-- Julia's normalized-pair factor: equal source orbits contribute `1/√2`. -/
def pairNormalization (a b : Orbit) : ℝ :=
  if a = b then Real.sqrt (1 / 2 : ℝ) else 1

/-- Exact real m-scheme coefficient before the JUN45 mass scaling. The sum
ranges over physical `J=0,…,9`; inadmissible channels vanish by the exact CG
selection gate. -/
def jun45MschemeRaw (p q r s : Mode) : ℝ :=
  if p.twoM + q.twoM = r.twoM + s.twoM then
    ∑ J ∈ Finset.range 10,
      clebschGordanRacah
          (jun45SourceTwoJ (sourceOrbit p) : ℤ) p.twoM
          (jun45SourceTwoJ (sourceOrbit q) : ℤ) q.twoM
          (2 * (J : ℤ)) (p.twoM + q.twoM) *
        clebschGordanRacah
          (jun45SourceTwoJ (sourceOrbit r) : ℤ) r.twoM
          (jun45SourceTwoJ (sourceOrbit s) : ℤ) s.twoM
          (2 * (J : ℤ)) (r.twoM + s.twoM) *
        jun45AntisymJME (sourceOrbit p) (sourceOrbit q)
          (sourceOrbit r) (sourceOrbit s) J
  else 0

/-- Exact Julia-compatible pair normalization for the recoupled coefficient. -/
def jun45MschemeV (p q r s : Mode) : ℝ :=
  jun45MassScale 64 * jun45MschemeRaw p q r s /
    (pairNormalization (sourceOrbit p) (sourceOrbit q) *
      pairNormalization (sourceOrbit r) (sourceOrbit s))

/-- Real Hermiticity of the recoupled interaction is exact pair exchange
symmetry. It uses the source table's pair-exchange theorem and the real CG
convention; no numerical tolerance is involved. -/
theorem jun45MschemeRaw_pairExchange (p q r s : Mode) :
    jun45MschemeRaw p q r s = jun45MschemeRaw r s p q := by
  by_cases h : p.twoM + q.twoM = r.twoM + s.twoM
  · simp only [jun45MschemeRaw, if_pos h, if_pos h.symm]
    apply Finset.sum_congr rfl
    intro J hJ
    rw [jun45AntisymJME_pairExchange]
    ring
  · have h' : r.twoM + s.twoM ≠ p.twoM + q.twoM := fun heq => h heq.symm
    simp [jun45MschemeRaw, h, h']

theorem jun45MschemeV_pairExchange (p q r s : Mode) :
    jun45MschemeV p q r s = jun45MschemeV r s p q := by
  unfold jun45MschemeV
  rw [jun45MschemeRaw_pairExchange]
  ring

/-- Magnetic projection conservation of the source-backed m-scheme
interaction: the matrix element is zero unless `m_p+m_q=m_r+m_s` in twice-m
coordinates. -/
theorem jun45MschemeRaw_eq_zero_of_twoM_mismatch
    (p q r s : Mode) (h : p.twoM + q.twoM ≠ r.twoM + s.twoM) :
    jun45MschemeRaw p q r s = 0 := by
  simp [jun45MschemeRaw, h]

/-- The mass-scaled JUN45 m-scheme matrix element has the same exact
magnetic-projection selection rule. -/
theorem jun45MschemeV_eq_zero_of_twoM_mismatch
    (p q r s : Mode) (h : p.twoM + q.twoM ≠ r.twoM + s.twoM) :
    jun45MschemeV p q r s = 0 := by
  simp [jun45MschemeV, jun45MschemeRaw_eq_zero_of_twoM_mismatch p q r s h]

/-- Within-pair antisymmetrization and source lookup preserve the exact JUN45
spatial-parity selection rule. -/
theorem jun45AntisymJME_eq_zero_of_parity_mismatch
    (a b c d : Orbit) (J : ℕ)
    (hpar : (jun45SourceL a + jun45SourceL b) % 2 ≠
      (jun45SourceL c + jun45SourceL d) % 2) :
    jun45AntisymJME a b c d J = 0 := by
  have hcan :
      (jun45SourceL (canonicalWithinPair a b).1 +
        jun45SourceL (canonicalWithinPair a b).2) % 2 ≠
      (jun45SourceL (canonicalWithinPair c d).1 +
        jun45SourceL (canonicalWithinPair c d).2) % 2 := by
    intro heq
    apply hpar
    calc
      (jun45SourceL a + jun45SourceL b) % 2 =
          (jun45SourceL (canonicalWithinPair a b).1 +
            jun45SourceL (canonicalWithinPair a b).2) % 2 :=
        canonicalWithinPair_parity a b
      _ = (jun45SourceL (canonicalWithinPair c d).1 +
            jun45SourceL (canonicalWithinPair c d).2) % 2 := heq
      _ = (jun45SourceL c + jun45SourceL d) % 2 :=
        (canonicalWithinPair_parity c d).symm
  unfold jun45AntisymJME
  rw [jun45SourceJME_eq_zero_of_pairParity_mismatch
    (canonicalWithinPair a b).1 (canonicalWithinPair a b).2
    (canonicalWithinPair c d).1 (canonicalWithinPair c d).2 J hcan]
  ring

/-- The source-instantiated m-scheme interaction vanishes when its incoming
and outgoing two-particle states have opposite spatial parity. -/
theorem jun45MschemeRaw_eq_zero_of_parity_mismatch
    (p q r s : Mode)
    (hpar : (jun45SourceL (sourceOrbit p) + jun45SourceL (sourceOrbit q)) % 2 ≠
      (jun45SourceL (sourceOrbit r) + jun45SourceL (sourceOrbit s)) % 2) :
    jun45MschemeRaw p q r s = 0 := by
  by_cases hm : p.twoM + q.twoM = r.twoM + s.twoM
  · simp only [jun45MschemeRaw, if_pos hm]
    apply Finset.sum_eq_zero
    intro J hJ
    rw [jun45AntisymJME_eq_zero_of_parity_mismatch
      (sourceOrbit p) (sourceOrbit q) (sourceOrbit r) (sourceOrbit s) J hpar]
    ring
  · simp [jun45MschemeRaw, hm]

/-- The mass-scaled JUN45 m-scheme matrix element preserves spatial parity. -/
theorem jun45MschemeV_eq_zero_of_parity_mismatch
    (p q r s : Mode)
    (hpar : (jun45SourceL (sourceOrbit p) + jun45SourceL (sourceOrbit q)) % 2 ≠
      (jun45SourceL (sourceOrbit r) + jun45SourceL (sourceOrbit s)) % 2) :
    jun45MschemeV p q r s = 0 := by
  simp [jun45MschemeV,
    jun45MschemeRaw_eq_zero_of_parity_mismatch p q r s hpar]

/-- Spatial-parity character of an incoming or outgoing two-particle JUN45
state. This is the product character `(-1)^(l₁+l₂)` transported through the
source-orbit dictionary. -/
def jun45PairSpatialParitySign (p q : Mode) : ℝ :=
  (orbitalSpatialParity
    (jun45SourceL (sourceOrbit p) + jun45SourceL (sourceOrbit q))).sign

/-- Single-particle spatial-parity character in the JUN45 source-orbit
dictionary. -/
def jun45SingleSpatialParitySign (p : Mode) : ℝ :=
  (orbitalSpatialParity (jun45SourceL (sourceOrbit p))).sign

private theorem jun45SingleSpatialParitySign_sq (p : Mode) :
    jun45SingleSpatialParitySign p * jun45SingleSpatialParitySign p = 1 := by
  have hvalues : jun45SingleSpatialParitySign p = 1 ∨
      jun45SingleSpatialParitySign p = -1 := by
    unfold jun45SingleSpatialParitySign
    cases orbitalSpatialParity (jun45SourceL (sourceOrbit p)) <;>
      simp [SpatialParity.sign]
  rcases hvalues with h | h <;> simp [h]

/-- JUN45 valence one-body matrix in the 44-mode carrier. The `.snt` source
has no core-energy offset; the core is the inert `⁵⁶Ni` reference. -/
def jun45Ge64OneBody (p q : Mode) : ℂ :=
  if p = q then Complex.ofReal p.subshell.speR else 0

def jun45Ge64OneBodyMatrix : Matrix Mode Mode ℂ := jun45Ge64OneBody

/-- The source JUN45 one-body matrix is covariant under the spatial-parity
characters of its incoming and outgoing orbitals. -/
theorem jun45Ge64OneBody_spatialParity_covariant (p q : Mode) :
    (jun45SingleSpatialParitySign p * jun45SingleSpatialParitySign q : ℂ) *
      jun45Ge64OneBody p q = jun45Ge64OneBody p q := by
  rw [jun45Ge64OneBody]
  by_cases hpq : p = q
  · subst q
    rw [← Complex.ofReal_mul, jun45SingleSpatialParitySign_sq]
    simp
  · simp [hpq]

/-- Source-backed, real-valued JUN45 m-scheme interaction as a complex tensor
for the existing CAR Hamiltonian owner. -/
def jun45Ge64Interaction (p q r s : Mode) : ℂ :=
  Complex.ofReal (jun45MschemeV p q r s)

/-- The source-instantiated two-body tensor is covariant under the spatial
parity characters on its incoming and outgoing pairs. Equivalently, a
nonzero coefficient has equal incoming and outgoing spatial parity. This is
the coefficient-level symmetry statement; operator commutation requires a
chosen spatial-parity operator representation on the CAR carrier. -/
theorem jun45Ge64Interaction_spatialParity_covariant
    (p q r s : Mode) :
    (jun45PairSpatialParitySign p q * jun45PairSpatialParitySign r s : ℂ) *
      jun45Ge64Interaction p q r s = jun45Ge64Interaction p q r s := by
  let lIn := jun45SourceL (sourceOrbit p) + jun45SourceL (sourceOrbit q)
  let lOut := jun45SourceL (sourceOrbit r) + jun45SourceL (sourceOrbit s)
  by_cases hpar : lIn % 2 = lOut % 2
  · have hsector : orbitalSpatialParity lIn = orbitalSpatialParity lOut :=
      (orbitalSpatialParity_eq_iff lIn lOut).mpr hpar
    have hsign : jun45PairSpatialParitySign p q =
        jun45PairSpatialParitySign r s := by
      simp [jun45PairSpatialParitySign, lIn, lOut, hsector]
    have hsignsq : jun45PairSpatialParitySign p q ^ 2 = 1 := by
      have hvalues : jun45PairSpatialParitySign p q = 1 ∨
          jun45PairSpatialParitySign p q = -1 := by
        unfold jun45PairSpatialParitySign
        cases orbitalSpatialParity (jun45SourceL (sourceOrbit p) +
          jun45SourceL (sourceOrbit q)) <;>
          simp [SpatialParity.sign]
      rcases hvalues with h | h <;> simp [h]
    rw [jun45Ge64Interaction, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    calc
      jun45PairSpatialParitySign p q * jun45PairSpatialParitySign r s *
          jun45MschemeV p q r s =
        jun45PairSpatialParitySign p q ^ 2 * jun45MschemeV p q r s := by
          rw [hsign]
          ring
      _ = jun45MschemeV p q r s := by rw [hsignsq]; ring
  · have hzero : jun45MschemeV p q r s = 0 :=
      jun45MschemeV_eq_zero_of_parity_mismatch p q r s hpar
    rw [jun45Ge64Interaction, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [hzero]
    simp

theorem jun45Ge64Interaction_pairExchange (p q r s : Mode) :
    jun45Ge64Interaction p q r s = star (jun45Ge64Interaction r s p q) := by
  simp [jun45Ge64Interaction, jun45MschemeV_pairExchange]

theorem jun45Ge64OneBody_hermitian (p q : Mode) :
    jun45Ge64OneBody p q = star (jun45Ge64OneBody q p) := by
  by_cases h : p = q
  · simp [jun45Ge64OneBody, h]
  · have h' : q ≠ p := fun hqp => h hqp.symm
    simp [jun45Ge64OneBody, h, h']

/-- The ⁶⁴Ge JUN45 valence Hamiltonian on the existing CAR carrier. `car` is
the chosen representation of the 44-mode CAR relations; the one- and two-body
coefficients are no longer arbitrary tensors. -/
def jun45Ge64Hamiltonian {A : Type*} [Ring A] [Algebra ℂ A]
    (car : QuasiparticleCAR Mode A) : A :=
  microscopicCARHamiltonian car 0 jun45Ge64OneBodyMatrix jun45Ge64Interaction

theorem jun45Ge64Interaction_eq_zero_of_twoM_mismatch
    (p q r s : Mode) (h : p.twoM + q.twoM ≠ r.twoM + s.twoM) :
    jun45Ge64Interaction p q r s = 0 := by
  simp [jun45Ge64Interaction, jun45MschemeV_eq_zero_of_twoM_mismatch p q r s h]

/-- The source-instantiated Hamiltonian preserves total valence-particle
number. The proof applies to its actual one- and two-body tensors through the
generic CAR relations: every `a†a` and `a†a†aa` monomial has number weight zero. -/
theorem jun45Ge64Hamiltonian_numberConserving
    {A : Type*} [Ring A] [Algebra ℂ A]
    (car : QuasiparticleCAR Mode A) :
    QuasiparticleCAR.comm (car.totalNumberOp Finset.univ)
      (jun45Ge64Hamiltonian car) = 0 := by
  let N := car.totalNumberOp Finset.univ
  have hadd (x y : A) : QuasiparticleCAR.comm N (x + y) =
      QuasiparticleCAR.comm N x + QuasiparticleCAR.comm N y := by
    unfold QuasiparticleCAR.comm
    noncomm_ring
  have hsmul (c : ℂ) (x : A) :
      QuasiparticleCAR.comm N (c • x) = c • QuasiparticleCAR.comm N x := by
    unfold QuasiparticleCAR.comm
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  have hsum (f : Mode → A) :
      QuasiparticleCAR.comm N (∑ i : Mode, f i) =
        ∑ i : Mode, QuasiparticleCAR.comm N (f i) := by
    unfold QuasiparticleCAR.comm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hscattering (i j : Mode) :
      QuasiparticleCAR.comm N (car.scatteringOp i j) = 0 := by
    exact car.comm_totalNumberOp_scattering Finset.univ
      (Finset.mem_univ i) (Finset.mem_univ j)
  have hpair (i j k l : Mode) :
      QuasiparticleCAR.comm N
        (car.adag i * car.adag j * car.a l * car.a k) = 0 := by
    have hshape :
        car.adag i * car.adag j * car.a l * car.a k =
          car.pairCreation i j * car.pairAnnihilation k l := by
      unfold QuasiparticleCAR.pairCreation QuasiparticleCAR.pairAnnihilation
      noncomm_ring
    rw [hshape]
    rw [comm_mul_right,
      car.comm_totalNumberOp_pairCreation Finset.univ
        (Finset.mem_univ i) (Finset.mem_univ j),
      car.comm_totalNumberOp_pairAnnihilation Finset.univ
        (Finset.mem_univ k) (Finset.mem_univ l)]
    noncomm_ring
  have hkinetic : QuasiparticleCAR.comm N
      (dGamma car jun45Ge64OneBodyMatrix) = 0 := by
    unfold dGamma
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hsum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hsmul, hscattering, smul_zero]
  have hpotential : QuasiparticleCAR.comm N
      (∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
        jun45Ge64Interaction i j k l •
          (car.adag i * car.adag j * car.a l * car.a k)) = 0 := by
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hsum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hsum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hsum]
    apply Finset.sum_eq_zero
    intro l hl
    rw [hsmul, hpair, smul_zero]
  have hcore : QuasiparticleCAR.comm N ((0 : ℂ) • (1 : A)) = 0 := by
    simp [QuasiparticleCAR.comm]
  unfold jun45Ge64Hamiltonian microscopicCARHamiltonian
  rw [hadd]
  rw [hadd]
  rw [hcore, hkinetic, hsmul, hpotential, smul_zero]
  simp

/-- Second-quantized total doubled magnetic projection on the JUN45 valence
carrier. The generator is the weighted sum of the actual CAR occupation
operators, with the physical `2m` labels from the source-aligned basis. -/
def jun45Ge64TotalTwoM {A : Type*} [Ring A] [Algebra ℂ A]
    (car : QuasiparticleCAR Mode A) : A :=
  ∑ p : Mode, (p.twoM : ℝ) • car.numberOp p

/-- The source-instantiated JUN45 Hamiltonian commutes with total `2M`.
This is the operator form of the exact `m`-scheme selection rule; it does not
claim invariance under the full rotation group. -/
theorem jun45Ge64Hamiltonian_twoMConserving
    {A : Type*} [Ring A] [Algebra ℂ A]
    (car : QuasiparticleCAR Mode A) :
    QuasiparticleCAR.comm (jun45Ge64TotalTwoM car)
      (jun45Ge64Hamiltonian car) = 0 := by
  let Jz := jun45Ge64TotalTwoM car
  have hsum (f : Mode → A) :
      QuasiparticleCAR.comm Jz (∑ i : Mode, f i) =
        ∑ i : Mode, QuasiparticleCAR.comm Jz (f i) := by
    unfold QuasiparticleCAR.comm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hweighted (x : A) :
      QuasiparticleCAR.comm Jz x =
        ∑ i : Mode, QuasiparticleCAR.comm
          ((i.twoM : ℝ) • car.numberOp i) x := by
    change QuasiparticleCAR.comm
      (∑ i : Mode, (i.twoM : ℝ) • car.numberOp i) x = _
    unfold QuasiparticleCAR.comm
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hadd (x y : A) : QuasiparticleCAR.comm Jz (x + y) =
      QuasiparticleCAR.comm Jz x + QuasiparticleCAR.comm Jz y := by
    unfold QuasiparticleCAR.comm
    noncomm_ring
  have hsmulLeft (c : ℝ) (x y : A) :
      QuasiparticleCAR.comm (c • x) y = c • QuasiparticleCAR.comm x y := by
    unfold QuasiparticleCAR.comm
    rw [smul_mul_assoc, mul_smul_comm, smul_sub]
  have hsmul (c : ℂ) (x : A) :
      QuasiparticleCAR.comm Jz (c • x) =
        c • QuasiparticleCAR.comm Jz x := by
    unfold QuasiparticleCAR.comm
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]
  have hcreate (p : Mode) :
      QuasiparticleCAR.comm Jz (car.adag p) = (p.twoM : ℝ) • car.adag p := by
    rw [hweighted, Finset.sum_eq_single p]
    · rw [hsmulLeft,
        car.comm_numberOp_adag_same]
    · intro i hi hip
      rw [hsmulLeft,
        car.comm_numberOp_adag_distinct i p hip, smul_zero]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  have hannihilate (p : Mode) :
      QuasiparticleCAR.comm Jz (car.a p) = -((p.twoM : ℝ) • car.a p) := by
    rw [hweighted, Finset.sum_eq_single p]
    · rw [hsmulLeft,
        car.comm_numberOp_a_same_ring]
      rw [smul_neg]
    · intro i hi hip
      rw [hsmulLeft,
        car.comm_numberOp_a_distinct_carrier i p hip, smul_zero]
    · intro hp
      exact False.elim (hp (Finset.mem_univ p))
  have hscattering (p q : Mode) :
      QuasiparticleCAR.comm Jz (car.scatteringOp p q) =
        ((p.twoM : ℝ) - (q.twoM : ℝ)) • car.scatteringOp p q := by
    change QuasiparticleCAR.comm Jz (car.adag p * car.a q) =
      ((p.twoM : ℝ) - (q.twoM : ℝ)) • (car.adag p * car.a q)
    rw [QuasiparticleCAR.comm_mul_right, hcreate, hannihilate]
    have hmove : car.adag p * (-( (q.twoM : ℝ) • car.a q)) =
        -((q.twoM : ℝ) • (car.adag p * car.a q)) := by
      rw [← neg_smul, mul_smul_comm, ← neg_smul]
    rw [smul_mul_assoc, hmove, ← neg_smul, ← add_smul]
    congr 1 <;> push_cast <;> ring
  have hquartic (p q r s : Mode) :
      QuasiparticleCAR.comm Jz
          (car.adag p * car.adag q * car.a s * car.a r) =
        ((p.twoM : ℝ) + (q.twoM : ℝ) - (s.twoM : ℝ) - (r.twoM : ℝ)) •
          (car.adag p * car.adag q * car.a s * car.a r) := by
    change QuasiparticleCAR.comm Jz
        (((car.adag p * car.adag q) * car.a s) * car.a r) = _
    rw [QuasiparticleCAR.comm_mul_right, QuasiparticleCAR.comm_mul_right,
      QuasiparticleCAR.comm_mul_right, hcreate, hcreate, hannihilate, hannihilate]
    have hpos :
        ((p.twoM : ℝ) + (q.twoM : ℝ)) • (car.adag p * car.adag q) *
          car.a s * car.a r =
        ((p.twoM : ℝ) + (q.twoM : ℝ)) •
          (car.adag p * car.adag q * car.a s * car.a r) := by
      rw [smul_mul_assoc, smul_mul_assoc]
    have hnegS :
        car.adag p * car.adag q * (-( (s.twoM : ℝ) • car.a s)) * car.a r =
        -((s.twoM : ℝ) • (car.adag p * car.adag q * car.a s * car.a r)) := by
      rw [← neg_smul, mul_smul_comm, smul_mul_assoc, ← neg_smul]
    have hnegR :
        car.adag p * car.adag q * car.a s *
          (-( (r.twoM : ℝ) • car.a r)) =
        -((r.twoM : ℝ) • (car.adag p * car.adag q * car.a s * car.a r)) := by
      rw [← neg_smul, mul_smul_comm, ← neg_smul]
    have hpairPos :
        ((p.twoM : ℝ) • car.adag p * car.adag q +
          car.adag p * ((q.twoM : ℝ) • car.adag q)) * car.a s * car.a r =
        ((p.twoM : ℝ) + (q.twoM : ℝ)) •
          (car.adag p * car.adag q * car.a s * car.a r) := by
      rw [smul_mul_assoc, mul_smul_comm, ← add_smul, hpos]
    rw [add_mul, hpairPos, hnegS, hnegR, ← neg_smul, ← neg_smul,
      ← add_smul, ← add_smul]
    congr 1 <;> push_cast <;> ring
  have hkinetic : QuasiparticleCAR.comm Jz
      (dGamma car jun45Ge64OneBodyMatrix) = 0 := by
    unfold dGamma
    rw [hsum]
    apply Finset.sum_eq_zero
    intro p hp
    rw [hsum]
    apply Finset.sum_eq_zero
    intro q hq
    rw [hsmul, hscattering]
    by_cases hpq : p = q
    · subst q
      simp [jun45Ge64OneBodyMatrix, jun45Ge64OneBody]
    · simp [jun45Ge64OneBodyMatrix, jun45Ge64OneBody, hpq]
  have hpotential :
      QuasiparticleCAR.comm Jz
        (∑ i : Mode, ∑ j : Mode, ∑ k : Mode, ∑ l : Mode,
          jun45Ge64Interaction i j k l •
            (car.adag i * car.adag j * car.a l * car.a k)) = 0 := by
    rw [hsum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [hsum]
    apply Finset.sum_eq_zero
    intro j hj
    rw [hsum]
    apply Finset.sum_eq_zero
    intro k hk
    rw [hsum]
    apply Finset.sum_eq_zero
    intro l hl
    rw [hsmul]
    by_cases hconserve : i.twoM + j.twoM = k.twoM + l.twoM
    · have hconserveR :
          (i.twoM : ℝ) + (j.twoM : ℝ) = (k.twoM : ℝ) + (l.twoM : ℝ) := by
        exact_mod_cast hconserve
      rw [hquartic]
      have hweight :
          (i.twoM : ℝ) + (j.twoM : ℝ) - (l.twoM : ℝ) - (k.twoM : ℝ) = 0 := by
        rw [hconserveR]
        ring
      simp [hweight]
    · rw [jun45Ge64Interaction_eq_zero_of_twoM_mismatch i j k l hconserve]
      simp
  have hcore : QuasiparticleCAR.comm Jz ((0 : ℂ) • (1 : A)) = 0 := by
    simp [QuasiparticleCAR.comm]
  unfold jun45Ge64Hamiltonian microscopicCARHamiltonian
  rw [hadd, hadd,
    hcore, hkinetic, hsmul (1 / 4 : ℂ), hpotential, smul_zero]
  simp

end InfoGeometry.Physics.NuclearGe64JUN45MScheme
