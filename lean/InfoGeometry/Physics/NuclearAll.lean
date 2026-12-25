/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.NuclearGradedBathCommutant
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Physics.NuclearHeisenbergChannelDecomposition
import InfoGeometry.Physics.NuclearSpinIsospinTensorRepresentation
import InfoGeometry.Physics.NuclearKohnShamPeirceBridge
import InfoGeometry.Physics.NuclearChargeExchangeBridge
import InfoGeometry.Physics.NuclearWignerSupermultipletSymmetry
import InfoGeometry.Physics.NuclearQuasiparticleCARBridge
import InfoGeometry.Physics.NuclearPhononRPAAlgebra
import InfoGeometry.Physics.NuclearPhononOperatorWeights
import InfoGeometry.Physics.SolovievQuasiparticlePhononEigenproblem
import InfoGeometry.Physics.SolovievProjectedParameterBridge
import InfoGeometry.Physics.SolovievTransitionStrength
import InfoGeometry.Physics.SolovievFiniteSecularEigenproblem
import InfoGeometry.Physics.SolovievInteractionParameterBridge
import InfoGeometry.Physics.NuclearFiniteCARProjection
import InfoGeometry.Physics.GammasphereZornMap
import InfoGeometry.Physics.NuclearCartanProjectorParityBridge
import InfoGeometry.Physics.NuclearFiniteCARCartanSolovievBridge
import InfoGeometry.Physics.NuclearParityGradedHamiltonian
import InfoGeometry.Physics.NuclearSolovievParitySymmetry
import InfoGeometry.Physics.NuclearSpectroscopyZ2GradingBridge
import InfoGeometry.Physics.NuclearQuantumNumberPacket
import InfoGeometry.Physics.NuclearRPAQuantumNumberSeparation
import InfoGeometry.Physics.NuclearCl55CartanParityDictionary
import InfoGeometry.Physics.NuclearCl55NativeSoldering
import InfoGeometry.Physics.NuclearCl55FiveGrade
import InfoGeometry.Physics.NuclearWignerDensityProjectorBridge
import InfoGeometry.Physics.NuclearCartanGradeNormalizationBridge
import InfoGeometry.Physics.NuclearExceptionalArtinGaloisBridge
import InfoGeometry.Physics.NuclearBdGTwoLevelExact
import InfoGeometry.Physics.NuclearFiveGradeSolovievBdGAll
import InfoGeometry.Physics.OperatorRPABlock
import InfoGeometry.Physics.NuclearFiveGradeParity
import InfoGeometry.Physics.NuclearGe64ProposalAudit
import InfoGeometry.Physics.NuclearGe64E3
import InfoGeometry.Physics.NuclearOctupoleLifetime

/-!
# Nuclear formalization umbrella

This declaration-free umbrella exposes the current finite nuclear lane:

* spin/isospin and Wigner ladder symmetry;
* quasiparticle CAR and RPA phonon algebras;
* Soloviev finite quasiparticle-phonon eigenproblem and transition strengths;
* finite CAR projection and spectral readouts;
* a concrete globally Jacobi-closed two-mode CAR five-grading;
* an explicit common quasiparticle--phonon carrier with exact CAR, exact CCR,
  and vanishing cross commutators;
* an embed--compress theorem deriving the Soloviev QPNM matrix from the common
  occupation-space Hamiltonian;
* an exact two-level BdG block with Hermiticity, square law, characteristic
  roots, spectral intertwiner, and conjugate-linear particle--hole symmetry;
* the affine decomposition of every finite Soloviev block into a scalar center
  plus a traceless BdG block;
* Cartan generators in both `±2` and balanced `±1` normalizations;
* occupation/isospin projectors and quasiparticle fermion parity;
* generic parity-graded Hamiltonians with the theorem
  `P (H₀ + λV) P = H₀ - λV` for even `H₀` and odd `V`;
* the finite Soloviev coupling-sign symmetry as a specialization of that
  generic theorem;
* the shared Z₂-odd conjugation invariant between the zero-diagonal Soloviev
  Hamiltonian and the mass-spectrometry doubled transfer operator, without
  identifying their distinct matrix representations;
* finite quantum-number packets (`2J`, occupation, `2T₃`);
* CAR/RPA commuting quantum-number separation;
* Cartan/parity dictionaries to the `SL2SpinorLadder` and `Cl(5,5)`
  Cartan-Fock owners;
* Wigner charge-exchange amplitudes as normalized left/right Gram densities.
* an exact rational arithmetic audit of the displayed ⁶⁴Ge AGATA proposal
  count-rate factors and its two conflicting transition-energy transcriptions.
* the finite ⁶⁴Ge parity/angular-momentum E3 selection model and conditional
  octupole lifetime-to-strength rate identities, including explicit
  conversion-corrected two-branch inference.

The generic Freudenthal contact bracket is still kept distinct: its known
mixed Jacobi obstruction must be closed by the missing triple identity before
it receives a global Lie-algebra instance.  The concrete two-mode realization
does not assume that identity; its Jacobi theorem is inherited from associative
matrix composition.

The umbrella does not assert a complete phenomenological nuclear model, a
complete shell-model quantum-number classification, or empirical predictive
validity. It is the stable import surface for the theorem-bearing finite
structural lane currently present in the repository.
-/

namespace InfoGeometry.Physics.NuclearAll

end InfoGeometry.Physics.NuclearAll
