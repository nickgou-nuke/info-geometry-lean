/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Tactic.NoncommRing
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
import InfoGeometry.Singular.SchulzMoorePenroseDrazin
import InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
import InfoGeometry.Canonical.OperatorLogDetDikinGeometry

set_option autoImplicit false

/-!
# Finite Schulz–Drazin–Goldstone and core Dikin composition

This file composes existing owners without identifying their different
carriers. A finite Newton–Schulz/Cline lift is proved equal to the canonical
Drazin inverse when the seed is an exact reflexive inverse of the relevant
power. For an approximate seed, the existing exact finite-step residual
identity remains the result; this file makes no analytic convergence claim.

The Ozaki theorem below is an exact integer-matrix GEMM under explicit CRT
residue and range-bound hypotheses. The native log-det theorem below acts on
the complex positive cone. The opaque CUDA FFI is not identified with either
Lean computation here.
-/

noncomputable section

namespace InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge

open InfoGeometry.OperatorAlgebra.NewtonSchulzClineDrazinBridge
open InfoGeometry.Analysis.PositiveMatrixDikin
open InfoGeometry.Analysis.ComplexMatrixLogDetCalculus
open InfoGeometry.Geometry.LegendreDifferential
open InfoGeometry.Canonical.OzakiIIFP4FP6FP8CRTEmulation
open InfoGeometry.Canonical.OzakiIICRTExactness

/-! ## Exact finite Cline–Schulz lift -/

section ClineSchulz

variable {R : Type*} [Ring R]

/-- A Newton–Schulz seed satisfying `G A G = G` is fixed at every finite
iterate. This is a fixed-point statement, not a convergence theorem. -/
theorem nsIter_eq_of_reflexive_seed {A G : R} (hG : G * A * G = G) :
    ∀ n : ℕ, nsIter A G n = G
  | 0 => rfl
  | n + 1 => by
      rw [nsIter, nsIter_eq_of_reflexive_seed hG n]
      change InfoGeometry.Singular.SchulzMoorePenroseDrazin.schulzStep A G = G
      exact InfoGeometry.Singular.SchulzMoorePenroseDrazin.schulzStep_fixed_of_outerInv hG

/-- The finite-step Cline lift of a Newton–Schulz inverse iterate. -/
def clineSchulzLift (A G : R) (k steps : ℕ) : R :=
  A ^ k * nsIter (A ^ (2 * k + 1)) G steps * A ^ k

/-- Convert the repository's canonical Drazin convention to the singular
owner's equivalent convention. The only change is the orientation of its
power equation. -/
theorem canonicalToSingularDrazin {A D : R} {k : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) :
    InfoGeometry.Singular.Drazin.IsDrazinInverse A D k :=
  InfoGeometry.Singular.Drazin.IsDrazinInverse.mk
    hD.idempotent hD.comm hD.power.symm

/-- If the seed is reflexive for `A^(2k+1)` and is an inner inverse of that
power, every finite Schulz iterate lifts to the exact Drazin inverse. -/
theorem clineSchulzLift_eq_drazin {A D G : R} {k steps : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k)
    (hseed : G * (A ^ (2 * k + 1)) * G = G)
    (hinner : A ^ (2 * k + 1) * G * A ^ (2 * k + 1) = A ^ (2 * k + 1)) :
    clineSchulzLift A G k steps = D := by
  unfold clineSchulzLift
  rw [nsIter_eq_of_reflexive_seed hseed steps]
  exact InfoGeometry.Singular.SchulzMoorePenroseDrazin.drazin_eq_pow_mul_innerInv_mul_pow
    (canonicalToSingularDrazin hD) hinner

/-- Exact finite-iterate error transfer from the generalized-inverse iterate
to the Drazin lift. No small-residual or convergence hypothesis is hidden. -/
theorem clineSchulzLift_error {A D G : R} {k steps : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) :
    clineSchulzLift A G k steps - D =
      D ^ (k + 1) *
        (A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G steps *
          A ^ (2 * k + 1) - A ^ (2 * k + 1)) * D ^ (k + 1) := by
  simpa [clineSchulzLift] using
    (InfoGeometry.Singular.SchulzMoorePenroseDrazin.drazin_approx_error_from_pow
      (canonicalToSingularDrazin hD :
        InfoGeometry.Singular.Drazin.IsDrazinInverse A D k))

/-- The finite Drazin-lift error is the Drazin sandwich of the exact
Newton–Schulz residual power. This is an algebraic error formula; norm
convergence still requires separate analytic bounds. -/
theorem clineSchulzLift_error_residual {A D G : R} {k steps : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) :
    clineSchulzLift A G k steps - D =
      D ^ (k + 1) *
        (-((1 - A ^ (2 * k + 1) * G) ^ (2 ^ steps) * A ^ (2 * k + 1))) *
          D ^ (k + 1) := by
  let B := A ^ (2 * k + 1)
  have hprod : B * nsIter B G steps * B - B =
      -((1 - B * nsIter B G steps) * B) := by noncomm_ring
  calc clineSchulzLift A G k steps - D
      = D ^ (k + 1) * (B * nsIter B G steps * B - B) * D ^ (k + 1) := by
          simpa [B, clineSchulzLift] using
            clineSchulzLift_error (A := A) (D := D) (G := G)
              (k := k) (steps := steps) hD
    _ = D ^ (k + 1) *
          (-((1 - B * G) ^ (2 ^ steps) * B)) * D ^ (k + 1) := by
          rw [hprod, nsIter_residual_pow B G steps]
    _ = D ^ (k + 1) *
          (-((1 - A ^ (2 * k + 1) * G) ^ (2 ^ steps) * A ^ (2 * k + 1))) *
            D ^ (k + 1) := by rfl

end ClineSchulz

section ClineSchulzNorm

variable {R : Type*} [NormedRing R] [NormOneClass R]

/-- Submultiplicative a-posteriori bound for the finite Cline--Schulz Drazin
lift. The exact error is controlled by the Drazin sandwich, the Newton--Schulz
residual power, and the operator power being inverted. This is a finite-step
bound; it makes no convergence claim. -/
theorem clineSchulzLift_norm_error_le
    {A D G : R} {k steps : ℕ}
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k) :
    ‖clineSchulzLift A G k steps - D‖ ≤
      ‖D ^ (k + 1)‖ *
        (‖1 - A ^ (2 * k + 1) * G‖ ^ (2 ^ steps) *
          ‖A ^ (2 * k + 1)‖) * ‖D ^ (k + 1)‖ := by
  let E := D ^ (k + 1)
  let R₀ := 1 - A ^ (2 * k + 1) * G
  let B := A ^ (2 * k + 1)
  let n := 2 ^ steps
  rw [clineSchulzLift_error_residual hD]
  change ‖E * (-(R₀ ^ n * B)) * E‖ ≤
    ‖E‖ * (‖R₀‖ ^ n * ‖B‖) * ‖E‖
  have hleft : ‖E * (-(R₀ ^ n * B))‖ ≤ ‖E‖ * ‖R₀ ^ n * B‖ := by
    calc
      ‖E * (-(R₀ ^ n * B))‖ ≤ ‖E‖ * ‖-(R₀ ^ n * B)‖ := norm_mul_le _ _
      _ = ‖E‖ * ‖R₀ ^ n * B‖ := by rw [norm_neg]
  have hres : ‖R₀ ^ n * B‖ ≤ ‖R₀‖ ^ n * ‖B‖ := by
    calc
      ‖R₀ ^ n * B‖ ≤ ‖R₀ ^ n‖ * ‖B‖ := norm_mul_le _ _
      _ ≤ ‖R₀‖ ^ n * ‖B‖ :=
        mul_le_mul_of_nonneg_right (norm_pow_le R₀ n) (norm_nonneg B)
  calc
    ‖E * (-(R₀ ^ n * B)) * E‖ ≤ ‖E * (-(R₀ ^ n * B))‖ * ‖E‖ :=
      norm_mul_le _ _
    _ ≤ (‖E‖ * ‖R₀ ^ n * B‖) * ‖E‖ :=
      mul_le_mul_of_nonneg_right hleft (norm_nonneg E)
    _ ≤ (‖E‖ * (‖R₀‖ ^ n * ‖B‖)) * ‖E‖ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hres (norm_nonneg E)) (norm_nonneg E)

end ClineSchulzNorm

/-! ## Multiplication-kernel refinement and CRT GEMM -/

section ExactGemmIteration

variable {R : Type*} [Ring R]

/-- One Newton–Schulz step routed through a supplied multiplication kernel. -/
def gemmSchulzStep (gemm : R → R → R) (A X : R) : R :=
  gemm X (2 - gemm A X)

/-- A finite Newton–Schulz run routed through `gemm`. -/
def gemmSchulzIter (gemm : R → R → R) (A X₀ : R) : ℕ → R
  | 0 => X₀
  | n + 1 => gemmSchulzStep gemm A (gemmSchulzIter gemm A X₀ n)

/-- A kernel that returns the two products in a Newton–Schulz step exactly
returns the native step. -/
theorem gemmSchulzStep_eq_nsStep {gemm : R → R → R} {A X : R}
    (hAX : gemm A X = A * X)
    (hstep : gemm X (2 - A * X) = X * (2 - A * X)) :
    gemmSchulzStep gemm A X = nsStep A X := by
  unfold gemmSchulzStep nsStep
  rw [hAX, hstep]

/-- If each multiplication-kernel call agrees with ring multiplication along
the finite exact orbit, the kernel-routed run equals the native iterate. -/
theorem gemmSchulzIter_eq_nsIter (gemm : R → R → R) (A X₀ : R) :
    ∀ steps : ℕ,
      (∀ n < steps,
        gemmSchulzStep gemm A (nsIter A X₀ n) = nsStep A (nsIter A X₀ n)) →
      gemmSchulzIter gemm A X₀ steps = nsIter A X₀ steps := by
  intro steps
  induction steps with
  | zero => intro _; rfl
  | succ steps ih =>
      intro hstep
      have hprev :
          gemmSchulzIter gemm A X₀ steps = nsIter A X₀ steps :=
        ih (fun n hn => hstep n (Nat.lt_trans hn (Nat.lt_succ_self steps)))
      simp only [gemmSchulzIter, nsIter]
      rw [hprev]
      exact hstep steps (Nat.lt_succ_self steps)

end ExactGemmIteration

section OzakiIntegerGemm

variable {d : ℕ}
local notation "IMat" => Matrix (Fin d) (Fin d) ℤ

/-- One matrix product assembled from per-modulus residue GEMMs by Garner
reconstruction and symmetric centering. -/
def ozakiGarnerGemm (ms : List ℕ)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A B : IMat) : IMat :=
  fun i j => symmetricCenter ms.prod
    (garnerReconstruct ms
      (ms.map fun m => ((Ares A B m * Bres A B m) i j) % (m : ℤ)))

/-- The Garner matrix-product routine returns the exact integer product when
the modular operands are congruent and the centered range bound holds. -/
theorem ozakiGarnerGemm_eq_mul (ms : List ℕ)
    (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A B : IMat)
    (hA : ∀ m ∈ ms, ∀ i k, Ares A B m i k ≡ A i k [ZMOD (m : ℤ)])
    (hB : ∀ m ∈ ms, ∀ k j, Bres A B m k j ≡ B k j [ZMOD (m : ℤ)])
    (hbound : ∀ i j, 2 * |(A * B) i j| < (ms.prod : ℤ)) :
    ozakiGarnerGemm ms Ares Bres A B = A * B := by
  ext i j
  exact ozaki_ii_matrix_gemm_exact_recovery ms hpos hpair A B
    (Ares A B) (Bres A B) hA hB hbound i j

/-- The concrete assumptions needed to recover one exact integer matrix
product from its modular Ozaki/Garner residues. -/
structure OzakiProductCertificate (ms : List ℕ)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A B : IMat) : Prop where
  positiveModuli : ∀ m ∈ ms, 0 < m
  pairwiseCoprime : ms.Pairwise Nat.Coprime
  leftResidues : ∀ m ∈ ms, ∀ i k,
    Ares A B m i k ≡ A i k [ZMOD (m : ℤ)]
  rightResidues : ∀ m ∈ ms, ∀ k j,
    Bres A B m k j ≡ B k j [ZMOD (m : ℤ)]
  centeredRange : ∀ i j, 2 * |(A * B) i j| < (ms.prod : ℤ)

/-- A residue-and-range certificate proves the actual Garner routine returns
the native integer product. -/
theorem ozakiGarnerGemm_eq_mul_certified (ms : List ℕ)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A B : IMat)
    (h : OzakiProductCertificate ms Ares Bres A B) :
    ozakiGarnerGemm ms Ares Bres A B = A * B :=
  ozakiGarnerGemm_eq_mul ms h.positiveModuli h.pairwiseCoprime
    Ares Bres A B h.leftResidues h.rightResidues h.centeredRange

/-- CRT-recovered products at both multiplications make one Ozaki-routed
Newton–Schulz step equal the exact integer-matrix step. -/
theorem ozakiGarnerSchulzStep_eq_nsStep (ms : List ℕ)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A X : IMat)
    (hAX : ozakiGarnerGemm ms Ares Bres A X = A * X)
    (hstep : ozakiGarnerGemm ms Ares Bres X (2 - A * X) = X * (2 - A * X)) :
    gemmSchulzStep (ozakiGarnerGemm ms Ares Bres) A X = nsStep A X :=
  gemmSchulzStep_eq_nsStep hAX hstep

/-- The finite CRT-routed Cline lift. Each multiplication in the iterative
step is the concrete Garner reconstruction above. -/
def ozakiClineSchulzLift (ms : List ℕ)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A G : IMat) (k steps : ℕ) : IMat :=
  A ^ k * gemmSchulzIter (ozakiGarnerGemm ms Ares Bres)
    (A ^ (2 * k + 1)) G steps * A ^ k

/-- Exact composition of per-call CRT GEMMs, finite Newton–Schulz iteration,
and the Cline formula. The CRT hypotheses are retained at every multiply on
the finite exact orbit. -/
theorem ozakiClineSchulzLift_eq_drazin (ms : List ℕ)
    (Ares Bres : IMat → IMat → ℕ → IMat) (A D G : IMat) (k steps : ℕ)
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k)
    (hseed : G * (A ^ (2 * k + 1)) * G = G)
    (hinner : A ^ (2 * k + 1) * G * A ^ (2 * k + 1) = A ^ (2 * k + 1))
    (hproducts : ∀ n < steps,
      OzakiProductCertificate ms Ares Bres (A ^ (2 * k + 1))
          (nsIter (A ^ (2 * k + 1)) G n) ∧
      OzakiProductCertificate ms Ares Bres (nsIter (A ^ (2 * k + 1)) G n)
          (2 - A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G n)) :
    ozakiClineSchulzLift ms Ares Bres A G k steps = D := by
  let B := A ^ (2 * k + 1)
  have hstep : ∀ n < steps,
      gemmSchulzStep (ozakiGarnerGemm ms Ares Bres) B (nsIter B G n) =
        nsStep B (nsIter B G n) := by
    intro n hn
    rcases hproducts n hn with ⟨hleftCert, hrightCert⟩
    have hleft := ozakiGarnerGemm_eq_mul_certified ms Ares Bres B
      (nsIter B G n) hleftCert
    have hright := ozakiGarnerGemm_eq_mul_certified ms Ares Bres
      (nsIter B G n) (2 - B * nsIter B G n) hrightCert
    exact gemmSchulzStep_eq_nsStep hleft hright
  have hiter := gemmSchulzIter_eq_nsIter
    (ozakiGarnerGemm ms Ares Bres) B G steps hstep
  calc ozakiClineSchulzLift ms Ares Bres A G k steps
      = A ^ k * nsIter B G steps * A ^ k := by
          simp only [ozakiClineSchulzLift, B]
          rw [hiter]
    _ = D := by
          simpa [B, clineSchulzLift] using clineSchulzLift_eq_drazin hD hseed hinner

/-- Canonical operand residue matrix: reduce each integer entry modulo `m`,
then move it into `[-m/2,m/2)` with the signed centering convention. For
`m = 256` this gives an actual signed-byte representative. -/
def centeredIntegerResidueMatrix (m : ℕ) (A : IMat) : IMat :=
  fun i j => signedSymmetricCenter m (A i j % (m : ℤ))

/-- Every entry of the canonical residue matrix represents its source entry
modulo `m`. -/
theorem centeredIntegerResidueMatrix_modEq (m : ℕ) (A : IMat)
    (i j : Fin d) :
    centeredIntegerResidueMatrix m A i j ≡ A i j [ZMOD (m : ℤ)] := by
  unfold centeredIntegerResidueMatrix
  exact (signedSymmetricCenter_modEq m (A i j % (m : ℤ))).trans
    (Int.mod_modEq (A i j) (m : ℤ))

/-- The actual CRT/Garner matrix product using the canonical symmetric entry
residues, rather than caller-chosen residue matrices. -/
def centeredResidueOzakiGemm (ms : List ℕ) : IMat → IMat → IMat :=
  ozakiGarnerGemm ms
    (fun A _ m => centeredIntegerResidueMatrix m A)
    (fun _ B m => centeredIntegerResidueMatrix m B)

/-- With positive pairwise-coprime moduli and the strict centered-product
bound, the canonical finite CRT/Garner GEMM equals integer multiplication. -/
theorem centeredResidueOzakiGemm_eq_mul (ms : List ℕ)
    (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A B : IMat) (hbound : ∀ i j, 2 * |(A * B) i j| < (ms.prod : ℤ)) :
    centeredResidueOzakiGemm ms A B = A * B := by
  unfold centeredResidueOzakiGemm
  apply ozakiGarnerGemm_eq_mul ms hpos hpair
    (fun A _ m => centeredIntegerResidueMatrix m A)
    (fun _ B m => centeredIntegerResidueMatrix m B) A B
  · intro m hm i k
    exact centeredIntegerResidueMatrix_modEq m A i k
  · intro m hm k j
    exact centeredIntegerResidueMatrix_modEq m B k j
  · exact hbound

/-- A finite Newton--Schulz iterate whose every product is reconstructed from
the canonical centered residues. -/
def centeredResidueOzakiSchulzIter (ms : List ℕ) (A X₀ : IMat) : ℕ → IMat :=
  gemmSchulzIter (centeredResidueOzakiGemm ms) A X₀

/-- The residue-routed finite iteration agrees with the exact integer-matrix
iteration when both products at each visited stage satisfy the strict
centered-reconstruction bound. The bound is imposed only on the actual exact
orbit, not on every matrix in the carrier. -/
theorem centeredResidueOzakiSchulzIter_eq_nsIter (ms : List ℕ)
    (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A X₀ : IMat) (steps : ℕ)
    (hbound : ∀ n < steps,
      (∀ i j, 2 * |(A * nsIter A X₀ n) i j| < (ms.prod : ℤ)) ∧
      (∀ i j,
        2 * |(nsIter A X₀ n * (2 - A * nsIter A X₀ n)) i j| < (ms.prod : ℤ))) :
    centeredResidueOzakiSchulzIter ms A X₀ steps = nsIter A X₀ steps := by
  apply gemmSchulzIter_eq_nsIter
  intro n hn
  obtain ⟨hleftBound, hrightBound⟩ := hbound n hn
  apply gemmSchulzStep_eq_nsStep
  · exact centeredResidueOzakiGemm_eq_mul ms hpos hpair A (nsIter A X₀ n)
      hleftBound
  · exact centeredResidueOzakiGemm_eq_mul ms hpos hpair (nsIter A X₀ n)
      (2 - A * nsIter A X₀ n) hrightBound

/-- Cline lift using the concrete centered-residue CRT/Garner iteration. -/
def centeredResidueOzakiClineSchulzLift (ms : List ℕ) (A G : IMat)
    (k steps : ℕ) : IMat :=
  A ^ k * centeredResidueOzakiSchulzIter ms (A ^ (2 * k + 1)) G steps * A ^ k

/-- Exact finite CRT-to-Drazin theorem. The seed is a reflexive inverse of the
power used by the Cline formula, and each visited integer product obeys the
centered CRT range bound. This theorem is about exact integer arithmetic; it
does not assert a floating-point rounding or hardware refinement theorem. -/
theorem centeredResidueOzakiClineSchulzLift_eq_drazin (ms : List ℕ)
    (hpos : ∀ m ∈ ms, 0 < m) (hpair : ms.Pairwise Nat.Coprime)
    (A D G : IMat) (k steps : ℕ)
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse A D k)
    (hseed : G * (A ^ (2 * k + 1)) * G = G)
    (hinner : A ^ (2 * k + 1) * G * A ^ (2 * k + 1) = A ^ (2 * k + 1))
    (hbound : ∀ n < steps,
      (∀ i j,
        2 * |(A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G n) i j| <
          (ms.prod : ℤ)) ∧
      (∀ i j,
        2 * |(nsIter (A ^ (2 * k + 1)) G n *
          (2 - A ^ (2 * k + 1) * nsIter (A ^ (2 * k + 1)) G n)) i j| <
          (ms.prod : ℤ))) :
    centeredResidueOzakiClineSchulzLift ms A G k steps = D := by
  let B : IMat := A ^ (2 * k + 1)
  have hiter : centeredResidueOzakiSchulzIter ms B G steps = nsIter B G steps := by
    apply centeredResidueOzakiSchulzIter_eq_nsIter ms hpos hpair B G steps
    intro n hn
    simpa [B] using hbound n hn
  calc centeredResidueOzakiClineSchulzLift ms A G k steps
      = A ^ k * nsIter (A ^ (2 * k + 1)) G steps * A ^ k := by
          simp only [centeredResidueOzakiClineSchulzLift]
          rw [hiter]
    _ = D := by
          exact clineSchulzLift_eq_drazin hD hseed hinner

end OzakiIntegerGemm

/-! ## Exact finite iterate to Goldstone–Thouless–Valatin radical -/

section SymplecticDrazinIteration

variable {𝕜 : Type*} [CommRing 𝕜]
  {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- A multiplication-kernel Cline lift built from a finite iterate of
`M^(2k+1)`. -/
def gemmClineLift (gemm : Module.End 𝕜 V → Module.End 𝕜 V → Module.End 𝕜 V)
    (M G : Module.End 𝕜 V) (k steps : ℕ) : Module.End 𝕜 V :=
  M ^ k * gemmSchulzIter gemm (M ^ (2 * k + 1)) G steps * M ^ k

/-- The radical computed from a finite lifted inverse candidate. -/
def gemmDrazinRadical (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin
    𝕜 V)
    (gemm : Module.End 𝕜 V → Module.End 𝕜 V → Module.End 𝕜 V)
    (G : Module.End 𝕜 V) (steps : ℕ) : Module.End 𝕜 V :=
  D.M.comp (LinearMap.id - D.M.comp (gemmClineLift gemm D.M G 2 steps))

/-- If the supplied multiplication kernel is exact on every operation in the
finite iterate, and the seed is a reflexive inverse for `M^5`, the computed
core lift is exactly the canonical index-two Drazin inverse. -/
theorem gemmClineLift_eq_MD
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin 𝕜 V)
    (gemm : Module.End 𝕜 V → Module.End 𝕜 V → Module.End 𝕜 V)
    (G : Module.End 𝕜 V) (steps : ℕ)
    (hseed : G * D.M ^ 5 * G = G)
    (hinner : D.M ^ 5 * G * D.M ^ 5 = D.M ^ 5)
    (hstep : ∀ n < steps,
      gemmSchulzStep gemm (D.M ^ 5) (nsIter (D.M ^ 5) G n) =
        nsStep (D.M ^ 5) (nsIter (D.M ^ 5) G n)) :
    gemmClineLift gemm D.M G 2 steps = D.MD := by
  have hiter := gemmSchulzIter_eq_nsIter gemm (D.M ^ 5) G steps hstep
  have hD : clineSchulzLift D.M G 2 steps = D.MD :=
    clineSchulzLift_eq_drazin D.drazin hseed hinner
  calc gemmClineLift gemm D.M G 2 steps = clineSchulzLift D.M G 2 steps := by
        simp only [gemmClineLift, clineSchulzLift]
        norm_num
        exact congrArg (fun X : Module.End 𝕜 V => D.M ^ 2 * X * D.M ^ 2) hiter
    _ = D.MD := hD

/-- Under the same finite exactness conditions, the radical assembled from
the iterate is the pre-existing Drazin radical `N_rad`. -/
theorem gemmDrazinRadical_eq_Nrad
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin 𝕜 V)
    (gemm : Module.End 𝕜 V → Module.End 𝕜 V → Module.End 𝕜 V)
    (G : Module.End 𝕜 V) (steps : ℕ)
    (hseed : G * D.M ^ 5 * G = G)
    (hinner : D.M ^ 5 * G * D.M ^ 5 = D.M ^ 5)
    (hstep : ∀ n < steps,
      gemmSchulzStep gemm (D.M ^ 5) (nsIter (D.M ^ 5) G n) =
        nsStep (D.M ^ 5) (nsIter (D.M ^ 5) G n)) :
    gemmDrazinRadical D gemm G steps = D.Nrad := by
  rw [gemmDrazinRadical, gemmClineLift_eq_MD D gemm G steps hseed hinner hstep]
  rfl

/-- The kernel-routed finite Cline lift therefore gives the same
contamination-invariant multi-mode Thouless–Valatin readout as `N_rad`. -/
theorem gemmIter_thoulessValatin_contaminated {ι : Type*}
    (S : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.SymplecticIndex2Drazin
      𝕜 V)
    (gemm : Module.End 𝕜 V → Module.End 𝕜 V → Module.End 𝕜 V)
    (G : Module.End 𝕜 V) (steps : ℕ)
    (hseed : G * S.M ^ 5 * G = G)
    (hinner : S.M ^ 5 * G * S.M ^ 5 = S.M ^ 5)
    (hstep : ∀ n < steps,
      gemmSchulzStep gemm (S.M ^ 5) (nsIter (S.M ^ 5) G n) =
        nsStep (S.M ^ 5) (nsIter (S.M ^ 5) G n))
    (q u k v : ι → V)
    (hq : ∀ a, S.M (q a) = 0)
    (hu : ∀ a, S.M (u a) = q a)
    (hk : ∀ a, S.M (k a) = 0) (a b : ι) :
    let uTilde := fun i => u i + k i + S.Pcore (v i)
    gemmDrazinRadical S.toIndex2Drazin gemm G steps (uTilde a) = q a ∧
      S.ω (gemmDrazinRadical S.toIndex2Drazin gemm G steps (uTilde a)) (uTilde b) =
        S.ω (q a) (u b) := by
  intro uTilde
  have hrad := gemmDrazinRadical_eq_Nrad S.toIndex2Drazin gemm G steps
    hseed hinner hstep
  rw [hrad]
  exact S.thoulessValatin_contaminated q u k v hq hu hk a b

end SymplecticDrazinIteration

/-! ## Native log-det barrier on the Drazin-core response -/

section CoreDikin

variable {n : Type*}
local notation "Mat" => Matrix n n ℂ

/-- The response to a forcing after projecting it to the Drazin core and
applying the inverse on that core. -/
def drazinCoreResponse
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (F : Mat) : Mat := D.MD (D.Pcore F)

/-- The response solves the projected equation `M X = P_core F`. -/
theorem drazinCoreResponse_solves_projected
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (F : Mat) :
    D.M (drazinCoreResponse D F) = D.Pcore F := by
  change D.Pcore (D.Pcore F) = D.Pcore F
  have h := congrArg (fun f : Mat →ₗ[ℝ] Mat => f F) D.Pcore_idem
  simpa only [LinearMap.comp_apply] using h

/-- The core response is fixed by the Drazin core projector. -/
theorem drazinCoreResponse_core_fixed
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (F : Mat) :
    D.Pcore (drazinCoreResponse D F) = drazinCoreResponse D F := by
  change D.Pcore (D.MD (D.Pcore F)) = D.MD (D.Pcore F)
  have h := congrArg (fun f : Mat →ₗ[ℝ] Mat => f (D.Pcore F)) D.Pcore_comp_MD
  simpa only [LinearMap.comp_apply] using h

/-- Consequently the response has no Drazin-radical component. -/
theorem drazinCoreResponse_radical_eq_zero
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (F : Mat) :
    D.Qrad (drazinCoreResponse D F) = 0 := by
  change drazinCoreResponse D F - D.Pcore (drazinCoreResponse D F) = 0
  rw [drazinCoreResponse_core_fixed, sub_self]

/-- Apply a finite multiplication-kernel Cline–Schulz lift to the projected
forcing. -/
def gemmDrazinCoreResponse
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (gemm : Module.End ℝ Mat → Module.End ℝ Mat → Module.End ℝ Mat)
    (G : Module.End ℝ Mat) (steps : ℕ) (F : Mat) : Mat :=
  (gemmClineLift gemm D.M G 2 steps) (D.Pcore F)

/-- Under the exact finite-iterate hypotheses, the kernel-routed response is
the native Drazin-core response. This is a finite algebraic equality; it does
not assert convergence for an approximate seed. -/
theorem gemmDrazinCoreResponse_eq
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (gemm : Module.End ℝ Mat → Module.End ℝ Mat → Module.End ℝ Mat)
    (G : Module.End ℝ Mat) (steps : ℕ)
    (hseed : G * D.M ^ 5 * G = G)
    (hinner : D.M ^ 5 * G * D.M ^ 5 = D.M ^ 5)
    (hstep : ∀ n < steps,
      gemmSchulzStep gemm (D.M ^ 5) (nsIter (D.M ^ 5) G n) =
        nsStep (D.M ^ 5) (nsIter (D.M ^ 5) G n))
    (F : Mat) :
    gemmDrazinCoreResponse D gemm G steps F = drazinCoreResponse D F := by
  unfold gemmDrazinCoreResponse drazinCoreResponse
  have hlift := gemmClineLift_eq_MD D gemm G steps hseed hinner hstep
  exact congrArg (fun X : Module.End ℝ Mat => X (D.Pcore F)) hlift

/-! The next region is the preimage of the native log-det unit Dikin
ellipsoid. It may be degenerate along the kernel of the core response map, so
no ellipsoid claim is made in forcing coordinates. -/
section NativeDikin

variable [Fintype n] [DecidableEq n]
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator

/-- The Drazin-core preimage of the native log-det unit Dikin ellipsoid. -/
def InDrazinCoreDikinRegion
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (P F : Mat) : Prop :=
  IsSelfAdjoint (drazinCoreResponse D F) ∧
    hessianMap negLogDet P (drazinCoreResponse D F) (drazinCoreResponse D F) < 1

/-- Every Drazin-core response in the actual log-det Dikin unit region keeps
the positive base point inside the strictly positive matrix cone. -/
theorem drazinCoreDikin_containment
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    {P F : Mat} (hP : IsStrictlyPositive P)
    (hF : InDrazinCoreDikinRegion D P F) :
    IsStrictlyPositive (P + drazinCoreResponse D F) := by
  exact InfoGeometry.Canonical.OperatorLogDetDikinGeometry.native_logDet_dikin_containment
    hP hF.1 hF.2

/-- Positive-cone containment also holds for the finite iterated response
when its exactness certificate identifies it with the Drazin-core response. -/
theorem gemmDrazinCoreDikin_containment
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    (gemm : Module.End ℝ Mat → Module.End ℝ Mat → Module.End ℝ Mat)
    (G : Module.End ℝ Mat) (steps : ℕ)
    (hseed : G * D.M ^ 5 * G = G)
    (hinner : D.M ^ 5 * G * D.M ^ 5 = D.M ^ 5)
    (hstep : ∀ n < steps,
      gemmSchulzStep gemm (D.M ^ 5) (nsIter (D.M ^ 5) G n) =
        nsStep (D.M ^ 5) (nsIter (D.M ^ 5) G n))
    {P F : Mat} (hP : IsStrictlyPositive P)
    (hF : InDrazinCoreDikinRegion D P F) :
    IsStrictlyPositive (P + gemmDrazinCoreResponse D gemm G steps F) := by
  rw [gemmDrazinCoreResponse_eq D gemm G steps hseed hinner hstep F]
  exact drazinCoreDikin_containment D hP hF

/-- Self-concordance of the same potential along a Drazin-core response
direction, using the actual iterated derivatives of `-log ‖det P‖`. -/
theorem drazinCoreResponse_selfConcordance
    (D : InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin.Index2Drazin ℝ Mat)
    {P F : Mat} (hP : IsStrictlyPositive P)
    (hF : IsSelfAdjoint (drazinCoreResponse D F)) :
    |deriv (deriv (deriv
      (fun t : ℝ => negLogDet (P + t • drazinCoreResponse D F)))) 0| ≤
      2 * (hessianMap negLogDet P (drazinCoreResponse D F)
        (drazinCoreResponse D F)) ^ (3 / 2 : ℝ) :=
  InfoGeometry.Canonical.OperatorLogDetDikinGeometry.native_logDet_selfConcordance hP hF

end NativeDikin

end CoreDikin

end InfoGeometry.Synthesis.GoldstoneSchulzOzakiDikinBridge
