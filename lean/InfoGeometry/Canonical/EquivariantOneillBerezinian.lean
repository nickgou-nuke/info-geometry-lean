/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OneillPeirceCurvature
import InfoGeometry.Canonical.CyclicEquivariantBerezinian
import Mathlib.Algebra.Group.PUnit

/-!
# Equivariant O'Neill Berezinian

Adjoint-equivariant graded Peirce curvature moments, orbit-quotient descent, and cyclic
observable spectral scheme lengths with binary Pin Berezinian factors.
-/

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.EquivariantOneillBerezinian
open SynthesisProjectorCurvature ProjectorChernWeilBianchi
open DrazinCyclicModule SpectralJetScheme CyclicEquivariantBerezinian

section Conjugation
variable {A : Type*} [Ring A]

theorem comm_adjoint (U : Aˣ) (a b : A) :
    SynthesisProjectorCurvature.comm (adjoint U a) (adjoint U b) =
      adjoint U (SynthesisProjectorCurvature.comm a b) := by
  simp only [SynthesisProjectorCurvature.comm, adjoint_mul, adjoint_sub]

theorem peirce_adjoint (U : Aˣ) (P a b : A) :
    projectorCurvature (adjoint U P) (adjoint U a) (adjoint U b) =
      adjoint U (projectorCurvature P a b) := by
  simp only [projectorCurvature,comm_adjoint,adjoint_mul]

theorem peirce_neg_lift (U : Aˣ) (P a b : A) :
    projectorCurvature (adjoint (-U) P) (adjoint (-U) a) (adjoint (-U) b) =
      projectorCurvature (adjoint U P) (adjoint U a) (adjoint U b) := by
  simp only [adjoint_neg_lift]
end Conjugation

section Trace
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℝ

def gradedPeirce (Gamma P a b : Mat) (j : ℕ) : ℝ :=
  supertrace Gamma (projectorCurvature P a b ^ j)

theorem gradedPeirce_adjoint (U : Matˣ) (Gamma P a b : Mat) (j : ℕ) :
    gradedPeirce (adjoint U Gamma) (adjoint U P) (adjoint U a) (adjoint U b) j =
      gradedPeirce Gamma P a b j := by
  unfold gradedPeirce supertrace
  rw [peirce_adjoint,← adjoint_pow,← adjoint_mul,trace_adjoint]

variable {G X : Type*} [Group G] [MulAction G X]

/-- Group action on the base, projective lifts on the ambient matrix
carrier. Only adjoint covariance is needed for scalar trace invariants;
no multiplication rule for the chosen lifts is needed for this proof. -/
structure EquivariantPeirceFamily (G X n : Type*) [Group G] [MulAction G X]
    [Fintype n] [DecidableEq n] where
  U : G → (Matrix n n ℝ)ˣ
  Gamma : X → Matrix n n ℝ
  P : X → Matrix n n ℝ
  a : X → Matrix n n ℝ
  b : X → Matrix n n ℝ
  transportGamma : ∀ g x, Gamma (g • x)=adjoint (U g) (Gamma x)
  transportP : ∀ g x, P (g • x)=adjoint (U g) (P x)
  transportA : ∀ g x, a (g • x)=adjoint (U g) (a x)
  transportB : ∀ g x, b (g • x)=adjoint (U g) (b x)

namespace EquivariantPeirceFamily
variable (F : EquivariantPeirceFamily G X n)

def moment (j : ℕ) (x : X) : ℝ :=
  gradedPeirce (F.Gamma x) (F.P x) (F.a x) (F.b x) j

theorem moment_invariant (j : ℕ) (g : G) (x : X) :
    F.moment j (g • x)=F.moment j x := by
  unfold moment
  rw [F.transportGamma,F.transportP,F.transportA,F.transportB,gradedPeirce_adjoint]

/-- Quotient relation is the actual action orbit; no free/proper action
hypothesis needed for scalar descent. -/
def orbitSetoid : Setoid X where
  r x y := ∃ g : G, g • x=y
  iseqv := ⟨fun x => ⟨1,one_smul _ _⟩,
    by
      intro x y h
      obtain ⟨g,hg⟩ := h
      exact ⟨g⁻¹,by rw [← hg,← mul_smul,inv_mul_cancel,one_smul]⟩,
    by
      intro x y z hxy hyz
      obtain ⟨g,hg⟩ := hxy
      obtain ⟨h,hh⟩ := hyz
      exact ⟨h*g,by rw [mul_smul,hg,hh]⟩⟩

def descendedMoment (j : ℕ) : Quotient (orbitSetoid (G := G) (X := X)) → ℝ :=
  Quotient.lift (F.moment j) (by
    intro x y h
    obtain ⟨g,rfl⟩ := h
    exact (F.moment_invariant j g x).symm)

theorem descendedMoment_mk (j : ℕ) (x : X) :
    F.descendedMoment j (Quotient.mk _ x)=F.moment j x := rfl
end EquivariantPeirceFamily
end Trace

instance : Inhabited (EquivariantPeirceFamily PUnit PUnit (Fin 1)) where
  default :=
    { U := fun _ => 1
      Gamma := fun _ => 1
      P := fun _ => 1
      a := fun _ => 0
      b := fun _ => 0
      transportGamma := fun _ _ => by simp [adjoint]
      transportP := fun _ _ => by simp [adjoint]
      transportA := fun _ _ => by simp [adjoint]
      transportB := fun _ _ => by simp [adjoint] }

section Cyclic
variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- For any idempotent splitting and nilpotent radical, use the actual
Peirce curvature as the seed of the observable spectral scheme. -/
theorem peirce_observable_scheme (P a b N : A) (k : ℕ) (hk : N^k=0) :
    ∃ r ≤ k, ExactOrder (projectorCurvature (1-P) a b) N r ∧
      Module.finrank K (LinearMap.range (synthesis (K := K)
        (projectorCurvature (1-P) a b) N))=r := by
  obtain ⟨r,hr,hex⟩ := exactOrder_exists (projectorCurvature (1-P) a b) N k
    (by rw [hk,mul_zero])
  exact ⟨r,hr,hex,cyclicRange_finrank _ _ _ hex⟩

/-- Scalar binary Berezinian factor depends on observable scheme length,
not ambient Drazin index. Actual graded lifts are still required. -/
theorem peirce_scalar_pin_factor (r : ℕ) (z : ℝ) (hz : z^2=1) :
    z^(evenRank r)/z^(oddRank r)=z^r :=
  pin_sign_length_factor r z hz

end Cyclic

/-- Non-commutativity witness on `Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem equivariantOneill_matrix2_noncomm_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
  let B : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 1 ∧ j = 0 then 1 else 0
  refine ⟨A, B, ?_⟩
  intro h
  have h00 : (A * B) 0 0 = (B * A) 0 0 := congr_fun (congr_fun h 0) 0
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h00
  simp [A, B] at h00

end InfoGeometry.Canonical.EquivariantOneillBerezinian
