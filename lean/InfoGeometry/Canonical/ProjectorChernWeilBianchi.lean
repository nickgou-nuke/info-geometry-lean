/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.SynthesisGrassmannianBundle
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

set_option autoImplicit false
noncomputable section
namespace InfoGeometry.Canonical.ProjectorChernWeilBianchi

section Algebra
variable {A : Type*} [Ring A]

/-- Noncommutative algebraic commutator `[a, b] = a * b - b * a`. -/
def comm (a b : A) : A := a * b - b * a

def curvature (P a b : A) : A := P * comm a b * P

theorem curvature_skew (P a b : A) :
    curvature P a b = -curvature P b a := by
  unfold curvature comm
  noncomm_ring

theorem curvature_supported (P a b : A) (hP : P * P = P) :
    P * curvature P a b * P = curvature P a b := by
  unfold curvature
  calc
    _ = (P * P) * comm a b * (P * P) := by noncomm_ring
    _ = _ := by rw [hP]

/-- First differential of a projector is Peirce-off-diagonal. -/
theorem tangent_move (P a : A) (ha : a * P + P * a = a) :
    P * a = a * (1 - P) := by
  calc
    _ = (a * P + P * a) - a * P := by abel
    _ = _ := by rw [ha]; noncomm_ring

theorem tangent_move_complement (P a : A) (ha : a * P + P * a = a) :
    (1 - P) * a = a * P := by
  rw [sub_mul, one_mul, tangent_move P a ha]
  noncomm_ring

/-- An odd product of tangent directions has zero diagonal compression. -/
theorem triple_compression_zero (P a b c : A) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) (hc : c * P + P * c = c) :
    P * a * b * c * P = 0 := by
  calc
    _ = (a * (1 - P)) * b * c * P := by rw [← tangent_move P a ha]
    _ = a * ((1 - P) * b) * c * P := by noncomm_ring
    _ = a * (b * P) * c * P := by rw [tangent_move_complement P b hb]
    _ = a * b * (P * c) * P := by noncomm_ring
    _ = a * b * c * ((1 - P) * P) := by rw [tangent_move P c hc]; noncomm_ring
    _ = 0 := by rw [sub_mul, one_mul, hP, sub_self, mul_zero]

/-- Product-rule jet of `d(P[a, b]P)`. `a'`, `b'` are second derivatives. -/
def curvatureJet (P d a b a' b' : A) : A :=
  d * comm a b * P + P * (comm a' b + comm a b') * P + P * comm a b * d

theorem compressed_curvatureJet (P d a b a' b' : A) (hP : P * P = P)
    (hd : d * P + P * d = d) (ha : a * P + P * a = a) (hb : b * P + P * b = b) :
    P * curvatureJet P d a b a' b' * P = P * (comm a' b + comm a b') * P := by
  unfold curvatureJet
  calc
    _ = P * d * a * b * (P * P) - P * d * b * a * (P * P) +
        (P * P) * (comm a' b + comm a b') * (P * P) +
        (P * P) * a * b * d * P - (P * P) * b * a * d * P := by
          unfold comm; noncomm_ring
    _ = _ := by
      rw [hP, triple_compression_zero P d a b hP hd ha hb,
        triple_compression_zero P d b a hP hd hb ha,
        triple_compression_zero P a b d hP ha hb hd,
        triple_compression_zero P b a d hP hb ha hd]
      abel

/-- Algebraic Bianchi identity for commuting coordinate directions.
This is the actual projected cyclic sum of the product-rule jets. -/
theorem chern_weil_bianchi_jet (P a b c ab bc ca : A) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) (hc : c * P + P * c = c) :
    P * (curvatureJet P a b c ab ca +
        curvatureJet P b c a bc ab +
        curvatureJet P c a b ca bc) * P = 0 := by
  rw [mul_add, mul_add, add_mul, add_mul,
    compressed_curvatureJet P a b c ab ca hP ha hb hc,
    compressed_curvatureJet P b c a bc ab hP hb hc ha,
    compressed_curvatureJet P c a b ca bc hP hc ha hb]
  unfold comm
  noncomm_ring

/-- Use native additive homomorphisms and a noncommutative Leibniz law.
The commutation hypotheses are needed only at the given projector. -/
def Leibniz (D : A →+ A) : Prop := ∀ x y, D (x * y) = D x * y + x * D y

theorem derivative_tangent (P : A) (D : A →+ A) (hD : Leibniz D)
    (hP : P * P = P) : D P * P + P * D P = D P := by
  rw [← hD, hP]

theorem derivative_curvature (P : A) (D E H : A →+ A) (hD : Leibniz D) :
    D (curvature P (E P) (H P)) =
      curvatureJet P (D P) (E P) (H P) (D (E P)) (D (H P)) := by
  dsimp only [Leibniz] at hD
  simp only [curvature, curvatureJet, comm, mul_sub, sub_mul, map_sub, hD]
  noncomm_ring

theorem chern_weil_bianchi (P : A) (D E H : A →+ A)
    (hD : Leibniz D) (hE : Leibniz E) (hH : Leibniz H) (hP : P * P = P)
    (hDE : D (E P) = E (D P)) (hEH : E (H P) = H (E P))
    (hHD : H (D P) = D (H P)) :
    P * (D (curvature P (E P) (H P)) +
       E (curvature P (H P) (D P)) +
       H (curvature P (D P) (E P))) * P = 0 := by
  rw [derivative_curvature P D E H hD, derivative_curvature P E H D hE,
    derivative_curvature P H D E hH, ← hDE, ← hEH, ← hHD]
  exact chern_weil_bianchi_jet P (D P) (E P) (H P) (D (E P))
    (E (H P)) (H (D P)) hP
    (derivative_tangent P D hD hP)
    (derivative_tangent P E hE hP)
    (derivative_tangent P H hH hP)

/-- Conjugate the covariant directions, not raw derivatives of a
base-dependent gauge. -/
def adjoint (U : Aˣ) (a : A) : A := (U : A) * a * (↑U⁻¹ : A)

theorem adjoint_mul (U : Aˣ) (a b : A) :
    adjoint U (a * b) = adjoint U a * adjoint U b := by
  unfold adjoint
  symm
  calc
    _ = (U : A) * a * ((↑U⁻¹ : A) * (U : A)) * b * (↑U⁻¹ : A) := by noncomm_ring
    _ = _ := by rw [Units.inv_mul]; simp [mul_assoc]

theorem adjoint_sub (U : Aˣ) (a b : A) :
    adjoint U (a - b) = adjoint U a - adjoint U b := by
  unfold adjoint
  noncomm_ring

theorem curvature_covariant (U : Aˣ) (P a b : A) :
    curvature (adjoint U P) (adjoint U a) (adjoint U b) =
      adjoint U (curvature P a b) := by
  simp only [curvature, comm, adjoint_mul, adjoint_sub]

theorem adjoint_pow (U : Aˣ) (a : A) (m : ℕ) :
    adjoint U (a ^ m) = adjoint U a ^ m := by
  induction m with
  | zero => simp [adjoint]
  | succ m ih => rw [pow_succ, pow_succ, adjoint_mul, ih]

/-- Multiplication of a lift by a binary sign is invisible to adjoint
observables, whether or not a determinant line descends. -/
theorem adjoint_neg_lift (U : Aˣ) (a : A) :
    adjoint (-U) a = adjoint U a := by
  simp [adjoint]

/-- O'Neill horizontal/vertical integrability tensor `A_a b = P (a (1 - P) b) P`
measuring the complementary Peirce `(1 - P)`-channel coupling between projector
tangent directions `a` and `b`. -/
def oneillIntegrability (P a b : A) : A :=
  P * (a * (1 - P) * b) * P

/-- **Souriau–Kubo–Mori–O'Neill–Peirce Reduction Correspondence Theorem:**
For any idempotent horizontal projector `P` (`P² = P`) with vertical complement `Q = 1 - P`
and tangent variations `a`, `b` satisfying `a * P + P * a = a`, `b * P + P * b = b`:
1. `(P, 1 - P)` form orthogonal complementary Peirce projections;
2. tangent directions are purely Peirce off-diagonal (`P * a * P = 0`, `(1 - P) * a * (1 - P) = 0`,
   `a = P * a * (1 - P) + (1 - P) * a * P`);
3. the compressed product factors through the vertical complement (`P * a * b * P = P * a * (1 - P) * b * P`);
4. the Grassmannian/Maurer–Cartan curvature equals the antisymmetrized O'Neill integrability
   tensor `curvature P a b = P * a * (1 - P) * b * P - P * b * (1 - P) * a * P`. -/
theorem oneill_peirce_maurer_cartan_correspondence
    (P a b : A) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) :
    ((1 - P) * (1 - P) = 1 - P ∧ P * (1 - P) = 0 ∧ (1 - P) * P = 0) ∧
    (P * a * P = 0 ∧ (1 - P) * a * (1 - P) = 0 ∧ a = P * a * (1 - P) + (1 - P) * a * P) ∧
    (P * a * b * P = P * a * (1 - P) * b * P ∧ P * b * a * P = P * b * (1 - P) * a * P) ∧
    (curvature P a b = P * a * (1 - P) * b * P - P * b * (1 - P) * a * P ∧
      curvature P a b = oneillIntegrability P a b - oneillIntegrability P b a) := by
  have hQ_idem : (1 - P) * (1 - P) = 1 - P := by
    calc
      (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
      _ = 1 - P := by rw [hP]; abel
  have hPQ : P * (1 - P) = 0 := by
    rw [mul_sub, mul_one, hP, sub_self]
  have hQP : (1 - P) * P = 0 := by
    rw [sub_mul, one_mul, hP, sub_self]
  have hPaP : P * a * P = 0 := by
    calc
      P * a * P = (a * (1 - P)) * P := by rw [tangent_move P a ha]
      _ = a * ((1 - P) * P) := by noncomm_ring
      _ = 0 := by rw [hQP, mul_zero]
  have hQaQ : (1 - P) * a * (1 - P) = 0 := by
    calc
      (1 - P) * a * (1 - P) = (a * P) * (1 - P) := by rw [tangent_move_complement P a ha]
      _ = a * (P * (1 - P)) := by noncomm_ring
      _ = 0 := by rw [hPQ, mul_zero]
  have hPeirce_split : a = P * a * (1 - P) + (1 - P) * a * P := by
    calc
      a = P * a + a * P := by rw [add_comm]; exact ha.symm
      _ = (P * a - P * a * P) + (a * P - P * a * P) := by rw [hPaP, sub_zero, sub_zero]
      _ = P * a * (1 - P) + (1 - P) * a * P := by noncomm_ring
  have hPbP : P * b * P = 0 := by
    calc
      P * b * P = (b * (1 - P)) * P := by rw [tangent_move P b hb]
      _ = b * ((1 - P) * P) := by noncomm_ring
      _ = 0 := by rw [hQP, mul_zero]
  have h_ab : P * a * b * P = P * a * (1 - P) * b * P := by
    symm
    calc
      P * a * (1 - P) * b * P = P * a * b * P - (P * a * P) * b * P := by noncomm_ring
      _ = P * a * b * P := by rw [hPaP]; noncomm_ring
  have h_ba : P * b * a * P = P * b * (1 - P) * a * P := by
    symm
    calc
      P * b * (1 - P) * a * P = P * b * a * P - (P * b * P) * a * P := by noncomm_ring
      _ = P * b * a * P := by rw [hPbP]; noncomm_ring
  have h_curv : curvature P a b = P * a * (1 - P) * b * P - P * b * (1 - P) * a * P := by
    calc
      curvature P a b = P * a * b * P - P * b * a * P := by
        unfold curvature comm; noncomm_ring
      _ = P * a * (1 - P) * b * P - P * b * (1 - P) * a * P := by
        rw [h_ab, h_ba]
  have h_oneill : curvature P a b = oneillIntegrability P a b - oneillIntegrability P b a := by
    rw [h_curv]
    unfold oneillIntegrability
    noncomm_ring
  exact ⟨⟨hQ_idem, hPQ, hQP⟩, ⟨hPaP, hQaQ, hPeirce_split⟩, ⟨h_ab, h_ba⟩, ⟨h_curv, h_oneill⟩⟩

/-- Leibniz-derivation specialization of `oneill_peirce_maurer_cartan_correspondence`
along two derivations `D, E` of `A` applied to an idempotent projector `P`. -/
theorem oneill_peirce_maurer_cartan_deriv_correspondence
    (P : A) (D E : A →+ A) (hD : Leibniz D) (hE : Leibniz E) (hP : P * P = P) :
    P * D P * E P * P = P * D P * (1 - P) * E P * P ∧
      curvature P (D P) (E P) =
        oneillIntegrability P (D P) (E P) - oneillIntegrability P (E P) (D P) := by
  have hc := oneill_peirce_maurer_cartan_correspondence P (D P) (E P) hP
    (derivative_tangent P D hD hP) (derivative_tangent P E hE hP)
  exact ⟨hc.2.2.1.1, hc.2.2.2.2⟩

end Algebra

section Trace
variable {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
local notation "Mat" => Matrix n n K

omit [DecidableEq n] in
theorem trace_compress_left (P X : Mat) (hP : P * P = P) :
    Matrix.trace (P * X * P) = Matrix.trace (P * X) := by
  rw [Matrix.trace_mul_comm, ← mul_assoc, hP]

theorem trace_odd_product (P a b c : Mat) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) (hc : c * P + P * c = c) :
    Matrix.trace (P * a * b * c) = 0 := by
  have he : P * (a * b * c) * P = 0 := by
    simpa only [mul_assoc] using triple_compression_zero P a b c hP ha hb hc
  calc
    _ = Matrix.trace (P * (a * b * c)) := by congr 1; noncomm_ring
    _ = Matrix.trace (P * (a * b * c) * P) := (trace_compress_left P _ hP).symm
    _ = 0 := by rw [he]; simp

theorem trace_odd_product_right (P a b c : Mat) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) (hc : c * P + P * c = c) :
    Matrix.trace (a * b * c * P) = 0 := by
  rw [Matrix.trace_mul_comm]
  simpa only [mul_assoc] using trace_odd_product P a b c hP ha hb hc

theorem trace_curvatureJet (P d a b a' b' : Mat) (hP : P * P = P)
    (hd : d * P + P * d = d) (ha : a * P + P * a = a) (hb : b * P + P * b = b) :
    Matrix.trace (curvatureJet P d a b a' b') =
      Matrix.trace (P * (comm a' b + comm a b') * P) := by
  unfold curvatureJet
  have he : d * comm a b * P + P * (comm a' b + comm a b') * P + P * comm a b * d =
      d * a * b * P - d * b * a * P + P * (comm a' b + comm a b') * P +
        (P * a * b * d - P * b * a * d) := by unfold comm; noncomm_ring
  rw [he]
  simp only [Matrix.trace_add, Matrix.trace_sub,
    trace_odd_product_right P d a b hP hd ha hb,
    trace_odd_product_right P d b a hP hd hb ha,
    trace_odd_product P a b d hP ha hb hd,
    trace_odd_product P b a d hP hb ha hd, sub_self, zero_add, add_zero]

/-- Cyclic trace of the product-rule derivatives vanishes without an
extra compression. With entrywise commuting derivatives this is the
first Chern--Weil closure identity in coordinate directions. -/
theorem chern_weil_trace_bianchi (P a b c ab bc ca : Mat) (hP : P * P = P)
    (ha : a * P + P * a = a) (hb : b * P + P * b = b) (hc : c * P + P * c = c) :
    Matrix.trace (curvatureJet P a b c ab ca +
        curvatureJet P b c a bc ab + curvatureJet P c a b ca bc) = 0 := by
  have hz : P * (comm ab c + comm b ca) * P +
      P * (comm bc a + comm c ab) * P + P * (comm ca b + comm a bc) * P = 0 := by
    unfold comm
    noncomm_ring
  rw [Matrix.trace_add, Matrix.trace_add,
    trace_curvatureJet P a b c ab ca hP ha hb hc,
    trace_curvatureJet P b c a bc ab hP hb hc ha,
    trace_curvatureJet P c a b ca bc hP hc ha hb,
    ← Matrix.trace_add, ← Matrix.trace_add, hz]
  simp

theorem trace_adjoint (U : Matˣ) (a : Mat) :
    Matrix.trace (adjoint U a) = Matrix.trace a := by
  unfold adjoint
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]

theorem trace_curvature_power_invariant (U : Matˣ)
    (P a b : Mat) (m : ℕ) :
    Matrix.trace ((curvature (adjoint U P) (adjoint U a) (adjoint U b)) ^ m) =
      Matrix.trace ((curvature P a b) ^ m) := by
  rw [curvature_covariant, ← adjoint_pow, trace_adjoint]

def supertrace (Gamma X : Mat) : K := Matrix.trace (Gamma * X)

theorem supertrace_curvature_power_invariant (U : Matˣ)
    (Gamma P a b : Mat) (m : ℕ) :
    supertrace (adjoint U Gamma)
      ((curvature (adjoint U P) (adjoint U a) (adjoint U b)) ^ m) =
      supertrace Gamma ((curvature P a b) ^ m) := by
  unfold supertrace
  rw [curvature_covariant, ← adjoint_pow, ← adjoint_mul, trace_adjoint]

/-- Grade-preserving gauge is the fixed-chirality special case. -/
theorem fixed_grading_supertrace_invariant (U : Matˣ)
    (Gamma P a b : Mat) (h : adjoint U Gamma = Gamma) (m : ℕ) :
    supertrace Gamma ((curvature (adjoint U P) (adjoint U a) (adjoint U b)) ^ m) =
      supertrace Gamma ((curvature P a b) ^ m) := by
  simpa only [h] using supertrace_curvature_power_invariant U Gamma P a b m

/-- Compatibility with `SynthesisGrassmannianBundle.grassmannianCurvature`. -/
theorem curvature_eq_grassmannianCurvature {m : Type*} [Fintype m] [DecidableEq m]
    (P dP₁ dP₂ : Matrix m m ℝ) :
    curvature P dP₁ dP₂ =
      InfoGeometry.Physics.SynthesisGrassmannianBundle.grassmannianCurvature P dP₁ dP₂ :=
  rfl

end Trace

section NoncommutativityWitness

/-- Closed `2 × 2` matrix non-commutativity witness over any nontrivial ring `K` (Trap T16). -/
theorem projector_matrix2_noncomm_witness {K : Type*} [Ring K] [Nontrivial K] :
    ∃ A B : Matrix (Fin 2) (Fin 2) K, A * B ≠ B * A := by
  refine ⟨!![0, 1; 1, 0], !![1, 1; 1, 0], ?_⟩
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Closed `2 × 2` real matrix non-commutativity witness (Trap T16). -/
theorem projector_matrix2_noncomm_witness_real :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℝ, A * B ≠ B * A :=
  projector_matrix2_noncomm_witness

end NoncommutativityWitness

end InfoGeometry.Canonical.ProjectorChernWeilBianchi
