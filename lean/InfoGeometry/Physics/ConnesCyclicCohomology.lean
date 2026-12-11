/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Physics.CyclicCohomologyChernCharacter
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.NCG.NoncommutativeKMSModularState
import InfoGeometry.OperatorAlgebra.RenormalizedTrace
import Mathlib.Data.Vector.Basic
import Mathlib.Analysis.Matrix.Order

open scoped ComplexOrder MatrixOrder

namespace InfoGeometry.Physics

/-!
# Low-degree Hochschild shadow and twisted Hochschild / cyclic operators

This owner records both:
1. the low-degree Hochschild shadow (`b₁ ∘ b₀ = 0`, trace-as-0-cocycle, and
   `chernCharacterCochain2`), and
2. the modular/twisted Hochschild boundary operators (`twistedHochschildB0..B3`)
   and concrete finite-matrix KMS cochains (`densityTraceOneCochain`).
-/

set_option autoImplicit false

section OrdinaryHochschild

variable {R : Type*} [CommRing R]
variable {A : Type*} [Ring A] [Algebra R A]

/-- 0-cochains as linear functionals over `ℝ`. -/
abbrev Cochain0 (A : Type*) [Ring A] [Algebra ℝ A] := A →ₗ[ℝ] ℝ

/-- 1-cochains over `ℝ`. -/
abbrev Cochain1 (A : Type*) [Ring A] [Algebra ℝ A] := A → A → ℝ

/-- 2-cochains over `ℝ`. -/
abbrev Cochain2 (A : Type*) [Ring A] [Algebra ℝ A] := A → A → A → ℝ

/-- Hochschild `b` on 0-cochains. -/
def hochschild_b0 (phi : A →ₗ[R] R) : A → A → R :=
  fun a0 a1 => phi (a0 * a1) - phi (a1 * a0)

/-- Hochschild `b` on 1-cochains. -/
def hochschild_b1 (psi : A → A → R) : A → A → A → R :=
  fun a0 a1 a2 => psi (a0 * a1) a2 - psi a0 (a1 * a2) + psi (a2 * a0) a1

/-- The low-degree Hochschild identity `b₁ ∘ b₀ = 0`. -/
theorem hochschild_b1_comp_b0_zero (phi : A →ₗ[R] R) (a0 a1 a2 : A) :
    hochschild_b1 (hochschild_b0 phi) a0 a1 a2 = 0 := by
  dsimp [hochschild_b1, hochschild_b0]
  simp [mul_assoc]

end OrdinaryHochschild

section RealChernShadow

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- A trace that is cyclic on binary products. -/
abbrev CyclicTraceData (A : Type*) [Ring A] [Algebra ℝ A] :=
  {Tr : A →ₗ[ℝ] ℝ // ∀ X Y, Tr (X * Y) = Tr (Y * X)}

namespace CyclicTraceData

variable {A : Type*} [Ring A] [Algebra ℝ A]

abbrev Tr (data : CyclicTraceData A) : A →ₗ[ℝ] ℝ := data.1
abbrev Tr_comm (data : CyclicTraceData A) :
    ∀ X Y, data.Tr (X * Y) = data.Tr (Y * X) := data.2

/-- The trace is a Hochschild 0-cocycle under cyclicity. -/
theorem trace_is_hochschild_cocycle (data : CyclicTraceData A) (a0 a1 : A) :
    hochschild_b0 data.Tr a0 a1 = 0 := by
  dsimp [hochschild_b0]
  rw [data.Tr_comm a0 a1]
  exact sub_self _

end CyclicTraceData

/-- The second Chern-character shadow as a 2-cochain. -/
def chernCharacterCochain2
    (Tr : A →ₗ[ℝ] ℝ) (Gamma D : A) : Cochain2 A :=
  fun a0 a1 a2 => superTrace Tr Gamma (a0 * diracCommutator D a1 * diracCommutator D a2)

theorem chernCharacterCochain2_eval
    (Tr : A →ₗ[ℝ] ℝ) (Gamma D : A) (a0 a1 a2 : A) :
    chernCharacterCochain2 (A := A) Tr Gamma D a0 a1 a2 =
      superTrace Tr Gamma (a0 * diracCommutator D a1 * diracCommutator D a2) :=
  rfl

theorem connes_cyclic_cohomology_synthesis
    (phi : Cochain0 A) (data : CyclicTraceData A) (a0 a1 a2 : A) :
    (hochschild_b1 (hochschild_b0 phi) a0 a1 a2 = 0) ∧
    (hochschild_b0 data.Tr a0 a1 = 0) :=
  ⟨hochschild_b1_comp_b0_zero (A := A) phi a0 a1 a2,
   CyclicTraceData.trace_is_hochschild_cocycle data a0 a1⟩

end RealChernShadow

variable {R : Type*} [CommRing R]
variable {A : Type*} [Ring A] [Algebra R A]

/-- The closing face for modular Hochschild chains. -/
def twistedHochschildClosingFace (σ : A ≃+* A) : List A → List A
  | [] => []
  | a :: tail =>
      match tail.getLast? with
      | none => [a]
      | some last => σ last * a :: tail.dropLast

/-- The modular closing face shortens every chain with at least two entries by
one entry. -/
theorem twistedHochschildClosingFace_length (σ : A ≃+* A) (chain : List A)
    (h : 2 ≤ chain.length) :
    (twistedHochschildClosingFace σ chain).length = chain.length - 1 := by
  cases chain with
  | nil => simp at h
  | cons a tail =>
    cases tail with
    | nil => simp at h
    | cons b rest =>
      cases hget : (b :: rest).getLast? with
      | none => simp at hget
      | some last =>
        simp [twistedHochschildClosingFace, hget, List.length_dropLast]

private theorem multiplyAdjacent_length {X : Type*} [Mul X] (chain : List X) (i : ℕ)
    (h : 2 ≤ chain.length) (hi : i < chain.length - 1) :
    (InfoGeometry.OperatorAlgebra.multiplyAdjacent chain i).length = chain.length - 1 := by
  induction chain generalizing i with
  | nil => simp at h
  | cons a tail ih =>
    cases tail with
    | nil => simp at h
    | cons b rest =>
      cases i with
      | zero => simp [InfoGeometry.OperatorAlgebra.multiplyAdjacent]
      | succ i =>
        cases rest with
        | nil => simp at hi
        | cons c rest =>
          simp only [InfoGeometry.OperatorAlgebra.multiplyAdjacent, List.length_cons]
          have htail : 2 ≤ (b :: c :: rest).length := by simp
          have hitail : i < (b :: c :: rest).length - 1 := by
            simp only [List.length_cons] at hi
            simp only [List.length_cons]
            omega
          rw [ih i htail hitail]
          simp only [List.length_cons]
          omega

/-- An adjacent multiplication face, with its degree determined by the input
chain length. -/
def twistedHochschildAdjacentFace (n : ℕ) (chain : List.Vector A (n + 2))
    (i : Fin (n + 1)) : List.Vector A (n + 1) :=
  ⟨InfoGeometry.OperatorAlgebra.multiplyAdjacent chain.toList i.val, by
    have hlen : chain.toList.length = n + 2 := by simp
    rw [multiplyAdjacent_length chain.toList i.val
      (by omega) (by omega)]
    omega⟩

/-- The modular closing face as a vector of the target cochain degree. -/
def twistedHochschildClosingFaceVector (σ : A ≃+* A) (n : ℕ)
    (chain : List.Vector A (n + 2)) : List.Vector A (n + 1) :=
  ⟨twistedHochschildClosingFace σ chain.toList, by
    rw [twistedHochschildClosingFace_length σ chain.toList (by
      have hlen : chain.toList.length = n + 2 := by simp
      omega)]
    have hlen : chain.toList.length = n + 2 := by simp
    omega⟩

/-- The degree-`n` modular Hochschild coboundary on a list of algebra entries.
For a chain `[a₀, …, aₙ₊₁]`, it sums all adjacent product faces and the
modular closing face `[σ(aₙ₊₁)a₀, a₁, …, aₙ]`. -/
def twistedHochschildCoboundaryList (σ : A ≃+* A) (n : ℕ)
    (φ : List.Vector A (n + 1) → ℂ) (chain : List.Vector A (n + 2)) : ℂ :=
  (∑ i : Fin (n + 1), (-1 : ℂ) ^ i.val * φ
    (twistedHochschildAdjacentFace n chain i)) +
    (-1 : ℂ) ^ (n + 1) * φ (twistedHochschildClosingFaceVector σ n chain)

/-- On a two-entry chain, the list boundary is the degree-zero modular
Hochschild coboundary. -/
theorem twistedHochschildCoboundaryList_degree_zero
    (σ : A ≃+* A) (φ : List.Vector A 1 → ℂ) (a b : A) :
    twistedHochschildCoboundaryList σ 0 φ ⟨[a, b], by simp⟩ =
      φ ⟨[a * b], by simp⟩ - φ ⟨[σ b * a], by simp⟩ := by
  change (∑ i : Fin 1, (-1 : ℂ) ^ i.val * φ
      (twistedHochschildAdjacentFace 0 ⟨[a, b], by simp⟩ i)) +
    (-1 : ℂ) ^ 1 * φ (twistedHochschildClosingFaceVector σ 0 ⟨[a, b], by simp⟩) = _
  simp [twistedHochschildAdjacentFace, twistedHochschildClosingFaceVector,
    twistedHochschildClosingFace, InfoGeometry.OperatorAlgebra.multiplyAdjacent]
  ring

/-- On a three-entry chain, the list boundary is the degree-one modular
Hochschild coboundary. -/
theorem twistedHochschildCoboundaryList_degree_one
    (σ : A ≃+* A) (φ : List.Vector A 2 → ℂ) (a b c : A) :
    twistedHochschildCoboundaryList σ 1 φ ⟨[a, b, c], by simp⟩ =
      φ ⟨[a * b, c], by simp⟩ - φ ⟨[a, b * c], by simp⟩ +
        φ ⟨[σ c * a, b], by simp⟩ := by
  change (∑ i : Fin 2, (-1 : ℂ) ^ i.val * φ
      (twistedHochschildAdjacentFace 1 ⟨[a, b, c], by simp⟩ i)) +
    (-1 : ℂ) ^ 2 * φ (twistedHochschildClosingFaceVector σ 1 ⟨[a, b, c], by simp⟩) = _
  simp [twistedHochschildAdjacentFace,
    twistedHochschildClosingFaceVector, twistedHochschildClosingFace,
    InfoGeometry.OperatorAlgebra.multiplyAdjacent]
  ring


def twistedHochschildB0 (σ : A →+* A) (phi : A →ₗ[R] R) : A → A → R :=
  fun a b => phi (a * b) - phi (σ b * a)

/-- Degree-one twisted Hochschild coboundary. -/
def twistedHochschildB1 (σ : A →+* A) (psi : A → A → R) : A → A → A → R :=
  fun a b c => psi (a * b) c - psi a (b * c) + psi (σ c * a) b

/-- The degree-one twisted cyclic rotation, including its cohomological sign. -/
def twistedCyclicRotateOne (σ : A →+* A) (psi : A → A → R) : A → A → R :=
  fun a b => -psi (σ b) a

/-- The twisted boundary of a modular-invariant zero-cochain satisfies the
degree-one twisted cyclic relation. -/
theorem twistedHochschildB0_cyclic_of_modular_invariant
    (σ : A →+* A) (phi : A →ₗ[R] R)
    (hphi : ∀ a, phi (σ a) = phi a) (a b : A) :
    twistedCyclicRotateOne σ (twistedHochschildB0 σ phi) a b =
      twistedHochschildB0 σ phi a b := by
  simp only [twistedCyclicRotateOne, twistedHochschildB0]
  rw [← map_mul, hphi (a * b)]
  ring

/-- A derivation annihilated by a modular trace defines a degree-one twisted
cyclic cocycle by pairing its value in the second argument. -/
theorem modularTrace_derivation_cochain_cocycle
    (σ : A ≃+* A) (phi : A →ₗ[R] R) (D : A →ₗ[R] A)
    (htrace : ∀ a b, phi (a * b) = phi (σ b * a))
    (hD : ∀ a b, D (a * b) = D a * b + a * D b) (a b c : A) :
    twistedHochschildB1 σ (fun x y => phi (x * D y)) a b c = 0 := by
  change phi ((a * b) * D c) - phi (a * D (b * c)) +
    phi ((σ c * a) * D b) = 0
  rw [hD b c, mul_add, map_add]
  simp only [mul_assoc]
  rw [← htrace (a * D b) c]
  simp only [mul_assoc]
  abel

/-- The same derivation cochain lies in the degree-one twisted cyclic
subspace. -/
theorem modularTrace_derivation_cochain_cyclic
    (σ : A ≃+* A) (phi : A →ₗ[R] R) (D : A →ₗ[R] A)
    (htrace : ∀ a b, phi (a * b) = phi (σ b * a))
    (hD : ∀ a b, D (a * b) = D a * b + a * D b)
    (hDtrace : ∀ a, phi (D a) = 0) (a b : A) :
    twistedCyclicRotateOne σ (fun x y => phi (x * D y)) a b =
      phi (a * D b) := by
  have h := hDtrace (a * b)
  rw [hD a b, map_add] at h
  have hKMS := htrace (D a) b
  rw [hKMS] at h
  have h' : phi (a * D b) + phi (σ b * D a) = 0 := by
    simpa [add_comm] using h
  simpa [twistedCyclicRotateOne] using (eq_neg_of_add_eq_zero_left h').symm

/-- The degree-zero and degree-one twisted Hochschild operators compose to zero
for every algebra endomorphism. -/
theorem twistedHochschildB1_comp_B0_zero
    (σ : A →+* A) (phi : A →ₗ[R] R) (a b c : A) :
    twistedHochschildB1 σ (twistedHochschildB0 σ phi) a b c = 0 := by
  simp [twistedHochschildB1, twistedHochschildB0, map_mul, mul_assoc]

/-- The degree-one twisted Hochschild boundary preserves simultaneous
modular invariance of a cochain. -/
theorem twistedHochschildB1_preserves_modular_invariance
    (σ : A →+* A) (psi : A → A → R)
    (hpsi : ∀ a b, psi (σ a) (σ b) = psi a b) (a b c : A) :
    twistedHochschildB1 σ psi (σ a) (σ b) (σ c) =
      twistedHochschildB1 σ psi a b c := by
  calc
    twistedHochschildB1 σ psi (σ a) (σ b) (σ c) =
        psi (σ (a * b)) (σ c) - psi (σ a) (σ (b * c)) +
          psi (σ (σ c * a)) (σ b) := by
            simp [twistedHochschildB1, map_mul]
    _ = psi (a * b) c - psi a (b * c) + psi (σ c * a) b := by
          rw [hpsi (a * b) c, hpsi a (b * c), hpsi (σ c * a) b]
    _ = twistedHochschildB1 σ psi a b c := by rfl

/-- Degree-two twisted Hochschild coboundary. -/
def twistedHochschildB2 (σ : A →+* A) (χ : A → A → A → R) :
    A → A → A → A → R :=
  fun a b c d => χ (a * b) c d - χ a (b * c) d +
    χ a b (c * d) - χ (σ d * a) b c

/-- The degree-two twisted Hochschild boundary preserves simultaneous
modular invariance of a cochain. -/
theorem twistedHochschildB2_preserves_modular_invariance
    (σ : A →+* A) (χ : A → A → A → R)
    (hχ : ∀ a b c, χ (σ a) (σ b) (σ c) = χ a b c) (a b c d : A) :
    twistedHochschildB2 σ χ (σ a) (σ b) (σ c) (σ d) =
      twistedHochschildB2 σ χ a b c d := by
  calc
    twistedHochschildB2 σ χ (σ a) (σ b) (σ c) (σ d) =
        χ (σ (a * b)) (σ c) (σ d) - χ (σ a) (σ (b * c)) (σ d) +
          χ (σ a) (σ b) (σ (c * d)) - χ (σ (σ d * a)) (σ b) (σ c) := by
            simp [twistedHochschildB2, map_mul]
    _ = χ (a * b) c d - χ a (b * c) d +
          χ a b (c * d) - χ (σ d * a) b c := by
          rw [hχ (a * b) c d, hχ a (b * c) d, hχ a b (c * d),
            hχ (σ d * a) b c]
    _ = twistedHochschildB2 σ χ a b c d := by rfl

/-- Consecutive twisted Hochschild boundaries compose to zero in degrees one
and two. The last face uses multiplicativity of the same endomorphism σ. -/
theorem twistedHochschildB2_comp_B1_zero
    (σ : A →+* A) (psi : A → A → R) (a b c d : A) :
    twistedHochschildB2 σ (twistedHochschildB1 σ psi) a b c d = 0 := by
  simp only [twistedHochschildB2, twistedHochschildB1, map_mul, mul_assoc]
  ring

/-- Degree-three twisted Hochschild coboundary. -/
def twistedHochschildB3 (σ : A →+* A) (χ : A → A → A → A → R) :
    A → A → A → A → A → R :=
  fun a b c d e => χ (a * b) c d e - χ a (b * c) d e +
    χ a b (c * d) e - χ a b c (d * e) + χ (σ e * a) b c d

/-- The degree-three twisted Hochschild boundary preserves simultaneous
modular invariance of a cochain. -/
theorem twistedHochschildB3_preserves_modular_invariance
    (σ : A →+* A) (χ : A → A → A → A → R)
    (hχ : ∀ a b c d, χ (σ a) (σ b) (σ c) (σ d) = χ a b c d)
    (a b c d e : A) :
    twistedHochschildB3 σ χ (σ a) (σ b) (σ c) (σ d) (σ e) =
      twistedHochschildB3 σ χ a b c d e := by
  calc
    twistedHochschildB3 σ χ (σ a) (σ b) (σ c) (σ d) (σ e) =
        χ (σ (a * b)) (σ c) (σ d) (σ e) -
          χ (σ a) (σ (b * c)) (σ d) (σ e) +
          χ (σ a) (σ b) (σ (c * d)) (σ e) -
          χ (σ a) (σ b) (σ c) (σ (d * e)) +
          χ (σ (σ e * a)) (σ b) (σ c) (σ d) := by
            simp [twistedHochschildB3, map_mul]
    _ = χ (a * b) c d e - χ a (b * c) d e +
          χ a b (c * d) e - χ a b c (d * e) +
          χ (σ e * a) b c d := by
          rw [hχ (a * b) c d e, hχ a (b * c) d e,
            hχ a b (c * d) e, hχ a b c (d * e),
            hχ (σ e * a) b c d]
    _ = twistedHochschildB3 σ χ a b c d e := by rfl

/-- Consecutive twisted Hochschild boundaries compose to zero in degrees two
and three. -/
theorem twistedHochschildB3_comp_B2_zero
    (σ : A →+* A) (χ : A → A → A → R) (a b c d e : A) :
    twistedHochschildB3 σ (twistedHochschildB2 σ χ) a b c d e = 0 := by
  simp only [twistedHochschildB3, twistedHochschildB2, map_mul, mul_assoc]
  ring

/-- Applying the degree-one twisted cyclic rotation twice applies σ to each
argument. -/
theorem twistedCyclicRotateOne_sq
    (σ : A →+* A) (psi : A → A → R) (a b : A) :
    twistedCyclicRotateOne σ (twistedCyclicRotateOne σ psi) a b =
      psi (σ a) (σ b) := by
  simp [twistedCyclicRotateOne]

/-- In degree one, the square of the twisted cyclic rotation is the identity
exactly on cochains invariant under applying σ to both arguments. -/
theorem twistedCyclicRotateOne_sq_eq_self_iff
    (σ : A →+* A) (psi : A → A → R) :
    twistedCyclicRotateOne σ (twistedCyclicRotateOne σ psi) = psi ↔
      ∀ a b, psi (σ a) (σ b) = psi a b := by
  constructor
  · intro h a b
    have h' := congrArg (fun f : A → A → R => f a b) h
    simpa [twistedCyclicRotateOne_sq] using h'
  · intro h
    funext a
    funext b
    simpa [twistedCyclicRotateOne_sq] using h a b

/-- Degree-two twisted cyclic rotation. -/
def twistedCyclicRotateTwo (σ : A →+* A) (χ : A → A → A → R) :
    A → A → A → R :=
  fun a b c => χ (σ c) a b

/-- Three degree-two rotations apply σ once to each argument. -/
theorem twistedCyclicRotateTwo_cube
    (σ : A →+* A) (χ : A → A → A → R) (a b c : A) :
    twistedCyclicRotateTwo σ
      (twistedCyclicRotateTwo σ (twistedCyclicRotateTwo σ χ)) a b c =
        χ (σ a) (σ b) (σ c) := by
  rfl

/-- Degree-two cyclic periodicity holds exactly for cochains invariant under
simultaneous modular transport of their three arguments. -/
theorem twistedCyclicRotateTwo_cube_eq_self_iff
    (σ : A →+* A) (χ : A → A → A → R) :
    twistedCyclicRotateTwo σ
      (twistedCyclicRotateTwo σ (twistedCyclicRotateTwo σ χ)) = χ ↔
        ∀ a b c, χ (σ a) (σ b) (σ c) = χ a b c := by
  constructor
  · intro h a b c
    have h' := congrArg (fun f : A → A → A → R => f a b c) h
    simpa [twistedCyclicRotateTwo_cube] using h'
  · intro h
    funext a
    funext b
    funext c
    simpa [twistedCyclicRotateTwo_cube] using h a b c

/-- Degree-three twisted cyclic rotation, with the sign from three transpositions. -/
def twistedCyclicRotateThree (σ : A →+* A) (χ : A → A → A → A → R) :
    A → A → A → A → R :=
  fun a b c d => -χ (σ d) a b c

/-- Four degree-three rotations apply σ once to each argument. -/
theorem twistedCyclicRotateThree_four
    (σ : A →+* A) (χ : A → A → A → A → R) (a b c d : A) :
    twistedCyclicRotateThree σ
      (twistedCyclicRotateThree σ
        (twistedCyclicRotateThree σ (twistedCyclicRotateThree σ χ))) a b c d =
          χ (σ a) (σ b) (σ c) (σ d) := by
  simp [twistedCyclicRotateThree]

/-- Degree-three cyclic periodicity holds exactly for cochains invariant under
simultaneous modular transport of their four arguments. -/
theorem twistedCyclicRotateThree_four_eq_self_iff
    (σ : A →+* A) (χ : A → A → A → A → R) :
    twistedCyclicRotateThree σ
      (twistedCyclicRotateThree σ
        (twistedCyclicRotateThree σ (twistedCyclicRotateThree σ χ))) = χ ↔
          ∀ a b c d, χ (σ a) (σ b) (σ c) (σ d) = χ a b c d := by
  constructor
  · intro h a b c d
    have h' := congrArg (fun f : A → A → A → A → R => f a b c d) h
    simpa [twistedCyclicRotateThree_four] using h'
  · intro h
    funext a
    funext b
    funext c
    funext d
    simpa [twistedCyclicRotateThree_four] using h a b c d

section FiniteMatrixKMS

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ

noncomputable def qubitWeight : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(2 / 3 : ℂ), 0; 0, 1 / 3]

def qubitE12 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

def qubitE21 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

/-- The two off-diagonal matrix units do not commute in `M₂(ℂ)`. -/
theorem qubitMatrixUnits_do_not_commute : qubitE12 * qubitE21 ≠ qubitE21 * qubitE12 := by
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [qubitE12, qubitE21, Matrix.mul_apply, Fin.sum_univ_two] at h00

noncomputable def qubitWeightUnit :
    (Matrix (Fin 2) (Fin 2) ℂ)ˣ where
  val := qubitWeight
  inv := !![(3 / 2 : ℂ), 0; 0, 3]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitWeight, Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [qubitWeight, Matrix.mul_apply, Fin.sum_univ_two]

/-- The linear functional obtained by weighting the native matrix trace by an
invertible matrix. -/
def densityTrace (ρ : Mat) : Mat →ₗ[ℂ] ℂ :=
  (Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ ρ)

/-- The inner modular automorphism associated with an invertible matrix. -/
noncomputable def densityModularAutomorphism (ρ : Matˣ) : Mat →+* Mat := by
  have h₁ : (↑(ρ⁻¹) : Mat) * (↑ρ : Mat) = 1 := by
    exact Units.inv_mul ρ
  have h₂ : (↑ρ : Mat) * (↑(ρ⁻¹) : Mat) = 1 := by
    exact Units.mul_inv ρ
  exact InfoGeometry.NCG.KMS.innerModularShiftRingHom
    (↑(ρ⁻¹) : Mat) (↑ρ : Mat) h₁ h₂

/-- The diagonal qubit weight has total mass one. -/
theorem qubitWeight_trace_eq_one : Matrix.trace qubitWeight = 1 := by
  norm_num [qubitWeight, Matrix.trace, Fin.sum_univ_two]

/-- The normalized qubit functional takes the value one on the identity. -/
theorem qubitWeight_densityTrace_one :
    densityTrace qubitWeight (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  simp [densityTrace, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Matrix.traceLinearMap_apply, qubitWeight_trace_eq_one]

/-- The normalized diagonal qubit weight is positive semidefinite. -/
theorem qubitWeight_posSemidef : Matrix.PosSemidef qubitWeight := by
  have hdiag : qubitWeight = Matrix.diagonal
      (fun i : Fin 2 => if i = 0 then (2 / 3 : ℂ) else 1 / 3) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [qubitWeight, Matrix.diagonal]
  rw [hdiag, Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> rw [Complex.nonneg_iff] <;> norm_num

/-- Weighting the matrix trace by the normalized qubit density is positive on
star squares. -/
theorem qubitWeight_densityTrace_positive (X : Matrix (Fin 2) (Fin 2) ℂ) :
    0 ≤ densityTrace qubitWeight (star X * X) := by
  have hgram := qubitWeight_posSemidef.mul_mul_conjTranspose_same X
  have htrace : Matrix.trace (qubitWeight * star X * X) =
      Matrix.trace (X * qubitWeight * star X) := by
    calc
      Matrix.trace (qubitWeight * star X * X) =
          Matrix.trace (X * (qubitWeight * star X)) :=
            Matrix.trace_mul_comm (qubitWeight * star X) X
      _ = Matrix.trace (X * qubitWeight * star X) := by simp [mul_assoc]
  rw [densityTrace, LinearMap.comp_apply, LinearMap.mulLeft_apply,
    Matrix.traceLinearMap_apply, ← mul_assoc, htrace]
  exact hgram.trace_nonneg

/-- The normalized qubit functional is nonnegative on every positive
semidefinite matrix. -/
theorem qubitWeight_densityTrace_nonneg (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hA : Matrix.PosSemidef A) : 0 ≤ densityTrace qubitWeight A := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact qubitWeight_densityTrace_positive X

/-- The ordinary degree-zero Hochschild boundary of the normalized diagonal
qubit functional is nonzero on the two off-diagonal matrix units. -/
theorem qubitWeight_ordinaryHochschildB0_ne_zero :
    hochschild_b0 (densityTrace qubitWeight) qubitE12 qubitE21 = (1 / 3 : ℂ) := by
  norm_num [hochschild_b0, densityTrace, qubitWeight, qubitE12, qubitE21,
    Matrix.mul_apply, Matrix.trace, Fin.sum_univ_two]

/-- The qubit modular automorphism scales the upper matrix unit by the ratio
of the two diagonal weights. -/
theorem qubitWeight_modular_E12 :
    densityModularAutomorphism qubitWeightUnit qubitE12 =
      (1 / 2 : ℂ) • qubitE12 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [densityModularAutomorphism, qubitWeightUnit, qubitWeight,
      qubitE12, InfoGeometry.NCG.KMS.innerModularShiftRingHom,
      InfoGeometry.NCG.KMS.innerModularShift, Matrix.mul_apply,
      Matrix.vecMul_eq_sum, Fin.sum_univ_two]

/-- The qubit modular automorphism scales the lower matrix unit by the inverse
ratio of the two diagonal weights. -/
theorem qubitWeight_modular_E21 :
    densityModularAutomorphism qubitWeightUnit qubitE21 =
      (2 : ℂ) • qubitE21 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [densityModularAutomorphism, qubitWeightUnit, qubitWeight,
      qubitE21, InfoGeometry.NCG.KMS.innerModularShiftRingHom,
      InfoGeometry.NCG.KMS.innerModularShift, Matrix.mul_apply,
      Matrix.vecMul_eq_sum, Fin.sum_univ_two]

/-- In the matrix-unit basis, the qubit modular automorphism fixes the
diagonal entries and scales the two off-diagonal entries reciprocally. -/
theorem qubitWeight_modular_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    densityModularAutomorphism qubitWeightUnit X =
      !![X 0 0, (1 / 2 : ℂ) * X 0 1;
        (2 : ℂ) * X 1 0, X 1 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [densityModularAutomorphism, qubitWeightUnit, qubitWeight,
      InfoGeometry.NCG.KMS.innerModularShiftRingHom,
      InfoGeometry.NCG.KMS.innerModularShift, Matrix.mul_apply,
      Matrix.vecMul_eq_sum, Fin.sum_univ_two]
  <;> ring

/-- The fixed matrices of the qubit modular automorphism are exactly the
diagonal matrices. -/
theorem qubitWeight_modular_fixed_iff_diagonal
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    densityModularAutomorphism qubitWeightUnit X = X ↔
      X 0 1 = 0 ∧ X 1 0 = 0 := by
  rw [qubitWeight_modular_apply]
  constructor
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 1) h
    have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 0) h
    constructor
    · have h01' : (1 / 2 : ℂ) * X 0 1 = X 0 1 := by simpa using h01
      have hmul : ((1 / 2 : ℂ) - 1) * X 0 1 = 0 := by linear_combination h01'
      have hc : (1 / 2 : ℂ) - 1 ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hmul).resolve_left hc
    · have h10' : (2 : ℂ) * X 1 0 = X 1 0 := by simpa using h10
      have hmul : ((2 : ℂ) - 1) * X 1 0 = 0 := by linear_combination h10'
      have hc : (2 : ℂ) - 1 ≠ 0 := by norm_num
      exact (mul_eq_zero.mp hmul).resolve_left hc
  · rintro ⟨h01, h10⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [h01, h10]

/-- The matrix functional satisfies the modular trace identity for the explicitly
constructed inner modular automorphism. -/
theorem densityTrace_kms (ρ : Matˣ) (a b : Mat) :
    densityTrace (↑ρ : Mat) (a * b) =
      densityTrace (↑ρ : Mat) (densityModularAutomorphism ρ b * a) := by
  have h₁ : (↑(ρ⁻¹) : Mat) * (↑ρ : Mat) = 1 := by
    exact Units.inv_mul ρ
  have h₂ : (↑ρ : Mat) * (↑(ρ⁻¹) : Mat) = 1 := by
    exact Units.mul_inv ρ
  have h := InfoGeometry.NCG.KMS.kms_condition
    (↑ρ : Mat) (↑(ρ⁻¹) : Mat) a
    ((↑(ρ⁻¹) : Mat) * b * (↑ρ : Mat)) h₂ h₁
  have hshift : InfoGeometry.NCG.KMS.innerModularShift
      (↑ρ : Mat) (↑(ρ⁻¹) : Mat)
      ((↑(ρ⁻¹) : Mat) * b * (↑ρ : Mat)) = b := by
    dsimp [InfoGeometry.NCG.KMS.innerModularShift]
    calc
      (↑ρ : Mat) * ((↑(ρ⁻¹) : Mat) * b * (↑ρ : Mat)) * ↑(ρ⁻¹) =
          ((↑ρ : Mat) * ↑(ρ⁻¹)) * b * ((↑ρ : Mat) * ↑(ρ⁻¹)) := by
            simp only [mul_assoc]
      _ = b := by simp
  rw [hshift] at h
  simpa [densityTrace, densityModularAutomorphism,
    InfoGeometry.NCG.KMS.stateOf,
    InfoGeometry.NCG.KMS.innerModularShift,
    InfoGeometry.NCG.KMS.innerModularShiftRingHom,
    LinearMap.comp_apply, LinearMap.mulLeft_apply] using h

/-- The finite matrix KMS functional is invariant under its modular
automorphism. -/
theorem densityTrace_modular_invariant (ρ : Matˣ) (a : Mat) :
    densityTrace (↑ρ : Mat) (densityModularAutomorphism ρ a) =
      densityTrace (↑ρ : Mat) a := by
  simpa using (densityTrace_kms ρ 1 a).symm

/-- The restriction of the finite-matrix KMS functional to the fixed algebra
of its modular automorphism is tracial. -/
theorem densityTrace_centralizer_cyclic (ρ : Matˣ) (a b : Mat)
    (hb : densityModularAutomorphism ρ b = b) :
    densityTrace (↑ρ : Mat) (a * b) = densityTrace (↑ρ : Mat) (b * a) := by
  rw [densityTrace_kms ρ a b, hb]

/-- The constructed finite matrix KMS functional is a degree-zero cocycle for
the corresponding twisted Hochschild boundary. -/
theorem densityTrace_twistedHochschildB0_eq_zero (ρ : Matˣ) (a b : Mat) :
    twistedHochschildB0 (densityModularAutomorphism ρ)
      (densityTrace (↑ρ : Mat)) a b = 0 := by
  simp only [twistedHochschildB0]
  rw [densityTrace_kms]
  exact sub_self _

/-- The inner derivation generated by the same matrix that defines the
finite-dimensional modular trace. -/
def densityInnerDerivation (ρ : Mat) (x : Mat) : Mat := ρ * x - x * ρ

/-- The degree-one cochain obtained by pairing the first argument with the
inner derivative of the second. -/
def densityTraceOneCochain (ρ : Matˣ) (a b : Mat) : ℂ :=
  densityTrace (↑ρ : Mat) (a * densityInnerDerivation (↑ρ : Mat) b)

theorem densityInnerDerivation_mul (ρ : Mat) (a b : Mat) :
    densityInnerDerivation ρ (a * b) =
      densityInnerDerivation ρ a * b + a * densityInnerDerivation ρ b := by
  simp [densityInnerDerivation, sub_mul, mul_sub, mul_assoc]

theorem densityInnerDerivation_commutes_modular (ρ : Matˣ) (a : Mat) :
    densityInnerDerivation (↑ρ : Mat)
        (densityModularAutomorphism ρ a) =
      densityModularAutomorphism ρ (densityInnerDerivation (↑ρ : Mat) a) := by
  have hr : (↑ρ : Mat) * (↑(ρ⁻¹) : Mat) = 1 := Units.mul_inv ρ
  have hl : (↑(ρ⁻¹) : Mat) * (↑ρ : Mat) = 1 := Units.inv_mul ρ
  change (↑ρ : Mat) * ((↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat)) -
      (↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat) * (↑ρ : Mat) =
    (↑(ρ⁻¹) : Mat) * ((↑ρ : Mat) * a - a * (↑ρ : Mat)) * (↑ρ : Mat)
  calc
    (↑ρ : Mat) * ((↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat)) -
        (↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat) * (↑ρ : Mat) =
      ((↑ρ : Mat) * (↑(ρ⁻¹) : Mat)) * a * (↑ρ : Mat) -
        (↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat) * (↑ρ : Mat) := by
      noncomm_ring
    _ = a * (↑ρ : Mat) - (↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat) * (↑ρ : Mat) := by
      rw [hr]; noncomm_ring
    _ = (↑(ρ⁻¹) : Mat) * (↑ρ : Mat) * a * (↑ρ : Mat) -
        (↑(ρ⁻¹) : Mat) * a * (↑ρ : Mat) * (↑ρ : Mat) := by
      rw [hl]; noncomm_ring
    _ = (↑(ρ⁻¹) : Mat) * ((↑ρ : Mat) * a - a * (↑ρ : Mat)) * (↑ρ : Mat) := by
      rw [mul_sub]; noncomm_ring

theorem densityTrace_innerDerivation_eq_zero (ρ : Matˣ) (a : Mat) :
    densityTrace (↑ρ : Mat) (densityInnerDerivation (↑ρ : Mat) a) = 0 := by
  change Matrix.trace ((↑ρ : Mat) * densityInnerDerivation (↑ρ : Mat) a) = 0
  simp only [densityInnerDerivation, Matrix.mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_mul_comm (↑ρ : Mat) ((↑ρ : Mat) * a)]
  simp [mul_assoc]

/-- The explicit inner-derivation cochain is a cocycle for the degree-one
modular Hochschild boundary. -/
theorem densityTraceOneCochain_twistedHochschildB1_eq_zero
    (ρ : Matˣ) (a b c : Mat) :
    twistedHochschildB1 (densityModularAutomorphism ρ)
      (densityTraceOneCochain ρ) a b c = 0 := by
  have hLeib := densityInnerDerivation_mul (↑ρ : Mat) b c
  change densityTrace (↑ρ : Mat) ((a * b) * densityInnerDerivation (↑ρ : Mat) c) -
      densityTrace (↑ρ : Mat) (a * densityInnerDerivation (↑ρ : Mat) (b * c)) +
      densityTrace (↑ρ : Mat)
        ((densityModularAutomorphism ρ c * a) * densityInnerDerivation (↑ρ : Mat) b) = 0
  rw [hLeib, mul_add, map_add]
  have hKMS := densityTrace_kms ρ
    (a * densityInnerDerivation (↑ρ : Mat) b) c
  simp only [mul_assoc] at hKMS ⊢
  rw [hKMS]
  simp [sub_eq_add_neg, add_comm]

/-- The explicit degree-one cochain satisfies the twisted cyclic relation. -/
theorem densityTraceOneCochain_twisted_cyclic
    (ρ : Matˣ) (a b : Mat) :
    densityTraceOneCochain ρ a b =
      -densityTraceOneCochain ρ (densityModularAutomorphism ρ b) a := by
  have hLeib := densityInnerDerivation_mul (↑ρ : Mat) a b
  have hzero := densityTrace_innerDerivation_eq_zero ρ (a * b)
  rw [hLeib] at hzero
  rw [map_add] at hzero
  rw [densityTrace_kms ρ (densityInnerDerivation (↑ρ : Mat) a) b] at hzero
  change densityTrace (↑ρ : Mat) (a * densityInnerDerivation (↑ρ : Mat) b) =
    -densityTrace (↑ρ : Mat)
      (densityModularAutomorphism ρ b * densityInnerDerivation (↑ρ : Mat) a)
  rw [add_comm] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

/-- The concrete matrix cochain is invariant under simultaneous modular
transport of its two arguments. -/
theorem densityTraceOneCochain_modularInvariant
    (ρ : Matˣ) (a b : Mat) :
    densityTraceOneCochain ρ
        (densityModularAutomorphism ρ a)
        (densityModularAutomorphism ρ b) =
      densityTraceOneCochain ρ a b := by
  change densityTrace (↑ρ : Mat)
      (densityModularAutomorphism ρ a *
        densityInnerDerivation (↑ρ : Mat) (densityModularAutomorphism ρ b)) =
    densityTrace (↑ρ : Mat) (a * densityInnerDerivation (↑ρ : Mat) b)
  rw [densityInnerDerivation_commutes_modular]
  rw [← (densityModularAutomorphism ρ).map_mul a
    (densityInnerDerivation (↑ρ : Mat) b)]
  have hone := densityTrace_kms ρ (1 : Mat) (a * densityInnerDerivation (↑ρ : Mat) b)
  simpa [densityModularAutomorphism] using hone.symm

end FiniteMatrixKMS


end InfoGeometry.Physics
