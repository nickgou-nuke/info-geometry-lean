/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

namespace InfoGeometry.Algebraic.OrthosymplecticSuperFactorizationBridge

/-!
# Orthosymplectic Super-Factorization & Bosonic Trivialization (Drissi–Saidi 2023)

Purely algebraic formalization over `[Ring A] [StarRing A]` of the Drissi–Saidi
(`Nucl. Phys. B 989, 2023, 116128`) orthosymplectic super-Hamiltonian factorization:
1. Biquadratic mixed-term separation (Eqs. 5.55–5.56): `{f * x, g * y}` separates into
   a fermionic anticommutator times bosonic product and a fermionic product times bosonic commutator.
2. Quadratic super-factorization (Eq. 5.60):
   `hf q Z = q * Z * star q` (fermionic block with Krein symmetry `Z² = 1`, `Z⋆ = Z`) and
   `hb q = star q * q` (bosonic block).
3. Polar factorization & topological dichotomy (Eqs. 6.18–6.19):
   For `q = V * Dhalf` with isometric `V` (`star V * V = 1`) and self-adjoint `Dhalf`
   (`star Dhalf = Dhalf`, `D = Dhalf * Dhalf`), the phase/isometry `V` cancels identically
   in the bosonic sector (`hb (V * Dhalf) = D`), while surviving in the fermionic sector
   (`hf (V * Dhalf) Z = V * (Dhalf * Z * Dhalf) * star V`).
4. Krein-projector specialization `Z = 2 * P - 1` and non-vacuous `2 × 2` witness.
-/

section SuperOscillatorSeparation

variable {A : Type*} [Ring A]

/-- **Biquadratic Mixed-Term Separation (Drissi–Saidi Eqs. 5.55–5.56):**
In any associative ring, whenever bosonic generators `x, y` commute with fermionic generators
`f, g` (`x * g = g * x` and `y * f = f * y`), the anticommutator `(f * x) * (g * y) + (g * y) * (f * x)`
splits cleanly into the fermionic anticommutator `(f * g + g * f) * (x * y)` plus the bosonic
commutator `g * f * (y * x - x * y)`, with no residual mixed quartic obstruction. -/
theorem biquadratic_anticommutator_separation
    (f g x y : A)
    (hxg : x * g = g * x)
    (hyf : y * f = f * y) :
    (f * x) * (g * y) + (g * y) * (f * x) =
      (f * g + g * f) * (x * y) + g * f * (y * x - x * y) := by
  calc
    (f * x) * (g * y) + (g * y) * (f * x)
        = f * (x * g) * y + g * (y * f) * x := by noncomm_ring
    _ = f * (g * x) * y + g * (f * y) * x := by rw [hxg, hyf]
    _ = (f * g + g * f) * (x * y) + g * f * (y * x - x * y) := by noncomm_ring

end SuperOscillatorSeparation

section OrthosymplecticFactorization

variable {A : Type*} [Ring A] [StarRing A]

/-- Fermionic quadratic Hamiltonian block `h_f(q, Z) = q * Z * q⋆` (Eq. 5.60). -/
def hf (q Z : A) : A := q * Z * star q

/-- Bosonic quadratic Hamiltonian block `h_b(q) = q⋆ * q` (Eq. 5.60). -/
def hb (q : A) : A := star q * q

/-- `hf q Z` is self-adjoint whenever `Z` is self-adjoint (`star Z = Z`). -/
theorem hf_selfadjoint (q Z : A) (hZ_sa : star Z = Z) :
    star (hf q Z) = hf q Z := by
  unfold hf
  simp only [star_mul, star_star, hZ_sa, mul_assoc]

/-- `hb q` is always self-adjoint. -/
theorem hb_selfadjoint (q : A) :
    star (hb q) = hb q := by
  unfold hb
  simp only [star_mul, star_star]

/-- Squared fermionic Hamiltonian factors through the bosonic Hamiltonian `hb q`:
`(hf q Z)^2 = q * Z * (hb q) * Z * q⋆`. -/
theorem hf_sq_eq (q Z : A) :
    hf q Z * hf q Z = q * Z * hb q * Z * star q := by
  unfold hf hb
  noncomm_ring

/-- Right multiplication by a unitary `u` commuting with `Z` leaves `hf q Z` invariant
while conjugating `hb q`. -/
theorem hf_right_unitary_invariant
    (q Z u : A)
    (hu_coiso : u * star u = 1)
    (hZu : Z * u = u * Z) :
    hf (q * u) Z = hf q Z := by
  unfold hf
  calc
    (q * u) * Z * star (q * u)
        = q * (u * Z) * (star u * star q) := by simp only [star_mul, mul_assoc]
    _ = q * (Z * u) * (star u * star q) := by rw [← hZu]
    _ = q * Z * (u * star u) * star q := by noncomm_ring
    _ = q * Z * 1 * star q := by rw [hu_coiso]
    _ = q * Z * star q := by noncomm_ring

/-- Right multiplication by any element `u` conjugates `hb q` to `u⋆ * hb q * u`. -/
theorem hb_right_conj (q u : A) :
    hb (q * u) = star u * hb q * u := by
  unfold hb
  simp only [star_mul, mul_assoc]

/-- **Bosonic Topological Trivialization under Polar Factorization (Drissi–Saidi Eqs. 6.18–6.19):**
If `q = V * Dhalf` where `V` is an isometry (`star V * V = 1`) and `Dhalf` is self-adjoint
(`star Dhalf = Dhalf`), then `V` cancels identically from `hb`:
`hb (V * Dhalf) = Dhalf * Dhalf`. -/
theorem hb_polar_trivial
    (V Dhalf : A)
    (hV_iso : star V * V = 1)
    (hDhalf_sa : star Dhalf = Dhalf) :
    hb (V * Dhalf) = Dhalf * Dhalf := by
  unfold hb
  calc
    star (V * Dhalf) * (V * Dhalf)
        = (star Dhalf * star V) * (V * Dhalf) := by simp only [star_mul]
    _ = Dhalf * (star V * V) * Dhalf := by rw [hDhalf_sa]; noncomm_ring
    _ = Dhalf * 1 * Dhalf := by rw [hV_iso]
    _ = Dhalf * Dhalf := by noncomm_ring

/-- **Fermionic Phase Survival under Polar Factorization (Drissi–Saidi Eqs. 6.18–6.19):**
Under the same polar decomposition `q = V * Dhalf`, the isometric phase `V` survives in `hf`:
`hf (V * Dhalf) Z = V * (Dhalf * Z * Dhalf) * star V`. -/
theorem hf_polar_nontrivial
    (V Dhalf Z : A)
    (hDhalf_sa : star Dhalf = Dhalf) :
    hf (V * Dhalf) Z = V * (Dhalf * Z * Dhalf) * star V := by
  unfold hf
  calc
    (V * Dhalf) * Z * star (V * Dhalf)
        = V * Dhalf * Z * (star Dhalf * star V) := by simp only [star_mul, mul_assoc]
    _ = V * (Dhalf * Z * Dhalf) * star V := by rw [hDhalf_sa]; noncomm_ring

/-- When `V` is unitary (`star V * V = 1` and `V * star V = 1`), the squared fermionic block
is unitarily conjugate to `(Dhalf * Z * Dhalf)^2`. -/
theorem hf_polar_sq_conjugate
    (V Dhalf Z : A)
    (hV_iso : star V * V = 1)
    (hDhalf_sa : star Dhalf = Dhalf) :
    hf (V * Dhalf) Z * hf (V * Dhalf) Z =
      V * ((Dhalf * Z * Dhalf) * (Dhalf * Z * Dhalf)) * star V := by
  rw [hf_polar_nontrivial V Dhalf Z hDhalf_sa]
  calc
    (V * (Dhalf * Z * Dhalf) * star V) * (V * (Dhalf * Z * Dhalf) * star V)
        = V * (Dhalf * Z * Dhalf) * (star V * V) * (Dhalf * Z * Dhalf) * star V := by
          noncomm_ring
    _ = V * (Dhalf * Z * Dhalf) * 1 * (Dhalf * Z * Dhalf) * star V := by rw [hV_iso]
    _ = V * ((Dhalf * Z * Dhalf) * (Dhalf * Z * Dhalf)) * star V := by noncomm_ring

/-- Unitary `q` (`star q * q = 1` and `q * star q = 1`) completely trivializes `hb q = 1`
while preserving the involutive Krein signature `(hf q Z)^2 = 1` whenever `Z^2 = 1`. -/
theorem unitary_hb_trivial_and_hf_involution
    (q Z : A)
    (hq_iso : star q * q = 1)
    (hq_coiso : q * star q = 1)
    (hZ_sq : Z * Z = 1) :
    hb q = 1 ∧ hf q Z * hf q Z = 1 := by
  refine ⟨hq_iso, ?_⟩
  rw [hf_sq_eq, hb, hq_iso]
  calc
    q * Z * 1 * Z * star q = q * (Z * Z) * star q := by noncomm_ring
    _ = q * 1 * star q := by rw [hZ_sq]
    _ = q * star q := by noncomm_ring
    _ = 1 := hq_coiso

/-- **Krein-Projector Specialization (`Z = 2 * P - 1`):**
Any self-adjoint idempotent `P` (`P * P = P`, `star P = P`) induces a Krein fundamental
symmetry `Z_P = 2 * P - 1` satisfying `Z_P^2 = 1` and `star Z_P = Z_P`, so `hf q (2 * P - 1)`
is self-adjoint and unitaries preserve its involutive square. -/
theorem kreinSymmetry_of_proj
    (P : A)
    (hP_idem : P * P = P)
    (hP_sa : star P = P) :
    (2 * P - 1) * (2 * P - 1) = 1 ∧ star (2 * P - 1) = (2 * P - 1) := by
  constructor
  · calc
      (2 * P - 1) * (2 * P - 1) = 4 * (P * P) - 4 * P + 1 := by noncomm_ring
      _ = 4 * P - 4 * P + 1 := by rw [hP_idem]
      _ = 1 := by noncomm_ring
  · simp only [star_sub, star_mul, star_ofNat, star_one, hP_sa]
    noncomm_ring

end OrthosymplecticFactorization

section NonVacuousWitness

open Matrix

/-- Concrete `2 × 2` Krein symmetry `Z = σ_z = !![1, 0; 0, -1]`. -/
def matZ2 : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

/-- Concrete `2 × 2` swap isometry/unitary `V = σ_x = !![0, 1; 1, 0]`. -/
def matVSwap : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

/-- Non-commutativity witness: `matZ2 * matVSwap ≠ matVSwap * matZ2` (in fact they anticommute). -/
theorem matZ2_matVSwap_noncomm : matZ2 * matVSwap ≠ matVSwap * matZ2 := by
  intro h
  have h01 := congrArg (fun m => m 0 1) h
  norm_num [matZ2, matVSwap, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Non-vacuous witness: `matZ2` is a self-adjoint involution, `matVSwap` is unitary,
`hb matVSwap = 1` (trivial bosonic block), yet `hf matVSwap matZ2 = -matZ2 ≠ matZ2`
(nontrivial fermionic sign flip). -/
theorem mat2_bosonic_trivial_fermionic_nontrivial :
    matZ2 * matZ2 = 1 ∧
      star matZ2 = matZ2 ∧
      hb matVSwap = 1 ∧
      hf matVSwap matZ2 = -matZ2 ∧
      hf matVSwap matZ2 ≠ matZ2 := by
  have hZ2 : matZ2 * matZ2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matZ2, Matrix.mul_apply, Fin.sum_univ_two]
  have hZsa : star matZ2 = matZ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matZ2]
  have hhb : hb matVSwap = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hb, matVSwap, Matrix.mul_apply, Fin.sum_univ_two]
  have hhf : hf matVSwap matZ2 = -matZ2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hf, matVSwap, matZ2, Matrix.mul_apply, Fin.sum_univ_two]
  have hne : hf matVSwap matZ2 ≠ matZ2 := by
    intro h
    rw [hhf] at h
    have h00 := congrArg (fun m => m 0 0) h
    norm_num [matZ2] at h00
  exact ⟨hZ2, hZsa, hhb, hhf, hne⟩

end NonVacuousWitness

end InfoGeometry.Algebraic.OrthosymplecticSuperFactorizationBridge
