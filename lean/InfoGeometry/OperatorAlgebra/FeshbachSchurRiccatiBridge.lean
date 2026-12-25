/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Feshbach Schur-Elimination and Noncommutative Graph-Evolution Riccati Equation

This module formalizes Section 5 of the Scattering–Krein–Modular dossier:

1. **Noncommutative feedback elimination**:
   `(1 - a * b)⁻¹ * a = a * (1 - b * a)⁻¹` and
   `(1 - a * b)⁻¹ = 1 + a * (1 - b * a)⁻¹ * b` over any unital ring.
2. **Feshbach effective Hamiltonian & Schur inverse**:
   For `H = [[a, b], [c, d]]`, `F = a - b d⁻¹ c`, `blockSchurInv b c d⁻¹ F⁻¹`
   is the exact two-sided inverse of `blockH a b c d`, and compressing to
   the `P = diag(1, 0)` sector satisfies `P H⁻¹ P = [[F⁻¹, 0], [0, 0]]`,
   with immediate specialization to `(H - z)⁻¹` at spectral parameter `z`.
3. **Graph-evolution Riccati equation**:
   For an invariant graph `Y(s) = X(s) * Z(s)` solving the linear system
   `Z' = A Z + B Y`, `Y' = C Z + D Y` in any noncommutative `NormedAlgebra ℝ E`,
   differentiation at an invertible point `Z t * Zinv = 1` yields
   `X'(t) = C + D * X(t) - X(t) * A - X(t) * B * X(t)`.

The Schur statements are algebraic identities for `2 × 2` matrices over a
unital ring, under the displayed inverse equations. The Riccati statement is a
conditional derivative identity in a real normed algebra. This file does not
construct unbounded Hamiltonians, operator domains, limiting-absorption
resolvents, analytic continuation, or resonance poles.
-/

namespace InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge

open Matrix

/-! ### 1. Noncommutative feedback elimination -/

section Feedback

variable {A : Type*} [Ring A]

/-- Noncommutative push-through identity: `(1 - a * b)⁻¹ * a = a * (1 - b * a)⁻¹`. -/
theorem feedback_push_through {a b u v : A}
    (huL : u * (1 - a * b) = 1) (hvR : (1 - b * a) * v = 1) :
    u * a = a * v := by
  have hinter : (1 - a * b) * a = a * (1 - b * a) := by noncomm_ring
  calc
    u * a = u * (a * ((1 - b * a) * v)) := by rw [hvR, mul_one]
    _ = u * ((a * (1 - b * a)) * v) := by noncomm_ring
    _ = u * (((1 - a * b) * a) * v) := by rw [← hinter]
    _ = (u * (1 - a * b)) * (a * v) := by noncomm_ring
    _ = a * v := by rw [huL, one_mul]

/-- Noncommutative Woodbury / Redheffer feedback formula:
`(1 - a * b)⁻¹ = 1 + a * (1 - b * a)⁻¹ * b`. -/
theorem feedback_woodbury {a b u v : A}
    (huL : u * (1 - a * b) = 1) (hvR : (1 - b * a) * v = 1) :
    u = 1 + a * v * b := by
  have hprod : (1 - a * b) * (1 + a * v * b) = 1 := by
    calc
      (1 - a * b) * (1 + a * v * b)
          = 1 - a * b + a * ((1 - b * a) * v) * b := by noncomm_ring
      _ = 1 - a * b + a * 1 * b := by rw [hvR]
      _ = 1 := by noncomm_ring
  calc
    u = u * 1 := (mul_one u).symm
    _ = u * ((1 - a * b) * (1 + a * v * b)) := by rw [hprod]
    _ = (u * (1 - a * b)) * (1 + a * v * b) := (mul_assoc _ _ _).symm
    _ = 1 + a * v * b := by rw [huL, one_mul]

/-! ### 2. Feshbach Schur-elimination effective Hamiltonian -/

/-- `2 × 2` block Hamiltonian `H = [[a, b], [c, d]]`. -/
def blockH (a b c d : A) : Matrix (Fin 2) (Fin 2) A := ![![a, b], ![c, d]]

/-- Feshbach effective operator `F = a - b d⁻¹ c`. -/
def feshbachSchur (a b c dInv : A) : A := a - b * dInv * c

/-- Explicit Schur-complement inverse of `blockH a b c d`. -/
def blockSchurInv (b c dInv fInv : A) : Matrix (Fin 2) (Fin 2) A :=
  ![![fInv, -(fInv * b * dInv)], ![-(dInv * c * fInv), dInv + dInv * c * fInv * b * dInv]]

/-- Sector projection `P = diag(1, 0)`. -/
def sectorProj0 : Matrix (Fin 2) (Fin 2) A := ![![1, 0], ![0, 0]]

/--
The energy-shifted block `E I - H` for
`H = [[a, b], [c, d]]`.  Here `e : A` is the image of the scalar energy in
the coefficient algebra; for the usual operator-theoretic interpretation it
is central.  The ring identity below does not need centrality.
-/
def energyResolvent (e a b c d : A) : Matrix (Fin 2) (Fin 2) A :=
  blockH (e - a) (-b) (-c) (e - d)

/-- The `P`-sector Feshbach operator for the energy-shifted block. -/
def energyFeshbach (e a b c dInv : A) : A := e - a - b * dInv * c

omit [Ring A] in
private lemma mat2_eq_iff (M N : Matrix (Fin 2) (Fin 2) A) :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  refine ⟨fun h => h ▸ ⟨rfl, rfl, rfl, rfl⟩, fun ⟨h00, h01, h10, h11⟩ => ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

theorem blockH_mul_blockSchurInv {a b c d dInv fInv : A}
    (hdR : d * dInv = 1) (hfR : feshbachSchur a b c dInv * fInv = 1) :
    blockH a b c d * blockSchurInv b c dInv fInv = 1 := by
  dsimp [feshbachSchur] at hfR
  have h := Matrix.two_mul_expl (blockH a b c d) (blockSchurInv b c dInv fInv)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]
    simp [blockH, blockSchurInv]
    calc
      _ = (a - b * dInv * c) * fInv := by noncomm_ring
      _ = 1 := hfR
  · rw [h.2.1]
    simp [blockH, blockSchurInv]
    calc
      _ = -((a - b * dInv * c) * fInv) * (b * dInv) + b * dInv := by noncomm_ring
      _ = -1 * (b * dInv) + b * dInv := by rw [hfR]
      _ = 0 := by noncomm_ring
  · rw [h.2.2.1]
    simp [blockH, blockSchurInv]
    calc
      _ = c * fInv - (d * dInv) * (c * fInv) := by noncomm_ring
      _ = c * fInv - 1 * (c * fInv) := by rw [hdR]
      _ = 0 := by noncomm_ring
  · rw [h.2.2.2]
    simp [blockH, blockSchurInv]
    calc
      _ = -(c * fInv * b * dInv) + d * dInv + (d * dInv) * (c * fInv * b * dInv) := by
            noncomm_ring
      _ = -(c * fInv * b * dInv) + 1 + 1 * (c * fInv * b * dInv) := by rw [hdR]
      _ = 1 := by noncomm_ring

theorem blockSchurInv_mul_blockH {a b c d dInv fInv : A}
    (hdL : dInv * d = 1) (hfL : fInv * feshbachSchur a b c dInv = 1) :
    blockSchurInv b c dInv fInv * blockH a b c d = 1 := by
  dsimp [feshbachSchur] at hfL
  have h := Matrix.two_mul_expl (blockSchurInv b c dInv fInv) (blockH a b c d)
  rw [mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h.1]
    simp [blockH, blockSchurInv]
    calc
      _ = fInv * (a - b * dInv * c) := by noncomm_ring
      _ = 1 := hfL
  · rw [h.2.1]
    simp [blockH, blockSchurInv]
    calc
      _ = fInv * b - fInv * b * (dInv * d) := by noncomm_ring
      _ = fInv * b - fInv * b * 1 := by rw [hdL]
      _ = 0 := by noncomm_ring
  · rw [h.2.2.1]
    simp [blockH, blockSchurInv]
    calc
      _ = -(dInv * c) * (fInv * (a - b * dInv * c)) + dInv * c := by noncomm_ring
      _ = -(dInv * c) * 1 + dInv * c := by rw [hfL]
      _ = 0 := by noncomm_ring
  · rw [h.2.2.2]
    simp [blockH, blockSchurInv]
    calc
      _ = -(dInv * c * fInv * b) + dInv * d + (dInv * c * fInv * b) * (dInv * d) := by
            noncomm_ring
      _ = -(dInv * c * fInv * b) + 1 + (dInv * c * fInv * b) * 1 := by rw [hdL]
      _ = 1 := by noncomm_ring

/-- Feshbach compression identity: `P H⁻¹ P = [[F⁻¹, 0], [0, 0]]`. -/
theorem sectorProj0_mul_blockSchurInv_mul_sectorProj0 (b c dInv fInv : A) :
    (sectorProj0 : Matrix (Fin 2) (Fin 2) A) * blockSchurInv b c dInv fInv * sectorProj0 =
      ![![fInv, 0], ![0, 0]] := by
  have h1 := Matrix.two_mul_expl
    ((sectorProj0 : Matrix (Fin 2) (Fin 2) A) * blockSchurInv b c dInv fInv) sectorProj0
  have h0 := Matrix.two_mul_expl
    (sectorProj0 : Matrix (Fin 2) (Fin 2) A) (blockSchurInv b c dInv fInv)
  refine (mat2_eq_iff
    ((sectorProj0 : Matrix (Fin 2) (Fin 2) A) * blockSchurInv b c dInv fInv * sectorProj0)
    (![![fInv, 0], ![0, 0]] : Matrix (Fin 2) (Fin 2) A)).mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [h1.1, h0.1, h0.2.1]; simp [sectorProj0, blockSchurInv]
  · rw [h1.2.1, h0.1, h0.2.1]; simp [sectorProj0]
  · rw [h1.2.2.1, h0.2.2.1, h0.2.2.2]; simp [sectorProj0]
  · rw [h1.2.2.2, h0.2.2.1, h0.2.2.2]; simp [sectorProj0]

/-- Shifted resolvent Feshbach compression at spectral parameter `z`:
`P (H - z)⁻¹ P = [[(a - z - b (d - z)⁻¹ c)⁻¹, 0], [0, 0]]`. -/
theorem feshbach_resolvent_compression {a b c d z dInv fInv : A}
    (hdR : (d - z) * dInv = 1) (hdL : dInv * (d - z) = 1)
    (hfR : feshbachSchur (a - z) b c dInv * fInv = 1)
    (hfL : fInv * feshbachSchur (a - z) b c dInv = 1) :
    blockH (a - z) b c (d - z) * blockSchurInv b c dInv fInv = 1 ∧
      blockSchurInv b c dInv fInv * blockH (a - z) b c (d - z) = 1 ∧
      (sectorProj0 : Matrix (Fin 2) (Fin 2) A) * blockSchurInv b c dInv fInv * sectorProj0 =
        ![![fInv, 0], ![0, 0]] :=
  ⟨blockH_mul_blockSchurInv hdR hfR, blockSchurInv_mul_blockH hdL hfL,
    sectorProj0_mul_blockSchurInv_mul_sectorProj0 b c dInv fInv⟩

/--
Energy-sign convention for Feshbach elimination.  If `dInv` is a two-sided
inverse of the `Q` corner `e - d`, and `fInv` is a two-sided inverse of
`e - a - b * dInv * c`, then the inverse of `E I - H` is the Schur inverse
with the two off-diagonal signs changed, and its `P` compression is
`[[fInv, 0], [0, 0]]`.

This is the bounded algebraic identity only: it makes no claim about domains
of unbounded operators, limiting absorption, or analytic continuation.
-/
theorem energy_feshbach_resolvent_compression {a b c d e dInv fInv : A}
    (hdR : (e - d) * dInv = 1) (hdL : dInv * (e - d) = 1)
    (hfR : energyFeshbach e a b c dInv * fInv = 1)
    (hfL : fInv * energyFeshbach e a b c dInv = 1) :
    energyResolvent e a b c d * blockSchurInv (-b) (-c) dInv fInv = 1 ∧
      blockSchurInv (-b) (-c) dInv fInv * energyResolvent e a b c d = 1 ∧
      (sectorProj0 : Matrix (Fin 2) (Fin 2) A) *
        blockSchurInv (-b) (-c) dInv fInv * sectorProj0 =
          ![![fInv, 0], ![0, 0]] := by
  have hA : -a - -e = e - a := by noncomm_ring
  have hD : -d - -e = e - d := by noncomm_ring
  have hF : feshbachSchur (-a - -e) (-b) (-c) dInv =
      energyFeshbach e a b c dInv := by
    dsimp [feshbachSchur, energyFeshbach]
    noncomm_ring
  have hdR' : ((-d) - (-e)) * dInv = 1 := by rw [hD]; exact hdR
  have hdL' : dInv * ((-d) - (-e)) = 1 := by rw [hD]; exact hdL
  have hfR' : feshbachSchur (-a - -e) (-b) (-c) dInv * fInv = 1 := by
    rw [hF]
    exact hfR
  have hfL' : fInv * feshbachSchur (-a - -e) (-b) (-c) dInv = 1 := by
    rw [hF]
    exact hfL
  rcases feshbach_resolvent_compression
      (a := -a) (b := -b) (c := -c) (d := -d) (z := -e)
      hdR' hdL' hfR' hfL' with ⟨hleft, hright, hcompression⟩
  refine ⟨?_, ?_, hcompression⟩
  · simpa [energyResolvent, blockH, hA, hD] using hleft
  · simpa [energyResolvent, blockH, hA, hD] using hright

end Feedback

/-! ### 3. Graph-evolution Riccati equation -/

section Riccati

variable {E : Type*} [NormedRing E] [NormedAlgebra ℝ E]

/-- **Noncommutative graph-evolution Riccati equation**:
If `(Z, Y)` solves `Z' = A Z + B Y`, `Y' = C Z + D Y`, and the moving subspace
is parametrized as a graph `Y = X * Z`, then at any point where `Z(t)` has right
inverse `Zinv`, the graph operator satisfies
`X'(t) = C + D * X(t) - X(t) * A - X(t) * B * X(t)`. -/
theorem graph_evolution_riccati {X Y Z : ℝ → E} {A B C D X' Zinv : E} {t : ℝ}
    (hZ : HasDerivAt Z (A * Z t + B * Y t) t)
    (hY : HasDerivAt Y (C * Z t + D * Y t) t)
    (hX : HasDerivAt X X' t)
    (hgraph : ∀ s, Y s = X s * Z s)
    (hZ_inv : Z t * Zinv = 1) :
    X' = C + D * X t - X t * A - X t * B * X t := by
  have hprod : HasDerivAt (fun s => X s * Z s)
      (X' * Z t + X t * (A * Z t + B * Y t)) t := hX.mul hZ
  have hY_eq : Y = fun s => X s * Z s := funext hgraph
  rw [← hY_eq] at hprod
  have heq : X' * Z t + X t * (A * Z t + B * Y t) = C * Z t + D * Y t :=
    hprod.unique hY
  have hright := congrArg (fun u => u * Zinv) heq
  have hYt : Y t = X t * Z t := hgraph t
  rw [hYt] at hright
  calc
    X' = X' * (Z t * Zinv) := by rw [hZ_inv, mul_one]
    _ = (X' * Z t + X t * (A * Z t + B * (X t * Z t))) * Zinv -
          (X t * A * (Z t * Zinv) + X t * B * X t * (Z t * Zinv)) := by noncomm_ring
    _ = (C * Z t + D * (X t * Z t)) * Zinv -
          (X t * A * (Z t * Zinv) + X t * B * X t * (Z t * Zinv)) := by rw [← hright]
    _ = C * (Z t * Zinv) + D * X t * (Z t * Zinv) -
          (X t * A * (Z t * Zinv) + X t * B * X t * (Z t * Zinv)) := by noncomm_ring
    _ = C + D * X t - X t * A - X t * B * X t := by
          rw [hZ_inv]; noncomm_ring

end Riccati

end InfoGeometry.OperatorAlgebra.FeshbachSchurRiccatiBridge
