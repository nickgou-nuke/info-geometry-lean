/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
import InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
import InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge
import InfoGeometry.Krein.StarHomAdjointTransport

set_option autoImplicit false

/-!
# Tomita-Mobius-Krein R3 Bridge and Operator Modular Geometry (F9-F12)

This module unifies R3-A (`TomitaMobiusKreinR3`, F9-F10) and R3-B (`OperatorModularGeometry`,
F11-F12) while strictly reusing M1 (`OpCD`, `OpCD.liftEquiv`), M2 (`Block2`, `kreinMetric`,
`kreinAdj`, `chiralDiag`, `leftCol`, `IsUnitaryUnit`, `IsKreinUnit`, `chiralCDAct`, `sheetSwap`),
`SplitAtomDoubling.Basic` (`twisted`, `negative`), `StarHomAdjointTransport` (`kreinConjugate`),
and `TomitaModularMobiusCayleySquashingBridge` (`ringMobius`, `ringCayleySquash`):

1. **Deduplication & Repository Bridges**:
   - `opCDCongruenceEquiv` via `OpCD.liftEquiv StarRingEquiv.refl u hcocycle` (no duplicate `OpCD`).
   - `gradeEps` (`twisted 1 = kreinMetric (-1)`) and `bivectorK` (`negative`) reusing
     `SplitAtomDoubling.Basic`, alongside `ChiralKreinCayleyDicksonBridge.sheetSwap`.
   - `ringMobiusBlock`, `cayleySquashUnit`, `cayleyExp` with explicit `Invertible` bridges
     `ringMobiusBlock_eq_ringMobius` and `cayleySquashUnit_eq_ringCayleySquash`.
   - Explicit `Ω = -1` bridge `kreinAdj_neg_one_eq_kreinConjugate_star` and
     `blockCongruenceEquiv_neg_one_of_unitary` reducing unitary block congruence to
     `StarHomAdjointTransport.{map_conjugate_star, self_adjoint_transport_iff}`.
2. **R3-A (F9-F10): Tomita Modular Automorphism, Connes Cocycle, & Cayley Exponential**:
   - `modularAut`, `connesCocycle`, `connesCocycle_intertwine`, `connesCocycle_chain`,
     `connesCocycle_star_eq`, `connesCocycle_selfAdjoint_iff_commute` (F9) + concrete `Mat2C`
     non-self-adjoint witness, `connesCocycle_of_unitary_congruence`.
   - `blockCongruenceEquiv` and `blockCongruenceEquiv_kreinAdj_and_leftCol`.
   - `ringMobiusBlock_comp`, `ringEquiv_ringMobiusBlock`, `cayleyExp_comm_form`,
     `one_add_cayleyExp` (`2 ∈ Aˣ` obstruction + concrete `ℤ` counterexample, F10),
     `cayleyExp_involutive`, `cayleySquash_selfAdjoint_and_modularFixed`,
     `cayleyExp_krein_isometry`, `cayleyKreinUnit`, `cayleyUnitaryUnit`, `cayleyChiralCDAct`,
     and `master_tomita_mobius_krein_r3_synthesis`.
3. **R3-B (F11-F12): Universal Automorphy Law & Three `Cl(1,1)` Geometries**:
   - `cayleyMatrix`, `automorphyJ`, `automorphyJ_cocycle_and_mobius_comp`,
     `noncomm_weight2_power_defect` (F12) + concrete `Mat2C` witness.
   - `hermKernel`, `hermKernel_gradeEps`, `hermKernel_sheetSwap`, `hermKernel_bivectorK`,
     `hermKernel_diag_selfAdjoint`, `hermKernel_mobius_automorphy`, `disk_kernel_automorphy`,
     `halfSpace_kernel_automorphy`, `siegel_symplectic_boundary_and_diff` (F11),
     `cayleyMatrix_conj_gradeEps`, `diskKernel_cayleySquash`, `mobiusOpCDLift`, and
     `mobiusOpCDLift_comp`.
-/

noncomputable section

namespace InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge

open Matrix
open scoped Matrix
open InfoGeometry.Algebra.FiniteSpin
open InfoGeometry.Clifford.SplitAtomDoubling
open InfoGeometry.Canonical.OpCDCayleyDicksonCocycle
open InfoGeometry.OperatorAlgebra.ChiralKreinCayleyDicksonBridge
open InfoGeometry.OperatorAlgebra.TomitaModularMobiusCayleySquashingBridge
open InfoGeometry.Krein
open InfoGeometry.Krein.StarHomAdjointTransport

/-! ## T16 Non-Commutativity Witness on `Mat2C` -/

/-- Closed T16 non-commutativity witness for `Matrix (Fin 2) (Fin 2) ℂ` (`Mat2C`). -/
theorem mat2C_noncomm_witness :
    (J_plus : Matrix (Fin 2) (Fin 2) ℂ) * J_minus ≠ J_minus * J_plus :=
  InfoGeometry.Algebra.FiniteSpin.j_plus_j_minus_ne

/-! ## Deduplication & Repository Bridges -/

section DeduplicationAndBridges

/-- Congruence cocycle `*`-equivalence `OpCD A ΩA ≃⋆+* OpCD A ΩB`, built directly via
`OpCD.liftEquiv` from M1 without duplicating the `OpCD` carrier. -/
def opCDCongruenceEquiv {A : Type*} [Ring A] [StarRing A] {ΩA ΩB : A}
    (u : Aˣ) (hcocycle : star (u : A) * ΩB * (u : A) = ΩA) :
    OpCD A ΩA ≃⋆+* OpCD A ΩB :=
  OpCD.liftEquiv (StarRingEquiv.refl : A ≃⋆+* A) u hcocycle

@[simp] theorem opCDCongruenceEquiv_apply {A : Type*} [Ring A] [StarRing A] {ΩA ΩB : A}
    (u : Aˣ) (hcocycle : star (u : A) * ΩB * (u : A) = ΩA) (x : OpCD A ΩA) :
    opCDCongruenceEquiv u hcocycle x = ⟨x.p, (u : A) * x.q⟩ := rfl

@[simp] theorem opCDCongruenceEquiv_symm_apply {A : Type*} [Ring A] [StarRing A] {ΩA ΩB : A}
    (u : Aˣ) (hcocycle : star (u : A) * ΩB * (u : A) = ΩA) (y : OpCD A ΩB) :
    (opCDCongruenceEquiv u hcocycle).symm y = ⟨y.p, (↑u⁻¹ : A) * y.q⟩ := rfl

/-- Grading element `diag(1, -1)` on `Block2 A`, reusing `SplitAtomDoubling.twisted (1 : A)`. -/
def gradeEps {A : Type*} [Ring A] : Block2 A := twisted (1 : A)

/-- Symplectic bivector `!![0, 1; -1, 0]` on `Block2 A`, reusing `SplitAtomDoubling.negative`. -/
def bivectorK {A : Type*} [Ring A] : Block2 A := negative

@[simp] theorem gradeEps_eq_twisted {A : Type*} [Ring A] :
    (gradeEps : Block2 A) = twisted (1 : A) := rfl

@[simp] theorem gradeEps_eq_kreinMetric_neg_one {A : Type*} [Ring A] :
    (gradeEps : Block2 A) = kreinMetric (-1 : A) := rfl

@[simp] theorem bivectorK_eq_negative {A : Type*} [Ring A] :
    (bivectorK : Block2 A) = negative := rfl

@[simp] theorem sheetSwap_eq_positive_bridge {A : Type*} [Ring A] :
    (sheetSwap : Block2 A) = positive :=
  sheetSwap_eq_positive

/-- Unit-parameterized operator-ring Möbius map `(G 0 0 * z + G 0 1) * u⁻¹` on `Block2 A`. -/
def ringMobiusBlock {A : Type*} [Ring A] (G : Block2 A) (z : A) (u : Aˣ) : A :=
  (G 0 0 * z + G 0 1) * (↑u⁻¹ : A)

/-- Unit-parameterized real-Cayley squashing `(z - 1) * u⁻¹`. -/
def cayleySquashUnit {A : Type*} [Ring A] (z : A) (u : Aˣ) : A :=
  (z - 1) * (↑u⁻¹ : A)

/-- Unit-parameterized rational Cayley exponential `(1 - x) * u⁻¹`. -/
def cayleyExp {A : Type*} [Ring A] (x : A) (u : Aˣ) : A :=
  (1 - x) * (↑u⁻¹ : A)

/-- Compatibility bridge between `ringMobiusBlock` (with `u : Aˣ`) and
`TomitaModularMobiusCayleySquashingBridge.ringMobius` (with `Invertible (G 1 0 * z + G 1 1)`). -/
theorem ringMobiusBlock_eq_ringMobius {A : Type*} [Ring A] (G : Block2 A) (z : A) (u : Aˣ)
    (hu : (u : A) = G 1 0 * z + G 1 1) [Invertible (G 1 0 * z + G 1 1)] :
    ringMobiusBlock G z u = ringMobius (G 0 0) (G 0 1) (G 1 0) (G 1 1) z := by
  have hinv : (↑u⁻¹ : A) = ⅟(G 1 0 * z + G 1 1) := by
    have hleft : (↑u⁻¹ : A) * (G 1 0 * z + G 1 1) = 1 := by
      simp [hu]
    calc
      (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((G 1 0 * z + G 1 1) * ⅟(G 1 0 * z + G 1 1)) := by
        rw [mul_invOf_self, mul_one]
      _ = ((↑u⁻¹ : A) * (G 1 0 * z + G 1 1)) * ⅟(G 1 0 * z + G 1 1) := by
        rw [mul_assoc]
      _ = ⅟(G 1 0 * z + G 1 1) := by rw [hleft, one_mul]
  simp [ringMobiusBlock, ringMobius, hinv]

/-- Compatibility bridge between `cayleySquashUnit` (with `u : Aˣ`) and
`TomitaModularMobiusCayleySquashingBridge.ringCayleySquash` (with `Invertible (Δ + 1)`). -/
theorem cayleySquashUnit_eq_ringCayleySquash {A : Type*} [Ring A] (Δ : A) (u : Aˣ)
    (hu : (u : A) = Δ + 1) [Invertible (Δ + 1)] :
    cayleySquashUnit Δ u = ringCayleySquash Δ := by
  have hinv : (↑u⁻¹ : A) = ⅟(Δ + 1) := by
    have hleft : (↑u⁻¹ : A) * (Δ + 1) = 1 := by
      simp [hu]
    calc
      (↑u⁻¹ : A) = (↑u⁻¹ : A) * ((Δ + 1) * ⅟(Δ + 1)) := by
        rw [mul_invOf_self, mul_one]
      _ = ((↑u⁻¹ : A) * (Δ + 1)) * ⅟(Δ + 1) := by
        rw [mul_assoc]
      _ = ⅟(Δ + 1) := by rw [hleft, one_mul]
  simp [cayleySquashUnit, ringCayleySquash, hinv]

/-- At `Ω = -1`, `ChiralKreinCayleyDicksonBridge.kreinAdj (-1 : Aˣ) M` equals
`InfoGeometry.Krein.kreinConjugate (kreinMetric (-1 : A)) (star M)`. -/
theorem kreinAdj_neg_one_eq_kreinConjugate_star {A : Type*} [Ring A] [StarRing A]
    (M : Block2 A) :
    kreinAdj (-1 : Aˣ) M = kreinConjugate (kreinMetric (-1 : A)) (star M) := by
  have hinv : kreinMetricInv (-1 : Aˣ) = kreinMetric (-1 : A) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kreinMetricInv, kreinMetric]
  change kreinMetricInv (-1 : Aˣ) * Mᴴ * kreinMetric (-1 : A) =
    kreinMetric (-1 : A) * Mᴴ * kreinMetric (-1 : A)
  rw [hinv]

end DeduplicationAndBridges

/-! ## R3-A (F9-F10): Tomita Modular Automorphism, Connes Cocycle, & Cayley Exponential -/

section CoreModularHelpers

variable {A : Type*} [Ring A]

/-- Inner modular automorphism `x ↦ Ω * x * Ω⁻¹` induced by a unit `Ω : Aˣ`. -/
def modularAut (Ω : Aˣ) : A ≃+* A where
  toFun x := (Ω : A) * x * (↑Ω⁻¹ : A)
  invFun x := (↑Ω⁻¹ : A) * x * (Ω : A)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by
    calc
      (Ω : A) * (x * y) * (↑Ω⁻¹ : A)
        = (Ω : A) * x * y * (↑Ω⁻¹ : A) := by noncomm_ring
      _ = (Ω : A) * x * ((↑Ω⁻¹ : A) * (Ω : A)) * y * (↑Ω⁻¹ : A) := by
        rw [Units.inv_mul]
        noncomm_ring
      _ = ((Ω : A) * x * (↑Ω⁻¹ : A)) * ((Ω : A) * y * (↑Ω⁻¹ : A)) := by noncomm_ring
  map_add' x y := by simp [mul_add, add_mul]

variable [StarRing A]

/-- Star-adjoint unit `u*` in `Aˣ` for a unit `u : Aˣ`. -/
def unitStar (u : Aˣ) : Aˣ where
  val := star (u : A)
  inv := star (↑u⁻¹ : A)
  val_inv := by rw [← star_mul, Units.inv_mul, star_one]
  inv_val := by rw [← star_mul, Units.mul_inv, star_one]

@[simp] theorem unitStar_val (u : Aˣ) : ((unitStar u : Aˣ) : A) = star (u : A) := rfl

@[simp] theorem unitStar_inv_val (u : Aˣ) : (((unitStar u)⁻¹ : Aˣ) : A) = star (↑u⁻¹ : A) := rfl

/-- Inversion preserves self-adjointness on `Aˣ`. -/
theorem star_inv_of_selfAdjoint {Ω : Aˣ} (hΩ : IsSelfAdjoint (Ω : A)) :
    star (↑Ω⁻¹ : A) = (↑Ω⁻¹ : A) := by
  have h1 : star (↑Ω⁻¹ : A) * (Ω : A) = 1 := by
    calc
      star (↑Ω⁻¹ : A) * (Ω : A) = star (↑Ω⁻¹ : A) * star (Ω : A) := by rw [hΩ.star_eq]
      _ = star ((Ω : A) * (↑Ω⁻¹ : A)) := by rw [← star_mul]
      _ = 1 := by simp
  simpa [mul_assoc] using congrArg (· * (↑Ω⁻¹ : A)) h1

/-- Skew-adjoint predicate `ξ* = -ξ`. -/
def IsSkewAdjoint (ξ : A) : Prop := star ξ = -ξ

/-- Krein skew-adjoint predicate `η* * Ω + Ω * η = 0`. -/
def IsKreinSkew (Ω η : A) : Prop := star η * Ω + Ω * η = 0

end CoreModularHelpers

section ConnesCocycleAndTransport

variable {A B : Type*} [Ring A] [StarRing A] [Ring B] [StarRing B]

/-- Connes Radon-Nikodym relative modular ratio `c(ΩB, ΩA) = ΩB * ΩA⁻¹` at `t = -i`. -/
def connesCocycle (ΩB ΩA : Aˣ) : Aˣ := ΩB * ΩA⁻¹

omit [StarRing A] in
theorem connesCocycle_intertwine (ΩB ΩA : Aˣ) (x : A) :
    modularAut ΩB x =
      (connesCocycle ΩB ΩA : A) * modularAut ΩA x * (↑(connesCocycle ΩB ΩA)⁻¹ : A) := by
  simp [connesCocycle, modularAut, mul_assoc]

omit [StarRing A] in
theorem connesCocycle_chain (ΩC ΩB ΩA : Aˣ) :
    connesCocycle ΩC ΩB * connesCocycle ΩB ΩA = connesCocycle ΩC ΩA := by
  simp [connesCocycle, mul_assoc]

theorem connesCocycle_star_eq {ΩB ΩA : Aˣ}
    (hΩB : IsSelfAdjoint (ΩB : A)) (hΩA : IsSelfAdjoint (ΩA : A)) :
    star (connesCocycle ΩB ΩA : A) = (modularAut ΩA).symm (connesCocycle ΩB ΩA : A) := by
  have hΩAinv := star_inv_of_selfAdjoint hΩA
  simp [connesCocycle, modularAut, star_mul, hΩB.star_eq, hΩAinv, mul_assoc]

/-- **F9 Sharp Characterization**: `connesCocycle ΩB ΩA` is self-adjoint if and only if
`ΩA` and `ΩB` commute. -/
theorem connesCocycle_selfAdjoint_iff_commute {ΩB ΩA : Aˣ}
    (hΩB : IsSelfAdjoint (ΩB : A)) (hΩA : IsSelfAdjoint (ΩA : A)) :
    IsSelfAdjoint (connesCocycle ΩB ΩA : A) ↔ Commute (ΩA : A) (ΩB : A) := by
  have hΩAinv := star_inv_of_selfAdjoint hΩA
  simp only [IsSelfAdjoint, connesCocycle, Units.val_mul, star_mul, hΩB.star_eq, hΩAinv,
    Commute, SemiconjBy]
  constructor
  · intro h
    have hmul := congrArg (fun t => (ΩA : A) * t * (ΩA : A)) h
    simpa [mul_assoc] using hmul.symm
  · intro h
    have hmul := congrArg (fun t => (↑ΩA⁻¹ : A) * t * (↑ΩA⁻¹ : A)) h
    simpa [mul_assoc] using hmul.symm

/-- **F9 Concrete `Mat2C` Non-Commuting Witness**:
For self-adjoint Pauli involutions `ΩA = diag(1, -1)` and `ΩB = !![0, 1; 1, 0]` in `Mat2Cˣ`,
the Connes cocycle `connesCocycle ΩB ΩA` fails to be self-adjoint. -/
theorem connesCocycle_non_selfAdjoint_Mat2C :
    ∃ ΩA ΩB : Mat2Cˣ,
      IsSelfAdjoint (ΩA : Mat2C) ∧ IsSelfAdjoint (ΩB : Mat2C) ∧
        ¬ IsSelfAdjoint (connesCocycle ΩB ΩA : Mat2C) := by
  let σz : Mat2C := !![(1 : ℂ), 0; 0, -1]
  let σx : Mat2C := !![(0 : ℂ), 1; 1, 0]
  have hσz_sq : σz * σz = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σz, Matrix.mul_apply, Fin.sum_univ_two]
  have hσx_sq : σx * σx = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [σx, Matrix.mul_apply, Fin.sum_univ_two]
  let ΩA : Mat2Cˣ := ⟨σz, σz, hσz_sq, hσz_sq⟩
  let ΩB : Mat2Cˣ := ⟨σx, σx, hσx_sq, hσx_sq⟩
  have hΩA : IsSelfAdjoint (ΩA : Mat2C) := by
    show star σz = σz
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σz]
  have hΩB : IsSelfAdjoint (ΩB : Mat2C) := by
    show star σx = σx
    ext i j
    fin_cases i <;> fin_cases j <;> simp [σx]
  refine ⟨ΩA, ΩB, hΩA, hΩB, ?_⟩
  rw [connesCocycle_selfAdjoint_iff_commute hΩB hΩA]
  intro hcomm
  have h01 := congrFun (congrFun hcomm.eq 0) 1
  norm_num [ΩA, ΩB, σz, σx, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Under a unitary congruence `u* * ΩB * u = ΩA`, `connesCocycle ΩB ΩA` collapses to a
`modularAut ΩB`-coboundary `modularAut ΩB (u⁻¹) * u`. -/
theorem connesCocycle_of_unitary_congruence {ΩB ΩA u : Aˣ}
    (hu : IsUnitaryUnit u) (hcong : star (u : A) * (ΩB : A) * (u : A) = (ΩA : A)) :
    (connesCocycle ΩB ΩA : A) = modularAut ΩB (↑u⁻¹ : A) * (u : A) := by
  have hst : star (u : A) = (↑u⁻¹ : A) := hu.star_eq_inv
  have hΩA_eq : (ΩA : A) = (↑u⁻¹ : A) * (ΩB : A) * (u : A) := by rw [← hst, hcong]
  have hΩAinv_eq : (↑ΩA⁻¹ : A) = (↑u⁻¹ : A) * (↑ΩB⁻¹ : A) * (u : A) := by
    have hmul : (ΩA : A) * ((↑u⁻¹ : A) * (↑ΩB⁻¹ : A) * (u : A)) = 1 := by
      rw [hΩA_eq]
      simp [mul_assoc]
    simpa [mul_assoc] using (congrArg ((↑ΩA⁻¹ : A) * ·) hmul).symm
  simp [connesCocycle, modularAut, hΩAinv_eq, mul_assoc]

private theorem block2_ext_iff {R : Type*} {M N : Block2 R} :
    M = N ↔ (M 0 0 = N 0 0 ∧ M 0 1 = N 0 1) ∧ (M 1 0 = N 1 0 ∧ M 1 1 = N 1 1) := by
  constructor
  · intro h
    subst h
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h00 | exact h01 | exact h10 | exact h11

private theorem block2_diag_mul_diag {R : Type*} [Ring R] (a b c d : R) (M : Block2 R) :
    chiralDiag a b * M * chiralDiag c d =
      !![a * M 0 0 * c, a * M 0 1 * d; b * M 1 0 * c, b * M 1 1 * d] := by
  refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [chiralDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, mul_zero, add_zero, zero_add]

private theorem kreinAdj_entry {R : Type*} [Ring R] [StarRing R] (Ω : Rˣ) (M : Block2 R) :
    kreinAdj Ω M =
      !![star (M 0 0), star (M 1 0) * (Ω : R);
         (↑Ω⁻¹ : R) * star (M 0 1), (↑Ω⁻¹ : R) * star (M 1 1) * (Ω : R)] := by
  unfold kreinAdj kreinMetric kreinMetricInv
  change chiralDiag (1 : R) (↑Ω⁻¹ : R) * Mᴴ * chiralDiag (1 : R) (Ω : R) = _
  rw [block2_diag_mul_diag]
  refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, mul_one]

/-- Ring isomorphism `Block2 A ≃+* Block2 B` induced by `M ↦ diag(1, u) * M.map φ * diag(1, u⁻¹)`. -/
private def innerConjRingEquiv {R : Type*} [Ring R] (v : Rˣ) : R ≃+* R where
  toFun x := (v : R) * x * (↑v⁻¹ : R)
  invFun x := (↑v⁻¹ : R) * x * (v : R)
  left_inv x := by simp [mul_assoc]
  right_inv x := by simp [mul_assoc]
  map_mul' x y := by simp [mul_assoc]
  map_add' x y := by noncomm_ring

private def chiralDiagUnitB {B : Type*} [Ring B] (u : Bˣ) : (Block2 B)ˣ where
  val := chiralDiag (1 : B) (u : B)
  inv := chiralDiag (1 : B) (↑u⁻¹ : B)
  val_inv := by
    refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [chiralDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, zero_mul, mul_zero,
        add_zero, zero_add, one_mul, Units.mul_inv] <;>
      rfl
  inv_val := by
    refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [chiralDiag, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, zero_mul, mul_zero,
        add_zero, zero_add, one_mul, Units.inv_mul] <;>
      rfl

def blockCongruenceEquiv (φ : A ≃⋆+* B) (u : Bˣ) : Block2 A ≃+* Block2 B :=
  (φ.toRingEquiv.mapMatrix).trans (innerConjRingEquiv (chiralDiagUnitB u))

/-- Simultaneous intertwining of `kreinAdj` on `Block2` and `OpCD.liftEquiv` along `leftCol`. -/
theorem blockCongruenceEquiv_kreinAdj_and_leftCol
    {ΩA : Aˣ} {ΩB : Bˣ} [hΩA : Fact (IsSelfAdjoint (ΩA : A))] [hΩB : Fact (IsSelfAdjoint (ΩB : B))]
    (φ : A ≃⋆+* B) (u : Bˣ) (hcocycle : star (u : B) * (ΩB : B) * (u : B) = φ (ΩA : A))
    (M : Block2 A) :
    blockCongruenceEquiv φ u (kreinAdj ΩA M) = kreinAdj ΩB (blockCongruenceEquiv φ u M) ∧
    leftCol (ΩB : B) (blockCongruenceEquiv φ u M) =
      OpCD.liftEquiv φ u hcocycle (leftCol (ΩA : A) M) := by
  have h_right : star (u : B) * (ΩB : B) = φ (ΩA : A) * (↑u⁻¹ : B) := by
    simpa [mul_assoc] using congrArg (· * (↑u⁻¹ : B)) hcocycle
  have h_left : (↑ΩB⁻¹ : B) * star (↑u⁻¹ : B) = (u : B) * φ (↑ΩA⁻¹ : A) := by
    have hst := congrArg star h_right
    simp only [star_mul, hΩB.out.star_eq, star_star, ← map_star, hΩA.out.star_eq] at hst
    have hmul := congrArg (fun t => (↑ΩB⁻¹ : B) * t * φ (↑ΩA⁻¹ : A)) hst
    have hφinv : φ (ΩA : A) * φ (↑ΩA⁻¹ : A) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hclean : (↑ΩB⁻¹ : B) * (star (↑u⁻¹ : B) * φ (ΩA : A)) * φ (↑ΩA⁻¹ : A) =
        (↑ΩB⁻¹ : B) * star (↑u⁻¹ : B) := by
      calc
        (↑ΩB⁻¹ : B) * (star (↑u⁻¹ : B) * φ (ΩA : A)) * φ (↑ΩA⁻¹ : A)
          = (↑ΩB⁻¹ : B) * star (↑u⁻¹ : B) * (φ (ΩA : A) * φ (↑ΩA⁻¹ : A)) := by noncomm_ring
        _ = (↑ΩB⁻¹ : B) * star (↑u⁻¹ : B) := by rw [hφinv, mul_one]
    rw [hclean] at hmul
    simpa [mul_assoc] using hmul.symm
  constructor
  · change chiralDiag (1 : B) (u : B) * (kreinAdj ΩA M).map φ * chiralDiag (1 : B) (↑u⁻¹ : B) =
      kreinAdj ΩB (chiralDiag (1 : B) (u : B) * M.map φ * chiralDiag (1 : B) (↑u⁻¹ : B))
    rw [block2_diag_mul_diag, kreinAdj_entry, kreinAdj_entry, block2_diag_mul_diag]
    refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_star, map_mul, star_mul, h_right, mul_assoc]
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, map_star, star_mul, one_mul, mul_one]
      calc
        star (φ (M 1 0)) * φ (ΩA : A) * (↑u⁻¹ : B)
          = star (φ (M 1 0)) * (φ (ΩA : A) * (↑u⁻¹ : B)) := by noncomm_ring
        _ = star (φ (M 1 0)) * (star (u : B) * (ΩB : B)) := by rw [← h_right]
        _ = star (φ (M 1 0)) * star (u : B) * (ΩB : B) := by noncomm_ring
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, map_star, star_mul, one_mul, mul_one]
      calc
        (u : B) * (φ (↑ΩA⁻¹ : A) * star (φ (M 0 1)))
          = ((u : B) * φ (↑ΩA⁻¹ : A)) * star (φ (M 0 1)) := by noncomm_ring
        _ = ((↑ΩB⁻¹ : B) * star (↑u⁻¹ : B)) * star (φ (M 0 1)) := by rw [← h_left]
        _ = (↑ΩB⁻¹ : B) * (star (↑u⁻¹ : B) * star (φ (M 0 1))) := by noncomm_ring
    · simp only [Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_mul, map_star, star_mul, one_mul, mul_one]
      calc
        (u : B) * (φ (↑ΩA⁻¹ : A) * star (φ (M 1 1)) * φ (ΩA : A)) * (↑u⁻¹ : B)
          = ((u : B) * φ (↑ΩA⁻¹ : A)) * star (φ (M 1 1)) * (φ (ΩA : A) * (↑u⁻¹ : B)) := by
              noncomm_ring
        _ = ((↑ΩB⁻¹ : B) * star (↑u⁻¹ : B)) * star (φ (M 1 1)) * (star (u : B) * (ΩB : B)) := by
              rw [← h_left, ← h_right]
        _ = (↑ΩB⁻¹ : B) * (star (↑u⁻¹ : B) * (star (φ (M 1 1)) * star (u : B))) * (ΩB : B) := by
              noncomm_ring
  · change leftCol (ΩB : B)
        (chiralDiag (1 : B) (u : B) * M.map φ * chiralDiag (1 : B) (↑u⁻¹ : B)) =
      OpCD.liftEquiv φ u hcocycle (leftCol (ΩA : A) M)
    rw [block2_diag_mul_diag]
    ext
    · simp only [leftCol, OpCD.liftEquiv_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, one_mul, mul_one]
    · simp only [leftCol, OpCD.liftEquiv_apply, Matrix.map_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]

/-- When `u` is unitary, `blockCongruenceEquiv φ.toStarRingEquiv u` upgrades to a full
`StarAlgEquiv` `Block2 A ≃⋆ₐ[F] Block2 B`. -/
def blockCongruenceStarAlgEquiv {F : Type*} [CommRing F] [Algebra F A] [Algebra F B]
    (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (hu : IsUnitaryUnit u) :
    Block2 A ≃⋆ₐ[F] Block2 B where
  toFun M := blockCongruenceEquiv φ.toStarRingEquiv u M
  invFun N := (blockCongruenceEquiv φ.toStarRingEquiv u).symm N
  left_inv := (blockCongruenceEquiv φ.toStarRingEquiv u).left_inv
  right_inv := (blockCongruenceEquiv φ.toStarRingEquiv u).right_inv
  map_mul' := (blockCongruenceEquiv φ.toStarRingEquiv u).map_mul'
  map_add' := (blockCongruenceEquiv φ.toStarRingEquiv u).map_add'
  map_smul' c M := by
    change chiralDiag (1 : B) (u : B) * (c • M).map φ * chiralDiag (1 : B) (↑u⁻¹ : B) =
      c • (chiralDiag (1 : B) (u : B) * M.map φ * chiralDiag (1 : B) (↑u⁻¹ : B))
    rw [block2_diag_mul_diag, block2_diag_mul_diag]
    refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_smul, mul_smul_comm, smul_mul_assoc]
  map_star' M := by
    have hu_star : star (u : B) = (↑u⁻¹ : B) := hu.star_eq_inv
    have huinv_star : star (↑u⁻¹ : B) = (u : B) := hu.star_inv_eq
    change chiralDiag (1 : B) (u : B) * (star M).map φ * chiralDiag (1 : B) (↑u⁻¹ : B) =
      star (chiralDiag (1 : B) (u : B) * M.map φ * chiralDiag (1 : B) (↑u⁻¹ : B))
    rw [block2_diag_mul_diag, block2_diag_mul_diag]
    refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [Matrix.star_apply, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_star, star_mul, hu_star, huinv_star, mul_assoc]

theorem blockCongruenceStarAlgEquiv_kreinMetric_neg_one {F : Type*} [CommRing F]
    [Algebra F A] [Algebra F B] (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (hu : IsUnitaryUnit u) :
    blockCongruenceStarAlgEquiv φ u hu (kreinMetric (-1 : A)) = kreinMetric (-1 : B) := by
  change chiralDiag (1 : B) (u : B) * (kreinMetric (-1 : A)).map φ * chiralDiag (1 : B) (↑u⁻¹ : B) =
    kreinMetric (-1 : B)
  rw [block2_diag_mul_diag]
  refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [kreinMetric, Matrix.map_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, map_one, map_neg, map_zero, Units.mul_inv]

/-- **Adjoint-Transport Reduction at `Ω = -1`**:
When `IsUnitaryUnit u`, `blockCongruenceEquiv φ.toStarRingEquiv u` upgrades to
`blockCongruenceStarAlgEquiv φ u hu` fixing `kreinMetric (-1)`, so
`blockCongruenceEquiv_kreinAdj_and_leftCol` reduces directly to
`StarHomAdjointTransport.map_conjugate_star` and `StarHomAdjointTransport.self_adjoint_transport_iff`. -/
theorem blockCongruenceEquiv_neg_one_of_unitary {F : Type*} [CommRing F]
    [Algebra F A] [Algebra F B] (φ : A ≃⋆ₐ[F] B) (u : Bˣ) (hu : IsUnitaryUnit u)
    (M : Block2 A) :
    (blockCongruenceStarAlgEquiv φ u hu (kreinMetric (-1 : A)) = kreinMetric (-1 : B)) ∧
    (blockCongruenceEquiv φ.toStarRingEquiv u (kreinAdj (-1 : Aˣ) M) =
      kreinConjugate (kreinMetric (-1 : B))
        (star (blockCongruenceStarAlgEquiv φ u hu M))) ∧
    (kreinConjugate (kreinMetric (-1 : B))
        (star (blockCongruenceStarAlgEquiv φ u hu M)) =
        blockCongruenceStarAlgEquiv φ u hu M ↔
      kreinConjugate (kreinMetric (-1 : A)) (star M) = M) := by
  let E := blockCongruenceStarAlgEquiv φ u hu
  have hmetric : E (kreinMetric (-1 : A)) = kreinMetric (-1 : B) :=
    blockCongruenceStarAlgEquiv_kreinMetric_neg_one φ u hu
  refine ⟨hmetric, ?_, ?_⟩
  · have hmap := StarHomAdjointTransport.map_conjugate_star E.toStarAlgHom
      (kreinMetric (-1 : A)) M
    change E (kreinAdj (-1 : Aˣ) M) = kreinConjugate (kreinMetric (-1 : B)) (star (E M))
    rw [kreinAdj_neg_one_eq_kreinConjugate_star]
    exact hmap.trans (congrArg (fun K => kreinConjugate K (star (E M))) hmetric)
  · exact StarHomAdjointTransport.self_adjoint_transport_iff E (kreinMetric (-1 : A))
      (kreinMetric (-1 : B)) (Or.inl hmetric) M

end ConnesCocycleAndTransport

section MobiusAndCayleyR3

variable {A B : Type*} [Ring A] [Ring B]

theorem ringMobiusBlock_comp (G₁ G₂ : Block2 A) (z : A) (u₂ u₁ : Aˣ)
    (hu₂ : (u₂ : A) = G₂ 1 0 * z + G₂ 1 1)
    (hu₁ : (u₁ : A) = G₁ 1 0 * ringMobiusBlock G₂ z u₂ + G₁ 1 1) :
    ((u₁ * u₂ : Aˣ) : A) = (G₁ * G₂) 1 0 * z + (G₁ * G₂) 1 1 ∧
    ringMobiusBlock (G₁ * G₂) z (u₁ * u₂) = ringMobiusBlock G₁ (ringMobiusBlock G₂ z u₂) u₁ := by
  have hnum : (G₁ * G₂) 0 0 * z + (G₁ * G₂) 0 1 =
      (G₁ 0 0 * ringMobiusBlock G₂ z u₂ + G₁ 0 1) * (u₂ : A) := by
    simp only [ringMobiusBlock, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (G₁ 0 0 * G₂ 0 0 + G₁ 0 1 * G₂ 1 0) * z + (G₁ 0 0 * G₂ 0 1 + G₁ 0 1 * G₂ 1 1)
        = G₁ 0 0 * (G₂ 0 0 * z + G₂ 0 1) + G₁ 0 1 * (G₂ 1 0 * z + G₂ 1 1) := by noncomm_ring
      _ = G₁ 0 0 * (G₂ 0 0 * z + G₂ 0 1) * ((↑u₂⁻¹ : A) * (u₂ : A)) + G₁ 0 1 * (u₂ : A) := by
            rw [← hu₂, Units.inv_mul, mul_one]
      _ = (G₁ 0 0 * ((G₂ 0 0 * z + G₂ 0 1) * (↑u₂⁻¹ : A)) + G₁ 0 1) * (u₂ : A) := by noncomm_ring
  have hden : ((u₁ * u₂ : Aˣ) : A) = (G₁ * G₂) 1 0 * z + (G₁ * G₂) 1 1 := by
    simp only [Units.val_mul, hu₁, ringMobiusBlock, Matrix.mul_apply, Fin.sum_univ_two]
    calc
      (G₁ 1 0 * ((G₂ 0 0 * z + G₂ 0 1) * (↑u₂⁻¹ : A)) + G₁ 1 1) * (u₂ : A)
        = G₁ 1 0 * (G₂ 0 0 * z + G₂ 0 1) * ((↑u₂⁻¹ : A) * (u₂ : A)) + G₁ 1 1 * (u₂ : A) := by
            noncomm_ring
      _ = G₁ 1 0 * (G₂ 0 0 * z + G₂ 0 1) + G₁ 1 1 * (G₂ 1 0 * z + G₂ 1 1) := by
            rw [Units.inv_mul, mul_one, hu₂]
      _ = (G₁ 1 0 * G₂ 0 0 + G₁ 1 1 * G₂ 1 0) * z + (G₁ 1 0 * G₂ 0 1 + G₁ 1 1 * G₂ 1 1) := by
            noncomm_ring
  refine ⟨hden, ?_⟩
  simp only [ringMobiusBlock]
  rw [hnum, _root_.mul_inv_rev, Units.val_mul, mul_assoc, ← mul_assoc (u₂ : A),
    Units.mul_inv, one_mul]
  simpa [ringMobiusBlock]

theorem ringEquiv_ringMobiusBlock (σ : A ≃+* B) (G : Block2 A) (z : A) (u : Aˣ) :
    σ (ringMobiusBlock G z u) = ringMobiusBlock (G.map σ) (σ z) (Units.map σ.toMonoidHom u) := by
  simp [ringMobiusBlock, map_mul, map_add]

theorem cayleyExp_comm_form (x : A) (u : Aˣ) (hu : (u : A) = 1 + x) :
    cayleyExp x u = (↑u⁻¹ : A) * (1 - x) := by
  have hcomm : (u : A) * (1 - x) = (1 - x) * (u : A) := by rw [hu]; noncomm_ring
  have hmul := congrArg (fun t => (↑u⁻¹ : A) * t * (↑u⁻¹ : A)) hcomm
  simpa [cayleyExp, mul_assoc] using hmul

/-- **F10 Sharp Obstruction Law**: `1 + cayleyExp x u = 2 * u⁻¹`, so `1 + cayleyExp x u` is a
unit if and only if `(2 : A)` is a unit. -/
theorem one_add_cayleyExp (x : A) (u : Aˣ) (hu : (u : A) = 1 + x) :
    1 + cayleyExp x u = (2 : A) * (↑u⁻¹ : A) := by
  calc
    1 + cayleyExp x u = (u : A) * (↑u⁻¹ : A) + (1 - x) * (↑u⁻¹ : A) := by
      rw [cayleyExp, Units.mul_inv]
    _ = ((1 + x) + (1 - x)) * (↑u⁻¹ : A) := by
      rw [hu, add_mul, sub_mul]
      noncomm_ring
    _ = (2 : A) * (↑u⁻¹ : A) := by noncomm_ring

/-- **F10 Concrete `ℤ` Counterexample**: at `x = 0` and `u = 1` over `ℤ`,
`1 + cayleyExp (0 : ℤ) 1 = 2` is not a unit. -/
theorem cayleyExp_two_not_unit_int :
    (1 : ℤ) + cayleyExp (0 : ℤ) (1 : ℤˣ) = (2 : ℤ) ∧
      ¬ IsUnit ((1 : ℤ) + cayleyExp (0 : ℤ) (1 : ℤˣ)) := by
  have hval : (1 : ℤ) + cayleyExp (0 : ℤ) (1 : ℤˣ) = (2 : ℤ) := by
    simpa using one_add_cayleyExp (0 : ℤ) (1 : ℤˣ) (by norm_num)
  refine ⟨hval, ?_⟩
  rw [hval]
  rintro ⟨u, hu⟩
  have hmul : (2 : ℤ) * (↑u⁻¹ : ℤ) = 1 := by
    rw [← hu, Units.mul_inv]
  omega

theorem cayleyExp_involutive (x : A) (u two : Aˣ)
    (hu : (u : A) = 1 + x) (htwo : (two : A) = 2) :
    ((two * u⁻¹ : Aˣ) : A) = 1 + cayleyExp x u ∧
    cayleyExp (cayleyExp x u) (two * u⁻¹) = x := by
  have hden : ((two * u⁻¹ : Aˣ) : A) = 1 + cayleyExp x u := by
    rw [one_add_cayleyExp x u hu, Units.val_mul, htwo]
  have hnum : 1 - cayleyExp x u = (2 : A) * x * (↑u⁻¹ : A) := by
    calc
      1 - cayleyExp x u = (u : A) * (↑u⁻¹ : A) - (1 - x) * (↑u⁻¹ : A) := by
        rw [cayleyExp, Units.mul_inv]
      _ = ((1 + x) - (1 - x)) * (↑u⁻¹ : A) := by
        rw [hu, add_mul, sub_mul]
        noncomm_ring
      _ = (2 : A) * x * (↑u⁻¹ : A) := by noncomm_ring
  have htwo_comm : (2 : A) * x = x * (2 : A) := by noncomm_ring
  refine ⟨hden, ?_⟩
  rw [cayleyExp]
  rw [hnum, _root_.mul_inv_rev, inv_inv, Units.val_mul]
  calc
    (2 : A) * x * (↑u⁻¹ : A) * ((u : A) * (↑two⁻¹ : A))
      = (x * (2 : A)) * ((↑u⁻¹ : A) * (u : A)) * (↑two⁻¹ : A) := by
          rw [htwo_comm]; noncomm_ring
    _ = x * ((two : A) * (↑two⁻¹ : A)) := by rw [Units.inv_mul, mul_one, ← htwo, mul_assoc]
    _ = x := by rw [Units.mul_inv, mul_one]

variable [StarRing A]

theorem cayleySquash_selfAdjoint_and_modularFixed {Ω : Aˣ}
    (hΩ : IsSelfAdjoint (Ω : A)) (u : Aˣ) (hu : (u : A) = (Ω : A) + 1) :
    IsSelfAdjoint (cayleySquashUnit (Ω : A) u) ∧
    modularAut Ω (cayleySquashUnit (Ω : A) u) = cayleySquashUnit (Ω : A) u := by
  have hu_sa : IsSelfAdjoint (u : A) := by
    show star (u : A) = (u : A)
    rw [hu, star_add, hΩ.star_eq, star_one]
  have huinv_sa : star (↑u⁻¹ : A) = (↑u⁻¹ : A) := star_inv_of_selfAdjoint hu_sa
  have hcomm_u : (u : A) * ((Ω : A) - 1) = ((Ω : A) - 1) * (u : A) := by
    rw [hu]; noncomm_ring
  have hcomm_uinv : (↑u⁻¹ : A) * ((Ω : A) - 1) = ((Ω : A) - 1) * (↑u⁻¹ : A) := by
    simpa [mul_assoc] using (congrArg (fun t => (↑u⁻¹ : A) * t * (↑u⁻¹ : A)) hcomm_u).symm
  have hcomm_Ωu : (Ω : A) * (u : A) = (u : A) * (Ω : A) := by rw [hu]; noncomm_ring
  have hcomm_Ωuinv : (Ω : A) * (↑u⁻¹ : A) = (↑u⁻¹ : A) * (Ω : A) := by
    simpa [mul_assoc] using (congrArg (fun t => (↑u⁻¹ : A) * t * (↑u⁻¹ : A)) hcomm_Ωu).symm
  constructor
  · show star (cayleySquashUnit (Ω : A) u) = cayleySquashUnit (Ω : A) u
    simp only [cayleySquashUnit, star_mul, star_sub, hΩ.star_eq, star_one, huinv_sa]
    exact hcomm_uinv
  · simp only [modularAut, cayleySquashUnit, RingEquiv.coe_mk, Equiv.coe_fn_mk]
    calc
      (Ω : A) * (((Ω : A) - 1) * (↑u⁻¹ : A)) * (↑Ω⁻¹ : A)
        = ((Ω : A) - 1) * ((Ω : A) * (↑u⁻¹ : A)) * (↑Ω⁻¹ : A) := by noncomm_ring
      _ = ((Ω : A) - 1) * ((↑u⁻¹ : A) * (Ω : A)) * (↑Ω⁻¹ : A) := by rw [hcomm_Ωuinv]
      _ = ((Ω : A) - 1) * (↑u⁻¹ : A) := by simp [mul_assoc]

theorem cayleyExp_krein_isometry {Ω η : A} (hη : IsKreinSkew Ω η)
    (u : Aˣ) (hu : (u : A) = 1 + η) :
    star (cayleyExp η u) * Ω * cayleyExp η u = Ω := by
  have hη' : star η * Ω = -(Ω * η) := eq_neg_of_add_eq_zero_left hη
  have hplus : star (u : A) * Ω = Ω * (1 - η) := by
    rw [hu, star_add, star_one, add_mul, one_mul, hη']; noncomm_ring
  have hminus : star (1 - η) * Ω = Ω * (u : A) := by
    rw [star_sub, star_one, sub_mul, one_mul, hη', hu]; noncomm_ring
  have hL : star (cayleyExp η u) = star (↑u⁻¹ : A) * star (1 - η) := by
    rw [cayleyExp, star_mul]
  have hR : cayleyExp η u = (↑u⁻¹ : A) * (1 - η) := cayleyExp_comm_form η u hu
  calc
    star (cayleyExp η u) * Ω * cayleyExp η u
      = star (↑u⁻¹ : A) * (star (1 - η) * Ω) * ((↑u⁻¹ : A) * (1 - η)) := by
          rw [hL, hR]; simp only [mul_assoc]
    _ = star (↑u⁻¹ : A) * (Ω * (u : A)) * ((↑u⁻¹ : A) * (1 - η)) := by rw [hminus]
    _ = star (↑u⁻¹ : A) * (Ω * (1 - η)) := by
          simp only [mul_assoc, Units.mul_inv_cancel_left]
    _ = star (↑u⁻¹ : A) * (star (u : A) * Ω) := by rw [← hplus]
    _ = (star (↑u⁻¹ : A) * star (u : A)) * Ω := by rw [← mul_assoc]
    _ = star ((u : A) * (↑u⁻¹ : A)) * Ω := by rw [← star_mul]
    _ = Ω := by simp

def cayleyKreinUnit {Ω : Aˣ} {η : A} (hη : IsKreinSkew (Ω : A) η)
    (u : Aˣ) (hu : (u : A) = 1 + η) : Aˣ :=
  let _ := hη
  let _ := hu
  Ω⁻¹ * unitStar u * Ω * u⁻¹

theorem cayleyKreinUnit_val {Ω : Aˣ} {η : A} (hη : IsKreinSkew (Ω : A) η)
    (u : Aˣ) (hu : (u : A) = 1 + η) :
    (cayleyKreinUnit hη u hu : A) = cayleyExp η u := by
  have hη' : star η * (Ω : A) = -((Ω : A) * η) := eq_neg_of_add_eq_zero_left hη
  have h1minus : (↑Ω⁻¹ : A) * star (u : A) * (Ω : A) = 1 - η := by
    have hplus : star (u : A) * (Ω : A) = (Ω : A) * (1 - η) := by
      rw [hu, star_add, star_one, add_mul, one_mul, hη']; noncomm_ring
    simpa [mul_assoc] using congrArg ((↑Ω⁻¹ : A) * ·) hplus
  simp [cayleyKreinUnit, cayleyExp, h1minus]

theorem cayleyKreinUnit_isKreinUnit {Ω : Aˣ} {η : A} (hη : IsKreinSkew (Ω : A) η)
    (u : Aˣ) (hu : (u : A) = 1 + η) :
    IsKreinUnit (Ω : A) (cayleyKreinUnit hη u hu) := by
  unfold IsKreinUnit
  rw [cayleyKreinUnit_val]
  exact cayleyExp_krein_isometry hη u hu

def cayleyUnitaryUnit {ξ : A} (hξ : IsSkewAdjoint ξ) (u : Aˣ) (hu : (u : A) = 1 + ξ) : Aˣ :=
  cayleyKreinUnit (Ω := (1 : Aˣ)) (by
    change star ξ * 1 + 1 * ξ = 0
    rw [mul_one, one_mul, hξ]
    exact neg_add_cancel ξ) u hu

theorem cayleyUnitaryUnit_isUnitaryUnit {ξ : A} (hξ : IsSkewAdjoint ξ)
    (u : Aˣ) (hu : (u : A) = 1 + ξ) :
    IsUnitaryUnit (cayleyUnitaryUnit hξ u hu) := by
  have h := cayleyKreinUnit_isKreinUnit (Ω := (1 : Aˣ)) (by
    change star ξ * 1 + 1 * ξ = 0
    rw [mul_one, one_mul, hξ]
    exact neg_add_cancel ξ) u hu
  simpa [IsUnitaryUnit, IsKreinUnit, cayleyUnitaryUnit] using h

/-- Rational Cayley exponential lifting `(ξ, η) ∈ u(A) ⊕ u(A, Ω)` into `U(A) × U(A, Ω)`
acting via `ChiralKreinCayleyDicksonBridge.chiralCDAct` on `OpCD A Ω`. -/
def cayleyChiralCDAct {Ω : Aˣ} {ξ η : A}
    (hξ : IsSkewAdjoint ξ) (hη : IsKreinSkew (Ω : A) η)
    (uξ uη : Aˣ) (huξ : (uξ : A) = 1 + ξ) (huη : (uη : A) = 1 + η) :
    OpCD A (Ω : A) ≃⋆+* OpCD A (Ω : A) :=
  chiralCDAct (cayleyUnitaryUnit hξ uξ huξ) (cayleyKreinUnit hη uη huη)
    (cayleyUnitaryUnit_isUnitaryUnit hξ uξ huξ)
    (cayleyKreinUnit_isKreinUnit hη uη huη)

end MobiusAndCayleyR3

/-- **R3-A Master Synthesis Theorem**: Connes cocycle intertwining and star law,
simultaneous Krein-adjoint and `OpCD` congruence-cocycle transport, modular-fixed
self-adjoint Cayley squashing, and rational Cayley Lie-to-group lifting. -/
theorem master_tomita_mobius_krein_r3_synthesis
    {A : Type*} [Ring A] [StarRing A]
    (ΩA ΩB : Aˣ) [hΩA : Fact (IsSelfAdjoint (ΩA : A))] [hΩB : Fact (IsSelfAdjoint (ΩB : A))]
    (u : Aˣ) (hcong : star (u : A) * (ΩB : A) * (u : A) = (ΩA : A))
    (uΩ : Aˣ) (huΩ : (uΩ : A) = (ΩA : A) + 1)
    (ξ η : A) (hξ : IsSkewAdjoint ξ) (hη : IsKreinSkew (ΩA : A) η)
    (uξ uη : Aˣ) (huξ : (uξ : A) = 1 + ξ) (huη : (uη : A) = 1 + η)
    (M : Block2 A) (x : A) :
    (modularAut ΩB x = (connesCocycle ΩB ΩA : A) * modularAut ΩA x * (↑(connesCocycle ΩB ΩA)⁻¹ : A) ∧
      star (connesCocycle ΩB ΩA : A) = (modularAut ΩA).symm (connesCocycle ΩB ΩA : A)) ∧
    (blockCongruenceEquiv (StarRingEquiv.refl : A ≃⋆+* A) u (kreinAdj ΩA M) =
        kreinAdj ΩB (blockCongruenceEquiv (StarRingEquiv.refl : A ≃⋆+* A) u M) ∧
      leftCol (ΩB : A) (blockCongruenceEquiv (StarRingEquiv.refl : A ≃⋆+* A) u M) =
        OpCD.liftEquiv (StarRingEquiv.refl : A ≃⋆+* A) u hcong (leftCol (ΩA : A) M)) ∧
    (IsSelfAdjoint (cayleySquashUnit (ΩA : A) uΩ) ∧
      modularAut ΩA (cayleySquashUnit (ΩA : A) uΩ) = cayleySquashUnit (ΩA : A) uΩ) ∧
    (IsUnitaryUnit (cayleyUnitaryUnit hξ uξ huξ) ∧
      IsKreinUnit (ΩA : A) (cayleyKreinUnit hη uη huη)) := by
  refine ⟨⟨connesCocycle_intertwine ΩB ΩA x,
      connesCocycle_star_eq hΩB.out hΩA.out⟩,
    blockCongruenceEquiv_kreinAdj_and_leftCol (StarRingEquiv.refl : A ≃⋆+* A) u hcong M,
    cayleySquash_selfAdjoint_and_modularFixed hΩA.out uΩ huΩ,
    ⟨cayleyUnitaryUnit_isUnitaryUnit hξ uξ huξ,
      cayleyKreinUnit_isKreinUnit hη uη huη⟩⟩

/-! ## R3-B (F11-F12): Universal Automorphy Law & Three `Cl(1,1)` Geometries -/

section UniversalAutomorphy

variable {A : Type*} [Ring A]

/-- Cayley transform block matrix `!![1, -1; 1, 1]` on `Block2 A`. -/
def cayleyMatrix : Block2 A := !![(1 : A), -1; 1, 1]

/-- Automorphy 1-cocycle `j(G, z) = G 1 0 * z + G 1 1`. -/
def automorphyJ (G : Block2 A) (z : A) : A := G 1 0 * z + G 1 1

/-- Noncommutative cocycle chain rule `j(G₁ G₂, z) = j(G₁, G₂·z) * j(G₂, z)` and Möbius
action composition law. -/
theorem automorphyJ_cocycle_and_mobius_comp (G₁ G₂ : Block2 A) (z : A) (u₂ u₁ : Aˣ)
    (hu₂ : (u₂ : A) = automorphyJ G₂ z)
    (hu₁ : (u₁ : A) = automorphyJ G₁ (ringMobiusBlock G₂ z u₂)) :
    ((u₁ * u₂ : Aˣ) : A) = automorphyJ (G₁ * G₂) z ∧
    ringMobiusBlock (G₁ * G₂) z (u₁ * u₂) = ringMobiusBlock G₁ (ringMobiusBlock G₂ z u₂) u₁ :=
  ringMobiusBlock_comp G₁ G₂ z u₂ u₁ hu₂ hu₁

/-- **F12 Weight-2 Noncommutative Power Defect**: `(j₁ * j₂)^2 - j₁^2 * j₂^2 = j₁ * [j₂, j₁] * j₂`. -/
theorem noncomm_weight2_power_defect (j₁ j₂ : A) :
    (j₁ * j₂) * (j₁ * j₂) - (j₁ * j₁) * (j₂ * j₂) = j₁ * (j₂ * j₁ - j₁ * j₂) * j₂ := by
  noncomm_ring

/-- **F12 Concrete `Mat2C` Witness**: `(J_plus * J_minus)^2 ≠ J_plus^2 * J_minus^2`. -/
theorem noncomm_weight2_power_defect_Mat2C :
    (J_plus * J_minus) * (J_plus * J_minus) ≠ (J_plus * J_plus) * (J_minus * J_minus) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  norm_num [J_plus, J_minus, Matrix.mul_apply, Fin.sum_univ_two] at h00

variable [StarRing A]

/-- Hermitian kernel `K_J(z₁, z₂) = z₁* * J 0 0 * z₂ + z₁* * J 0 1 + J 1 0 * z₂ + J 1 1`. -/
def hermKernel (J : Block2 A) (z₁ z₂ : A) : A :=
  star z₁ * J 0 0 * z₂ + star z₁ * J 0 1 + J 1 0 * z₂ + J 1 1

theorem hermKernel_gradeEps (w₁ w₂ : A) :
    hermKernel (gradeEps : Block2 A) w₁ w₂ = star w₁ * w₂ - 1 := by
  simp [hermKernel, gradeEps, twisted, sub_eq_add_neg]

theorem hermKernel_sheetSwap (z₁ z₂ : A) :
    hermKernel (sheetSwap : Block2 A) z₁ z₂ = star z₁ + z₂ := by
  simp [hermKernel, sheetSwap]

theorem hermKernel_bivectorK (z₁ z₂ : A) :
    hermKernel (bivectorK : Block2 A) z₁ z₂ = star z₁ - z₂ := by
  simp [hermKernel, bivectorK, negative, sub_eq_add_neg]

theorem hermKernel_diag_selfAdjoint {J : Block2 A} (hJ : Jᴴ = J) (z : A) :
    IsSelfAdjoint (hermKernel J z z) := by
  have h00 : star (J 0 0) = J 0 0 := by simpa using congrFun (congrFun hJ 0) 0
  have h01 : star (J 1 0) = J 0 1 := by simpa using congrFun (congrFun hJ 0) 1
  have h10 : star (J 0 1) = J 1 0 := by simpa using congrFun (congrFun hJ 1) 0
  have h11 : star (J 1 1) = J 1 1 := by simpa using congrFun (congrFun hJ 1) 1
  show star (hermKernel J z z) = hermKernel J z z
  simp only [hermKernel, star_add, star_mul, star_star, h00, h01, h10, h11]
  noncomm_ring

/-- **Universal Noncommutative Automorphy Law**:
Whenever `Gᴴ * J * G = J`, `j(G, z₁)* * K_J(G·z₁, G·z₂) * j(G, z₂) = K_J(z₁, z₂)`. -/
theorem hermKernel_mobius_automorphy {J G : Block2 A} (hG : Gᴴ * J * G = J)
    (z₁ z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = automorphyJ G z₁) (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) * hermKernel J (ringMobiusBlock G z₁ u₁) (ringMobiusBlock G z₂ u₂) * (u₂ : A) =
      hermKernel J z₁ z₂ := by
  have h00 := congrFun (congrFun hG 0) 0
  have h01 := congrFun (congrFun hG 0) 1
  have h10 := congrFun (congrFun hG 1) 0
  have h11 := congrFun (congrFun hG 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] at h00 h01 h10 h11
  set n₁ : A := G 0 0 * z₁ + G 0 1
  set n₂ : A := G 0 0 * z₂ + G 0 1
  have hl : star (u₁ : A) * star (ringMobiusBlock G z₁ u₁) = star n₁ := by
    simp only [ringMobiusBlock, star_mul]
    calc
      star (u₁ : A) * (star (↑u₁⁻¹ : A) * star n₁)
        = (star (u₁ : A) * star (↑u₁⁻¹ : A)) * star n₁ := by rw [mul_assoc]
      _ = star ((↑u₁⁻¹ : A) * (u₁ : A)) * star n₁ := by rw [← star_mul]
      _ = star n₁ := by simp
  have hr : ringMobiusBlock G z₂ u₂ * (u₂ : A) = n₂ := by
    simp [n₂, ringMobiusBlock, mul_assoc]
  calc
    star (u₁ : A) * hermKernel J (ringMobiusBlock G z₁ u₁) (ringMobiusBlock G z₂ u₂) * (u₂ : A)
      = (star (u₁ : A) * star (ringMobiusBlock G z₁ u₁)) * J 0 0 * (ringMobiusBlock G z₂ u₂ * (u₂ : A)) +
        (star (u₁ : A) * star (ringMobiusBlock G z₁ u₁)) * J 0 1 * (u₂ : A) +
        star (u₁ : A) * J 1 0 * (ringMobiusBlock G z₂ u₂ * (u₂ : A)) +
        star (u₁ : A) * J 1 1 * (u₂ : A) := by
          simp only [hermKernel]; noncomm_ring
    _ = star n₁ * J 0 0 * n₂ + star n₁ * J 0 1 * (u₂ : A) +
        star (u₁ : A) * J 1 0 * n₂ + star (u₁ : A) * J 1 1 * (u₂ : A) := by rw [hl, hr]
    _ = star z₁ * ((star (G 0 0) * J 0 0 + star (G 1 0) * J 1 0) * G 0 0 +
          (star (G 0 0) * J 0 1 + star (G 1 0) * J 1 1) * G 1 0) * z₂ +
        star z₁ * ((star (G 0 0) * J 0 0 + star (G 1 0) * J 1 0) * G 0 1 +
          (star (G 0 0) * J 0 1 + star (G 1 0) * J 1 1) * G 1 1) +
        ((star (G 0 1) * J 0 0 + star (G 1 1) * J 1 0) * G 0 0 +
          (star (G 0 1) * J 0 1 + star (G 1 1) * J 1 1) * G 1 0) * z₂ +
        ((star (G 0 1) * J 0 0 + star (G 1 1) * J 1 0) * G 0 1 +
          (star (G 0 1) * J 0 1 + star (G 1 1) * J 1 1) * G 1 1) := by
            simp only [n₁, n₂, hu₁, hu₂, automorphyJ, star_add, star_mul]; noncomm_ring
    _ = hermKernel J z₁ z₂ := by rw [h00, h01, h10, h11]; rfl

theorem disk_kernel_automorphy {G : Block2 A} (hG : Gᴴ * gradeEps * G = gradeEps)
    (w₁ w₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = automorphyJ G w₁) (hu₂ : (u₂ : A) = automorphyJ G w₂) :
    star (u₁ : A) * (1 - star (ringMobiusBlock G w₁ u₁) * ringMobiusBlock G w₂ u₂) * (u₂ : A) =
      1 - star w₁ * w₂ := by
  have h := hermKernel_mobius_automorphy hG w₁ w₂ u₁ u₂ hu₁ hu₂
  rw [hermKernel_gradeEps, hermKernel_gradeEps] at h
  have hneg := congrArg Neg.neg h
  calc
    star (u₁ : A) * (1 - star (ringMobiusBlock G w₁ u₁) * ringMobiusBlock G w₂ u₂) * (u₂ : A)
        = -(star (u₁ : A) * (star (ringMobiusBlock G w₁ u₁) * ringMobiusBlock G w₂ u₂ - 1) * (u₂ : A)) := by
            noncomm_ring
    _ = -(star w₁ * w₂ - 1) := hneg
    _ = 1 - star w₁ * w₂ := by abel

theorem halfSpace_kernel_automorphy {G : Block2 A} (hG : Gᴴ * sheetSwap * G = sheetSwap)
    (z₁ z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = automorphyJ G z₁) (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    star (u₁ : A) * (star (ringMobiusBlock G z₁ u₁) + ringMobiusBlock G z₂ u₂) * (u₂ : A) =
      star z₁ + z₂ := by
  have h := hermKernel_mobius_automorphy hG z₁ z₂ u₁ u₂ hu₁ hu₂
  rw [hermKernel_sheetSwap, hermKernel_sheetSwap] at h
  exact h

/-- **F11 Siegel Hermitian-Symplectic Boundary & Weight-2 Difference Law**:
Symmetries preserving `bivectorK` preserve self-adjointness (`H(A)`) and obey
`u₁* * (G·z₁ - G·z₂) * u₂ = z₁ - z₂` without requiring centrality or `ad - bc`. -/
theorem siegel_symplectic_boundary_and_diff {G : Block2 A} (hG : Gᴴ * bivectorK * G = bivectorK)
    (z₁ z₂ : A) (hz₁ : IsSelfAdjoint z₁) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = automorphyJ G z₁) (hu₂ : (u₂ : A) = automorphyJ G z₂) :
    IsSelfAdjoint (ringMobiusBlock G z₁ u₁) ∧
    star (u₁ : A) * (ringMobiusBlock G z₁ u₁ - ringMobiusBlock G z₂ u₂) * (u₂ : A) = z₁ - z₂ := by
  have hself : star (u₁ : A) * (star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁) * (u₁ : A) = 0 := by
    have h := hermKernel_mobius_automorphy hG z₁ z₁ u₁ u₁ hu₁ hu₁
    rw [hermKernel_bivectorK, hermKernel_bivectorK, hz₁.star_eq, sub_self] at h
    exact h
  have hsa : IsSelfAdjoint (ringMobiusBlock G z₁ u₁) := by
    show star (ringMobiusBlock G z₁ u₁) = ringMobiusBlock G z₁ u₁
    have hmul := congrArg (fun t => star (↑u₁⁻¹ : A) * t * (↑u₁⁻¹ : A)) hself
    have hkill : star (↑u₁⁻¹ : A) *
        (star (u₁ : A) * (star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁) * (u₁ : A)) *
        (↑u₁⁻¹ : A) = star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁ := by
      calc
        star (↑u₁⁻¹ : A) *
            (star (u₁ : A) * (star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁) * (u₁ : A)) *
            (↑u₁⁻¹ : A)
          = (star (↑u₁⁻¹ : A) * star (u₁ : A)) *
              (star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁) *
              ((u₁ : A) * (↑u₁⁻¹ : A)) := by noncomm_ring
        _ = star ((u₁ : A) * (↑u₁⁻¹ : A)) *
              (star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁) * 1 := by
                rw [← star_mul, Units.mul_inv]
        _ = star (ringMobiusBlock G z₁ u₁) - ringMobiusBlock G z₁ u₁ := by simp
    rw [hkill, mul_zero, zero_mul] at hmul
    exact sub_eq_zero.mp hmul
  refine ⟨hsa, ?_⟩
  have hdiff := hermKernel_mobius_automorphy hG z₁ z₂ u₁ u₂ hu₁ hu₂
  rw [hermKernel_bivectorK, hermKernel_bivectorK, hz₁.star_eq, hsa.star_eq] at hdiff
  exact hdiff

theorem cayleyMatrix_conj_gradeEps :
    (cayleyMatrix : Block2 A)ᴴ * gradeEps * cayleyMatrix = !![(0 : A), -2; -2, 0] := by
  refine block2_ext_iff.mpr ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [cayleyMatrix, gradeEps, twisted, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      star_one, star_neg, add_zero, zero_add, one_mul, mul_one,
      neg_mul, mul_neg, neg_neg, neg_zero, ← one_add_one_eq_two, neg_add] <;>
    abel

theorem diskKernel_cayleySquash (z₁ z₂ : A) (u₁ u₂ : Aˣ)
    (hu₁ : (u₁ : A) = z₁ + 1) (hu₂ : (u₂ : A) = z₂ + 1) :
    star (u₁ : A) * (1 - star (cayleySquashUnit z₁ u₁) * cayleySquashUnit z₂ u₂) * (u₂ : A) =
      (2 : A) * (star z₁ + z₂) := by
  have hl : star (u₁ : A) * star (cayleySquashUnit z₁ u₁) = star (z₁ - 1) := by
    simp only [cayleySquashUnit, star_mul]
    calc
      star (u₁ : A) * (star (↑u₁⁻¹ : A) * star (z₁ - 1))
        = (star (u₁ : A) * star (↑u₁⁻¹ : A)) * star (z₁ - 1) := by rw [mul_assoc]
      _ = star ((↑u₁⁻¹ : A) * (u₁ : A)) * star (z₁ - 1) := by rw [← star_mul]
      _ = star (z₁ - 1) := by simp
  have hr : cayleySquashUnit z₂ u₂ * (u₂ : A) = z₂ - 1 := by simp [cayleySquashUnit, mul_assoc]
  calc
    star (u₁ : A) * (1 - star (cayleySquashUnit z₁ u₁) * cayleySquashUnit z₂ u₂) * (u₂ : A)
      = star (u₁ : A) * (u₂ : A) -
        (star (u₁ : A) * star (cayleySquashUnit z₁ u₁)) * (cayleySquashUnit z₂ u₂ * (u₂ : A)) := by
          noncomm_ring
    _ = star (z₁ + 1) * (z₂ + 1) - star (z₁ - 1) * (z₂ - 1) := by rw [hl, hr, hu₁, hu₂]
    _ = (2 : A) * (star z₁ + z₂) := by simp only [star_add, star_sub, star_one]; noncomm_ring

/-- Functorial lift of a `J`-unitary Möbius transformation `G` on the bundle
`z ↦ OpCD A (hermKernel J z z)` via `opCDCongruenceEquiv` (`OpCD.liftEquiv`). -/
def mobiusOpCDLift {J G : Block2 A} (hJ : Jᴴ = J) (hG : Gᴴ * J * G = J)
    (z : A) (u : Aˣ) (hu : (u : A) = automorphyJ G z) :
    letI : Fact (IsSelfAdjoint (hermKernel J z z)) := ⟨hermKernel_diag_selfAdjoint hJ z⟩
    letI : Fact (IsSelfAdjoint (hermKernel J (ringMobiusBlock G z u) (ringMobiusBlock G z u))) :=
      ⟨hermKernel_diag_selfAdjoint hJ (ringMobiusBlock G z u)⟩
    OpCD A (hermKernel J z z) ≃⋆+*
      OpCD A (hermKernel J (ringMobiusBlock G z u) (ringMobiusBlock G z u)) :=
  letI : Fact (IsSelfAdjoint (hermKernel J z z)) := ⟨hermKernel_diag_selfAdjoint hJ z⟩
  letI : Fact (IsSelfAdjoint (hermKernel J (ringMobiusBlock G z u) (ringMobiusBlock G z u))) :=
    ⟨hermKernel_diag_selfAdjoint hJ (ringMobiusBlock G z u)⟩
  opCDCongruenceEquiv u (hermKernel_mobius_automorphy hG z z u u hu hu)

theorem mobiusOpCDLift_comp {J G₁ G₂ : Block2 A} (hJ : Jᴴ = J)
    (hG₁ : G₁ᴴ * J * G₁ = J) (hG₂ : G₂ᴴ * J * G₂ = J)
    (z : A) (u₂ u₁ : Aˣ)
    (hu₂ : (u₂ : A) = automorphyJ G₂ z)
    (hu₁ : (u₁ : A) = automorphyJ G₁ (ringMobiusBlock G₂ z u₂))
    (x : OpCD A (hermKernel J z z)) :
    (mobiusOpCDLift hJ hG₁ (ringMobiusBlock G₂ z u₂) u₁ hu₁
      (mobiusOpCDLift hJ hG₂ z u₂ hu₂ x)).p = x.p ∧
    (mobiusOpCDLift hJ hG₁ (ringMobiusBlock G₂ z u₂) u₁ hu₁
      (mobiusOpCDLift hJ hG₂ z u₂ hu₂ x)).q = ((u₁ * u₂ : Aˣ) : A) * x.q := by
  constructor
  · rfl
  · change (u₁ : A) * ((u₂ : A) * x.q) = ((u₁ * u₂ : Aˣ) : A) * x.q
    rw [Units.val_mul, mul_assoc]

end UniversalAutomorphy

end InfoGeometry.OperatorAlgebra.TomitaMobiusKreinR3Bridge

end
