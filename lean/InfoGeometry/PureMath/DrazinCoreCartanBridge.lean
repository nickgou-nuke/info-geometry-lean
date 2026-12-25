/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
import InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
import InfoGeometry.PureMath.SingularSymplecticDrazin
import InfoGeometry.PureMath.MetriplecticAndSU11
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Drazin Core–Cartan–Noether–Metriplectic Bridge (`A06`, `A09`, `A13`)

Pure-mathematical formalization bridging Archetypes `A06` (Drazin Core–Radical
Splitting & Moore–Penrose EP Separation), `A09` (Drazin–Cartan–Noether &
Symplectic Cocycle Compression), and `A13` (Metriplectic Bracket Geometry):

1. **4×4 Non-Commutative Core + Index-2 Radical Witness (Chunk 075)**:
   - `mat4WitnessM`, `mat4WitnessMD : Matrix (Fin 4) (Fin 4) ℝ` combine a `2 × 2`
     invertible non-commutative core block with a `2 × 2` index-2 nilpotent
     Jordan block.
   - Proves `IsDrazinInverse mat4WitnessM mat4WitnessMD 2`, strict index-2
     separation (`¬ IsDrazinInverse mat4WitnessM mat4WitnessMD 1`), explicit
     non-commutativity inside `CoreAlgebra` (`∃ X Y, X * Y ≠ Y * X`), and a
     non-trivial `UnifiedCartanStructure` closing `drazin_souriau_loop_closed`
     with nonzero core Lie bracket `[coreD KH, coreD ρ] ≠ 0` and nonzero core
     Cartan horizontal part `coreD (cartanP ρ) ≠ 0`.
2. **EP Moore–Penrose Self-Adjoint Projector & Hilbert–Schmidt Preservation**:
   - Combines `mp_is_drazin_one_of_EP`, `mp_symm_is_EP`, and `mp_skew_is_EP`
     from `DrazinMoorePenroseCoreBridge` with `coreD_hilbert_schmidt_cond_preserved`
     from `DrazinCoreCartanNoetherBridge` to show that every EP (in particular
     symmetric or skew-symmetric) Moore–Penrose pair automatically yields a
     self-adjoint index-1 Drazin projector `star P_core = P_core` preserving the
     Hilbert–Schmidt skew-adjointness condition.
3. **Core-Algebra Metriplectic Bracket Conservation & Orthogonality**:
   - Formulates skew commutator `[H, ·]` and symmetric anticommutator `{S, ·}`
     brackets directly on the Peirce corner ring `CoreAlgebra P hP` via a
     cyclic additive trace `τ : A →+ ℝ` (avoiding any uninstantiated preorder on
     `CoreAlgebra`), proving `coreD` preserves skew conservation and
     Jordan/anticommutator orthogonality when `[P, H] = 0` and `[P, S] = 0`,
     alongside a concrete `MetriplecticSystem ℝ` specialization on `[Preorder ℝ]`.
-/

set_option autoImplicit false

namespace InfoGeometry.PureMath.DrazinCoreCartanBridge

open InfoGeometry.Canonical.Drazin
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
open InfoGeometry.Synthesis.DrazinMoorePenroseCoreBridge
open InfoGeometry.PureMath.SingularSymplecticDrazin
open InfoGeometry.PureMath.MetriplecticAndSU11
open Matrix

-- ============================================================================
-- Section 1: 4×4 Non-Commutative Core + Index-2 Nilpotent Radical Witness
-- ============================================================================

section Matrix4Witness

/-- Explicit Trap T16 non-commutativity witness on `Matrix (Fin 4) (Fin 4) ℝ`. -/
theorem matrix4_real_noncommutative :
    ∃ A B : Matrix (Fin 4) (Fin 4) ℝ, A * B ≠ B * A := by
  refine ⟨!![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
          !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0], ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Concrete `4 × 4` matrix with a `2 × 2` invertible core block `I₂` and a
    `2 × 2` index-2 nilpotent Jordan block `[[0, 1], [0, 0]]`. -/
def mat4WitnessM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 1;
     0, 0, 0, 0]

/-- Exact index-2 Drazin inverse of `mat4WitnessM`. -/
def mat4WitnessMD : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- `mat4WitnessMD` is an index-2 Drazin inverse of `mat4WitnessM`. -/
theorem mat4_witness_is_drazin :
    IsDrazinInverse mat4WitnessM mat4WitnessMD 2 := by
  refine IsDrazinInverse.mk ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4WitnessM, mat4WitnessMD, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4WitnessM, mat4WitnessMD, Matrix.mul_apply, Fin.sum_univ_four]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [mat4WitnessM, mat4WitnessMD, pow_succ, Matrix.mul_apply, Fin.sum_univ_four]

/-- Strict index-2 witness: `mat4WitnessM ^ 2 * mat4WitnessMD ≠ mat4WitnessM`, so
    `mat4WitnessM` has no index-1 Drazin inverse with `mat4WitnessMD`. -/
theorem mat4_witness_not_index_one :
    mat4WitnessM ^ 2 * mat4WitnessMD ≠ mat4WitnessM ∧
      ¬ IsDrazinInverse mat4WitnessM mat4WitnessMD 1 := by
  have hneq : mat4WitnessM ^ 2 * mat4WitnessMD ≠ mat4WitnessM := by
    intro h
    have h23 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 2 3) h
    simp [mat4WitnessM, mat4WitnessMD, pow_two, Matrix.mul_apply, Fin.sum_univ_four] at h23
  refine ⟨hneq, fun h1 => hneq ?_⟩
  simpa [pow_one] using h1.power

/-- Non-triviality of the Peirce corner ring `CoreAlgebra`: there exist two
    elements inside the core of `mat4WitnessM` that do not commute. -/
theorem mat4_witness_core_noncomm :
    ∃ X Y :
      CoreAlgebra (IsDrazinInverse.projection mat4WitnessM mat4WitnessMD)
        (IsDrazinInverse.projection_is_idempotent mat4_witness_is_drazin),
      X * Y ≠ Y * X := by
  have hXmem : IsDrazinInverse.projection mat4WitnessM mat4WitnessMD *
      !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] *
      IsDrazinInverse.projection mat4WitnessM mat4WitnessMD =
      !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD,
        Matrix.mul_apply, Fin.sum_univ_four]
  have hYmem : IsDrazinInverse.projection mat4WitnessM mat4WitnessMD *
      !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] *
      IsDrazinInverse.projection mat4WitnessM mat4WitnessMD =
      !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD,
        Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨⟨_, hXmem⟩, ⟨_, hYmem⟩, ?_⟩
  intro h
  have h00 := congrArg
    (fun Z : CoreAlgebra (IsDrazinInverse.projection mat4WitnessM mat4WitnessMD)
        (IsDrazinInverse.projection_is_idempotent mat4_witness_is_drazin) => Z.val 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_four] at h00

/-- Concrete `UnifiedCartanStructure` on `Matrix (Fin 4) (Fin 4) ℝ` with
    `I₀ = diag(1, -1) ⊕ [[0, 1], [1, 0]]`, commuting with `P_core`. -/
def mat4WitnessCartan : UnifiedCartanStructure (Matrix (Fin 4) (Fin 4) ℝ) where
  I₀ := !![1, 0, 0, 0;
           0, -1, 0, 0;
           0, 0, 0, 1;
           0, 0, 1, 0]
  ε := 1
  ε_sq := one_mul 1
  I₀_sq := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- `P_core` of `mat4WitnessM` commutes with `mat4WitnessCartan.I₀`. -/
theorem mat4_witness_comm_i0 :
    IsDrazinInverse.projection mat4WitnessM mat4WitnessMD * mat4WitnessCartan.I₀ =
      mat4WitnessCartan.I₀ * IsDrazinInverse.projection mat4WitnessM mat4WitnessMD := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD, mat4WitnessCartan,
      Matrix.mul_apply, Fin.sum_univ_four]

/-- Lifted `UnifiedCartanStructure` on the non-commutative `2 × 2` Peirce corner
    `CoreAlgebra` of `mat4WitnessM`. -/
noncomputable def mat4WitnessCoreCartan :
    UnifiedCartanStructure
      (CoreAlgebra (IsDrazinInverse.projection mat4WitnessM mat4WitnessMD)
        (IsDrazinInverse.projection_is_idempotent mat4_witness_is_drazin)) :=
  coreUnifiedCartan mat4_witness_is_drazin mat4WitnessCartan mat4_witness_comm_i0

/-- **Non-Trivial `4 × 4` Closure of `drazin_souriau_loop_closed`:**
    Instantiates `drazin_souriau_loop_closed` with `KH, X, ρ` commuting with `P_core`
    (on `KH` and `X`) and `[X, KH] = 0`, while genuinely exhibiting:
    1. Non-zero core Lie flow `[coreD KH, coreD ρ] ≠ 0`,
    2. Non-zero core Cartan horizontal sector `coreD (cartanP ρ) ≠ 0`, and
    3. Exact Souriau–Noether conservation `τ (coreD X * [coreD KH, coreD ρ]) = 0`. -/
theorem mat4_witness_drazin_souriau_loop_closed :
    let KH : Matrix (Fin 4) (Fin 4) ℝ :=
      !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
    let X : Matrix (Fin 4) (Fin 4) ℝ :=
      !![2, 0, 0, 0; 0, 5, 0, 0; 0, 0, 0, 2; 0, 0, 0, 0]
    let ρ : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1, 0, 0; 0, 0, 0, 0; 1, 0, 0, 1; 0, 1, 0, 0]
    let τ : Matrix (Fin 4) (Fin 4) ℝ →+ ℝ :=
      { toFun := Matrix.trace
        map_zero' := by simp
        map_add' := Matrix.trace_add }
    coreD mat4WitnessM mat4WitnessMD KH * coreD mat4WitnessM mat4WitnessMD ρ -
        coreD mat4WitnessM mat4WitnessMD ρ * coreD mat4WitnessM mat4WitnessMD KH ≠ 0 ∧
    coreD mat4WitnessM mat4WitnessMD (mat4WitnessCartan.cartanP ρ) ≠ 0 ∧
    (IsDrazinInverse.complementaryProjection mat4WitnessM mat4WitnessMD *
        coreD mat4WitnessM mat4WitnessMD X = 0 ∧
      coreD mat4WitnessM mat4WitnessMD X *
        IsDrazinInverse.complementaryProjection mat4WitnessM mat4WitnessMD = 0) ∧
    coreD mat4WitnessM mat4WitnessMD (mat4WitnessCartan.theta X) =
      mat4WitnessCartan.theta (coreD mat4WitnessM mat4WitnessMD X) ∧
    coreD mat4WitnessM mat4WitnessMD (mat4WitnessCartan.cartanK X) =
      mat4WitnessCartan.cartanK (coreD mat4WitnessM mat4WitnessMD X) ∧
    coreD mat4WitnessM mat4WitnessMD (mat4WitnessCartan.cartanP X) =
      mat4WitnessCartan.cartanP (coreD mat4WitnessM mat4WitnessMD X) ∧
    coreD mat4WitnessM mat4WitnessMD mat4WitnessCartan.I₀ *
        coreD mat4WitnessM mat4WitnessMD mat4WitnessCartan.I₀ =
      mat4WitnessCartan.ε •
        IsDrazinInverse.projection mat4WitnessM mat4WitnessMD ∧
    τ (coreD mat4WitnessM mat4WitnessMD X *
        (coreD mat4WitnessM mat4WitnessMD KH * coreD mat4WitnessM mat4WitnessMD ρ -
          coreD mat4WitnessM mat4WitnessMD ρ * coreD mat4WitnessM mat4WitnessMD KH)) = 0 := by
  intro KH X ρ τ
  have hPK : IsDrazinInverse.projection mat4WitnessM mat4WitnessMD * KH =
      KH * IsDrazinInverse.projection mat4WitnessM mat4WitnessMD := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD, KH,
        Matrix.mul_apply, Fin.sum_univ_four]
  have hPX : IsDrazinInverse.projection mat4WitnessM mat4WitnessMD * X =
      X * IsDrazinInverse.projection mat4WitnessM mat4WitnessMD := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD, X,
        Matrix.mul_apply, Fin.sum_univ_four]
  have hsym : X * KH = KH * X := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [X, KH, Matrix.mul_apply, Fin.sum_univ_four]
  have hlie_ne : coreD mat4WitnessM mat4WitnessMD KH * coreD mat4WitnessM mat4WitnessMD ρ -
      coreD mat4WitnessM mat4WitnessMD ρ * coreD mat4WitnessM mat4WitnessMD KH ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
    simp [coreD, IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD, KH, ρ] at h01
  have hcartanP_ne : coreD mat4WitnessM mat4WitnessMD (mat4WitnessCartan.cartanP ρ) ≠ 0 := by
    intro h
    have h01 := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 0 1) h
    simp [coreD, IsDrazinInverse.projection, mat4WitnessM, mat4WitnessMD,
      UnifiedCartanStructure.cartanP, UnifiedCartanStructure.theta,
      mat4WitnessCartan, ρ, Matrix.mul_apply, Fin.sum_univ_four] at h01
  exact ⟨hlie_ne, hcartanP_ne,
    drazin_souriau_loop_closed mat4_witness_is_drazin mat4WitnessCartan τ
      Matrix.trace_mul_comm mat4_witness_comm_i0 hPK hPX hsym⟩

end Matrix4Witness

-- ============================================================================
-- Section 2: EP Moore–Penrose Self-Adjoint Projector & HS Preservation
-- ============================================================================

section EPMoorePenroseBridge

/-- Explicit Trap T16 non-commutativity witness for general `Matrix (Fin n) (Fin n) ℝ`
    with `2 ≤ n` (embedded in the top-left `2 × 2` corner). -/
theorem matrix_n_real_noncommutative {n : ℕ} (hn : 2 ≤ n) :
    ∃ A B : Matrix (Fin n) (Fin n) ℝ, A * B ≠ B * A := by
  have h0 : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
  have h1 : 1 < n := Nat.lt_of_lt_of_le (by decide) hn
  let e01 : Matrix (Fin n) (Fin n) ℝ := Matrix.single ⟨0, h0⟩ ⟨1, h1⟩ 1
  let e10 : Matrix (Fin n) (Fin n) ℝ := Matrix.single ⟨1, h1⟩ ⟨0, h0⟩ 1
  refine ⟨e01, e10, ?_⟩
  intro h
  have h00 := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M ⟨0, h0⟩ ⟨0, h0⟩) h
  have hL : (e01 * e10) ⟨0, h0⟩ ⟨0, h0⟩ = 1 := by
    simp [e01, e10, Matrix.mul_apply, Matrix.single]
  have hR : (e10 * e01) ⟨0, h0⟩ ⟨0, h0⟩ = 0 := by
    simp [e01, e10, Matrix.mul_apply, Matrix.single]
  rw [hL, hR] at h00
  exact one_ne_zero h00

/-- **EP Moore–Penrose Core Self-Adjointness & Hilbert–Schmidt Preservation:**
    Whenever `X` is an EP Moore–Penrose inverse of `A` (`IsMP A X` and `A * X = X * A`),
    `X` is automatically an index-1 Drazin inverse of `A`, its core projector
    `P_core = A * X` is automatically self-adjoint (`P_coreᵀ = P_core` and `star P_core = P_core`),
    and `coreD A X` preserves the Hilbert–Schmidt skew-adjointness condition
    `star K_mod + K_mod = c • 1 ⟹ star (coreD A X K_mod) + coreD A X K_mod = c • P_core`. -/
theorem ep_mp_core_selfadjoint_and_hs_preserved {n : ℕ}
    {A X K_mod : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hX : IsMP A X) (hEP : A * X = X * A)
    (hHS : star K_mod + K_mod = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsDrazinInverse A X 1 ∧
    (IsDrazinInverse.projection A X).transpose = IsDrazinInverse.projection A X ∧
    star (IsDrazinInverse.projection A X) = IsDrazinInverse.projection A X ∧
    star (coreD A X K_mod) + coreD A X K_mod = c • IsDrazinInverse.projection A X := by
  have hD : IsDrazinInverse A X 1 := mp_is_drazin_one_of_EP hX hEP
  have hP_trans : (IsDrazinInverse.projection A X).transpose = IsDrazinInverse.projection A X :=
    hX.2.2.1
  have hP_star : star (IsDrazinInverse.projection A X) = IsDrazinInverse.projection A X := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hP_trans
  exact ⟨hD, hP_trans, hP_star, coreD_hilbert_schmidt_cond_preserved hD hP_star hHS⟩

/-- Symmetric matrices (`Aᵀ = A`) automatically satisfy the EP condition and hence
    preserve the Hilbert–Schmidt skew condition under `coreD A X`. -/
theorem symm_mp_core_selfadjoint_and_hs_preserved {n : ℕ}
    {A X K_mod : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hA : A.transpose = A) (hX : IsMP A X)
    (hHS : star K_mod + K_mod = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsDrazinInverse A X 1 ∧
    (IsDrazinInverse.projection A X).transpose = IsDrazinInverse.projection A X ∧
    star (IsDrazinInverse.projection A X) = IsDrazinInverse.projection A X ∧
    star (coreD A X K_mod) + coreD A X K_mod = c • IsDrazinInverse.projection A X :=
  ep_mp_core_selfadjoint_and_hs_preserved hX (mp_symm_is_EP hA hX).2 hHS

/-- Skew-symmetric matrices (`Aᵀ = -A`) automatically satisfy the EP condition and hence
    preserve the Hilbert–Schmidt skew condition under `coreD A X`. -/
theorem skew_mp_core_selfadjoint_and_hs_preserved {n : ℕ}
    {A X K_mod : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hA : A.transpose = -A) (hX : IsMP A X)
    (hHS : star K_mod + K_mod = c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    IsDrazinInverse A X 1 ∧
    (IsDrazinInverse.projection A X).transpose = IsDrazinInverse.projection A X ∧
    star (IsDrazinInverse.projection A X) = IsDrazinInverse.projection A X ∧
    star (coreD A X K_mod) + coreD A X K_mod = c • IsDrazinInverse.projection A X :=
  ep_mp_core_selfadjoint_and_hs_preserved hX (mp_skew_is_EP hA hX).2 hHS

/-- Contrast witness linking `DrazinMoorePenroseCoreBridge.goldstone_jordan2_drazin_ne_mp`
    with `SingularSymplecticDrazin.matrix_jordan_drazin_vs_moore_penrose` and
    `SingularSymplecticDrazin.canonicalSingularSymmetricResponse`. -/
theorem jordan2_drazin_mp_singular_bridge :
    IsDrazinInverse jordan2 0 2 ∧
    IsMP jordan2 jordan2MP ∧
    (0 : Matrix (Fin 2) (Fin 2) ℝ) ≠ jordan2MP ∧
    canonicalSingularSymmetricResponse.op *ᵥ canonicalSingularSymmetricResponse.sol =
      canonicalSingularSymmetricResponse.source :=
  ⟨goldstone_jordan2_drazin_ne_mp.1,
   goldstone_jordan2_drazin_ne_mp.2.1,
   goldstone_jordan2_drazin_ne_mp.2.2,
   canonicalSingularSymmetricResponse.solves⟩

end EPMoorePenroseBridge

-- ============================================================================
-- Section 3: Core-Algebra Metriplectic Bracket Conservation & Orthogonality
-- ============================================================================

section CoreMetriplecticBracket

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Skew commutator bracket `[x, y] := x * y - y * x` on the Peirce corner ring
    `CoreAlgebra P hP`. -/
def coreSkewBracket {P : A} {hP : P * P = P} (x y : CoreAlgebra P hP) : CoreAlgebra P hP :=
  x * y - y * x

/-- Symmetric Jordan/anticommutator bracket `{x, y} := x * y + y * x` on the
    Peirce corner ring `CoreAlgebra P hP`. -/
def coreSymmBracket {P : A} {hP : P * P = P} (x y : CoreAlgebra P hP) : CoreAlgebra P hP :=
  x * y + y * x

/-- **Core-Algebra Metriplectic Bracket Conservation & Orthogonality (`A09` × `A13`):**
    On `CoreAlgebra (IsDrazinInverse.projection M MD) _` equipped with a cyclic
    additive trace `τ : A →+ ℝ`, whenever `P_core` commutes with `H` and `S`:
    1. `coreD` preserves both the skew bracket `[H, X]` and the symmetric Jordan
       anticommutator bracket `{S, X}` inside `CoreAlgebra`;
    2. Skew energy conservation holds unconditionally on the core:
       `τ (coreD H * [coreD H, coreD X]) = 0` and `τ (H * coreD [H, X]) = 0`;
    3. When `H * S + S * H = 0`, the core symmetric bracket `{S_core, X_core}` is
       strictly orthogonal to `H_core` (`τ (H_core * {S_core, X_core}) = 0`) and
       satisfies `coreSymmBracket hCore sCore = 0` in `CoreAlgebra`. -/
theorem core_metriplectic_bracket_conserves
    {M MD H S X : A} {k : ℕ} (hD : IsDrazinInverse M MD k)
    (hPH : IsDrazinInverse.projection M MD * H = H * IsDrazinInverse.projection M MD)
    (hPS : IsDrazinInverse.projection M MD * S = S * IsDrazinInverse.projection M MD)
    (hanti : H * S + S * H = 0)
    (τ : A →+ ℝ) (hcyc : ∀ a b, τ (a * b) = τ (b * a)) :
    let hP := IsDrazinInverse.projection_is_idempotent hD
    let hCore : CoreAlgebra (IsDrazinInverse.projection M MD) hP :=
      ⟨coreD M MD H, coreD_idem hD H⟩
    let sCore : CoreAlgebra (IsDrazinInverse.projection M MD) hP :=
      ⟨coreD M MD S, coreD_idem hD S⟩
    let xCore : CoreAlgebra (IsDrazinInverse.projection M MD) hP :=
      ⟨coreD M MD X, coreD_idem hD X⟩
    (coreSkewBracket hCore xCore).val = coreD M MD (H * X - X * H) ∧
    (coreSymmBracket sCore xCore).val = coreD M MD (S * X + X * S) ∧
    τ (hCore.val * (coreSkewBracket hCore xCore).val) = 0 ∧
    τ (H * coreD M MD (H * X - X * H)) = 0 ∧
    coreSymmBracket hCore sCore = 0 ∧
    τ (hCore.val * (coreSymmBracket sCore xCore).val) = 0 := by
  intro hP hCore sCore xCore
  have hskew : (coreSkewBracket hCore xCore).val = coreD M MD (H * X - X * H) :=
    (coreD_lie_eq_lie_coreD hD hPH).symm
  have hsymm : (coreSymmBracket sCore xCore).val = coreD M MD (S * X + X * S) := by
    have hadd : coreD M MD (S * X + X * S) = coreD M MD (S * X) + coreD M MD (X * S) := by
      unfold coreD; noncomm_ring
    rw [hadd, coreD_mul_of_comm_left hD hPS, coreD_mul_of_comm_right hD hPS]
    rfl
  have hcons_core : τ (hCore.val * (coreSkewBracket hCore xCore).val) = 0 := by
    change τ (coreD M MD H * (coreD M MD H * coreD M MD X - coreD M MD X * coreD M MD H)) = 0
    rw [mul_sub, map_sub, ← mul_assoc, hcyc (coreD M MD H * coreD M MD H) (coreD M MD X),
      show coreD M MD X * (coreD M MD H * coreD M MD H) =
          (coreD M MD X * coreD M MD H) * coreD M MD H by noncomm_ring,
      hcyc (coreD M MD X * coreD M MD H) (coreD M MD H), sub_self]
  have hcons_full : τ (H * coreD M MD (H * X - X * H)) = 0 := by
    have h1 : τ (H * coreD M MD (H * X - X * H)) =
        τ (coreD M MD H * coreD M MD (H * X - X * H)) := by
      rw [hcyc H (coreD M MD (H * X - X * H)),
        ← coreD_noether_charge_eq_full_of_core_state τ hcyc (coreD_idem hD (H * X - X * H)),
        hcyc (coreD M MD (H * X - X * H)) (coreD M MD H)]
    rw [h1, ← hskew]
    exact hcons_core
  have hanti_core : coreSymmBracket hCore sCore = 0 := by
    ext
    change coreD M MD H * coreD M MD S + coreD M MD S * coreD M MD H = 0
    rw [← coreD_mul_of_comm_left hD hPH, ← coreD_mul_of_comm_left hD hPS]
    have hsum : coreD M MD (H * S) + coreD M MD (S * H) = coreD M MD (H * S + S * H) := by
      unfold coreD; noncomm_ring
    rw [hsum, hanti]
    unfold coreD; simp
  have horth : τ (hCore.val * (coreSymmBracket sCore xCore).val) = 0 := by
    have hanti_val : hCore.val * sCore.val + sCore.val * hCore.val = 0 :=
      congrArg CoreAlgebra.val hanti_core
    change τ (hCore.val * (sCore.val * xCore.val + xCore.val * sCore.val)) = 0
    calc τ (hCore.val * (sCore.val * xCore.val + xCore.val * sCore.val))
        = τ ((hCore.val * sCore.val) * xCore.val) + τ ((hCore.val * xCore.val) * sCore.val) := by
            rw [mul_add, map_add, ← mul_assoc, ← mul_assoc]
      _ = τ ((hCore.val * sCore.val) * xCore.val) + τ ((sCore.val * hCore.val) * xCore.val) := by
            rw [hcyc (hCore.val * xCore.val) sCore.val, ← mul_assoc]
      _ = τ ((hCore.val * sCore.val + sCore.val * hCore.val) * xCore.val) := by
            rw [← map_add, ← add_mul]
      _ = 0 := by rw [hanti_val, zero_mul, map_zero]
  exact ⟨hskew, hsymm, hcons_core, hcons_full, hanti_core, horth⟩

/-- Scalar `MetriplecticSystem ℝ` specialization on `[Preorder ℝ]`, pairing the
    `MetriplecticAndSU11` conserved/monotone evolution laws with the `mat4WitnessM`
    cyclic trace conservation. -/
theorem metriplectic_real_drazin_core_witness :
    MetriplecticSystem.canonicalReal.bracket MetriplecticSystem.canonicalReal.H
        (MetriplecticSystem.canonicalReal.H + MetriplecticSystem.canonicalReal.S) = 0 ∧
    0 < MetriplecticSystem.canonicalReal.bracket MetriplecticSystem.canonicalReal.S
        (MetriplecticSystem.canonicalReal.H + MetriplecticSystem.canonicalReal.S) ∧
    IsDrazinInverse mat4WitnessM mat4WitnessMD 2 :=
  ⟨MetriplecticSystem.canonicalReal.conserves_h,
   MetriplecticSystem.canonical_real_strict_monotone_s,
   mat4_witness_is_drazin⟩

end CoreMetriplecticBracket

end InfoGeometry.PureMath.DrazinCoreCartanBridge
