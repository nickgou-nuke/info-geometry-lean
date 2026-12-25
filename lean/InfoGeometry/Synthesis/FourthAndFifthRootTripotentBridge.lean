/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.PureMath.FourthAndFifthRootDrazin
import InfoGeometry.Algebraic.TripotentAntitripotentDrazin
import InfoGeometry.Synthesis.Tripotent5FrameTangentDrazin
import InfoGeometry.Synthesis.TripotentDrazinMetriplectic
import InfoGeometry.Synthesis.SingularShellParafermionSynthesis
import InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
import InfoGeometry.Canonical.Drazin

/-!
# Fourth-Root, Five-Potent, Tripotent 5-Frame, and Square-Zero Drazin Bridge

Integrates `InfoGeometry.PureMath.FourthAndFifthRootDrazin` into the repository's
tripotent 5-frame, metriplectic tangent flow, square-zero Drazin radical,
Goldstone–Thouless–Valatin index-2 Drazin, and periodic-4 polynomial Drazin
modules:
1. **Pillar 1 (`Tripotent5Frame` & 5-Graded Tangent Flow)**:
   Periodic-4 positive core `T₊ = T * drazinProjPlus ℝ T k` is a tripotent
   (`T₊³ = T₊`) inducing a `TripotentFrame`, `IsFiveGraded` grading, 5-grading
   minimal polynomial, `adDrazin4` tangent characterization, and exact collapse
   when `T³ = T` or `T = F.J` for `F : TripotentFrame A`.
2. **Pillar 2 (Square-Zero Drazin Radical, `k = 2`)**:
   Exact identification of `T * drazinProjZero T 2` (`N² = 0`) with
   `SingularShellParafermionSynthesis` (`drazinCoreProj`, `drazinShellProj`,
   `drazinCore`, `drazinRadical`, `two_sheeted_condensate_vortex_inv`),
   `GoldstoneThoulessValatinDrazin.Index2Drazin`, and
   `TripotentDrazinMetriplectic` (`core_preserves_tripotent`,
   `core_metriplectic_tangent_stays_in_core`).
3. **Pillar 3 (Exact Polynomial `T^D = T₊ - T₋ = T^(4k+3)` & `Mat6R` Witness)**:
   Exact bridge to `TripotentAntitripotentDrazin` (`coreProj`, `radProj`,
   `tripotentPart`, `antitripotentPart`, `radPart`, `drazinInvPeriodic`),
   index-independent uniqueness via `IsDrazinInverse.unique_of_indices`,
   index-0 specialization (`T⁴ = 1 → T^D = T³`), and concrete non-trivial
   `Mat6R` witness `T6` together with a Trap T16 non-commutativity witness.
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge

open InfoGeometry.PureMath.FourthAndFifthRootDrazin
open InfoGeometry.Algebraic.TripotentAntitripotentDrazin
open InfoGeometry.Tripotent5FrameDynamics
open InfoGeometry.Synthesis.TripotentDrazinMetriplectic
open InfoGeometry.Algebraic.GoldstoneThoulessValatinDrazin
open InfoGeometry.Algebra.FiveGradedSplit55TripotentAndSuperPoincare
open InfoGeometry.Algebra.FiveGradedIwasawa

section Helpers

/-- Construct `Invertible (2 : A)` in any `ℝ`-algebra via `(1 / 2 : ℝ) • (1 : A)`. -/
@[instance_reducible]
def invertibleTwoOfAlgebraReal (A : Type*) [Ring A] [Algebra ℝ A] : Invertible (2 : A) where
  invOf := (1 / 2 : ℝ) • (1 : A)
  invOf_mul_self := by
    have h2 : (2 : ℝ) • (1 : A) = (2 : A) := by rw [two_smul, ← two_mul, mul_one]
    rw [smul_mul_assoc, one_mul, ← h2, smul_smul]
    norm_num
  mul_invOf_self := by
    have h2 : (2 : ℝ) • (1 : A) = (2 : A) := by rw [two_smul, ← two_mul, mul_one]
    rw [mul_smul_comm, mul_one, ← h2, smul_smul]
    norm_num

private lemma inv_of_two_mul_eq_half_smul {A : Type*} [Ring A] [Algebra ℝ A]
    [Invertible (2 : A)] (x : A) :
    ⅟(2 : A) * x = (⅟(2 : ℝ)) • x := by
  have h2 : (2 : A) * ((⅟(2 : ℝ)) • x) = x := by
    rw [two_mul, ← two_smul ℝ, smul_smul, show (2 : ℝ) * ⅟(2 : ℝ) = 1 by norm_num, one_smul]
  calc
    ⅟(2 : A) * x = ⅟(2 : A) * ((2 : A) * ((⅟(2 : ℝ)) • x)) := by rw [h2]
    _ = (⅟(2 : A) * 2) * ((⅟(2 : ℝ)) • x) := (mul_assoc _ _ _).symm
    _ = (⅟(2 : ℝ)) • x := by rw [invOf_mul_self, one_mul]

private lemma cube_eq_self_of_is_tripotent {A : Type*} [Ring A] {T : A}
    (hT : IsTripotent T) : T * T * T = T := by
  change T ^ 3 = T at hT
  simpa only [pow_succ, pow_zero, one_mul] using hT

private lemma is_tripotent_of_cube_eq_self {A : Type*} [Ring A] {T : A}
    (hT : T * T * T = T) : IsTripotent T := by
  change T ^ 3 = T
  simpa only [pow_succ, pow_zero, one_mul] using hT

private lemma two_smul_half_real {A : Type*} [Ring A] [Algebra ℝ A] (x : A) :
    (⅟(2 : ℝ)) • (x + x) = x := by
  rw [← two_smul ℝ x, smul_smul, invOf_mul_self, one_smul]

end Helpers

section Pillar1Tripotent5Frame

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- The positive periodic-4 core component `T₊ = T * drazinProjPlus ℝ T k` is tripotent
    (`T₊ * T₊ * T₊ = T₊`). -/
theorem drazin_core_plus_tripotent {T : A} {k : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) :
    let Tplus := T * drazinProjPlus ℝ T k
    Tplus * Tplus * Tplus = Tplus := by
  have hU := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ hT hk
  exact cube_eq_self_of_is_tripotent hU.2.2.2.2.2.2.2.2.1

/-- Induced `TripotentFrame A` from the positive periodic-4 core `T₊ = T * drazinProjPlus ℝ T k`. -/
def drazinCorePlusFrame {T : A} {k : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) : TripotentFrame A :=
  tripotentFrameOfTripotent (drazin_core_plus_tripotent hk hT)

/-- The `J` generator of `drazinCorePlusFrame` equals `T * drazinProjPlus ℝ T k`. -/
theorem drazin_core_plus_frame_j {T : A} {k : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) :
    (drazinCorePlusFrame hk hT).J = T * drazinProjPlus ℝ T k :=
  tripotentFrameOfTripotent_J (drazin_core_plus_tripotent hk hT)

/-- Full `Tripotent5FrameDynamics` lift of the periodic-4 positive core `T₊`:
    `IsFiveGraded T₊`, 5-grading minimal polynomial `ad_T₊⁵ - 5 ad_T₊³ + 4 ad_T₊ = 0`,
    Drazin adjoint law `ad_T₊ (D₄ (ad_T₊ X)) = 4 ad_T₊ X`, and direct sandwich tangent
    characterization `V ∈ range (ad T₊) ↔ sandwichProj2 T₊ V + sandwichProj1 T₊ V = V`. -/
theorem drazin_core_plus_five_graded_and_tangent [Invertible (2 : A)] {T : A} {k : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) :
    let Tplus := T * drazinProjPlus ℝ T k
    IsFiveGraded Tplus ∧
      (∀ X : A, ad Tplus (ad Tplus (ad Tplus (ad Tplus (ad Tplus X)))) -
        5 * ad Tplus (ad Tplus (ad Tplus X)) + 4 * ad Tplus X = 0) ∧
      (∀ X : A, ad Tplus (adDrazin4 Tplus (ad Tplus X)) = 4 * ad Tplus X) ∧
      (∀ V : A, V ∈ Set.range (ad Tplus) ↔ sandwichProj2 Tplus V + sandwichProj1 Tplus V = V) := by
  intro Tplus
  have hTplus : Tplus * Tplus * Tplus = Tplus := drazin_core_plus_tripotent hk hT
  exact ⟨isFiveGraded_of_tripotent hTplus,
    fun X => ad_five_grading_poly Tplus X hTplus,
    fun X => ad_adDrazin4_ad Tplus X hTplus,
    fun V => mem_range_ad_iff_sandwichProj_sum_eq Tplus V hTplus⟩

/-- `[Algebra ℝ A]`-only variant of `drazin_core_plus_five_graded_and_tangent` supplying
    `invertibleTwoOfAlgebraReal A`. -/
theorem drazin_core_plus_five_graded_of_algebra_real {T : A} {k : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) :
    let _ : Invertible (2 : A) := invertibleTwoOfAlgebraReal A
    let Tplus := T * drazinProjPlus ℝ T k
    IsFiveGraded Tplus ∧
      (∀ X : A, ad Tplus (ad Tplus (ad Tplus (ad Tplus (ad Tplus X)))) -
        5 * ad Tplus (ad Tplus (ad Tplus X)) + 4 * ad Tplus X = 0) ∧
      (∀ X : A, ad Tplus (adDrazin4 Tplus (ad Tplus X)) = 4 * ad Tplus X) ∧
      (∀ V : A, V ∈ Set.range (ad Tplus) ↔ sandwichProj2 Tplus V + sandwichProj1 Tplus V = V) :=
  @drazin_core_plus_five_graded_and_tangent A _ _ (invertibleTwoOfAlgebraReal A) T k hk hT

omit [Algebra ℝ A] in
/-- Every tripotent `T * T * T = T` is `5`-potent and a periodic-4 operator of index `1`. -/
theorem is_drazin_fourth_root_one_of_tripotent {T : A} (hT : T * T * T = T) :
    IsFifthPowerIdempotent T ∧ IsDrazinFourthRoot T 1 := by
  have h5 : T ^ 5 = T := by
    calc
      T ^ 5 = (T * T * T) * (T * T) := by noncomm_ring
      _ = T * (T * T) := by rw [hT]
      _ = T * T * T := (mul_assoc _ _ _).symm
      _ = T := hT
  have h1 : IsDrazinFourthRoot T 1 := by
    rw [IsDrazinFourthRoot, show 1 + 4 = 5 by norm_num, pow_one]
    exact h5
  exact ⟨h5, h1⟩

/-- Exact projector collapse of the periodic-4 decomposition on any tripotent `T * T * T = T`:
    the anti-tripotent sector vanishes, `drazinProjPlus ℝ T 1 = T * T = peircePlus T + peirceMinus T`,
    `drazinProjZero T 1 = peirceZero T`, and `T^D = T₊ - T₋ = T³ = T`. -/
theorem tripotent_drazin_projector_collapse {T : A} (hT : T * T * T = T) :
    drazinProjMinus ℝ T 1 = 0 ∧
      T * drazinProjMinus ℝ T 1 = 0 ∧
      drazinProjPlus ℝ T 1 = T * T ∧
      drazinProjPlus ℝ T 1 = peircePlus T + peirceMinus T ∧
      drazinProjZero T 1 = peirceZero T ∧
      T * drazinProjPlus ℝ T 1 = T ∧
      T * drazinProjPlus ℝ T 1 - T * drazinProjMinus ℝ T 1 = T ^ 3 ∧
      T ^ 3 = T ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse T T 1 := by
  have h5 : IsFifthPowerIdempotent T := (is_drazin_fourth_root_one_of_tripotent hT).1
  have hT3 : T ^ 3 = T := is_tripotent_of_cube_eq_self hT
  have hT4 : T ^ 4 = T * T := by
    calc
      T ^ 4 = T ^ 3 * T := by noncomm_ring
      _ = T * T := by rw [hT3]
  have hT6 : T ^ 6 = T * T := by
    calc
      T ^ 6 = T ^ 5 * T := by noncomm_ring
      _ = T * T := by rw [h5]
  have hPminus : drazinProjMinus ℝ T 1 = 0 := by
    dsimp [drazinProjMinus, coreProjMinus]
    rw [hT4, hT6, sub_self, smul_zero]
  have hTminus : T * drazinProjMinus ℝ T 1 = 0 := by
    rw [hPminus, mul_zero]
  have hPplus : drazinProjPlus ℝ T 1 = T * T := by
    dsimp [drazinProjPlus, coreProjPlus]
    rw [hT4, hT6]
    exact two_smul_half_real (T * T)
  have hPeirceSum : drazinProjPlus ℝ T 1 = peircePlus T + peirceMinus T := by
    rw [hPplus, (peirce_relations_of_tripotent hT).2.2.2.2.2.2.2.2.2.2.2]
  have hPzero : drazinProjZero T 1 = peirceZero T := by
    dsimp [drazinProjZero, peirceZero]
    rw [hT4]
  have hTplus : T * drazinProjPlus ℝ T 1 = T := by
    rw [hPplus, ← mul_assoc, hT]
  have hDiff : T * drazinProjPlus ℝ T 1 - T * drazinProjMinus ℝ T 1 = T ^ 3 := by
    rw [hTplus, hTminus, sub_zero, hT3]
  have hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse T T 1 := by
    have hD3 := (fifth_power_unifies_tripotent_and_antitripotent ℝ h5).2.2.2.2.2.2.2.2.2.2.2
    simpa only [hT3] using hD3
  exact ⟨hPminus, hTminus, hPplus, hPeirceSum, hPzero, hTplus, hDiff, hT3, hD⟩

/-- Converse bridge from any `F : TripotentFrame A`: `F.J` is `5`-potent and index-1 periodic-4,
    with `drazinProjPlus ℝ F.J 1 = F.Pp + F.Pm`, `drazinProjMinus ℝ F.J 1 = 0`,
    `drazinProjZero F.J 1 = F.P0`, and `IsDrazinInverse F.J F.J 1`. -/
theorem tripotent_frame_drazin_collapse (F : TripotentFrame A) :
    IsFifthPowerIdempotent F.J ∧
      IsDrazinFourthRoot F.J 1 ∧
      drazinProjPlus ℝ F.J 1 = F.Pp + F.Pm ∧
      drazinProjMinus ℝ F.J 1 = 0 ∧
      drazinProjZero F.J 1 = F.P0 ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse F.J F.J 1 := by
  have hJ3 : F.J * F.J * F.J = F.J := F.tripotent_cube
  have hJ2 : F.J * F.J = F.Pp + F.Pm := by
    unfold TripotentFrame.J
    calc
      (F.Pp - F.Pm) * (F.Pp - F.Pm)
          = F.Pp * F.Pp - F.Pp * F.Pm - F.Pm * F.Pp + F.Pm * F.Pm := by noncomm_ring
      _ = F.Pp + F.Pm := by rw [F.hpp, F.hpm, F.hmp, F.hmm]; noncomm_ring
  have h1 := is_drazin_fourth_root_one_of_tripotent hJ3
  have hcol := tripotent_drazin_projector_collapse hJ3
  have hP0 : drazinProjZero F.J 1 = F.P0 := by
    rw [hcol.2.2.2.2.1]
    unfold peirceZero TripotentFrame.P0
    rw [hJ2]
    abel
  exact ⟨h1.1, h1.2, hcol.2.2.1.trans hJ2, hcol.1, hP0, hcol.2.2.2.2.2.2.2.2⟩

end Pillar1Tripotent5Frame

section Pillar2SquareZeroRadical

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Index-2 periodic-4 square-zero radical decomposition (`k = 2`, `N * N = 0`),
    bridging directly to `SingularShellParafermionSynthesis` (`drazinCoreProj`,
    `drazinShellProj`, `drazinCore`, `drazinRadical`, `two_sheeted_condensate_vortex_inv`). -/
theorem drazin_index2_square_zero_and_singular_shell {T : A}
    (hT : IsDrazinFourthRoot T 2) :
    let Pcore := drazinCoreProj T 2
    let Qrad := drazinProjZero T 2
    let N := T * Qrad
    let Tcore := T * Pcore
    let TD := T * drazinProjPlus ℝ T 2 - T * drazinProjMinus ℝ T 2
    TD = T ^ 11 ∧
      N * N = 0 ∧
      Tcore * N = 0 ∧
      N * Tcore = 0 ∧
      T = Tcore + N ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse T TD 2 ∧
      SingularShellParafermionSynthesis.drazinCoreProj T TD = Pcore ∧
      SingularShellParafermionSynthesis.drazinShellProj T TD = Qrad ∧
      SingularShellParafermionSynthesis.drazinCore T TD = Tcore ∧
      SingularShellParafermionSynthesis.drazinRadical T TD = N ∧
      (SingularShellParafermionSynthesis.drazinRadical T TD) ^ 2 = 0 ∧
      (∀ Δ : ℝ, (1 + Δ • N) * (1 - Δ • N) = 1 ∧ (1 - Δ • N) * (1 + Δ • N) = 1) := by
  intro Pcore Qrad N Tcore TD
  obtain ⟨hT_eq, _, _, hpz, hzp, hmz, hzm, _, _, _, _, hN2, hD, hDeq⟩ :=
    drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ hT (by omega)
  have hTD11 : TD = T ^ 11 := by
    simpa only [show 4 * 2 + 3 = 11 by norm_num] using hDeq
  have hNsq : N * N = 0 := by
    simpa only [sq] using hN2
  have hTcore_eq : Tcore = T * drazinProjPlus ℝ T 2 + T * drazinProjMinus ℝ T 2 := by
    have hpeirce := drazin_fourth_root_peirce_three ℝ hT
    have hsum : drazinProjPlus ℝ T 2 + drazinProjMinus ℝ T 2 = Pcore := by
      have h := hpeirce.sum_eq_one
      dsimp [drazinProjZero] at h
      have h' : drazinProjPlus ℝ T 2 + drazinProjMinus ℝ T 2 = T ^ (4 * 2) := by
        calc
          drazinProjPlus ℝ T 2 + drazinProjMinus ℝ T 2
              = (drazinProjPlus ℝ T 2 + drazinProjMinus ℝ T 2 + (1 - T ^ (4 * 2))) -
                  (1 - T ^ (4 * 2)) := by abel
          _ = 1 - (1 - T ^ (4 * 2)) := by rw [h]
          _ = T ^ (4 * 2) := by abel
      exact h'
    dsimp [Tcore]
    rw [← hsum, mul_add]
  have hTN : Tcore * N = 0 := by
    rw [hTcore_eq, add_mul, hpz, hmz, add_zero]
  have hNT : N * Tcore = 0 := by
    rw [hTcore_eq, mul_add, hzp, hzm, add_zero]
  have hsplit : T = Tcore + N := by
    rw [hTcore_eq]
    exact hT_eq
  have hPcore_eq : SingularShellParafermionSynthesis.drazinCoreProj T TD = Pcore := by
    unfold SingularShellParafermionSynthesis.drazinCoreProj
    rw [hTD11]
    exact drazin_core_proj_eq_mul_drazin hT
  have hQrad_eq : SingularShellParafermionSynthesis.drazinShellProj T TD = Qrad := by
    unfold SingularShellParafermionSynthesis.drazinShellProj
    have h1 : T * TD = Pcore := by
      simpa only [SingularShellParafermionSynthesis.drazinCoreProj] using hPcore_eq
    rw [h1]
    rfl
  have hCore_eq : SingularShellParafermionSynthesis.drazinCore T TD = Tcore := by
    unfold SingularShellParafermionSynthesis.drazinCore
    have h1 : T * TD = Pcore := by
      simpa only [SingularShellParafermionSynthesis.drazinCoreProj] using hPcore_eq
    rw [h1]
  have hRad_eq : SingularShellParafermionSynthesis.drazinRadical T TD = N := by
    unfold SingularShellParafermionSynthesis.drazinRadical
    have h1 : T * TD = Pcore := by
      simpa only [SingularShellParafermionSynthesis.drazinCoreProj] using hPcore_eq
    rw [h1]
    rfl
  have hRad_sq : (SingularShellParafermionSynthesis.drazinRadical T TD) ^ 2 = 0 := by
    rw [hRad_eq]
    exact hN2
  have hvortex : ∀ Δ : ℝ, (1 + Δ • N) * (1 - Δ • N) = 1 ∧ (1 - Δ • N) * (1 + Δ • N) = 1 :=
    fun Δ => SingularShellParafermionSynthesis.two_sheeted_condensate_vortex_inv hNsq Δ
  exact ⟨hTD11, hNsq, hTN, hNT, hsplit, hD, hPcore_eq, hQrad_eq, hCore_eq, hRad_eq, hRad_sq, hvortex⟩

section GoldstoneIndex2Bridge

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Construct a canonical `GoldstoneThoulessValatinDrazin.Index2Drazin ℝ V` package
    from any periodic-4 index-2 endomorphism `M` (`M ^ 6 = M ^ 2`). -/
def index2DrazinOfFourthRoot (M : Module.End ℝ V)
    (hM : IsDrazinFourthRoot M 2) : Index2Drazin ℝ V where
  M := M
  MD := M ^ 11
  drazin := by
    simpa only [show 4 * 2 + 3 = 11 by norm_num] using
      drazin_inverse_of_drazin_fourth_root hM

/-- Exact identification of `Pcore`, `Qrad`, `Mcore`, `Nrad`, and `Nrad^2 = 0` on
    `index2DrazinOfFourthRoot M hM` with the `FourthAndFifthRootDrazin` projectors. -/
theorem index2_drazin_of_fourth_root_identities (M : Module.End ℝ V)
    (hM : IsDrazinFourthRoot M 2) :
    let D := index2DrazinOfFourthRoot M hM
    D.Pcore = drazinCoreProj M 2 ∧
      D.Qrad = drazinProjZero M 2 ∧
      D.Mcore = M * drazinCoreProj M 2 ∧
      D.Nrad = M * drazinProjZero M 2 ∧
      D.Nrad.comp D.Nrad = 0 := by
  intro D
  have hPcore : D.Pcore = drazinCoreProj M 2 := by
    change M * (M ^ 11) = drazinCoreProj M 2
    simpa only [show 4 * 2 + 3 = 11 by norm_num] using drazin_core_proj_eq_mul_drazin hM
  have hQrad : D.Qrad = drazinProjZero M 2 := by
    change (1 : Module.End ℝ V) - D.Pcore = 1 - M ^ (4 * 2)
    rw [hPcore]
    rfl
  have hMcore : D.Mcore = M * drazinCoreProj M 2 := by
    change M * D.Pcore = M * drazinCoreProj M 2
    rw [hPcore]
  have hNrad : D.Nrad = M * drazinProjZero M 2 := by
    change M * D.Qrad = M * drazinProjZero M 2
    rw [hQrad]
  have hNsq : D.Nrad.comp D.Nrad = 0 := D.Nrad_sq_eq_zero
  exact ⟨hPcore, hQrad, hMcore, hNrad, hNsq⟩

end GoldstoneIndex2Bridge

/-- Metriplectic compatibility for any periodic-4 operator `T` (`1 ≤ k`):
    `Pcore = drazinCoreProj T k` commutes with `T₊` and `T₋`, fixes `T₊` (`Pcore * T₊ * Pcore = T₊`),
    annihilates radial leakage (`Qrad * T₊ = T₊ * Qrad = 0`), and every core-projected metriplectic
    flow built from `T₊`, `K`, `H` stays strictly tangent to `T₊³ = T₊` inside `Pcore`. -/
theorem drazin_core_metriplectic_compatibility {T K H : A} {k : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) (γ : ℝ) :
    let Pcore := drazinCoreProj T k
    let Qrad := drazinProjZero T k
    let Tplus := T * drazinProjPlus ℝ T k
    let Tminus := T * drazinProjMinus ℝ T k
    let Tc := Pcore * Tplus * Pcore
    let Kc := Pcore * K * Pcore
    let Hc := Pcore * H * Pcore
    let dTc := (Kc * Tc - Tc * Kc) - γ • (Tc * (Tc * Hc - Hc * Tc) - (Tc * Hc - Hc * Tc) * Tc)
    Pcore * Tplus = Tplus * Pcore ∧
      Pcore * Tminus = Tminus * Pcore ∧
      Pcore * Tplus * Pcore = Tplus ∧
      Qrad * Tplus = 0 ∧
      Tplus * Qrad = 0 ∧
      Tc = Tplus ∧
      Tc * Tc * Tc = Tc ∧
      IsTripotentTangent Tc dTc ∧
      Pcore * dTc * Pcore = dTc ∧
      Qrad * dTc = 0 ∧
      dTc * Qrad = 0 := by
  intro Pcore Qrad Tplus Tminus Tc Kc Hc dTc
  have hPcore_idem : Pcore * Pcore = Pcore := by
    simpa only [IsIdempotentElem] using drazin_core_proj_idem hT
  have hcomm_T : Commute T Pcore := Commute.pow_right (Commute.refl T) (4 * k)
  have hcomm_P : Pcore * drazinProjPlus ℝ T k = drazinProjPlus ℝ T k * Pcore := by
    dsimp [Pcore, drazinCoreProj, drazinProjPlus, coreProjPlus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_add, add_mul,
      (Commute.pow_pow (Commute.refl T) (4 * k + 2) (4 * k)).eq]
  have hcomm_M : Pcore * drazinProjMinus ℝ T k = drazinProjMinus ℝ T k * Pcore := by
    dsimp [Pcore, drazinCoreProj, drazinProjMinus, coreProjMinus]
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_sub, sub_mul,
      (Commute.pow_pow (Commute.refl T) (4 * k + 2) (4 * k)).eq]
  have hcomm_plus : Pcore * Tplus = Tplus * Pcore := by
    dsimp [Tplus]
    calc
      Pcore * (T * drazinProjPlus ℝ T k) = (Pcore * T) * drazinProjPlus ℝ T k :=
          (mul_assoc _ _ _).symm
      _ = (T * Pcore) * drazinProjPlus ℝ T k := by rw [hcomm_T.eq]
      _ = T * (Pcore * drazinProjPlus ℝ T k) := mul_assoc _ _ _
      _ = T * (drazinProjPlus ℝ T k * Pcore) := by rw [hcomm_P]
      _ = (T * drazinProjPlus ℝ T k) * Pcore := (mul_assoc _ _ _).symm
  have hcomm_minus : Pcore * Tminus = Tminus * Pcore := by
    dsimp [Tminus]
    calc
      Pcore * (T * drazinProjMinus ℝ T k) = (Pcore * T) * drazinProjMinus ℝ T k :=
          (mul_assoc _ _ _).symm
      _ = (T * Pcore) * drazinProjMinus ℝ T k := by rw [hcomm_T.eq]
      _ = T * (Pcore * drazinProjMinus ℝ T k) := mul_assoc _ _ _
      _ = T * (drazinProjMinus ℝ T k * Pcore) := by rw [hcomm_M]
      _ = (T * drazinProjMinus ℝ T k) * Pcore := (mul_assoc _ _ _).symm
  have hpeirce := drazin_fourth_root_peirce_three ℝ hT
  have hPcore_ProjPlus : Pcore * drazinProjPlus ℝ T k = drazinProjPlus ℝ T k := by
    have hsum : drazinProjPlus ℝ T k + drazinProjMinus ℝ T k = Pcore := by
      have h := hpeirce.sum_eq_one
      dsimp [drazinProjZero] at h
      calc
        drazinProjPlus ℝ T k + drazinProjMinus ℝ T k
            = (drazinProjPlus ℝ T k + drazinProjMinus ℝ T k + (1 - T ^ (4 * k))) -
                (1 - T ^ (4 * k)) := by abel
        _ = 1 - (1 - T ^ (4 * k)) := by rw [h]
        _ = T ^ (4 * k) := by abel
    calc
      Pcore * drazinProjPlus ℝ T k
          = (drazinProjPlus ℝ T k + drazinProjMinus ℝ T k) * drazinProjPlus ℝ T k := by rw [hsum]
      _ = drazinProjPlus ℝ T k * drazinProjPlus ℝ T k +
            drazinProjMinus ℝ T k * drazinProjPlus ℝ T k := add_mul _ _ _
      _ = drazinProjPlus ℝ T k := by
            rw [hpeirce.idem_plus.eq, hpeirce.ortho_mp, add_zero]
  have hPcore_Tplus : Pcore * Tplus = Tplus := by
    dsimp [Tplus]
    calc
      Pcore * (T * drazinProjPlus ℝ T k) = (Pcore * T) * drazinProjPlus ℝ T k :=
          (mul_assoc _ _ _).symm
      _ = (T * Pcore) * drazinProjPlus ℝ T k := by rw [hcomm_T.eq]
      _ = T * (Pcore * drazinProjPlus ℝ T k) := mul_assoc _ _ _
      _ = T * drazinProjPlus ℝ T k := by rw [hPcore_ProjPlus]
  have hTc_eq : Tc = Tplus := by
    dsimp [Tc]
    rw [hPcore_Tplus, ← hcomm_plus, hPcore_Tplus]
  have hTplus3 : Tplus * Tplus * Tplus = Tplus := drazin_core_plus_tripotent hk hT
  have hpres := core_preserves_tripotent hPcore_idem hcomm_plus hTplus3
  have hmet := core_metriplectic_tangent_stays_in_core (K := K) (H := H)
    hPcore_idem hcomm_plus hTplus3 γ
  have hQrad_eq : Qrad = 1 - Pcore := rfl
  have hQT : Qrad * Tplus = 0 := by
    change (1 - Pcore) * Tplus = 0
    rw [← hTc_eq]
    exact hpres.2.1
  have hTQ : Tplus * Qrad = 0 := by
    change Tplus * (1 - Pcore) = 0
    rw [← hTc_eq]
    exact hpres.2.2
  refine ⟨hcomm_plus, hcomm_minus, hTc_eq, hQT, hTQ, hTc_eq, hpres.1, hmet.1, hmet.2.1, ?_, ?_⟩
  · simpa only [hQrad_eq] using hmet.2.2.1
  · simpa only [hQrad_eq] using hmet.2.2.2

end Pillar2SquareZeroRadical

section Pillar3PolynomialFormulaAndWitness

variable {A : Type*} [Ring A] [Algebra ℝ A]

/-- Exact bridge between `FourthAndFifthRootDrazin` and `TripotentAntitripotentDrazin`
    for any periodic-4 operator `T` (`1 ≤ k`, `T^(k+4) = T^k`), proving
    `T^D = T₊ - T₋ = T^(4k+3) = drazinInvPeriodic k T`. -/
theorem periodic4_drazin_unifies_with_tripotent_antitripotent [Invertible (2 : A)]
    {T : A} {k : ℕ} (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) :
    coreProj k T = drazinCoreProj T k ∧
      radProj k T = drazinProjZero T k ∧
      tripotentPart (corePart k T) = T * drazinProjPlus ℝ T k ∧
      antitripotentPart (corePart k T) = T * drazinProjMinus ℝ T k ∧
      radPart k T = T * drazinProjZero T k ∧
      drazinInvPeriodic k T = T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k ∧
      T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k = T ^ (4 * k + 3) := by
  have hcore : coreProj k T = drazinCoreProj T k := by
    unfold coreProj drazinCoreProj
    have hle : k ≤ 4 * k := by omega
    calc
      T ^ (4 * (k + 1)) = T ^ (4 * k + 4 * 1) := by ring_nf
      _ = T ^ (4 * k) := drazin_fourth_root_pow_add_four_mul hT hle 1
  have hradProj : radProj k T = drazinProjZero T k := by
    unfold radProj drazinProjZero
    rw [hcore]
    rfl
  have hradPart : radPart k T = T * drazinProjZero T k := by
    unfold radPart
    rw [hradProj]
  have hcorePart : corePart k T = T ^ (4 * k + 1) := by
    unfold corePart
    rw [hcore]
    change T * T ^ (4 * k) = T ^ (4 * k + 1)
    exact (pow_succ' T (4 * k)).symm
  have hcorePart3 : (corePart k T) ^ 3 = T ^ (4 * k + 3) := by
    rw [hcorePart, ← pow_mul]
    have hle : k ≤ 4 * k + 3 := by omega
    calc
      T ^ ((4 * k + 1) * 3) = T ^ ((4 * k + 3) + 4 * (2 * k)) := by ring_nf
      _ = T ^ (4 * k + 3) := drazin_fourth_root_pow_add_four_mul hT hle (2 * k)
  have htri : tripotentPart (corePart k T) = T * drazinProjPlus ℝ T k := by
    unfold tripotentPart drazinProjPlus coreProjPlus
    rw [hcorePart3, hcorePart, inv_of_two_mul_eq_half_smul, Algebra.mul_smul_comm, mul_add,
      ← pow_succ' T (4 * k), ← pow_succ' T (4 * k + 2)]
  have hanti : antitripotentPart (corePart k T) = T * drazinProjMinus ℝ T k := by
    unfold antitripotentPart drazinProjMinus coreProjMinus
    rw [hcorePart3, hcorePart, inv_of_two_mul_eq_half_smul, Algebra.mul_smul_comm, mul_sub,
      ← pow_succ' T (4 * k), ← pow_succ' T (4 * k + 2)]
  have hU := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ hT hk
  have hcomp := drazinInvPeriodic_component_formula hT
  have hinv : drazinInvPeriodic k T = T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k := by
    rw [hcomp.1, htri, hanti]
  exact ⟨hcore, hradProj, htri, hanti, hradPart, hinv, hU.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- `[Algebra ℝ A]`-only variant of `periodic4_drazin_unifies_with_tripotent_antitripotent`
    using `invertibleTwoOfAlgebraReal A`. -/
theorem periodic4_drazin_unifies_of_algebra_real
    {T : A} {k : ℕ} (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k) :
    let _ : Invertible (2 : A) := invertibleTwoOfAlgebraReal A
    coreProj k T = drazinCoreProj T k ∧
      radProj k T = drazinProjZero T k ∧
      tripotentPart (corePart k T) = T * drazinProjPlus ℝ T k ∧
      antitripotentPart (corePart k T) = T * drazinProjMinus ℝ T k ∧
      radPart k T = T * drazinProjZero T k ∧
      drazinInvPeriodic k T = T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k ∧
      T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k = T ^ (4 * k + 3) :=
  @periodic4_drazin_unifies_with_tripotent_antitripotent A _ _ (invertibleTwoOfAlgebraReal A) T k hk hT

/-- Index-independent uniqueness of the polynomial Drazin inverse
    `D = T_+ - T_- = T^(4k+3)` via `InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique_of_indices`. -/
theorem drazin_inverse_eq_polynomial {T D : A} {k ℓ : ℕ}
    (hk : 1 ≤ k) (hT : IsDrazinFourthRoot T k)
    (hD : InfoGeometry.Canonical.Drazin.IsDrazinInverse T D ℓ) :
    D = T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k ∧
      D = T ^ (4 * k + 3) := by
  have hU := drazin_fourth_root_unifies_tripotent_antitripotent_nilpotent ℝ hT hk
  have hD_diff : InfoGeometry.Canonical.Drazin.IsDrazinInverse T
      (T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k) k := hU.2.2.2.2.2.2.2.2.2.2.2.2.1
  have huniq : D = T * drazinProjPlus ℝ T k - T * drazinProjMinus ℝ T k :=
    InfoGeometry.Canonical.Drazin.IsDrazinInverse.unique_of_indices hD hD_diff
  exact ⟨huniq, huniq.trans hU.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Index-0 specialization (`T⁴ = 1`): `T^D = T³ = T * fourthProjPlus ℝ T - T * fourthProjMinus ℝ T`,
    and `drazinInvPeriodic 0 T = T³`. -/
theorem fourth_root_drazin_index_zero {T : A} (hT : IsFourthRootOfOne T) :
    InfoGeometry.Canonical.Drazin.IsDrazinInverse T (T ^ 3) 0 ∧
      T ^ 3 = T * fourthProjPlus ℝ T - T * fourthProjMinus ℝ T ∧
      drazinInvPeriodic 0 T = T ^ 3 := by
  have h4 := fourth_root_unifies_hypercomplex_and_complex ℝ hT
  have hT4 : T ^ 4 = 1 := hT
  have hD0 : InfoGeometry.Canonical.Drazin.IsDrazinInverse T (T ^ 3) 0 :=
    fourthRoot_drazinInverse hT4
  have hk4 : T ^ (0 + 4) = T ^ 0 := by simpa using hT4
  have hper : drazinInvPeriodic 0 T = T ^ 3 := by
    simpa using drazinInvPeriodic_eq_four_k_add_three (k := 0) hk4
  exact ⟨hD0, h4.2.2.2.2.2.2, hper⟩

/-- Concrete non-trivial `Mat6R` witness `T6 = blockDiag3 K2 J2 N2`:
    `T6` has periodic-4 Drazin index `2` (`T6^6 = T6^2`), is not `5`-potent (`T6^5 ≠ T6`),
    has exact polynomial Drazin inverse `T6^D = T6₊ - T6₋ = T6^11 = drazinInvPeriodic 2 T6`,
    and has nonzero square-zero radical `N = T6 * drazinProjZero T6 2` (`N^2 = 0`, `N ≠ 0`). -/
theorem t6_drazin_polynomial_witness :
    IsDrazinFourthRoot T6 2 ∧
      ¬ IsFifthPowerIdempotent T6 ∧
      InfoGeometry.Canonical.Drazin.IsDrazinInverse T6 (T6 ^ 11) 2 ∧
      T6 * drazinProjPlus ℝ T6 2 - T6 * drazinProjMinus ℝ T6 2 = T6 ^ 11 ∧
      drazinInvPeriodic 2 T6 = T6 ^ 11 ∧
      (T6 * drazinProjZero T6 2) ^ 2 = 0 ∧
      T6 * drazinProjZero T6 2 ≠ 0 := by
  have hT6 : IsDrazinFourthRoot T6 2 := by
    change T6 ^ (2 + 4) = T6 ^ 2
    simpa only [show 2 + 4 = 6 by norm_num] using T6_pow6_eq_pow2
  have hnot5 : ¬ IsFifthPowerIdempotent T6 := T6_pow5_ne_T6
  have hP2 := drazin_index2_square_zero_and_singular_shell hT6
  have hper : drazinInvPeriodic 2 T6 = T6 ^ 11 := by
    simpa only [show 4 * 2 + 3 = 11 by norm_num] using
      drazinInvPeriodic_eq_four_k_add_three (k := 2) hT6
  have hNsq : (T6 * drazinProjZero T6 2) ^ 2 = 0 := by
    rw [sq]
    exact hP2.2.1
  have hD11 : InfoGeometry.Canonical.Drazin.IsDrazinInverse T6 (T6 ^ 11) 2 :=
    hP2.1 ▸ hP2.2.2.2.2.2.1
  have hN_ne : T6 * drazinProjZero T6 2 ≠ 0 := by
    intro hzero
    have hT9 : T6 ^ 9 = T6 ^ 5 := by
      calc
        T6 ^ 9 = T6 ^ 6 * T6 ^ 3 := by noncomm_ring
        _ = T6 ^ 2 * T6 ^ 3 := by rw [T6_pow6_eq_pow2]
        _ = T6 ^ 5 := by noncomm_ring
    have hsub : T6 - T6 ^ 5 = 0 := by
      calc
        T6 - T6 ^ 5 = T6 - T6 ^ 9 := by rw [hT9]
        _ = T6 * (1 - T6 ^ 8) := by noncomm_ring
        _ = T6 * drazinProjZero T6 2 := rfl
        _ = 0 := hzero
    exact hnot5 (sub_eq_zero.mp hsub).symm
  exact ⟨hT6, hnot5, hD11, hP2.1, hper, hNsq, hN_ne⟩

/-- Explicit Trap T16 non-commutativity witness on `Mat6R`. -/
theorem mat6_real_noncomm_witness : ∃ A B : Mat6R, A * B ≠ B * A := by
  refine ⟨blockDiag3 K2 0 0, blockDiag3 N2 0 0, ?_⟩
  intro h
  rw [blockDiag3_mul, blockDiag3_mul] at h
  apply K2_N2_noncomm
  ext i j
  have hij := congrArg (fun M : Mat6R => M (Sum.inl i) (Sum.inl j)) h
  simpa [blockDiag3, Matrix.fromBlocks] using hij

end Pillar3PolynomialFormulaAndWitness

end InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge

#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_core_plus_tripotent
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_core_plus_frame_j
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_core_plus_five_graded_and_tangent
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_core_plus_five_graded_of_algebra_real
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.is_drazin_fourth_root_one_of_tripotent
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.tripotent_drazin_projector_collapse
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.tripotent_frame_drazin_collapse
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_index2_square_zero_and_singular_shell
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.index2_drazin_of_fourth_root_identities
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_core_metriplectic_compatibility
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.periodic4_drazin_unifies_with_tripotent_antitripotent
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.periodic4_drazin_unifies_of_algebra_real
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.drazin_inverse_eq_polynomial
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.fourth_root_drazin_index_zero
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.t6_drazin_polynomial_witness
#print axioms InfoGeometry.Synthesis.FourthAndFifthRootTripotentBridge.mat6_real_noncomm_witness
