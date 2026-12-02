import Mathlib.Tactic
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Meta.Architecture
import InfoGeometry.Meta.BridgeTarget
import InfoGeometry.Meta.SocketTarget
import InfoGeometry.Canonical.PrimeHurwitzLimit
import InfoGeometry.Canonical.PrimePartitionPolynomials

/-!
# InfoGeometry.Canonical.PrimeLeeYangConvergence

witness-gated (Native Closure Mandated: Closure Debt) convergence socket for the prime Lee--Yang program.

This file owns the exact analytic target needed by `PrimeHurwitzLimit`:

* finite Lee--Yang approximants `A : LeeYangApproximants`;
* nonvanishing renormalization already stored in `A`;
* locally uniform convergence of `A.renormZ`;
* a limiting Cayley pullback of completed `xi`;
* zero-freeness on the inner and outer components of the Lee--Yang circle
  complement;
* nontriviality of the limiting readout on both components;
* the zero predicate comparison between completed `xi` and the limiting
  Cayley readout.

Scope: this module assembles the locally-uniform Lee--Yang convergence and
zero-transfer witnesses into the corrected Hurwitz bridge without reproving
Hurwitz's theorem or global RH from scratch here.
-/

noncomputable section

namespace InfoGeometry.Canonical.PrimeLeeYangConvergence

open InfoGeometry.Canonical.PrimeHurwitzLimit
open InfoGeometry.Canonical.PrimePartitionPolynomials

/--
Coupling-limit identity socket for finite prime Lee--Yang approximants.

The intended mathematical content is:

`R_N(z) * Z_N(z) → ξ(z / (1 + z))`

locally uniformly on the Cayley chart, with the two zero-free complement
domains transferred by Hurwitz.  Every analytic part is stored as data.
-/
@[socket_debt_tag, rep_depth operator]
structure PrimeLeeYangConvergenceSocket
    (Ξ : CompletedXiZeroPredicate)
    (A : LeeYangApproximants) where
  /-- Limiting readout of the renormalized finite approximants. -/
  limitF :
    ℂ → ℂ

  /-- Intended Cayley pullback of completed `xi`. -/
  xiCayleyPullback :
    ℂ → ℂ

  /-- Locally uniform convergence of `A.renormZ` to `limitF`. -/
  locallyUniformRenormalizedLimit :
    LocallyUniformLimit A.renormZ limitF

  /-- The limit is not identically zero on the inner component. -/
  nontrivial_in :
    ∃ z : ℂ, InUnitDisk z ∧ limitF z ≠ 0

  /-- The limit is not identically zero on the outer component. -/
  nontrivial_out :
    ∃ z : ℂ, OutsideUnitDisk z ∧ limitF z ≠ 0

  /-- Hurwitz-transferred zero-freeness inside the Lee--Yang circle. -/
  inner_zero_free :
    ∀ z : ℂ, InUnitDisk z → limitF z ≠ 0

  /-- Hurwitz-transferred zero-freeness outside the Lee--Yang circle. -/
  outer_zero_free :
    ∀ z : ℂ, OutsideUnitDisk z → limitF z ≠ 0

  /-- Every zero of the limiting readout lies on the Lee--Yang circle. -/
  noSpuriousZeros :
    ∀ z : ℂ, limitF z = 0 → OnUnitCircle z

  /--
  Comparison between completed-`xi` zeros and zeros of the limiting Cayley
  readout.
  -/
  xi_zero_iff_limit_zero :
    ∀ s : ℂ, s ≠ 1 → (Ξ.XiZero s ↔ limitF (cayley s) = 0)

namespace PrimeLeeYangConvergenceSocket

variable {Ξ : CompletedXiZeroPredicate}
variable {A : LeeYangApproximants}
variable (S : PrimeLeeYangConvergenceSocket Ξ A)

/-- Zero-free complement transfer induced by the convergence socket. -/
@[bridge_target_tag, rep_depth operator]
def zeroFreeTransfer :
    ZeroFreeDomainTransfer where
  limitF := S.limitF
  inner_zero_free := S.inner_zero_free
  outer_zero_free := S.outer_zero_free

/--
Build the corrected Hurwitz witness consumed by `PrimeHurwitzLimit`.
-/
@[bridge_target_tag, rep_depth operator]
def toCorrectHurwitzZeroTransferWitness :
    CorrectHurwitzZeroTransferWitness Ξ A where
  limitF := S.limitF
  locallyUniformRenormalizedLimit := S.locallyUniformRenormalizedLimit
  nontrivial_in := S.nontrivial_in
  nontrivial_out := S.nontrivial_out
  noSpuriousZeros := fun z hz =>
    ZeroFreeDomainTransfer.zero_on_unit_of_inner_outer_zero_free
      S.zeroFreeTransfer hz
  transfer := S.zeroFreeTransfer
  transfer_limitF := rfl
  xi_zero_iff_limit_zero := S.xi_zero_iff_limit_zero

/-- The convergence socket maps completed-`xi` zeros to the Lee--Yang circle. -/
@[bridge_target_tag, rep_depth operator]
theorem xiZeros_map_to_unit_circle
    (S : PrimeLeeYangConvergenceSocket Ξ A)
    (s : ℂ)
    (hs_ne_one : s ≠ 1)
    (hs : Ξ.XiZero s) :
    OnUnitCircle (cayley s) :=
  corrected_hurwitz_xiZeros_map_to_unit_circle
    (toCorrectHurwitzZeroTransferWitness S) s hs_ne_one hs

/--
Conditional RH theorem from a prime Lee--Yang convergence socket.

This is a theorem-safe reduction: all hard convergence, nontriviality, and
zero-transfer inputs are supplied by `S`.
-/
@[bridge_target_tag, rep_depth operator]
theorem limitF_zero_on_unitCircle
    (S : PrimeLeeYangConvergenceSocket Ξ A)
    {z : ℂ}
    (hz : S.limitF z = 0) :
    OnUnitCircle z :=
  ZeroFreeDomainTransfer.zero_on_unit_of_inner_outer_zero_free
    S.zeroFreeTransfer hz

/-- Conditional RH theorem from a prime Lee--Yang convergence socket. -/
@[bridge_target_tag, rep_depth operator]
theorem RH_of_convergence_socket
    (S : PrimeLeeYangConvergenceSocket Ξ A)
    (C : (∀ s : ℂ, s ≠ 1 → cayleyInv (cayley s) = s) ∧
      (∀ s : ℂ, s ≠ 1 → OnCriticalLine s → OnUnitCircle (cayley s)) ∧
        (∀ s : ℂ, s ≠ 1 → OnUnitCircle (cayley s) → OnCriticalLine s) ∧
          (∀ s : ℂ, s ≠ 0 → s ≠ 1 → cayley (1 - s) = (cayley s)⁻¹)) :
    RiemannHypothesis Ξ :=
  RH_from_Correct_Hurwitz_LeeYang
    Ξ C _ (toCorrectHurwitzZeroTransferWitness S)

/-- Any point inside or outside the open/exterior unit-circle complement cannot be a
zero of `S.limitF`, and every `Ξ`-zero at `s ≠ 1` maps strictly away from both components. -/
@[bridge_target_tag, rep_depth operator]
theorem limitF_zero_free_on_complement
    (S : PrimeLeeYangConvergenceSocket Ξ A) (z : ℂ) :
    (InUnitDisk z ∨ OutsideUnitDisk z) → S.limitF z ≠ 0 := by
  rintro (hin | hout)
  · exact S.inner_zero_free z hin
  · exact S.outer_zero_free z hout

/-- Every nontrivial zero `Ξ.XiZero s` (`s ≠ 1`) yields a limit zero excluded from
both the inner and outer unit-circle complement components. -/
@[bridge_target_tag, rep_depth operator]
theorem xiZero_cayley_excluded_from_complement
    (S : PrimeLeeYangConvergenceSocket Ξ A) {s : ℂ} (hs1 : s ≠ 1) (hz : Ξ.XiZero s) :
    S.limitF (cayley s) = 0 ∧
      ¬ InUnitDisk (cayley s) ∧ ¬ OutsideUnitDisk (cayley s) := by
  have hlim : S.limitF (cayley s) = 0 := (S.xi_zero_iff_limit_zero s hs1).mp hz
  refine ⟨hlim, ?_, ?_⟩
  · exact fun hin => S.inner_zero_free (cayley s) hin hlim
  · exact fun hout => S.outer_zero_free (cayley s) hout hlim

end PrimeLeeYangConvergenceSocket

end InfoGeometry.Canonical.PrimeLeeYangConvergence
