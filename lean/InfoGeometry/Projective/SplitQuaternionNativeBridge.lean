/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Projective.SplitQuaternionHopfAlgebra
import InfoGeometry.Projective.SplitQuaternionMotivicDPn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
set_option autoImplicit false

/-!
# Compatibility of native split quaternions and existing projectors

The basis convention `(s, x, y, z) ↦ (s, -y, x, z)` identifies the existing
coquaternion carrier with Mathlib's native split quaternion algebra. The
pre-existing matrix representations commute with this equivalence exactly.
-/

noncomputable section

namespace InfoGeometry.Projective.SplitQuaternionNativeBridge

open InfoGeometry.Canonical.SplitCayleyDicksonEquiv
open InfoGeometry.Clifford.Coquaternion
open InfoGeometry.Clifford.Coquaternion.Coquaternion
open InfoGeometry.Projective.SplitComposition

def toNative (q : Coquaternion ℝ) : SplitQuaternion := ⟨q.s, -q.y, q.x, q.z⟩

def fromNative (q : SplitQuaternion) : Coquaternion ℝ :=
  ⟨q.re, q.imJ, -q.imI, q.imK⟩

/-- The explicit basis-compatible algebra equivalence, retaining multiplication. -/
def nativeEquiv : Coquaternion ℝ ≃ₐ[ℝ] SplitQuaternion where
  toFun := toNative
  invFun := fromNative
  left_inv q := by ext <;> simp [toNative, fromNative]
  right_inv q := by ext <;> simp [toNative, fromNative]
  map_mul' p q := by ext <;> simp [toNative] <;> ring
  map_add' p q := by ext <;> simp [toNative, add_comm]
  commutes' r := by
    ext <;> simp [toNative, SplitQuaternionMotivicDPn.algebraMap_apply,
      QuaternionAlgebra.algebraMap_eq]

@[simp] theorem nativeEquiv_conj (q : Coquaternion ℝ) :
    nativeEquiv (conj q) = star (nativeEquiv q) := by
  ext <;> simp [nativeEquiv, toNative, conj]

@[simp] theorem reducedNorm_nativeEquiv (q : Coquaternion ℝ) :
    reducedNorm (nativeEquiv q) = normSq q := by
  simp [reducedNorm_def, nativeEquiv, toNative, normSq]
  ring

/-- The new carrier bridge respects both previously owned matrix representations. -/
theorem nativeEquiv_matrix (q : Coquaternion ℝ) :
    splitQuaternionEquivMatrix (nativeEquiv q) = toMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [splitQuaternionEquivMatrix, splitQuaternionToMatrix,
      nativeEquiv, toNative, toMatrix]

/-- The two-component equivalence induced by the proved algebra equivalence. -/
def pairEquiv : SphereVector2 ℝ ≃ SplitQuaternion × SplitQuaternion where
  toFun v := (nativeEquiv v.v1, nativeEquiv v.v2)
  invFun v := ⟨nativeEquiv.symm v.1, nativeEquiv.symm v.2⟩
  left_inv v := by ext <;> simp
  right_inv v := by simp

theorem totalNorm_pairEquiv (v : SphereVector2 ℝ) :
    SplitQuaternionHopf.totalNorm (pairEquiv v) = normSq2 v := by
  simp [SplitQuaternionHopf.totalNorm, pairEquiv, normSq2]

/-- The normalized source owners and the native total space are equivalent. -/
def totalEquiv : {v : SphereVector2 ℝ // normSq2 v = 1} ≃ SplitQuaternionHopf.Total where
  toFun v := ⟨pairEquiv v.val, by rw [totalNorm_pairEquiv, v.property]⟩
  invFun v := ⟨pairEquiv.symm v.val, by
    rw [← totalNorm_pairEquiv, pairEquiv.apply_symm_apply]
    exact v.property⟩
  left_inv v := by apply Subtype.ext; exact pairEquiv.symm_apply_apply v.val
  right_inv v := by apply Subtype.ext; exact pairEquiv.apply_symm_apply v.val

/-- Equality of projectors survives the carrier equivalence entry by entry. -/
theorem projector_native (v : {v : SphereVector2 ℝ // normSq2 v = 1}) :
    (projector v.val).map nativeEquiv = SplitQuaternionHopf.projector (totalEquiv v) := by
  funext i j
  fin_cases i <;> fin_cases j <;>
    simp [projector, SplitQuaternionHopf.projector, SplitQuaternionHopf.toColumn,
      NormalizedColumnGauge.projector, totalEquiv, pairEquiv, Matrix.vecMulVec,
      nativeEquiv_conj]

theorem action_native (v : SphereVector2 ℝ) (u : Coquaternion ℝ) :
    pairEquiv (SplitQuaternionMotivicHopf.action v u) =
      SplitQuaternionHopf.action (pairEquiv v) (nativeEquiv u) := by
  simp [pairEquiv, SplitQuaternionMotivicHopf.action, SplitQuaternionHopf.action]

/-- The old projector equality and the native quadratic Hopf equality agree. -/
theorem projector_eq_iff_hopf_eq
    (v w : {v : SphereVector2 ℝ // normSq2 v = 1}) :
    projector v.val = projector w.val ↔
      SplitQuaternionHopf.hopf (totalEquiv v) = SplitQuaternionHopf.hopf (totalEquiv w) := by
  rw [SplitQuaternionHopf.hopf_eq_iff_projector_eq,
    ← projector_native, ← projector_native]
  constructor
  · intro h
    rw [h]
  · intro h
    funext i j
    apply nativeEquiv.injective
    exact congrFun (congrFun h i) j

/-- The previously owned projector fibers have a unique native unitary gauge. -/
theorem projector_eq_iff_existsUnique_gauge
    (v w : {v : SphereVector2 ℝ // normSq2 v = 1}) :
    projector v.val = projector w.val ↔
      ∃! u : SplitQuaternionHopf.Gauge,
        SplitQuaternionHopf.rightAction (totalEquiv v) u = totalEquiv w := by
  rw [projector_eq_iff_hopf_eq, SplitQuaternionHopf.sameHopf_iff_existsUnique_gauge]

/-- The existing higher-dimensional projector uses the same native outer product. -/
theorem projectorN_native {n : ℕ} (v : SplitQuaternionMotivicDPn.VectorD n ℝ) :
    (SplitQuaternionMotivicDPn.projectorN v).map nativeEquiv =
      Matrix.vecMulVec (fun i => nativeEquiv (v i)) (star (fun i => nativeEquiv (v i))) := by
  funext i j
  change nativeEquiv (v i * conj (v j)) = nativeEquiv (v i) * star (nativeEquiv (v j))
  rw [map_mul, nativeEquiv_conj]

/-- The finite-dimensional right action retains its noncommutative multiplication order. -/
theorem actionN_native {n : ℕ} (v : SplitQuaternionMotivicDPn.VectorD n ℝ)
    (u : Coquaternion ℝ) (i : Fin (n + 1)) :
    nativeEquiv (SplitQuaternionMotivicDPn.actionN v u i) =
      nativeEquiv (v i) * nativeEquiv u := by
  exact map_mul nativeEquiv (v i) u

end InfoGeometry.Projective.SplitQuaternionNativeBridge
