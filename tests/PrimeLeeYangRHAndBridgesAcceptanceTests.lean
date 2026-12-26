/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Physics.PrimeLeeYangRHAndLogCFT
import InfoGeometry.Physics.PrimeLeeYangRHAndAsanoBridge
import Lean

/-!
# Black-Box Acceptance Tests: `PrimeLeeYangRHAndLogCFT` & `PrimeLeeYangRHAndAsanoBridge`

Independent black-box acceptance suite verifying:
1. Programmatic `Lean.collectAxioms` and safety audit across every constant owned by
   `InfoGeometry.Physics.PrimeLeeYangRHAndLogCFT` and
   `InfoGeometry.Physics.PrimeLeeYangRHAndAsanoBridge`, confirming nonzero declaration
   counts in each module, zero `unsafe`/`partial` declarations, all axiom dependencies
   strictly within `[propext, Classical.choice, Quot.sound]`, and module ownership of
   every required declaration.
2. Verbatim signature and structure preservation checks (`example` / `#check`) across
   all provided definitions, `ConvergenceSocket` (and its fields), and theorems from
   `ORIGINAL_REQUEST.md` for both modules.
3. Closed OpenGauss T16 `Matrix (Fin 2) (Fin 2) ℂ` non-commutativity witnesses from
   both modules (`logJordanN_noncomm_witness`, `jordanNilpotent2_noncomm_witness`).
4. Explicit `#print axioms` audit on key exported theorems and T16 witnesses.
-/

set_option autoImplicit false

noncomputable section

namespace PrimeLeeYangRHAndBridgesAcceptanceTests

-- ============================================================================
-- Section 1: Programmatic Module-Wide `Lean.collectAxioms` & Safety Audit
-- ============================================================================

section ModuleAxiomAudit

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modLogCFT : Name := `InfoGeometry.Physics.PrimeLeeYangRHAndLogCFT
  let modAsano : Name := `InfoGeometry.Physics.PrimeLeeYangRHAndAsanoBridge
  let targets : Array Name := #[modLogCFT, modAsano]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Required module not imported: {target}"

  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut countLogCFT : Nat := 0
  let mut countAsano : Nat := 0
  let mut allAxioms : Array Name := #[]
  let mut errors : Array String := #[]

  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCtorIdxImpl := !info.isAxiom && match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCtorIdxImpl then continue
    let isUnsafeRec := !info.isAxiom && name.isInternalDetail && name.toString.endsWith "_unsafe_rec"
    if isUnsafeRec then continue
    if info.isUnsafe || info.isPartial then
      errors := errors.push s!"Unsafe or partial declaration in {owner}: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        errors := errors.push s!"Disallowed axiom {ax} in {name} (owner {owner})"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    if owner == modLogCFT then
      countLogCFT := countLogCFT + 1
    else if owner == modAsano then
      countAsano := countAsano + 1

  if countLogCFT == 0 then
    errors := errors.push s!"Zero declarations audited in {modLogCFT}"
  if countAsano == 0 then
    errors := errors.push s!"Zero declarations audited in {modAsano}"

  let requiredLogCFT : Array Name := #[
    `PrimeLeeYangRHAndLogCFT.cayleyToCircle,
    `PrimeLeeYangRHAndLogCFT.circleToStrip,
    `PrimeLeeYangRHAndLogCFT.cayley_inv_left,
    `PrimeLeeYangRHAndLogCFT.cayley_inv_right,
    `PrimeLeeYangRHAndLogCFT.cayley_symmetry_one_sub,
    `PrimeLeeYangRHAndLogCFT.circleToStrip_symmetry_inv,
    `PrimeLeeYangRHAndLogCFT.cayley_norm_trichotomy,
    `PrimeLeeYangRHAndLogCFT.circleToStrip_trichotomy,
    `PrimeLeeYangRHAndLogCFT.primeFugacity_unitCircle_iff_criticalLine,
    `PrimeLeeYangRHAndLogCFT.re_mem_strip_of_nontrivial,
    `PrimeLeeYangRHAndLogCFT.riemannHypothesis_iff_strip,
    `PrimeLeeYangRHAndLogCFT.riemannHypothesis_iff_completedRiemannZeta,
    `PrimeLeeYangRHAndLogCFT.riemannHypothesis_iff_cayley_unitCircle,
    `PrimeLeeYangRHAndLogCFT.ConvergenceSocket,
    `PrimeLeeYangRHAndLogCFT.ConvergenceSocket.readout,
    `PrimeLeeYangRHAndLogCFT.ConvergenceSocket.zeroFree_interior,
    `PrimeLeeYangRHAndLogCFT.ConvergenceSocket.zeroFree_exterior,
    `PrimeLeeYangRHAndLogCFT.ConvergenceSocket.xi_zero_iff_readout_zero,
    `PrimeLeeYangRHAndLogCFT.rh_of_convergenceSocket,
    `PrimeLeeYangRHAndLogCFT.convergenceSocket_of_rh,
    `PrimeLeeYangRHAndLogCFT.convergenceSocket_iff_rh,
    `PrimeLeeYangRHAndLogCFT.logJordanN,
    `PrimeLeeYangRHAndLogCFT.lehmerTransfer,
    `PrimeLeeYangRHAndLogCFT.logJordanN_sq,
    `PrimeLeeYangRHAndLogCFT.lehmerTransfer_charpoly,
    `PrimeLeeYangRHAndLogCFT.lehmerCoalescence_jordan_decomposition,
    `PrimeLeeYangRHAndLogCFT.lehmerCoalescence_unipotent_flow,
    `PrimeLeeYangRHAndLogCFT.logJordanNLower,
    `PrimeLeeYangRHAndLogCFT.logJordanN_noncomm_witness
  ]

  let requiredAsano : Array Name := #[
    `PrimeLeeYangRHAndAsanoBridge.completedRiemannZeta_zero_iff_zeta_zero_of_re_pos,
    `PrimeLeeYangRHAndAsanoBridge.rh_iff_criticalStrip_zeros_on_line,
    `PrimeLeeYangRHAndAsanoBridge.rh_iff_rightHalfStrip_nonvanishing,
    `PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane,
    `PrimeLeeYangRHAndAsanoBridge.cayleyFromHalfPlane,
    `PrimeLeeYangRHAndAsanoBridge.cayley_left_inv,
    `PrimeLeeYangRHAndAsanoBridge.cayley_right_inv,
    `PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane_norm_lt_iff,
    `PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane_norm_eq_iff,
    `PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane_norm_gt_iff,
    `PrimeLeeYangRHAndAsanoBridge.cayleyFromHalfPlane_norm_eq_iff,
    `PrimeLeeYangRHAndAsanoBridge.cayleyFromHalfPlane_norm_gt_iff,
    `PrimeLeeYangRHAndAsanoBridge.localPrimeFugacity,
    `PrimeLeeYangRHAndAsanoBridge.localPrimeFugacity_unit_circle_iff,
    `PrimeLeeYangRHAndAsanoBridge.rh_of_leeYang_exterior_bridge,
    `PrimeLeeYangRHAndAsanoBridge.hadamard_root_on_unit_circle_of_RH,
    `PrimeLeeYangRHAndAsanoBridge.hadamard_factor_cayley_zeros_on_circle,
    `PrimeLeeYangRHAndAsanoBridge.transferMatrix,
    `PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2,
    `PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2_sq,
    `PrimeLeeYangRHAndAsanoBridge.lehmer_distinct_diagonalizable,
    `PrimeLeeYangRHAndAsanoBridge.lehmer_coalescence_jordan_cell,
    `PrimeLeeYangRHAndAsanoBridge.lehmer_coalescence_unipotent_flow,
    `PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2Lower,
    `PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2_noncomm_witness,
    `PrimeLeeYangRHAndAsanoBridge.asano_ruelle_arbitrary_set_contraction,
    `PrimeLeeYangRHAndAsanoBridge.asano_ruelle_exterior_disks,
    `PrimeLeeYangRHAndAsanoBridge.asano_ruelle_interior_disks
  ]

  for decl in requiredLogCFT do
    match env.getModuleIdxFor? decl with
    | none => errors := errors.push s!"Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != modLogCFT then
        errors := errors.push s!"Declaration {decl} owned by {owner}, expected {modLogCFT}"

  for decl in requiredAsano do
    match env.getModuleIdxFor? decl with
    | none => errors := errors.push s!"Missing required declaration: {decl}"
    | some idx =>
      let owner := env.header.moduleNames[idx.toNat]!
      if owner != modAsano then
        errors := errors.push s!"Declaration {decl} owned by {owner}, expected {modAsano}"

  unless errors.isEmpty do
    throwError (String.intercalate "\n" errors.toList)

  logInfo m!"PRIME_LEEYANG_LOGCFT_AUDIT_COUNT: {countLogCFT}"
  logInfo m!"PRIME_LEEYANG_ASANO_AUDIT_COUNT: {countAsano}"
  logInfo m!"PRIME_LEEYANG_AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"

end ModuleAxiomAudit

-- ============================================================================
-- Section 2: Exact Signature & Structure Preservation Audit (Module 1)
-- ============================================================================

section Module1SignatureAudit

open PrimeLeeYangRHAndLogCFT

example : ℂ → ℂ := cayleyToCircle
example : ℂ → ℂ := circleToStrip

example {s : ℂ} (hs : s ≠ 0) :
    circleToStrip (cayleyToCircle s) = s :=
  cayley_inv_left hs

example {z : ℂ} (hz : z ≠ -1) :
    cayleyToCircle (circleToStrip z) = z :=
  cayley_inv_right hz

example {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    cayleyToCircle (1 - s) = (cayleyToCircle s)⁻¹ :=
  cayley_symmetry_one_sub hs0 hs1

example {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ -1) :
    circleToStrip (z⁻¹) = 1 - circleToStrip z :=
  circleToStrip_symmetry_inv hz0 hz1

example {s : ℂ} (hs : s ≠ 0) :
    (‖cayleyToCircle s‖ = 1 ↔ s.re = 1 / 2) ∧
      (‖cayleyToCircle s‖ < 1 ↔ 1 / 2 < s.re) ∧
      (1 < ‖cayleyToCircle s‖ ↔ s.re < 1 / 2) :=
  cayley_norm_trichotomy hs

example {z : ℂ} (hz : z ≠ -1) :
    (‖z‖ = 1 ↔ (circleToStrip z).re = 1 / 2) ∧
      (‖z‖ < 1 ↔ 1 / 2 < (circleToStrip z).re) ∧
      (1 < ‖z‖ ↔ (circleToStrip z).re < 1 / 2) :=
  circleToStrip_trichotomy hz

example {p : ℕ} (hp : 2 ≤ p) (s : ℂ) :
    ‖(p : ℂ) ^ (1 / 2 - s)‖ = 1 ↔ s.re = 1 / 2 :=
  primeFugacity_unitCircle_iff_criticalLine hp s

example {s : ℂ} (hz : riemannZeta s = 0)
    (ht : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) :
    0 < s.re ∧ s.re < 1 :=
  re_mem_strip_of_nontrivial hz ht h1

example :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 :=
  riemannHypothesis_iff_strip

example :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → completedRiemannZeta s = 0 → s.re = 1 / 2 :=
  riemannHypothesis_iff_completedRiemannZeta

example :
    RiemannHypothesis ↔
      ∀ z : ℂ, z ≠ -1 →
        0 < (circleToStrip z).re → (circleToStrip z).re < 1 →
        completedRiemannZeta (circleToStrip z) = 0 → ‖z‖ = 1 :=
  riemannHypothesis_iff_cayley_unitCircle

example : Type := ConvergenceSocket
example (S : ConvergenceSocket) : ℂ → ℂ := S.readout
example (S : ConvergenceSocket) :
    ∀ z : ℂ, z ≠ -1 →
      0 < (circleToStrip z).re → (circleToStrip z).re < 1 →
      ‖z‖ < 1 → S.readout z ≠ 0 :=
  S.zeroFree_interior
example (S : ConvergenceSocket) :
    ∀ z : ℂ, z ≠ -1 →
      0 < (circleToStrip z).re → (circleToStrip z).re < 1 →
      1 < ‖z‖ → S.readout z ≠ 0 :=
  S.zeroFree_exterior
example (S : ConvergenceSocket) :
    ∀ s : ℂ, 0 < s.re → s.re < 1 →
      (completedRiemannZeta s = 0 ↔ S.readout (cayleyToCircle s) = 0) :=
  S.xi_zero_iff_readout_zero

example (S : ConvergenceSocket) : RiemannHypothesis :=
  rh_of_convergenceSocket S

example (hRH : RiemannHypothesis) : ConvergenceSocket :=
  convergenceSocket_of_rh hRH

example : Nonempty ConvergenceSocket ↔ RiemannHypothesis :=
  convergenceSocket_iff_rh

example : Matrix (Fin 2) (Fin 2) ℂ := logJordanN
example : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℂ := lehmerTransfer

example : logJordanN * logJordanN = 0 :=
  logJordanN_sq

example (t₁ t₂ : ℝ) (z : ℂ) :
    (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - lehmerTransfer t₁ t₂).det =
      (z - (1 / 2 + Complex.I * t₁)) * (z - (1 / 2 + Complex.I * t₂)) :=
  lehmerTransfer_charpoly t₁ t₂ z

example (t₀ : ℝ) :
    let s₀ : ℂ := 1 / 2 + Complex.I * t₀
    lehmerTransfer t₀ t₀ = s₀ • 1 + logJordanN ∧
      (lehmerTransfer t₀ t₀ - s₀ • 1) ^ 2 = 0 ∧
      cayleyToCircle s₀ * star (cayleyToCircle s₀) = 1 :=
  lehmerCoalescence_jordan_decomposition t₀

example (t₀ : ℝ) (τ : ℂ) :
    let s₀ : ℂ := 1 / 2 + Complex.I * t₀
    NormedSpace.exp (τ • lehmerTransfer t₀ t₀) =
      Complex.exp (τ * s₀) • (1 + τ • logJordanN) :=
  lehmerCoalescence_unipotent_flow t₀ τ

example : Matrix (Fin 2) (Fin 2) ℂ := logJordanNLower

#check @PrimeLeeYangRHAndLogCFT.ConvergenceSocket.mk
#check @PrimeLeeYangRHAndLogCFT.logJordanN_noncomm_witness

end Module1SignatureAudit

-- ============================================================================
-- Section 3: Exact Signature Preservation Audit (Module 2)
-- ============================================================================

section Module2SignatureAudit

open PrimeLeeYangRHAndAsanoBridge

example {s : ℂ} (hs : 0 < s.re) :
    completedRiemannZeta s = 0 ↔ riemannZeta s = 0 :=
  completedRiemannZeta_zero_iff_zeta_zero_of_re_pos hs

example :
    RiemannHypothesis ↔
      ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.re = 1 / 2 :=
  rh_iff_criticalStrip_zeros_on_line

example :
    RiemannHypothesis ↔
      ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → completedRiemannZeta s ≠ 0 :=
  rh_iff_rightHalfStrip_nonvanishing

example : ℂ → ℂ := cayleyToHalfPlane
example : ℂ → ℂ := cayleyFromHalfPlane

example {z : ℂ} (hz : z + 1 ≠ 0) :
    cayleyFromHalfPlane (cayleyToHalfPlane z) = z :=
  cayley_left_inv hz

example {s : ℂ} (hs : 3 / 2 - s ≠ 0) :
    cayleyToHalfPlane (cayleyFromHalfPlane s) = s :=
  cayley_right_inv hs

example {z : ℂ} (hz : z + 1 ≠ 0) :
    ‖z‖ < 1 ↔ (cayleyToHalfPlane z).re < 1 / 2 :=
  cayleyToHalfPlane_norm_lt_iff hz

example {z : ℂ} (hz : z + 1 ≠ 0) :
    ‖z‖ = 1 ↔ (cayleyToHalfPlane z).re = 1 / 2 :=
  cayleyToHalfPlane_norm_eq_iff hz

example {z : ℂ} (hz : z + 1 ≠ 0) :
    1 < ‖z‖ ↔ 1 / 2 < (cayleyToHalfPlane z).re :=
  cayleyToHalfPlane_norm_gt_iff hz

example {s : ℂ} (hs : 3 / 2 - s ≠ 0) :
    ‖cayleyFromHalfPlane s‖ = 1 ↔ s.re = 1 / 2 :=
  cayleyFromHalfPlane_norm_eq_iff hs

example {s : ℂ} (hs : 3 / 2 - s ≠ 0) :
    1 < ‖cayleyFromHalfPlane s‖ ↔ 1 / 2 < s.re :=
  cayleyFromHalfPlane_norm_gt_iff hs

example : ℕ → ℂ → ℂ := localPrimeFugacity

example {p : ℕ} (hp : 1 < p) (s : ℂ) :
    ‖localPrimeFugacity p s‖ = 1 ↔ s.re = 1 / 2 :=
  localPrimeFugacity_unit_circle_iff hp s

example
    (F : ℂ → ℂ)
    (heq : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 →
      (completedRiemannZeta s = 0 ↔ F (cayleyFromHalfPlane s) = 0))
    (hExt : ∀ z : ℂ, 1 < ‖z‖ → F z ≠ 0) :
    RiemannHypothesis :=
  rh_of_leeYang_exterior_bridge F heq hExt

example (hRH : RiemannHypothesis)
    {s : ℂ} (hzeta : riemannZeta s = 0)
    (hnotriv : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1)) (hne1 : s ≠ 1) :
    ‖cayleyFromHalfPlane s‖ = 1 :=
  hadamard_root_on_unit_circle_of_RH hRH hzeta hnotriv hne1

example (hRH : RiemannHypothesis)
    {s₀ : ℂ} (hzeta : riemannZeta s₀ = 0)
    (hnotriv : ¬∃ n : ℕ, s₀ = -2 * ((n : ℂ) + 1)) (hne1 : s₀ ≠ 1)
    {z : ℂ} (hz1 : z + 1 ≠ 0)
    (hroot : (cayleyToHalfPlane z - s₀) * (cayleyToHalfPlane z - star s₀) = 0) :
    ‖z‖ = 1 :=
  hadamard_factor_cayley_zeros_on_circle hRH hzeta hnotriv hne1 hz1 hroot

example : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ := transferMatrix
example : Matrix (Fin 2) (Fin 2) ℂ := jordanNilpotent2

example : jordanNilpotent2 ^ 2 = 0 :=
  jordanNilpotent2_sq

example {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) :
    let P : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, z₂ - z₁]
    let Pinv : Matrix (Fin 2) (Fin 2) ℂ := !![1, -(z₂ - z₁)⁻¹; 0, (z₂ - z₁)⁻¹]
    Pinv * P = 1 ∧ Pinv * transferMatrix z₁ z₂ * P = Matrix.diagonal ![z₁, z₂] :=
  lehmer_distinct_diagonalizable hne

example (zc : ℂ) :
    transferMatrix zc zc = zc • (1 : Matrix (Fin 2) (Fin 2) ℂ) + jordanNilpotent2 :=
  lehmer_coalescence_jordan_cell zc

example (t : ℝ) :
    NormedSpace.exp (t • jordanNilpotent2) =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) + t • jordanNilpotent2 :=
  lehmer_coalescence_unipotent_flow t

example : Matrix (Fin 2) (Fin 2) ℂ := jordanNilpotent2Lower

example (K : Set ℂ)
    (A B C D : ℂ) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, u ∉ K → v ∉ K → A + B * u + C * v + D * u * v ≠ 0)
    {z : ℂ} (hz : A + D * z = 0) :
    ∃ k₁ ∈ K, ∃ k₂ ∈ K, z = -(k₁ * k₂) :=
  asano_ruelle_arbitrary_set_contraction K A B C D hD hzero hz

example {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (A B C D : ℂ) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, R₁ < ‖u‖ → R₂ < ‖v‖ → A + B * u + C * v + D * u * v ≠ 0)
    {z : ℂ} (hz : A + D * z = 0) :
    ‖z‖ ≤ R₁ * R₂ :=
  asano_ruelle_exterior_disks hR₁ hR₂ A B C D hD hzero hz

example {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR₂ : 0 < R₂)
    (A B C D : ℂ) (hD : D ≠ 0)
    (hzero : ∀ u v : ℂ, ‖u‖ < R₁ → ‖v‖ < R₂ → A + B * u + C * v + D * u * v ≠ 0)
    {z : ℂ} (hz : A + D * z = 0) :
    R₁ * R₂ ≤ ‖z‖ :=
  asano_ruelle_interior_disks hR₁ hR₂ A B C D hD hzero hz

#check @PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2_noncomm_witness

end Module2SignatureAudit

-- ============================================================================
-- Section 4: Trap T16 Closed `2x2 ℂ` Non-Commutativity Witnesses
-- ============================================================================

section TrapT16Witnesses

section LogCFTWitness
open PrimeLeeYangRHAndLogCFT

theorem t16_mat2_complex_logJordan_witness :
    logJordanN * logJordanNLower ≠ logJordanNLower * logJordanN :=
  logJordanN_noncomm_witness

theorem t16_mat2_complex_exists_witness :
    ∃ A B : Matrix (Fin 2) (Fin 2) ℂ, A * B ≠ B * A :=
  ⟨logJordanN, logJordanNLower, logJordanN_noncomm_witness⟩

end LogCFTWitness

section AsanoWitness
open PrimeLeeYangRHAndAsanoBridge

theorem t16_mat2_complex_jordanNilpotent2_witness :
    jordanNilpotent2 * jordanNilpotent2Lower ≠ jordanNilpotent2Lower * jordanNilpotent2 :=
  jordanNilpotent2_noncomm_witness

end AsanoWitness

end TrapT16Witnesses

-- ============================================================================
-- Section 5: Explicit `#print axioms` Audit on Key Exported Theorems & Witnesses
-- ============================================================================

section AxiomPrints

#print axioms PrimeLeeYangRHAndLogCFT.cayley_inv_left
#print axioms PrimeLeeYangRHAndLogCFT.cayley_norm_trichotomy
#print axioms PrimeLeeYangRHAndLogCFT.primeFugacity_unitCircle_iff_criticalLine
#print axioms PrimeLeeYangRHAndLogCFT.riemannHypothesis_iff_cayley_unitCircle
#print axioms PrimeLeeYangRHAndLogCFT.rh_of_convergenceSocket
#print axioms PrimeLeeYangRHAndLogCFT.convergenceSocket_iff_rh
#print axioms PrimeLeeYangRHAndLogCFT.lehmerCoalescence_jordan_decomposition
#print axioms PrimeLeeYangRHAndLogCFT.lehmerCoalescence_unipotent_flow
#print axioms PrimeLeeYangRHAndLogCFT.logJordanN_noncomm_witness

#print axioms PrimeLeeYangRHAndAsanoBridge.completedRiemannZeta_zero_iff_zeta_zero_of_re_pos
#print axioms PrimeLeeYangRHAndAsanoBridge.rh_iff_rightHalfStrip_nonvanishing
#print axioms PrimeLeeYangRHAndAsanoBridge.cayley_left_inv
#print axioms PrimeLeeYangRHAndAsanoBridge.cayleyToHalfPlane_norm_eq_iff
#print axioms PrimeLeeYangRHAndAsanoBridge.localPrimeFugacity_unit_circle_iff
#print axioms PrimeLeeYangRHAndAsanoBridge.rh_of_leeYang_exterior_bridge
#print axioms PrimeLeeYangRHAndAsanoBridge.hadamard_factor_cayley_zeros_on_circle
#print axioms PrimeLeeYangRHAndAsanoBridge.lehmer_distinct_diagonalizable
#print axioms PrimeLeeYangRHAndAsanoBridge.lehmer_coalescence_unipotent_flow
#print axioms PrimeLeeYangRHAndAsanoBridge.jordanNilpotent2_noncomm_witness
#print axioms PrimeLeeYangRHAndAsanoBridge.asano_ruelle_arbitrary_set_contraction
#print axioms PrimeLeeYangRHAndAsanoBridge.asano_ruelle_exterior_disks
#print axioms PrimeLeeYangRHAndAsanoBridge.asano_ruelle_interior_disks

#print axioms t16_mat2_complex_logJordan_witness
#print axioms t16_mat2_complex_jordanNilpotent2_witness

end AxiomPrints

end PrimeLeeYangRHAndBridgesAcceptanceTests
