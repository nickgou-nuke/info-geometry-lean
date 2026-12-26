/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import «InfoGeometry».«Synthesis».«DrazinCoreCartanNoetherBridge»
import «InfoGeometry».«Categorical».«Erlangen2FunctorOntology»
import «InfoGeometry».«Synthesis».«NuclearPhylogenyMatrix»
import Lean.Data.Json
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-!
# Erlangen 2.0 Functor Ontology, Drazin Core Loop & Nuclear Phylogeny Axiom Audit

Verifies:
1. Every declaration across the 3 owned Erlangen 2.0 modules:
   - `InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge`
   - `InfoGeometry.Categorical.Erlangen2FunctorOntology`
   - `InfoGeometry.Synthesis.NuclearPhylogenyMatrix`
   has zero `unsafe` / `partial` definitions, non-zero audited declaration counts,
   and depends solely on `[propext, Classical.choice, Quot.sound]`.
2. Compile-time type-signature & `#print axioms` checks on the key functors,
   natural isomorphisms/transformations, 5 phylogeny operations, 3-metric
   distinction, Drazin core loop closure, and nuclear phylogeny anchor theorems.
3. Exact `Lean.Json.parse` + `Lean.FromJson.fromJson?` parity against both
   `/home/goutev/repos/info-geometry-lean-v4.36.0/data/nuclear/nuclear_phylogeny_matrix.json`
   and `/home/goutev/ge64-model/data/nuclear_phylogeny_matrix.json` matching
   `Lean.toJson nuclearPhylogenyMatrix` and `.ok nuclearPhylogenyMatrix`.
-/

set_option autoImplicit false

open Lean Elab Command

-- ============================================================================
-- Section 1: Module-Wide Axiom & Safety Audit
-- ============================================================================

run_cmd do
  let env ← getEnv
  let targets : Array Name := #[
    `«InfoGeometry».«Synthesis».«DrazinCoreCartanNoetherBridge»,
    `«InfoGeometry».«Categorical».«Erlangen2FunctorOntology»,
    `«InfoGeometry».«Synthesis».«NuclearPhylogenyMatrix»
  ]
  for target in targets do
    unless env.header.moduleNames.contains target do
      throwError "Selected module not imported: {target}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut ownerCounts : NameMap Nat := {}
  let mut allAxioms : Array Name := #[]
  for (name, info) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[idx.toNat]!
    if !targets.contains owner then continue
    let isCompilerCtorIdxImpl := match name with
      | .str (.str _ "ctorIdx") "_impl" => name.isInternalDetail
      | _ => false
    if isCompilerCtorIdxImpl then continue
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration in reviewed module: {name}"
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Disallowed axiom {ax} in {name}"
      if !allAxioms.contains ax then
        allAxioms := allAxioms.push ax
    count := count + 1
    ownerCounts := ownerCounts.insert owner ((ownerCounts.find? owner).getD 0 + 1)
  for target in targets do
    let moduleCount := (ownerCounts.find? target).getD 0
    logInfo m!"AUDIT_MODULE_COUNT: {target}: {moduleCount}"
    if moduleCount == 0 then
      throwError "No declarations audited in reviewed module: {target}"
    logInfo m!"AUDIT_MODULE: {target}"
  if count == 0 then throwError "No declarations audited"
  logInfo m!"AUDIT_AXIOMS: {allAxioms.qsort Name.lt}"
  logInfo m!"AUDIT_COUNT: {count}"

-- ============================================================================
-- Section 2: Compile-Time Signature Checks & `#print axioms`
-- ============================================================================

section SignatureAudit

open CategoryTheory
open scoped Matrix
open InfoGeometry.Categorical.FiveGradedSuperalgebraCategory
open InfoGeometry.Categorical.Erlangen2FunctorOntology
open InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge
open InfoGeometry.Synthesis.NuclearPhylogenyMatrix
open InfoGeometry.Quantization.ParaKahlerSuperGrassmannianKilling
open InfoGeometry.Canonical.Drazin
open InfoGeometry.SuperGrassmannian.QuantizedSuperGrassmannianSeamBridge

noncomputable example :
    InfoGeometry.Categorical.Erlangen2FunctorOntology.SymPairObj.{0} ⥤
      InfoGeometry.Categorical.Erlangen2FunctorOntology.HomSpaceObj.{0} :=
  Erlangen

noncomputable example :
    InfoGeometry.Categorical.Erlangen2FunctorOntology.HomSpaceObj.{0} ⥤
      InfoGeometry.Categorical.Erlangen2FunctorOntology.MetriplecticObj.{0} :=
  KKS

noncomputable example :
    InfoGeometry.Categorical.Erlangen2FunctorOntology.MetriplecticObj.{0} ⥤
      InfoGeometry.Categorical.Erlangen2FunctorOntology.ModGObj.{0} :=
  Noether

noncomputable example :
    InfoGeometry.Categorical.Erlangen2FunctorOntology.SymPairObj.{0} ⥤
      InfoGeometry.Categorical.Erlangen2FunctorOntology.ModGObj.{0} :=
  erlangenNoetherComposite

noncomputable example (n_orb : ℕ) :
    InfoGeometry.Categorical.Erlangen2FunctorOntology.ModGObj.{0} :=
  fockRepModObj n_orb

noncomputable example :
    dualSwapFunctor ℝ ⋙ dualSwapFunctor ℝ ≅ 𝟭 (FiveGradedObj.{0, 0} ℝ) :=
  dualSwapInvolutiveIso

noncomputable example :
    homSpaceDualSwap ⋙ homSpaceDualSwap ≅ 𝟭 HomSpaceObj.{0} :=
  homSpaceDualSwapInvolutiveIso

noncomputable example (pPlus pMinus : ℕ) :
    coreMatrixFunctor ℝ false ⟶ complementFunctor ℝ pPlus pMinus false :=
  coreInclusionNat pPlus pMinus

noncomputable example :
    symPairNegFlow ⋙ symPairNegFlow ≅ 𝟭 SymPairObj.{0} :=
  symPairNegFlowIso

example (p q : ℕ) :=
  dKrein_doubling_signature_and_o55_obstruction p q

example {n : ℕ}
    {hp hn hpn Δpp Δnn ΔT1 ΔT0 : Matrix (Fin n) (Fin n) ℂ}
    (hhp : hpᴴ = hp) (hhn : hnᴴ = hn)
    (hΔpp : Δppᵀ = -Δpp) (hΔnn : Δnnᵀ = -Δnn)
    (hΔT1 : ΔT1ᵀ = -ΔT1) (hΔT0 : ΔT0ᵀ = ΔT0)
    (h_real Δ_real : Matrix (Fin n) (Fin n) ℝ)
    (hh_r : h_realᵀ = h_real) (hΔ_r : Δ_realᵀ = -Δ_real) :=
  dNambu_fourBlock_hermiticity_and_embedding (hpn := hpn)
    hhp hhn hΔpp hΔnn hΔT1 hΔT0 h_real Δ_real hh_r hΔ_r

example {A : Type} [Ring A] [Algebra ℝ A] (C : CartanInvolution A) (X Y : A) :
    contractionBracket C 0 (C.projP X) (C.projP Y) = 0 ∧
    contractionBracket C 0 (C.projK X) (C.projP Y) = lie (C.projK X) (C.projP Y) :=
  contractionBracket_c_zero_abelian_p C X Y

noncomputable example {n : ℕ} (U : UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℂ)) :
    UnifiedCartanStructure (Matrix (Fin n) (Fin n) ℂ) :=
  twistUnifiedCartanComplex U

noncomputable example {X : SymPairObj.{0}} {M MD : X.A} {k : ℕ}
    (hD : IsDrazinInverse M MD k)
    (hPI : IsDrazinInverse.projection M MD * X.cartan.I₀ =
      X.cartan.I₀ * IsDrazinInverse.projection M MD) :
    SymPairObj.{0} :=
  coreDSymPair hD hPI

noncomputable example {X : SymPairObj.{0}} {M MD : X.A} {k : ℕ}
    (hD : IsDrazinInverse M MD k)
    (hPI : IsDrazinInverse.projection M MD * X.cartan.I₀ =
      X.cartan.I₀ * IsDrazinInverse.projection M MD)
    (hH : coreD M MD X.H_gen = X.H_gen) :
    coreDSymPair hD hPI ⟶ X :=
  coreDInclusionHom hD hPI hH

example {n b : ℕ} (hnb : 0 < n + b) {ℏ : ℝ} (hℏ : ℏ ≠ 0)
    (s : QuantizedSeamPair n b) (hθ : s.theta = 0)
    (hM : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.IsEvenSuperMat s.superMat)
    (u v : InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.PhaseSpace4 ℝ)
    (F G : InfoGeometry.Clifford.WeylMoyalSuperGrassmannian.AffineObservable ℝ)
    (y : ℂ × InfoGeometry.Canonical.MoyalQuantumTorus.FourierMode)
    (A_osp B_osp : InfoGeometry.SuperGrassmannian.OrthosymplecticSupermatrixBerezinian.OSpMat n b ℝ) :=
  classicalLimitSeamReduction hnb hℏ s hθ hM u v F G y A_osp B_osp

example (n : ℕ) :=
  three_metric_distinction n

example :=
  mat3Witness_drazin_souriau_loop_closed

example :=
  nuclearPhylogenyMatrix_anchor_theorems_witness

#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.Erlangen
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.KKS
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.Noether
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.erlangenNoetherComposite
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.fockRepModObj
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.dualSwapInvolutiveIso
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.homSpaceDualSwapInvolutiveIso
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.coreInclusionNat
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.symPairNegFlowIso
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.dKrein_doubling_signature_and_o55_obstruction
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.dNambu_fourBlock_hermiticity_and_embedding
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.contractionBracket_c_zero_abelian_p
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.twistUnifiedCartanComplex
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.coreDSymPair
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.coreDInclusionHom
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.classicalLimitSeamReduction
#print axioms InfoGeometry.Categorical.Erlangen2FunctorOntology.three_metric_distinction
#print axioms InfoGeometry.Synthesis.DrazinCoreCartanNoetherBridge.mat3Witness_drazin_souriau_loop_closed
#print axioms InfoGeometry.Synthesis.NuclearPhylogenyMatrix.nuclearPhylogenyMatrix_anchor_theorems_witness

end SignatureAudit

-- ============================================================================
-- Section 3: Cross-Repo JSON Parity Check (`Lean.Json.parse` & `fromJson?`)
-- ============================================================================

#eval show IO Unit from do
  let leanPath : System.FilePath :=
    "/home/goutev/repos/info-geometry-lean-v4.36.0/data/nuclear/nuclear_phylogeny_matrix.json"
  let juliaPath : System.FilePath :=
    "/home/goutev/ge64-model/data/nuclear_phylogeny_matrix.json"
  let expectedTable := InfoGeometry.Synthesis.NuclearPhylogenyMatrix.nuclearPhylogenyMatrix
  let expectedJson := Lean.toJson expectedTable
  for p in [leanPath, juliaPath] do
    unless (← p.pathExists) do
      throw (IO.userError s!"Missing phylogeny JSON file: {p}")
    let contents ← IO.FS.readFile p
    let parsedJson ← match Lean.Json.parse contents with
      | .ok j => pure j
      | .error err => throw (IO.userError s!"Json.parse failed on {p}: {err}")
    unless parsedJson == expectedJson do
      throw (IO.userError s!"Parsed JSON does not equal Lean.toJson nuclearPhylogenyMatrix at {p}")
    let decodedTable : Except String InfoGeometry.Synthesis.NuclearPhylogenyMatrix.NuclearPhylogenyTable :=
      Lean.FromJson.fromJson? parsedJson
    unless decodedTable == .ok expectedTable do
      throw (IO.userError s!"FromJson.fromJson? mismatch against nuclearPhylogenyMatrix at {p}")
  IO.println "ERLANGEN2_JSON_PARITY_PASS: Lean and Julia JSONs match nuclearPhylogenyMatrix"
