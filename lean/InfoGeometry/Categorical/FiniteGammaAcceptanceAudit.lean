/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Categorical.FinitePointedGamma
import InfoGeometry.Categorical.FinitePointedGammaProduct
import InfoGeometry.Categorical.FinitePointedGammaProbability
import InfoGeometry.Categorical.SeminormGammaBudget
import InfoGeometry.Categorical.FiniteGammaAdditiveRecovery
import InfoGeometry.Canonical.FiniteGammaCoarseGraining
import Lean.Util.CollectAxioms
import Lean.Util.FoldConsts
import Lean.Data.Json

/-!
# Declaration acceptance audit for finite pointed coefficient functors

This command module reuses the repository's declaration-provenance audit
pattern. It audits every constant owned by the six mathematical modules below,
including private and generated kernel declarations. It rejects owned axioms,
unsafe declarations, partial declarations, and any transitive axiom dependency
outside `propext`, `Classical.choice`, and `Quot.sound`.

The named requirements are interface-presence checks, not a restriction on audit
coverage. Every owner must be imported and contribute at least one declaration.
JSON lines record the declaration kind, complete direct constant dependencies,
the dependencies within this owner set, and the transitive axiom dependencies.
The final summary is printed only after every declaration passes.

Keep this as a legacy command module (without a `module` header) so private
declarations and checked bodies remain available for inspection. Lean's
transitive axiom collection also uses imported axiom summaries. This audit is distinct
from an independent `leanchecker` replay and from a semantic review of theorem
statements. It does not claim coverage of every declaration in the repository
or a fresh replay of all imported Mathlib dependencies.
-/

open Lean Elab Command

namespace InfoGeometry.Categorical.FiniteGammaAcceptanceAudit

private def owners : Array Name := #[
  `InfoGeometry.Categorical.FinitePointedGamma,
  `InfoGeometry.Categorical.FinitePointedGammaProduct,
  `InfoGeometry.Categorical.FinitePointedGammaProbability,
  `InfoGeometry.Categorical.SeminormGammaBudget,
  `InfoGeometry.Categorical.FiniteGammaAdditiveRecovery,
  `InfoGeometry.Canonical.FiniteGammaCoarseGraining
]

private def required : Array Name := #[
  `InfoGeometry.Categorical.FinitePointedGamma.push_comp,
  `InfoGeometry.Categorical.FinitePointedGamma.H,
  `InfoGeometry.Categorical.FinitePointedGamma.coefficientMap,
  `InfoGeometry.Categorical.FinitePointedGammaProduct.push_external,
  `InfoGeometry.Categorical.FinitePointedGammaProduct.external_assoc,
  `InfoGeometry.Categorical.FinitePointedGammaProduct.external_nonsymmetric_matrix_witness,
  `InfoGeometry.Categorical.FinitePointedGammaProbability.mass_split,
  `InfoGeometry.Categorical.FinitePointedGammaProbability.sum_push_eq_iff,
  `InfoGeometry.Categorical.FinitePointedGammaProbability.normalized_face_not_preserved,
  `InfoGeometry.Categorical.FinitePointedGammaProbability.complete_natural,
  `InfoGeometry.Categorical.SeminormGammaBudget.mass_push_le,
  `InfoGeometry.Categorical.SeminormGammaBudget.mass_external_le,
  `InfoGeometry.Categorical.SeminormGammaBudget.budgetH,
  `InfoGeometry.Categorical.SeminormGammaBudget.budgetInclusion,
  `InfoGeometry.Categorical.FiniteGammaAdditiveRecovery.naturalEquivAddHom,
  `InfoGeometry.Canonical.FiniteGammaCoarseGraining.totalWeight_eq_lost_add_push,
  `InfoGeometry.Canonical.FiniteGammaCoarseGraining.totalWeight_push_of_no_deletion
]

private def ownerOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

private def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "definition"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quotient"

run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut names : Array Name := #[]
  for (name, _) in env.constants.toList do
    if owners.contains (ownerOf env name) then
      names := names.push name
  names := names.qsort Name.lt
  for owner in owners do
    unless env.header.moduleNames.contains owner do
      throwError "Requested owner not imported: {owner}"
    unless names.any (fun name => ownerOf env name == owner) do
      throwError "No declarations found in requested owner: {owner}"
  for name in required do
    unless names.contains name do
      throwError "Required declaration absent from audited owners: {name}"
  let mut observedAxioms : Array Name := #[]
  let mut theoremCount : Nat := 0
  for name in names do
    let some info := env.checked.get.find? name | throwError "Missing checked declaration {name}"
    let axioms ← collectAxioms name
    if info.isUnsafe || info.isPartial || kindOf info == "axiom" then
      throwError "Rejected declaration {name}: unsafe, partial, or owned axiom"
    for ax in axioms do
      if !allowed.contains ax then
        throwError "Rejected axiom {ax} in declaration {name}"
      if !observedAxioms.contains ax then
        observedAxioms := observedAxioms.push ax
    if let .thmInfo _ := info then
      theoremCount := theoremCount + 1
    let dependencies := info.getUsedConstantsAsSet.toArray.qsort Name.lt
    let ownedDeps := dependencies.filter fun d => owners.contains (ownerOf env d)
    liftIO <| IO.println (Json.mkObj [
      ("record", toJson "declaration"),
      ("name", toJson name.toString),
      ("module", toJson (ownerOf env name).toString),
      ("kind", toJson (kindOf info)),
      ("unsafe", toJson info.isUnsafe),
      ("partial", toJson info.isPartial),
      ("axioms", toJson ((axioms.qsort Name.lt).map Name.toString)),
      ("dependencies", toJson (dependencies.map Name.toString)),
      ("owned_dependencies", toJson (ownedDeps.map Name.toString))
    ]).compress
  liftIO <| IO.println (Json.mkObj [
    ("record", toJson "summary"),
    ("declarations", toJson names.size),
    ("theorems_including_generated", toJson theoremCount),
    ("modules", toJson (owners.map Name.toString)),
    ("owner_counts", Json.mkObj (owners.toList.map fun owner =>
      (owner.toString, toJson ((names.filter fun name => ownerOf env name == owner).size)))),
    ("required_declarations", toJson (required.map Name.toString)),
    ("axiom_whitelist", toJson (allowed.map Name.toString)),
    ("observed_axioms", toJson ((observedAxioms.qsort Name.lt).map Name.toString)),
    ("coverage", toJson "all constants owned by the six listed mathematical modules"),
    ("axiom_scope", toJson "Lean.collectAxioms transitive closure, using imported summaries and available checked bodies"),
    ("status", toJson "PASS")
  ]).compress

end InfoGeometry.Categorical.FiniteGammaAcceptanceAudit
