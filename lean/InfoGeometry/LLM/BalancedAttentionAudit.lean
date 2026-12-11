/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.LLM.BalancedAttention
import InfoGeometry.Physics.TransportBirkhoff
import Lean.Util.CollectAxioms

/-! Check dependencies of every declaration in the transport and alignment modules.
The two aggregate entry points are deliberately outside the audit. -/

open Lean Elab Command

namespace BalancedAttentionAudit

private def owners : Array Name := #[
  `InfoGeometry.Physics.ElementaryKraus,
  `InfoGeometry.Physics.TransportPolytope,
  `InfoGeometry.Physics.SinkhornPythagorean,
  `InfoGeometry.Physics.TransportBirkhoff,
  `InfoGeometry.LLM.AlignmentPolytope,
  `InfoGeometry.LLM.BalancedAttention,
  `InfoGeometry.LLM.EntropicAttention,
  `InfoGeometry.LLM.EntropySelection,
  `InfoGeometry.LLM.KrausAttentionReadout,
  `InfoGeometry.LLM.LogDomainAttention
]

run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let owner := env.header.moduleNames[i.toNat]!
    unless owners.contains owner do continue
    if name.isInternal || name.isInternalDetail then continue
    unless seen.contains owner do seen := seen.push owner
    if info.isUnsafe || info.isPartial then
      throwError "Unsafe or partial declaration {name}"
    if let .axiomInfo _ := info then
      throwError "Unexpected axiom declaration {name}"
    for ax in (← collectAxioms name) do
      unless allowed.contains ax do
        throwError "{name} depends on unexpected axiom {ax}"
    count := count + 1
  for owner in owners do
    unless seen.contains owner do
      throwError "No declarations found for {owner}"
  logInfo m!"Checked {count} declarations in {seen.size} modules"

end BalancedAttentionAudit
