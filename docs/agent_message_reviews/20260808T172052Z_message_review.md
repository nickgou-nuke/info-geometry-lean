# GEPA Agent Message Observer Review

Status: `review-only`

This packet reviews what agents submitted to model/oracle/collaborator
lanes and what came back. It is not SOP promotion authority.

## Thermodynamic Score

- observations: `488912`
- scored observations: `488833`
- fitness: `0.00713`
- success_rate: `0.004363`
- temperature: `1.558288`
- free_energy: `-19.417779`
- entropy: `13.098522`

## Top Failure Patterns

- `unscored_legacy_prompt`: `79`
- `exception_before_send`: `358`
- `exception_after_send_started`: `2`
- `unknown_message_outcome`: `486014`
- `oracle_needs_readback`: `18`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `SplitCliffordMultiModeSuperVirasoro.lean:77`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Info`: `3`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `HodgeStarOperator.lean:56`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\n\nset_option `: `2`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `TomitaTakesakiRealification`\nContext:\n```lean4\n/-\nCopyright (c) 2026 Nikolay Goutev and Dimitar To`: `37`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `BoundedTransformSpectralTriple`\nContext:\n```lean4\nimport Mathlib\n\n/-!\n\nInfoGeometry.Canonical.B`: `30`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `PrimeCantorTiltFockNilpotents`\nContext:\n```lean4\nimport Mathlib\nimport InfoGeometry.Arithmetic.Pri`: `3`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `MultiLogPotential`\nContext:\n```lean4\nimport Mathlib.Algebra.BigOperators.Field\nimport Mathlib.Anal`: `6`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `PrimeLeeYangDefectFreeLimit`\nContext:\n```lean4\nimport InfoGeometry.Canonical.CayleyCriticalLineCirc`: `10`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `PrimeWaveletMRA`\nContext:\n```lean4\nimport Mathlib\n\n/-!\n# Prime Wavelet MRA\n\nSmall compiled own`: `1`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `Finite.lean:70`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\nimport InfoGeometry.Basi`: `1`
- `Command '['pi', '-p', "Lean compilation error. Fix the proof at `Finite.lean:70`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\nimport InfoGeometry.Basi`: `1`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `PrimeLeeYangDefectFreeLimit.lean:69`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeometry`: `4`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `PrimeLeeYangDefectFreeLimit.lean:85`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeometry`: `2`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `DiscreteHurwitzCliffordWavelet.lean:130`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\`: `3`
- `Command '['pi', '-p', "Lean compilation error. Fix the proof at `HeckePurification.lean:126`.\nError:\n```\n\n```\nCode:\n```lean4\n/-\nInfoGeometry/Automorphic`: `3`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `ModularCartanCantorSystem`\nContext:\n```lean4\nimport Mathlib\n\n/-!\n# Modular Cartan/Cantor Toy Own`: `5`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `MajoranaKitaevSpinorBridge.lean:116`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeometry`: `4`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `CertificateDetector`\nContext:\n```lean4\nimport InfoGeometry.Projective.SelfDualCone\nimport InfoGeom`: `2`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `Finite`\nContext:\n```lean4\nimport Mathlib\nimport InfoGeometry.Basic\nimport InfoGeometry.Exponentia`: `5`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `Shadow.lean:146`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\n\n/-!\n\nShadowCone — T`: `2`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `SelfDualNormalConeBridge`\nContext:\n```lean4\nimport InfoGeometry.Arithmetic.ProjectiveEntropy\n\nnon`: `6`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `ProjectiveRelativeEntropy`\nContext:\n```lean4\nimport InfoGeometry.Canonical.SelfDualNormalConeBridge`: `5`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `SouriauOperatorialLogPotential.lean:341`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeom`: `2`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `MultiLogPotential.lean:309`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib.Algebra.BigOp`: `1`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `PrimeSpinorWittenIndex.lean:283`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\nimport `: `1`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `SplitCliffordMultiModeSuperVirasoro.lean:74`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Info`: `3`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `PhotonicParabolicChannel.lean:61`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeometry.Ca`: `1`
- `Command '['pi', '-p', "Lean compilation error. Fix the proof at `LPrimitive.lean:144`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeometry.Arithmetic.Prim`: `1`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `HeckePurification`\nContext:\n```lean4\n/-\nInfoGeometry/Automorphic/HeckePurification.lean\n\nHecke s`: `2`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `SplitCliffordMultiModeSuperVirasoro.lean:72`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Info`: `3`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `DiscreteHurwitzCliffordWavelet`\nContext:\n```lean4\nimport Mathlib\nimport InfoGeometry.Meta.Architec`: `2`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `PrimeCantorTiltFockNilpotents.lean:1055`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\`: `1`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `LPrimitive`\nContext:\n```lean4\nimport InfoGeometry.Arithmetic.PrimitiveSetsAbove\n\n/-!\n# InfoGeome`: `1`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `PrimeSpinorWittenIndex`\nContext:\n```lean4\nimport Mathlib\nimport InfoGeometry.Arithmetic.PrimeBitWi`: `1`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `CliffordWaveletDonohoStark.lean:95`.\nError:\n```\n\n```\nCode:\n```lean4\nimport Mathlib\nimpo`: `1`
- `Command '['pi', '-p', 'Lean compilation error. Fix the proof at `SelfDualNormalConeBridge.lean:108`.\nError:\n```\n\n```\nCode:\n```lean4\nimport InfoGeometry.A`: `2`
- `Hermes timeout after 90s`: `137`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `SouriauOperatorialLogPotential`\nContext:\n```lean4\nimport InfoGeometry.Canonical.SouriauTomitaModula`: `1`
- `[Errno 2] No such file or directory: 'pi'`: `9`
- `Command '['pi', '-p', 'Lean proof generation.\n\nTarget: `SplitCliffordMultiModeSuperVirasoro`\nContext:\n```lean4\nimport InfoGeometry.Canonical.SplitCliffordS`: `1`
- `oracle_lane_busy`: `2`
- `Traceback (most recent call last):
  File "/home/goutev/.local/bin/browser-harness", line 10, in <module>
    sys.exit(main())
             ^^^^^^
  File "/home`: `1`

## Candidate Prompt/Process Mutations

- `proposal_only`: Require readback/release before another browser-oracle send
  Reason: Observed unresolved or suspect oracle lane outcomes.
- `proposal_only`: Summarize retrieved context before oracle submission
  Reason: Observed 27 prompt(s) over 20k characters.

## Evidence

- observations: `artifacts/gepa_agent_message_observer/20260808T172052Z_message_observations.jsonl`
- report: `artifacts/gepa_agent_message_observer/20260808T172052Z_message_report.json`

Promotion boundary: use this as empirical evidence only. Stable Archon
workflows, commandments, and skills require explicit review/promotion.
