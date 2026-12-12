# JUN45 source data

`jun45.snt` is the KSHELL JUN45 `f5pg9` interaction file from
[`vetlewi/kshell`](https://github.com/vetlewi/kshell/blob/0ac64e504bcbed0b8ed9279f643cb9fde9f3a5cc/snt/jun45.snt), pinned at commit
`0ac64e504bcbed0b8ed9279f643cb9fde9f3a5cc`.

SHA-256:

```text
f3cc79b01f6a9d519fda651046b4325ef0aff397c48e55edafc33a7f025c7174
```

The file identifies the JUN45 interaction and cites M. Honma, T. Otsuka,
T. Mizusaki, and M. H.-Jensen, *Phys. Rev. C* **80**, 064323 (2009). Its
model-space header contains four proton and four neutron orbit records, a
`(A_ref, exponent) = (58, -0.3)` mass-scaling convention, eight one-body
entries, and 334 J-coupled antisymmetrized two-body entries.

Run `python3 tools/infra/generate_jun45_lean.py` to check the pinned checksum
and regenerate `lean/InfoGeometry/Physics/NuclearGe64JUN45InteractionData.lean`.
That Lean owner stores the source decimals as exact rationals and checks the
table count, source-row angular-momentum admissibility, parity compatibility,
and pair-exchange symmetry of the canonicalized source lookup.

`lean/InfoGeometry/Physics/NuclearGe64JUN45MScheme.lean` transports these
coefficients to the existing 44-mode `JUN45SingleParticleState` carrier,
defines the exact Racah-sum m-scheme tensor and mass-scaled JUN45 Hamiltonian,
and proves pair-exchange Hermiticity of the coefficients, magnetic-projection
selection, and total-number conservation in every representation of the
generic CAR relations. This does not yet prove operator self-adjointness in a
star representation, spatial-parity invariance of the full operator, or
commutation with the full rotation action; those require corresponding
structure on the CAR representation and recoupling identities beyond the
selection rule.
