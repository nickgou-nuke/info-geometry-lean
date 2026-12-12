# Grothendieck construction source taxonomy

`tools/quality/grothendieck_taxonomy.py` produces a deterministic JSON inventory
of Grothendieck-related Lean source in the checked-out `lean/` and `src/` owner
roots. It is the missing domain-specific counterpart to the repository's
repository-evolution taxonomy tools.

Run from the checkout root:

```bash
python3 tools/quality/grothendieck_taxonomy.py --out /tmp/grothendieck-taxonomy.json
python3 tests/test_grothendieck_taxonomy.py
```

The report records every source file matched, syntactic declaration-header
candidates, imports, line-numbered token evidence, and all applicable labels.
Labels intentionally overlap. The current rule families distinguish:

- additive group-completion owners and uses of the canonical completion;
- ring-completion owners;
- projective-module `K₀`;
- categorical completion packaging;
- coherent-sheaf `K₀` / GRR;
- Grothendieck topologies;
- locally defined completion or fiber terminology;
- specialized class-map/application uses; and
- Grothendieck/K-theory mentions that do not match a more specific rule.

This is a source-navigation taxonomy, **not** Lean semantic inference. A label
means that a deterministic lexical rule matched source text after comments and
strings were removed. The report retains the rule ID and exact source evidence
so reviewers can audit false positives and update the controlled rules. It
does not prove that a filename/docstring accurately characterizes its carrier,
that a declaration is instantiated or consumed, or that a mathematical bridge
exists. In particular, occurrences in an additive completion, a projective
module `K₀`, coherent-sheaf `K₀`, and a Grothendieck topology are not merged.
No external references, generated artifacts, archives, or graph-service state
are included.
