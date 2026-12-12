# Twisted geometry: source-grounded compilation

## Corpus and authority

Alexandria downloaded and digested the arXiv source for six papers into
`artifacts/alexandria/twisted_geometries/` (six documents, 561 chunks, 1,389
entities). The local corpus is retrieval context, not proof evidence. The
relevant primary sources are:

- Freidel and Speziale, [Twisted geometries: A geometric parametrisation of
  SU(2) phase space](https://arxiv.org/abs/1001.2748).
- Rovelli and Speziale, [On the geometry of loop quantum gravity on a
  graph](https://arxiv.org/abs/1005.2927).
- Freidel and Speziale, [From twistors to twisted
  geometries](https://arxiv.org/abs/1006.0199).
- Bianchi, Dona, and Speziale, [Polyhedra in loop quantum
  gravity](https://arxiv.org/abs/1009.3402).
- Livine and Tambornino, [Spinor Representation for Loop Quantum
  Gravity](https://arxiv.org/abs/1105.3385).
- Speziale and Wieland, [The twistorial structure of loop-gravity transition
  amplitudes](https://arxiv.org/abs/1207.6348).

The first paper describes a fixed-graph edge phase space by an area, two
unit normals in adjacent frames, and an angle. The graph phase space has a
symplectic parametrization by these variables; closure at vertices produces
the gauge-invariant reduction. The second paper distinguishes the generic
twisted data from the Regge subspace: area matching across a face does not
imply shape matching, and the latter is an additional condition. The twistor
papers identify the area-matching reduction with null-twistor data. These are
distinct constructions; none identifies twisted geometries with nuclear
Feshbach or CAR data.

## Corrected mathematical vocabulary

For an oriented graph, one link carries data of the form
`(j, N, Ntilde, xi)`: a shared face area, source and target unit normals, and
an angle. The edge phase space is related to `T* SU(2)`. At a vertex, the
closure equation is a signed sum of area-weighted normals equal to zero. This
gives local polyhedral geometry. It does not impose that the two polyhedra
induce the same metric shape on a shared face. Shape matching is an extra
condition; in the triangulated setting it selects the Regge sector.

The primary papers' exact global claims include symplectic forms, group
actions, reductions, and symplectomorphisms. A data record alone does not
formalize those claims. The current Lean frontier below proves only the
finite algebraic obstruction that equal area does not force equal shape.

## Causal dependency graph

The arrows below mean “is used to define or constrain,” not a theorem that
the target is equivalent to the source.

```text
oriented graph
├── edge phase space T*SU(2) ── parametrized by ── link data (j,N,Ntilde,xi)
│                                                   └── area matching
│                                                       └── null-twistor reduction
└── vertex incidence ── closure Σ ε j N = 0 ── closed polyhedra
                                              └── shared-face areas agree
                                                   └── shape matching [extra]
                                                        └── Regge sector
```

The Lean owner `Physics.TwistedGeometryAreaShape` formalizes a local terminal
claim: two explicit triangles have equal area but unequal side metrics. The
edge-phase-space symplectomorphism, closure reduction, null-twistor
correspondence, and global Regge reconstruction remain separate frontiers;
no adapters or proxy structures are introduced to pretend those bridges have
been proved.

## Kernel-checked local theorem

The owner uses exact planar coordinates. The triangle with vertices
`(0,0),(2,0),(0,2)` and the one with `(0,0),(4,0),(1,1)` both have oriented
double area `4`, while their first side squared lengths are `4` and `16`.
Thus equal face area does not imply matching face shape. The result is a
counterexample to that implication, not a reconstruction theorem for general
polyhedra.

Validation commands and results:

```text
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Physics/TwistedGeometryAreaShape.lean
  passed
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Physics.TwistedGeometryAreaShapeAudit
  passed; built owner and audit target (8,925 Lake jobs)
```

The audit reports only `propext`, `Classical.choice`, and `Quot.sound` for both
theorems. A successful owner build does not establish the six papers' global
geometric claims.
