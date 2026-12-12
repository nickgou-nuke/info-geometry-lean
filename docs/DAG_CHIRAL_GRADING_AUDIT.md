# DAG chiral grading: compatibility and scope

The graph Dirac construction uses a grading of the **cell space**, not a
grading into past-pointing and future-pointing causal cones. For the standard
cell parity, vertices and faces have sign `+1`, edges have sign `-1`, and the
Dirac operator only connects cells of opposite parity. This gives
`ΓD + DΓ = 0` independently of graph cycles; see
`DAG.MatrixRepresentation.chiral_anticommutation` and
`DAG.ChiralDiracAnticommutation.dirac_anticommutes_gamma`.

The executable graph-analysis lane also allows a user-supplied sign on each
vertex. Its `extendedChiralGrading` assigns an edge the negative of its
source's sign. For an oriented incidence edge from `s` to `t`, anticommutation
at the source-edge matrix entry is automatic, while the target-edge entry is
proportional to `γ(t) - γ(s)`. Thus this extension is compatible precisely
when the endpoints have equal signs (for nonzero incidence coefficient).
It is not true that every source/sink or depth-parity vertex labeling
anticommutes automatically.

`DAG.VertexEdgeChiralityCounterexample.source_sink_grading_not_chiral` is a
kernel-checked minimal example: one edge between opposite-sign vertices gives
an anticommutator entry `-2`. The correct general theorem for the executable
array representation should state and check grading compatibility, rather
than interpret failure as a graph cycle or as broken chirality.

The DAG supplies directed reachability cones separately from Hodge incidence
operators. The Dirac operator alone does not generate Lean proof terms,
classify declarations as fundamental, or assign semantic energy levels.
Likewise, the dimensions of the two chiral kernels define an index; that index
is not generally the number of roots minus the number of leaves.
