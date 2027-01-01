# One-sided differences on the refining torus

Import `SplitLimitEdgeJets` and open `ADM.SplitLimit`. The operator `edgeDelta n i b` evaluates the neighboring translate minus the original field and divides by the positive mesh. The flag `false` gives the forward edge and `true` the backward edge.

For any family with `hf : Jets F f`, the theorem `hf.edge i b` gives joint convergence of every ordered spatial derivative of the difference. The forward limit is \(\partial_i f\). The backward limit is \(-\partial_i f\). In particular, \((\texttt{hf.edge i false}).\texttt{edge i true}\) gives the limit \(-\partial_i^2 f\) for the composition.

The mean value theorem evaluates a forward difference at an intermediate point at most one mesh away. Joint convergence allows this point to depend on both the mesh and the evaluation position. Reversing the edge gives exactly the negative forward difference at the other endpoint by `edgeDelta_reverse`. No error rate for the original family is required.
