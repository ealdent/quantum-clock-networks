# From embedding brackets to nearby metric readings

Import `SlicePair` and open `ADM.Slice.Pair`. A single complex normed fiber $E$ is used throughout, including when $E$ is a Hilbert space. The inverse metric $G(t,x)$ takes two real spacetime covectors to a bounded complex-linear operator on $E$. Its spacetime indices are symmetric. No same-event commutativity, self-adjointness or differentiability of $G$ is needed here.

## What is tested

`Covers f t h G` uses a classical frame $f$ only to specify an open domain of admissible immersion jets containing the horizontal slice. Fix separated torus points $x,y$. On every smooth periodic time graph $F$ through $(t,x)$ in the patch over the period box and both lifts, `Tests` asks for one local chart of sections containing constant vectors and stable under the eight centered coordinate multiplications. The unit lapse and the six fixed positive sine and cosine pulses act on this common domain. Their product rules use the same normal coefficients. Only the six brackets with the unit lapse are tested, only at the selected graph and only on mixed products of centered coordinates times constants. The comparison operators have vanishing mixed second commutator.

The local section chart, operators and normal field may depend on the whole graph and the selected pair. The two scalar unit relations relate their central values to **one fixed event field** $G$ in a common trivialization. With $p=dF(x)$ they read
\[
 (n^0-p_i n^i)^2=-G(t,x)((1,-p),(1,-p)),
\]
and likewise at $y$. `covector_graph` and `covector_normal` check the sign and graph tangency. The alternative hypothesis `Compressed` needs only one scalar multiplier per point given by the conormal of the central graph, held fixed on the local chart. Its product rules are required only for that pair. Squaring these two commuting contractions suffices without recovering commutation of the individual normals.

## Consequences

* `Covers.near` and `Compressed.near` prove that for every separated pair, for every $s$ sufficiently close to $t$, all contractions of $G(t,x)$ commute with all contractions of $G(s,y)$. The neighborhood can depend on the pair. `slopeTime_frame_realizes` gives independent small slopes while holding the events fixed. Polarizing each contraction then recovers the full metric.
* `c.dense_inverse` gives `DenseReads (inverseReads G) t`. Given `hg : LocalInverse G g t`, `c.dense_metric hg` gives `DenseReads (metricReads g) t`. The two-sided block inverse is required only locally at each spatial point.
* For `c : Covers f t h G`, `c.dense_joint hg` also handles averages combining both index positions. `c.dense_invOf` is the specialization with global invertibility instances. Component indices are ordered pairs from `Option (Fin 3)`, with `none` denoting time.
* These are inputs to `DenseReads.operator_mean` in `SliceMeanCompact`. That additional step requires regularity of the chosen components and smearings. No common unequal-time window as points approach coincidence is supplied or required.

This is a necessary condition for the specified off-shell first-order representation with $h\ne0$. The classical frame supplies admissible graphs. It does not construct a quantization, prescribe the event field, or identify an independent physical reading with a metric average. Graph-dependent choices of the event field or singular distributional coefficients fall outside the test.

All six modules were checked serially using Lean 4.24.0 with `-j2 --trust=0 -DwarningAsError=true`. Printed axioms used only `propext`, `Classical.choice` and `Quot.sound`.
