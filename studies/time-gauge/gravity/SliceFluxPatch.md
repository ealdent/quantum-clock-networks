# Local graph flattening

Import `SliceFluxPatch`. The results live in `ADM.Slice.GraphFlux`, with `Point`, `R` and `eval` from `TorusSpace`.

* `flatten h F x hf` modifies a smooth periodic spacelike time graph \(T\) to a smooth periodic spacelike graph \(V\) which is constant with value \(T(x)\) near \(x\) and agrees with \(T\) near every point where the data \(F\) are nonzero. The assumption \(hf\) is that both tensors in \(F\) vanish throughout a neighborhood of \(x\).
* `flatten_near h F x hf hη` permits any uniform height tolerance \(η>0\). At every point either the graphs agree on a neighborhood or both tensors vanish on a neighborhood. Thus the graph agrees on an open neighborhood of the closed data support.
* `local_cut hv` supplies a smooth periodic test \(b\) with \(b(x)\ne0\) and, at every point, either \(b\) vanishes on a neighborhood or \(V=V(x)\) on a neighborhood. This covers the boundary of the test support.

## Construction

The periodic gauge \(\sum_i(1-\cos(y_i-x_i))\) has a unique zero in the closed period cell centered at \(x\). Compactness gives a positive sublevel on which the local hypothesis holds, including all periodic copies. A smooth transition on a smaller sublevel supplies a cutoff \(0\le b\le1\) with a plateau at \(x\) and room at its support boundary.

Let \(S\) be the smooth unit step and \(\sigma(t)=\int_0^t S(2-u^2)\,du\). Then \(\sigma\) is the identity on \([-1,1]\), \(|\sigma|\le2\) and \(0\le\sigma'\le1\). Set

\[
V=T-\varepsilon b\,\sigma((T-T(x))/\varepsilon).
\]

Its gradient has the form \(p\nabla T-z\nabla b\) with \(0\le p\le1\) and \(|z|\le2\varepsilon\). For \(z=0\) the squared gradient is strictly below one for every \(p\) and every point in a period cell. The compact tube lemma gives a single positive tolerance for \(|z|\), regardless of how narrow the chosen cutoff is. Choosing \(2\varepsilon\) below this tolerance and below \(η\) proves the assertions.

The result concerns smooth classical graphs and data. It supplies the support control needed for the response comparison. It assumes no locality or propagation law for quantum observables.
