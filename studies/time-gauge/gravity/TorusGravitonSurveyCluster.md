# Twelve lattice probes at six moving radii

Import `TorusGravitonSurveyCluster` and open `ADM.Quantum.Osgood.Pair.Survey`.
The base file imports `TorusGravitonSurveyBase` and `TorusGravitonWedge`.

A `Probe` pairs one of six tags with one of two polarizations. For tag
\(j=0,\ldots,5\), put \(m=\operatorname{multiple}(j)\), \(b=\operatorname{offset}(j)\).
The targets are \(n^4+b\) for \(b=0,1,2,\sqrt2,2\sqrt2\) and \(2n^4\) for the last tag.
For \(n>0\), `group n (j,p)` uses polarization \(p\) with momenta
\[
   \left(mn^4,\ \left\lfloor\sqrt{2mbn^4}\right\rfloor,\ -(6r+j+1)\right),
       \qquad 0\le r<n.
\]
At \(n=0\) each group is empty. The positive first coordinate selects
the forward representative. The third coordinate encodes both the row
and tag and is negative for every member. Wedge sites have nonnegative
third coordinate. `group_card`, `group_disjoint` and `group_wedge` prove
the exact size, pairwise disjointness at each fixed \(n\), and disjointness
from every wedge at every size.

Writing \(X=\sqrt{2mbn^4}\), the rounding error in the squared second
coordinate is at most \(2X\le8n^2\). The squared third coordinate is
at most \(36n^2\) and \(b^2\le9\). Thus `Cluster.sq_error` bounds the
absolute difference between the squared frequency and \((mn^4+b)^2\)
by \(53n^2\). Both the frequency and the target exceed or equal \(n^4\).
Dividing by their sum gives the uniform estimate `group_error`
\[
   \left|\operatorname{siteFreq}(i)-\operatorname{center}(n,j)\right|
      \le 27/n^2 .
\]
`group_lower` gives the lower bound for every member. `group_close` and
`group_freq` give eventual simultaneous accuracy and containment in
\([n^4,4n^5]\). These statements concern the exact lattice and make
no assumptions about launch data or statistical independence.
