# A finite spatial average suppresses an exceptional cone

Fix the half-chord distance
\(c(x,y)=\max_i |\sin((x_i-y_i)/2)|\) on the marked torus. For \(n\ge1\)
and a translation \(z\), define
\[
 A_{n,z}= n^{-3}\sum_{p\in\{0,\ldots,n-1\}^3} A(z+p/n).
\]
This samples a translated unit cube. It requires no spatial integration or
measurability.

Suppose \(\|A(x)\|\le M\), \(k>0\), \(\varepsilon\ge0\), and
\(\|[A(x),B]\|\le\varepsilon\) whenever \(d<k c(x,y)\). Then
`ADM.Slice.SiteGrid.bound` gives, for every translation and \(d<k/(2\pi n)\),
\[
 \|[A_{n,z},B]\|\le\varepsilon+2M\|B\|/n^3.
\]
The sites are separated by at least \(1/(\pi n)\). The triangle inequality
allows at most one site in the closed exceptional region. At that site use
the unrestricted bound \(2M\|B\|\); summing operator norms proves the result.
`exact_bound` takes exact outside commutation. The estimates work for
operators on any complex normed space. The average preserves the norm cap
and, on a Hilbert space, self-adjointness.

For \(0<d\le k/(4\pi)\), `choose_grid` rounds \(k/(4\pi d)\) upwards to
a positive integer strictly below \(k/(2\pi d)\). Thus `cubic` gives one grid
size depending only on \(d,k\), valid for all operators, points, and translations,
with error at most
\(\varepsilon+2M\|B\|(4\pi d/k)^3\).
At \(d=0\) the finite-grid estimate holds for every positive \(n\); no finite
grid has zero reciprocal cardinality. These bounds concern the average
itself. Identifying it with a specific compressed physical reading requires
a separate argument.
