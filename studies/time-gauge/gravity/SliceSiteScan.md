# Testing only the observed commutator

Let \(D\) be any real-linear contraction from bounded operators into a real
normed space. Examples include compression by a fixed isometry and evaluation
of a complex matrix element between unit vectors, including its real or
imaginary part. The same map is applied throughout each translated grid.

Let \(\|A(x)\|\le M\) everywhere. Outside the cone, where
\(d<k\,\mathrm{chord}(x,y)\), assume only
\(\|D([A(x),B])\|\le\varepsilon\). The full commutator can be large there.
For \(k>0\), \(n\ge1\), and \(d<k/(2\pi n)\), `SiteGrid.scan_bound_sharp` proves
\[
  \|D([A_{n,z},B])\|
  \le (1-n^{-3})\varepsilon+n^{-3}2M\|B\|,
\]
where \(A_{n,z}\) is the translated finite average from `SliceSiteGrid`.
Linearity moves the scan through the average. The grid separation estimate
allows one exceptional site, which costs at most \(2M\|B\|\). The proof
uses neither self-adjointness nor spatial measurability.

For \(0<d\le k/(4\pi)\) and \(\varepsilon\ge0\), `scan_cubic` supplies one
size independent of the operators, scan, and sites giving the upper bound
\(\varepsilon+2M\|B\|(4\pi d/k)^3\). For real-valued scans,
`scan_upper_sharp` removes both norm signs on the scanned quantities and
allows a signed outside upper bound. The corresponding nonnegative-error
estimates are `scan_upper` and `scan_upper_cubic`.

For a compression this controls \(J^*[A_{n,z},B]J\). Replacing it by a
commutator of the compressed operators requires a separate argument.
