# A common exceptional set for surface evaluations

`SliceCommonNullBase` defines `ADM.Slice.Direct.Encoded`, `raw`, `lift` and
`lift_ae`. The complex submodule `raw` requires a separate square-integrable
function of \(r\) for each surface, together with a common second-countable
parameter space in which every evaluation is continuous. The parameter map
from \(\mathbb R\) need not be measurable. Addition combines the parameter
spaces by taking their product.

`SliceCommonNull` proves `Encoded.detect`. For two families, take the union
over all surfaces of the open subsets of the product parameter space where
their evaluations differ. Second countability preserves that union on a
countable subfamily. Thus a single countable set of surfaces detects equality
for every pair of parameters. `Encoded.common` then intersects only countably
many full-measure sets and works with any measure on \(\mathbb R\).

Consequently `lift_eq_iff` identifies equality of the surface-indexed
\(L^2\) classes with equality of the entire surface functions outside one
null set. `pure_mem` includes \(F(r,A)\psi(r)\) whenever \(\psi\in L^2\)
and each \(F(\cdot,A)\) is bounded and continuous. The encoding is
\(r\mapsto(r,\psi(r))\) in \(\mathbb R\times\mathbb C\). No uniform bound
over surfaces is required. The common-set argument applies to encoded
families and does not justify exchanging arbitrary uncountable intersections
with almost-everywhere quantifiers.
