# Cubic contact volume for metric readings

Import `SliceCausal`. All new declarations are in `ADM.Slice`. For either `c : Pair.Covers f t h G` or `c : Pair.Compressed f t h G`, use `c.graphLaw`. The common `GraphLaw f t G` only needs horizontal admissibility on the box at \(t\) and commutation of the two inverse-metric conormal contractions on admissible graphs through the first event.

Let `ht : OnBox G g t`. This says that at each point in the marked cell the spacetime indices of \(G\) are symmetric and \(g\) is its two-sided block inverse. Obtain `⟨C,hC,contact⟩ := c.graphLaw.contact_weighted ht`. Then `contact s hs I J v w` gives `ContactSets` for independent real weighted sums at \(t,s\), with `hs : OnBox G g s`. The constant precedes all choices of the second time, components and weights.

For each first label \(x\), the exceptional set is `coneCell x (B*|s-t|)`. Outside it, the cone construction supplies independent slopes around zero. Polarization and block inversion give joint entrywise commutation. The exceptional volume in unnormalized Lebesgue measure restricted to `slopeBox` is at most
\[
 (2\pi/\sqrt2)^3 B^3 |s-t|^3 .
\]
Here \(B\) is the geometric coefficient in `GraphLaw.cone`.

`GraphLaw.contact` also works for any `LocalRead` in the pointwise double commutant. This includes noncommutative products, scalar multiples, sums and pointwise operator norm limits. `GraphLaw.contact_inverse` only requires symmetry when the inverse metric \(G\) is the only field used. No spacetime continuity or measurability of the readings enters the contact estimate. Integrability is a separate hypothesis when bounding actual spatial means.
