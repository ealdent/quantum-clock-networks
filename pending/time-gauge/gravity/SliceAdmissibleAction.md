# Local rank-one tests on a class of admissible slices

All declarations are in `ADM.Slice.LocalAction`. The set `U : Set Surface` is arbitrary. Histories are represented by functions on surfaces. The action identities are imposed only on members of `U` that pass the relevant local jet tests. At an observation surface `A`, `Stays U F A P` asks for a short line in `U` along each actual outer deformation `deform (F ξ) P 0 A`. The allowable interval can depend on ξ. Smoothness near the sites and membership of the jets in the common domain propagate along those lines by the local deformation lemmas.

## Two sites

`commute_at` and `Closure.commute_at` use the rank-one two-site product probe. Its value and every first variation vanish at `A`. The two orders of differentiation give the two orders of multiplication of the averaged normal readings. An arbitrary correction linear in the current probe value drops out. First-order closure on flat probes therefore forces the two readings to commute, for nonzero generator scale. The proof requires short lines for the two outer pulses and invokes the action rules only on admissible surfaces.

## One site

The observed jet is `z = jet A 0`. A smooth `Pulse P l` vanishes at the site and has derivative `l` there. Its deformation fixes `A 0` along the whole line and varies the tangent map by `l.smulRight ((F ξ).n z)`. Thus the unit-lapse correction on a mark centered at `A 0` vanishes identically along that line, even when the correction has no assumed regularity.

For continuous rows `X,Y,W` with the two factorizations specified in `LawAt`, `Acts.bracket` computes the tested defect on a fiber vector `v` as

\[
 h^2\big(D(X)D(Y)-D(W)\big)v .
\]

At nonzero `h`, `Acts.test_zero_iff` is the exact operator equivalence for these rows. `lawAt` lets the pulse, correction, invariant domain and three generators depend on the covector. Conversely `LawAt.test` uses the signed mixed-normal factorization to obtain all the mark tests on that slice. This implication also works at zero scale.

These statements require neither an affine extension of a measured jet nor a linear lapse on the full spatial domain. They leave existence of globally admissible surfaces, preservation of the class by the indicated lines, and realization of the generator rules as separate hypotheses.
