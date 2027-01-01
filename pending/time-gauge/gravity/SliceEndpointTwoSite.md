# Two localized probes force commutation of normal readings

The Lean namespace is `ADM.Slice.Endpoint.TwoSite`. The main implication
`Closure.commute` yields precisely `Endpoint.NormalCommute D F`. For any two
jets in the common patch, even with unrelated events or tangent planes, and
any two real ambient covectors, it gives

\[
 [D(N_{\mu,z}),D(N_{\nu,z'})]=0,\qquad
 N_{\mu,z}(\xi)=\mu(n_\xi(z)).
\]

## What closure must do

Fix two spatial labels and smooth lapses P and Q. Their values on
neighborhoods of the two labels are respectively (1,0) and (0,1).
For any distinct pair on the three-torus, `pulses_exist` constructs such
periodic lapses. With a separating coordinate i, `mask_commute` needs
only the specific pair `mask x y i` and `1 - mask x y i`.

Use a single invariant section domain containing the products of two
centered coordinates times an arbitrary constant fiber vector. `probe_mem`
verifies this for the usual smooth sections. The two normal generators
obey the common readout rule only when the family of directional
derivatives factors as a continuous scalar label function times a fixed
vector. The coefficient is −iℏ with ℏ nonzero. Independent order-zero
corrections may be arbitrary surface-dependent bounded operators.
`Closure` also gives the rank-one rule for their commutator with the
actual spatial bracket. The weaker `normalCommute` theorem only requires
that the commutator kills sections with zero value and all first variations
zero at the surface.

## Why it works

Center the test at A and use the section

\[
 \Psi(B)=\mu(B(x)-A(x))\nu(B(y)-A(y))v .
\]

Along any outer P-deformation line through A, the entire germ at y
stays fixed. Thus the inner Q action on the test has vanishing correction
along the whole line. Its derivative in the outer direction factors
again. At A, the outer correction also vanishes. The two ordered actions
give the two ordered products of the averaged normal readings times
\((-i\hbar)^2\), with no prior commutativity. The first jet of the test
vanishes at A. First-order closure therefore equates these products.
No continuity or derivative of the order-zero terms enters this argument.

For arbitrary prescribed jets the surface `realize` patches together
sine functions with the two lapse plateaus. It is globally smooth and
periodic for the chosen periodic lapses. `FitsAt` requires smoothness
throughout a neighborhood and common admissibility at the center.
Openness gives admissibility on a neighborhood too. `fits_iff_good`
identifies this with the usual two-site `Good` condition on a frame
with the common domain. No global spacelike or injectivity condition
is imposed away from the marked labels. On a more restrictive global
class only the fixed-surface argument `commute_at` applies directly,
and simultaneous realization must be checked separately.

`Closure.patch` substitutes the commutation result in the existing
classification. With the stated orientation and one-site action hypotheses,
the six one-site tilted tests throughout the patch are then equivalent to
sharpness on the functions of the marked metric. Commutation by itself
does not establish this last sharpness claim.
