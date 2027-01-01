# A sharp metric from two sites and six tilt families

Can an unsharp quantum reading of a continuum of Lorentzian geometries
satisfy the algebra of infinitesimal changes of slice? In the setting
below, even a subset of its tests forces a sharp reading of the metric.
The normals, including their tangential shifts, may vary continuously
with the geometry. The orientations must agree at the tested jets.

## What Lean proves

Import `SliceEndpointTwoSite`. In `ADM.Slice.Endpoint`,
`TwoSite.Closure.patch` gives this equivalence.

* At every common jet, six one-parameter families of actual centered
  commutator tests vanish for sufficiently small tilts of either sign.
* Every continuous real function of the marked ambient metric on the
  common patch belongs to the multiplicative domain of the readout \(D\).
  In particular \(D(fg)=D(f)D(g)\) for such a reading \(f\) and **any**
  continuous \(g\).

This is an operator statement on an arbitrary complex Hilbert space.
It allows a general positive unital continuous readout on compact labels.
If metric values separate labels, the readout is multiplicative on the
whole continuous algebra. Labels with identical metrics may still carry
other quantum degrees of freedom. The marked metric includes its
coordinate identification across labels. Quotienting it by all changes of
spacetime coordinates is a separate problem.

The hypotheses matter. Use one fixed readout for all jets, a smooth
family of frames with jointly continuous normals and jet derivatives, and
a common open patch. At each tested jet choose a reference normal so its
dual time form is positive on every normal. Take nonzero \(\hbar\).
Use the first-order normal action rules in `Acts` and `TwoSite.Closure`,
including their domain and rank-one readout hypotheses. The one-site and
two-site section domains may differ. The order-zero corrections may depend
on the surface.


## How the tests work

1. Use two disjoint plateaus of smooth lapse functions and a product of
   two centered coordinates. Closure to first order kills the result
   of commuting the two deformations on this probe. Computing in the
   other order gives the commutator of the two averaged normal components.
   The jets at the two marked sites can be prescribed independently in
   this class. Hence all these components commute, even for unrelated
   jets. [Two-site construction](SliceEndpointTwoSite.md) explains the
   restriction to local admissibility. It includes periodic probes. A
   global spacelike embedding condition could prevent the simultaneous
   prescription of jets.
2. At one jet \(z\) take a reference normal \(n_0\), the time form
   \(\alpha\) that annihilates the tangent and takes value 1 on \(n_0\),
   and tangent projection \(\pi\) along \(n_0\). For each of the six
   covectors \(\ell=e_i+e_j,\ i\le j\), tilt the tangent by
   \(t\,n_0\otimes\ell\). The inverse Gram calculation in
   [the geometric reduction](SliceEndpointGeometry.md) yields
   \[
     r=\alpha(n),\quad c=\ell(\pi n)/r,\quad
     s=\ell(\operatorname{up}\ell)/r^2,\quad
     a,b=c\pm\sqrt s,\qquad Q=(1-at)(1-bt).
   \]
   Here \(\operatorname{up}\) raises an index with the initial induced
   inverse metric. With \(X=r\sqrt Q\), the test is exactly
   \[
      D(X)\,D(rs/Q^{3/2})=D(r^2s/Q).
   \]
   The left factor belongs to the commuting algebra of measured normals.
   The order is fixed by the commutator.


3. [Norming states](SliceEndpointState.md) transfer this equation to
   scalar means \(m\). For any such mean, both endpoints and the rate are
   constant on its support. To see the main obstruction, [translate the
   endpoints](SliceEndpointReparam.md) to be positive. At
   \(R=1/\max_{\rm supp}a\), a nonconstant top endpoint leaves
   \(m(X(R))>0\). Write \(m(X(t))=C-\sum f_n t^n\) with \(C=m(r)\),
   \(f_0=0\), and denote the coefficients of the second and right-hand
   readings by \(g_n,H_n\). The [series estimates](SliceEndpointUniform.md)
   give \(Cg=H+f*g\), \(g_n=(n+2)(n+1)f_{n+2}\) and
   \(H_n\le\|r\|g_n/\sqrt{n+1}\). Positivity and the gap at R
   [extend the coefficient bound](SliceEndpointBootstrap.md) to a
   radius strictly larger than R. A positive bump near the maximizing
   endpoint contradicts that bound, even if the maximum has zero mass.
   Reflection handles the other endpoint. The zeroth identity then
   fixes the rate.
4. The measured normal algebra contains \(A=D(r), B=D(rs), J=D(rsc)\)
   and \(K=D(rs(4c^2+s))\) by divided differences. Scalar rigidity gives
   \(ABK=4AJ^2+B^3\) and \(D(r^2s)=AB\). [Weighted
   squares](SliceEndpointMoment.md) convert these relations into sharp
   readings of \(r,c,s\). [Polarization](SliceEndpointReconstruct.md)
   recovers the ambient metric. This argument avoids any assumption that
   the readout initially preserved products, or that its operators had
   simultaneous eigenvectors.


`local_classification` and `event_classification` give versions at one
jet or any selected collection of jets when normal commutation is already
known. These six **curves** require a neighborhood of zero in each
direction. In the [common-normal case](SliceContinuous.md), finitely
many individual tilts suffice under the conditions there.

The converse concerns the selected tests. The proof supplies no general
Hamiltonian constraint operator, interacting evolution or continuum
renormalization. In particular it does not establish the rest of the
constraint algebra. With both time orientations present, a [compact
nonatomic example](SliceEndpointOpposite.md) satisfies the exact
single-direction scalar law but fails a transverse one. That example
is a written analytic argument. It motivates testing two independent
tilts together.
