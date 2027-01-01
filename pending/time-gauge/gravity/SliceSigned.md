# Which geometric data must be measured sharply?

**The result.** In the representation below, the normal deformation tests
force every accessible metric component *and the choice of unit normal*
to be sharp. A sharp function \(f\) obeys \(D(fg)=D(f)D(g)\) for
every continuous real \(g\). In particular the measured geometry at
different events commutes. Even a mixture with both signs of time
orientation cannot hide metric noise. The two signs may live in different
sharp sectors.

Import [SliceSignedClosure](SliceSignedClosure.lean) in `ADM.Slice.Signed`.
Here are the hypotheses of `two_site_iff` and `two_site_all`.

* A compact space of labels carries a `SmoothFamily` of Lorentz frames.
  At every common spacelike first jet \(z=(p,L)\) the frame supplies
  a metric \(g_\xi(p)\) and a chosen unit normal \(n_\xi(z)\).
  A reference label is available at each such jet. No prior relation
  between the choices of sign is imposed.
* A **fixed** positive unital real-linear readout \(D:C(\Omega,\mathbb R)
  \to \mathcal B(E)_{\rm sa}\) acts on a complex Hilbert space and
  \(\hbar\ne0\). The one-site `ContinuousMeter.Acts` rules specify
  the action on a common domain including the required marks. The
  allowed order-zero correction is retained. The tests use the
  commutator of a unit lapse and a lapse with prescribed gradient,
  subtracting the specified tangential term.
* `Endpoint.TwoSite.Closure` and `Pulses` supply a second test with
  separated plateaus. Its mixed second derivative gives commutation
  of the measured normal components for independent common jets.
  This step uses the allowed surfaces and domain. See
  [the admissible-class formulation](SliceAdmissible.md) for a version
  with much less access to jets.


Under these hypotheses each of the following three conditions implies
the other two.

1. At every common jet, take the three coordinate two-planes in the
   spatial dual. In each plane test all sufficiently small tilts of
   the tangent along the reference normal, with both the lapse gradient
   and the spatial mark in that plane. The centered residual vanishes
   on every constant fiber vector. See `TiltTests`.
2. The full set of centered one-site residuals vanishes on the patch.
3. \(D\) is multiplicative on all continuous real functions constant on
   joint fibers of \(\xi\mapsto(g_\xi(p),n_\xi(z))_{z\ {\rm common}}\).
   See `SharpHistory`. For separating histories this means \(D^\sharp=\top\).

One can also fix a **single** jet and use `local_classification` under
normal commutation, or apply `tests_iff` directly to the plane laws with
only local commutation of the first rows. The patch conclusion joins
the sharp functions by the real Stone–Weierstrass argument on fibers.
A single one-parameter pencil can miss mixed orientations, as the
[scalar counterexample](SliceEndpointOpposite.md) illustrates.

## How two directions detect the sign

**Geometry and scalarization.** The [graph calculation](SliceSignedGraph.md)
gives \(r\ne0\), linear \(c\), positive definite \(M\) and, near \(x=0\)
in each two-plane, label-dependent functions
\[
 Q=(1-c(x))^2-M(x,x),\qquad d=r\sqrt Q,\qquad H=-d\,D_x^2d .
\]
\(H\) is the inverse induced metric restricted to the two directions.
In each entry the actual residual is
\(-\hbar^2[D(H)-D(d)D(H/d)]\). The ordering comes from the generator
actions. Commuting measured speeds admit norming positive functionals
that factor products with the speed algebra. Each gives a probability
mean \(m\) on label functions. Put \(F=m(d)\).


The operator identity implies \(F D_x^2F=m(dD_x^2d)\).
A second compatibility condition follows by differentiating this
identity in **two** directions. Applying the two-dimensional Saint-Venant
operator to \(fD^2 f\) gives twice the Hessian determinant.
The [two skew derivatives](SliceSignedCurl.md) cancel all the dangerous
terms with \(C^3\) regularity. Compare the very weak determinant in
[Lewicka and Pakzad, section 1](https://arxiv.org/pdf/1508.01362#page=2)
via \(D^2(f^2/2)=fD^2f+df\otimes df\).
Thus \(\det D^2F=m(\det D^2d)\). Taking the determinant of the first
identity now gives the [plane law](SliceSignedPlane.md)
\[
 F^2m(J)=m(X)m(Z)-m(Y)^2,\qquad
 H=\begin{pmatrix}X&Y\\Y&Z\end{pmatrix},\quad
 J=\det D^2d .
\]
The deduction requires no division by \(F\).

**A line selected by the scalar support.** Maximize
\(c(v)+\sqrt{M(v,v)}\) over unit directions and the support of \(m\).
Take the transverse direction \(w\) by a quarter-turn. The
[selection argument](SliceSignedSelect.md) also rescales \(v\) and
adds a linear form \(l\) to \(c\), with \(l(w)=0\).
This is legitimate because \(d'(x)=(1-l(x))d(x/(1-l(x)))\) preserves
the scalar law locally by `Plane.shift_law`. Use the transformed
coefficients from now on. Put \(s=M(v,v),\,g=M(v,w),\,u=M(w,w)\),
\(c_v=c(v),\,e=c(w)\). Along \(x=tv\) the roots
\(a,b=c_v\pm\sqrt{s}\) satisfy \(0<b<a\le1\) on the support,

and \(a=1\) is attained there. Every supported maximizer satisfies
\(e+g/\sqrt s=0\). Capping both roots by the same rescaling off
the support changes none of the means.

Put \(Q=(1-at)(1-bt),\,A=r^2s,\,B=r^2[g+(se-gc_v)t]\),
\(C=r^2(u-g^2/s)>0\). The axial calculation gives
\[
 X=A/Q,\qquad Y=B/Q,\qquad Z=C+B^2/(AQ),\qquad
 J=\frac{AC}{r^2Q^2}.
\]
In particular the transverse numerator \(B(1)\) vanishes at every
supported maximizer. The factor \(1/r^2\) in \(J\) accounts for the
two factors of \(d\) in \(\det H\).

**Detecting a boundary value without an atom.** Write \(M_n=m(a^n)\).
By [moment concentration](SliceSignedMoment.md),
\(M_iM_j\le M_{i+j}\) and the ratio of moments a fixed distance apart
tends to one. By [partial fractions](SliceSignedRational.md),
\(j_n=[t^n]m(J)\) is comparable to \((n+1)M_n\) and has the same
ratio property. The coefficients of \(m(X)\) are \(O(M_n)\).
Those of \(m(Y)\) and \(m(Z)\) are \(o(M_n)\) by the numerator
cancellation. Meanwhile \(|[t^n]F^2|\le u_n M_n\) with \(u\)
[summable](SliceSignedSeries.md). Compare coefficients in the plane
law and divide by \(j_n\). The [two convolution limits](SliceSignedTauber.md)
give \(F(1)^2=0\). All identities used initially were local. Convergent
series give the radial and determinant identities on \(0<t<1\).


**From the edge back to the support.** Cauchy gives
\(m(X)m(Z)-m(Y)^2\ge m(X)m(C)\). Since
\((1-t)J\le \|C/r^2\|_\infty X/(1-\max b)\), the determinant law
forces \(F(t)^2\ge\kappa(1-t)\) with \(\kappa>0\).
Combine this with the radial law \(F m(X/d)=m(X)\) and \(F(1)=0\).
The [matching secant and Cauchy bounds](SliceSignedBoundary.md) force
\(m(1-a)=0\). After division by \(\sqrt{1-t}\) in the speed and
the compensating scaling in the other rows, the radial law at the
boundary says that \(r\sqrt{1-b}\) has zero variance. It is nowhere
zero. Hence \(r\) has a single sign throughout this scalar support.
See [Plane.orientation](SliceSignedOrientation.lean).

**Operator conclusion.** The positive-band theorem from
[SliceEndpoint](SliceEndpoint.md) applies separately on each such
support. [Recentered moments and a weighted variance identity](SliceSignedOperator.md)
recover a sharp sign operator even when the commutative algebra has
continuous spectrum. [Six directional triples](SliceSignedReconstruct.md)
recover the ambient metric and chosen normal. In the reverse direction
one sharp factor in each product kills the actual residual.

## Scope

This is a necessary restriction on a specified representation of local
deformations and a sufficiency theorem for the stated centered tests
given the two-site hypothesis. Closure on arbitrary sections, lapse and
shift dependence on the canonical data, a physical inner product and
spacetime covariance remain separate questions. For the distinction
between the off-shell deformation brackets and spacetime diffeomorphisms
see [Bojowald et al.](https://journals.aps.org/prd/abstract/10.1103/c1kn-xljx).
The proofs do not constrain quantum theories that change the action,
allow the readout to depend on the embedding, or identify observables
only after projection to physical states.
