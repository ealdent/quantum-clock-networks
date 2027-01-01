# The ground-state cubic in the white scalar Hilbert space

At every smooth metric and for nonzero cubic coupling, the third-grade
correction cannot have its prescribed third Hermite coefficient in the
existing scalar Gaussian completion. This remains true if the cutoff
includes arbitrary linear subtractions. A Fourier cutoff with component
bound \(6n\) costs at least a positive constant times \(n^6\) in **squared**
norm.

## Which coefficient the constraints fix

In GroundCubic, the unit-lapse error through relative grade three and the
two relevant grade conditions determine the difference of ground partial
sums. In the notation of the expansion, let
\[
  \beta=\frac{-b/6}{3m+i\,\mathrm{rateH}(c)}\,
             \mathrm{amp}(m)^3,\qquad
  \nu=1/\sqrt v.
\]
After setting \(\phi=\mathrm{amp}(m)\nu h\) at a fixed geometry \(z\),
Lifted.low_cubic gives
\[
  \Delta_z(h)=(\mathrm{low}_2-\mathrm{low}_1)(z,\phi)
              =\beta\,\mathrm{avg}(\nu h^3).
\]
Here the average is the normalized torus integral, \(m>0\), and
\(b\ne0\) makes \(\beta\ne0\). The coefficient is fixed independently
of the higher corrections. These statements concern the lifted formal
branch. They do not assert convergence of that branch.

## Which Hilbert interpretation fails

HalfFock has covariance \(\mathrm{avg}(fg)\) on real smooth smears.
For the three-creation polynomial \(W(f,g,h)\), its coefficient in a
vector \(\psi\) is \(\langle W(f,g,h),\psi\rangle\). On polynomial
vectors this is the Gaussian expectation of the third directional
derivative, by WhiteCubic.coefficient_core. A local cubic has constant
third derivative, verified by differentiating the actual integrals.
The required coefficient is therefore
\[
  6\beta\,\mathrm{avg}(\nu fgh).
\]
No evaluation of a general Hilbert vector on a smooth field is assumed.

WhiteCubic.no_vector rules out any nonzero multiple of
\(\mathrm{avg}(afgh)\) for every nonzero real smooth \(a\), even when
\(a\) changes sign. Test with \(f=a\) and \(g=h=\sin(kx_0)\).
The corresponding Wick vectors at distinct frequencies are orthogonal.
Their squared norms approach \(\mathrm{avg}(a^2)/2\), and the desired
response divided by its constant factor approaches the same positive
number. The finite block estimate in cutoff_floor gives the obstruction.
The theorem norm_blowup applies even to a net whose tested coefficients
only converge to the requested values.

WhiteCubicGround specializes this to the actual ground increment.
Theorems ground_no_vector and ground_no_core separate failure of the
prescribed Hilbert coefficients from failure of membership in the original
algebra of smooth-field polynomials.

## Two cutoff results

* For finite sets of smooth smears ordered by inclusion, project onto their
  spans and evaluate the local cubic there. Each projected function is an
  actual polynomial. At any fixed smooth field it eventually equals the exact
  answer, by groundCut_eventually. Nevertheless groundCut_diverge forces
  the squared norms to infinity. The independent proof groundCut_no_weak
  excludes even weak convergence tested on the original polynomial core.
* For the Fourier sequence, retain all real sines and cosines with frequencies
  in \([-6n,6n]^3\). Choose \(k\in\{n+1,\ldots,2n\}^3\) and
  \(l\in\{3n+1,\ldots,4n\}^3\). For each pair, expand the real part of
  \(e^{ikx}e^{ilx}e^{-i(k+l)x}=1\) into four real products and replace
  each by its three-creation Wick test. The separate frequency bands
  give \(n^6\) orthogonal tests, each of squared norm \(1/2\).
  Their common response is \(6\beta\,\mathrm{avg}(\nu)\).
  Fourier.ground_floor proves
  \[
     \|\mathrm{cut}_n-u_n\|^2
       \ge 2 n^6 |6\beta\,\mathrm{avg}(\nu)|^2.
  \]
  Fourier.prefactor_pos proves strict positivity. The more general
  Fourier.ultraviolet needs only a finite projection that fixes these
  Fourier smears.

In both results \(u\) may depend on the cutoff without a norm bound,
provided every third Hermite test annihilates it. This includes Wick
linear subtractions and other excitation layers. The obstruction concerns
one separate correction with this covariance. It leaves open a different
covariance, a weaker norm, or an interacting resummation whose coefficients
need not be Hilbert vectors individually.

The umbrella import is WhiteCubicUV. The namespace is
ADM.Quantum.HalfFock.WhiteCubic. The eleven WhiteCubic modules were
checked incrementally in Lean 4.24 with trust level zero, warnings as
errors, and 45 axiom reports containing only the standard logical axioms.
