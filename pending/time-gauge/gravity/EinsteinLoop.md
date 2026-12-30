# A sharp vacuum phase test for the switched Einstein cubic

Import `EinsteinLoop` and open `ADM.Quantum.HJ.TensorCubic.Loop`.
The three external roots are `TensorCubicPulse`, `EinsteinConeThreshold` and `DeSitterWickMask`.

## Result

Take an arbitrary site catalog `e` and a fixed reference time `u`. Assume
`h : Window.Bump s t f`, `hr : ∀ r, conj (f r) = f r`, `hc : c ≠ 0` and
`ha : Active s t f`. Here `Bump` means smooth and zero near each endpoint.
`Active` requires a nonzero value **inside** the open interval, since a
globally nonzero bump can vanish throughout the experiment. The expansion
rate is \(H=-c/4\), of either sign, and \(a(r)=e^{Hr}\).

* `dyson_real` gives the limit of the real part of the second Dyson
  coefficient as \(-\|\mathrm{Window.pulse}\|^2/2\).
  `dyson_escape` gives \(+\infty\) for its imaginary part.
* `dyson_corrected` gives convergence after adding \(i\,\mathrm{phaseShift}\).
  The correction is an integral of equal-time expressions. It leaves
  the real part exactly unchanged at every cutoff.
* `sharp e u h hr hc ha n` proves that the corrected complex coefficient
  `atOrder ... n` converges **if and only if \(n\ge 7\)**. The integer \(n\)
  counts terms starting at derivative order zero. `summable_iff` gives the
  same criterion for the scalar series. `summable_long` proves absolute
  convergence. `required_escape` proves that each individual signed
  Dyson phase contribution at orders 0 through 6 tends to \(+\infty\).
  These assertions use the directed set of all finite site cutoffs ordered
  by inclusion, so they also hold along any family eventually containing
  each finite set.
* `terminal_costs` and `terminal_residuals` give two-sided logarithmic
  bounds for each of the last two contributions and for the imaginary
  part after five or six subtractions. The radial cutoff `sites N` keeps
  each site of frequency at most \(N\). `Logarithmic` means bounds
  \(L\log N\le F_N\le U\log N\) with \(0<L,U\) for every sufficiently
  large \(N\). No precise asymptotic coefficient is asserted.

## Matrix element and sign

On the translation-fixed finite occupation span `Wick.core e c u` use
\(A_K(r)=i\,a(r)f(r)\) times the instantaneous finite Wick vertex, freely
transported to \(u\). `insertion` is a genuine endomorphism of that core.
`inserted_vacuum` identifies its vacuum action with the existing cubic
integrand. `insert_skew` uses reality of the switch. `dyson_eq` proves

\[
\begin{aligned}
D_K
 &=\int_s^t dr\int_s^r dv\,
   \langle\Omega,A_K(r)A_K(v)\Omega\rangle\\
 &=-\sum_{g\in\mathrm{cutoff}(K)}2\int_s^t
    \overline{w_g(r)}\int_s^r w_g(v)\,dv\,dr.
\end{aligned}
\]

Here \(w_g=f\,\mathrm{sourceRate}_g\). The factor two follows from the
orthogonal opposite circular excitations. Each balanced support occurs once.
The positive ordered pairing `total` is \(-D_K\), so its imaginary part
escapes in the other direction. The first-order pulse and second-order
matrix element use the same vacuum, normalization and reference frame.
This is a two-vertex vacuum contraction with two independent spatial
momenta and three nonzero TT legs.

## The local series

Write \(x,y,z\) for the site frequencies, \(S=x+y+z\), \(P=xyz\),
\(p=i/(Ha)=-i\eta\) and \(\eta'=1/a\). With \(V\) the actual TT Einstein
vertex and \(M\) the existing `multiplier`, `drive_eq` and `density_eq` give

\[
w_g=(iVMP)e^{iS\eta}\,b_g,\qquad
b_g=af\,(p+x^{-1})(p+y^{-1})(p+z^{-1}),\qquad
\rho_g=2|iVMP|^2=4H^6|V|^2/P.
\]

Define \(Dq=(a q)'\) and
\((u,v)_a=\int_s^t\overline{u(r)}v(r)a(r)\,dr\).
For the positive ordered pairing the subtraction is

\[
C_{g,n}=\rho_g\sum_{j=0}^{n-1}
      \frac{(-1)^j(b_g,D^j b_g)_a}{(iS)^{j+1}} .
\]

`face` implements the recursion and `subtraction_incr` verifies the
individual coefficient. `contact_step` makes \(D\) skew on the endpoint
domain, hence `subtraction_re` gives \(\Re C_{g,n}=0\).
The Dyson expression is \(D_K+i\sum_g\Im C_{g,n}\).
`term_estimate` bounds the remainder by \(C_n\rho_g/S^{n+1}\) uniformly
in the triad. After seven terms the global vertex bound \(|V|\le C S^2\)
leaves \(C'/(S^4 P)\), summable by `Shell.upper`. Smooth switching already
controls the first-order transition. The diagonal \(v=r\) in the ordered
integral generates this additional phase.

## Why both terminal terms are needed

Let \(q_j=-\Im(C_{g,j+1}-C_{g,j})\). `cost_even` gives
\(S^{2m+1}q_{2m}=\rho_g\|D^m b_g\|_a^2\).
The commutator \([D,p]=-i\) yields
\(\|u\|_a^2=2\Im(u,pDu)_a\), hence
\(\|u\|_a^2\le4\sup|p|^2\,\|Du\|_a^2\) on the bump domain.
`coercive` uses any positive uniform bound for \(|p|\).
As \(p\) is imaginary, \(|b_g|\ge |afp^3|\). This proves a positive
uniform floor even after three derivatives.

For the odd terms put \(u=af,\ v=pu,\ w=p^2u\), and let \(e_j\) denote
the elementary symmetric functions of \(1/x,1/y,1/z\).
Then \(b_g=pw+e_1w+e_2v+e_3u\). Its highest-frequency profile alone
has zero odd pairing for real \(f\). The commutator with \(p\) fixes
the signs of the cross terms. `cost_odd` and `odd_slow` prove

\[
S^{2m+2}q_{2m+1}=\rho_g
\left[(2m+1)\left(e_1\|D^m w\|_a^2+
e_1e_2\|D^m v\|_a^2+e_2e_3\|D^m u\|_a^2\right)+e_3 Z_m\right].
\]

Here \(Z_m\) is the frequency-independent cross pairing of \(pw\) with
\(u\). Since \(e_3 S=e_2\le e_1\) and \(S e_1\ge1\), the first term
controls the bracket at high frequency. In particular orders five and
six have the **same sign and critical order** on the balanced cone.

`Critical.increment` proves uniform positive lower and finite upper bounds
per radial band \(N\) to \(8N\) at high \(N\). The lower bound uses
`Shell.rich`, with at least a constant times \(N^6\) distinct supports
where \(|V|\ge S^2/200\). For the upper bound, two sites determine the
third wavevector and leave two polarization choices. `radial_sums` bounds
the sums of \(1/k\) and \(1/k^2\) up to frequency \(N\) by constants times
\(N^2\) and \(N\). `triWeight_le` and `triWeight_sum` use all three choices
of the site pair, covering arbitrarily unbalanced triangles.

## Limits of the result

This is a vacuum scalar at second perturbative order for the specified
switched, translation-fixed TT cubic on the fixed background. The threshold
is for prefixes of this integration-by-parts series. Time locality means
only equal-time profiles and finitely many derivatives enter each term.
The proof does not select a unique finite phase, derive generally covariant
spacetime counterterms, construct an interacting evolution, or treat
quartic, zero-mode, matter or other gravitational contributions.
A divergent overall vacuum phase by itself gives no divergence of a
transition probability. The termwise real-part identity is consistent
with the order-two normalization condition.
