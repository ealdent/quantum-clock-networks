# Periodic Cauchy data and the limits of classical Gowdy reconstruction

The Lean entry point is `GowdyCauchy.lean` in `ADM.Gowdy.Cauchy`.
The calculation uses the existing polarized vacuum ansatz with the two
Killing directions, fixed areal time and unit overall scale. With the
conventions of [Torre, §2](https://arxiv.org/pdf/gr-qc/0206083#page=4) the
diagonal metric in the ordered coordinates $(t,x,y,z)$ is

\[
  (-e^{\gamma-\phi},\ e^{\gamma-\phi},\ t^2 e^{-\phi},\ e^\phi).
\]

The earlier `GowdyGeometry` modules verify the reduction using the
Ricci tensor of this metric. The new result starts at an arbitrary
$s>0$ with data on the spatial cover,
$g(x)=\phi(s,x)$ of class $C^2$ and $p(x)=s\phi_t(s,x)$ of class $C^1$.
No finite Fourier expansion, smallness bound or analyticity is assumed.

## Existence, constraints and uniqueness

`exists_wave_iff` and `Trace.unique` give a unique periodic $C^2$
solution of $\phi_{tt}+t^{-1}\phi_t-\phi_{xx}=0$ on $t>0$ exactly when
both data functions have period $2\pi$. Uniqueness here and below is
equality on the positive half-plane. The functions in Lean have ambient
domain $\mathbb R^2$ only to use ordinary derivative APIs.

The construction uses $Y=\sqrt t\,\phi$. Its initial value is $\sqrt s\,g$
and its initial derivative is $(p+g/2)/\sqrt s$. It obeys

\[
   Y_{tt}=Y_{xx}-Y/(4t^2).
\]

`GowdyCauchyCone` proves directly from the oriented characteristic
integrals that the solution uses coefficient values only between the
two slices. The argument applies in both time directions. The spatial
domain of dependence at $(t,x)$ is $[x-|t-s|,x+|t-s|]$.
`GowdyCauchyBand` and `GowdyCauchyGlue` use a smooth positive extension
of the time coordinate below a cutoff $\epsilon<\min(s,t)$.
On every overlap the representatives agree. Thus a fixed smooth
representative computes all local derivatives. `GowdyCauchyWave`
establishes the original wave equation and canonical trace.

For periodic data `Data.conserved` and `Data.jump` prove

\[
  J=\int_0^{2\pi}p\,g'\,dx
   =\int_0^{2\pi}t\phi_t\phi_x\,dx
   =\gamma(t,x+2\pi)-\gamma(t,x).
\]

The last equality uses the vacuum reconstruction on the cover with
$\gamma(s,0)=c$. It holds for nonzero $J$ as well. `exists_development_iff`
says a periodic vacuum metric with the prescribed data exists exactly
when the data are periodic and $J=0$. `global_cauchy` constructs it,
establishes uniqueness in the fixed chart, and classifies its curvature.
The two flat families have constant $g$ and constant $p=0$ or $p=2$.
In every other admissible case each positive slice has a point where at
least one of two tested Riemann components is nonzero. In particular,
variation of either initial function suffices.

`State.transfer` is a bijection between any two positive slices, keeping
the integration constant as part of the state and updating it to
$\gamma(t,0)$. `State.restart` and `State.evolve_comp` prove consistency
for both fields in arbitrary time order. `Data.flow_omega` proves
conservation of $\int(g_1p_2-p_1g_2)\,dx$ for all periodic wave data.
This is a statement about the field pairing. No nondegeneracy on the
constraint surface, symplectic form for the constant $c$, or quotient
by rigid translations is assumed.

## From the full classical field to the measured modes

`projection_flow` tests the conserved bilinear pairing against exact
standing waves. It shows that every harmonic projection of the field
and momentum evolves by the two-dimensional canonical mode solution
`UV.start`, including frequency zero. `scaled_flow` proves the same
transfer matrix `UV.scaled` used in the Gaussian covariance calculations
acts on the positive-frequency projections in the variables
$(\sqrt t\,q,(p+q/2)/(k\sqrt t))$. This bridge requires no
termwise differentiation of infinite series.

`coordinates` takes the two coefficients at each $k=n+1$ against
$\cos(kx)/\sqrt\pi$ and $\sin(kx)/\sqrt\pi$. `bessel` and
`coordinates_summable` prove finite total square sum for any real
$L^2$ field over a period. For the existing independent paired
position law `UV.bothQ s t` at any fixed $s,t>0$, `no_L2` rules out
such a field almost surely. The same full-measure event permits arbitrary
mode-wise rotations and arbitrary additive errors with finite total
square sum. The zero mode is unconstrained.

## A geometric obstruction even for smooth approximations

Let $D_j$ be *any* sequence of periodic constrained data at the observed
area $t$ whose field coefficients tend, one by one, to a pair sequence
of infinite total square sum. The momenta and the constants $c_j$ can
vary freely subject to the vacuum constraints. `gradient_diverges` uses
integration by parts and finite Bessel bounds to prove
$\int_0^{2\pi}|g'_j|^2 dx \to +\infty$.
For every $0<a<b$, even when $t$ is outside this interval,
`Development.drift_lower` gives

\[
 \int_0^{2\pi}\big[\gamma_j(b,x)-\gamma_j(a,x)\big]dx
 \ \ge\
 (b-a)\frac{\min(a,t)}{\max(b,t)}\frac{t}{2}
 \int_0^{2\pi}|g'_j(x)|^2 dx .
\]

This follows from $\gamma_t=t(\phi_t^2+\phi_x^2)/2$ and the earlier
two weighted energy monotonicity inequalities. The left side diverges.
In particular, for every real $M$, eventually there is some $x$ in
each approximant where

\[
  (g_{xx}g_{zz})_j(b,x)> e^M (g_{xx}g_{zz})_j(a,x),
\]

since $g_{xx}g_{zz}=e^\gamma$ in this chart. The point $x$ may depend
on $j$ and $M$. An additive constant in $\gamma_j$ cancels from the
comparison. `gaussian_instability` gives this conclusion almost surely
for the entire class of rotations, errors, admissible approximations
and positive intervals. `gaussian_truncations` exhibits actual
approximating vacuum developments by keeping the first $N$ pairs and
setting canonical momentum to zero at $t$.

These theorems test direct classical reconstruction from the specified
position law. They give no obstruction to a different, renormalized
definition of the composite metric, and make no assertion about
pointwise curvature limits, extension through $t=0$, geodesic
completeness or unrestricted Einstein gravity.
