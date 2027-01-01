# Canonical translations and the bounded detector

These proof details accompany [the calibration result](TorusSharp.md). Notation is local to each section.

## One real quadrature of a single Bargmann mode

For bounded continuous real \(f\), `ADM.Quantum.Sharp.bargmann` computes the matrix element of the anti-Wick operator for \(f(\Re u)\) between coherent vectors \(z,w\). The vector with label zero equals the empty occupation basis vector.

The one-mode area measure is \(dx\,dy/\pi\), with \(u=x+iy\). Absolute integrability follows from the coherent analysis map and boundedness of the multiplier. After removing the two coherent normalization factors, the integrand is
\[
f(x)\exp[-x^2+(w+\bar z)x]\exp[-y^2+i(\bar z-w)y].
\]
The imaginary coordinate integrates to \(\sqrt\pi\exp[-(w-\bar z)^2/4]\). This yields the exact `reduced` kernel, including its complex off-diagonal phase. Identifying a position representation or drawing a commutator conclusion requires separate arguments.

## Totality of the position kets

Each ket belongs to \(L^2(\mathbb R,dx)\). Its squared modulus is the norm of a constant times a complex Gaussian with quadratic coefficient \(-1/2\), so the Gaussian integrability theorem applies for every complex label.

Even the imaginary labels suffice for a dense span. For real \(p\),

\[
\mathrm{ket}(ip,x)=e^{ipx}\mathrm{gauss}(x).
\]

If \(v\) is orthogonal to all those kets, the product of the positive vacuum Gaussian with \(v\) is integrable by the \(L^2\) pairing. All its Fourier integrals vanish. The project's `Gowdy.Weyl.fourier_zero` theorem then gives a zero product almost everywhere. Positivity of the Gaussian forces \(v=0\) almost everywhere.

`Sharp.ket_total_imaginary` and `Sharp.ket_total` establish density for the position side of the transform. The identification of operators across representations uses the corresponding kernel identities separately.

## One shear oscillator inside the neutral Hilbert space

`Sharp.seat i` puts the one-mode occupation in shear \(i\) and every other oscillator in its vacuum. Each such basis vector has zero translation momentum. The closed neutral subspace therefore contains the whole isometric image, including the physical vacuum.

For any physical detector depending only on that shear, `seat_detector` proves exact operator intertwining on every one-mode vector. The proof uses the tensor identity on arbitrary spectator occupations. Passing from the slice identity to its adjoint is valid because the symbols are real and the operators bounded self-adjoint. `seat_act` specializes this to continuous bounded functions of the real quadrature.

Thus products of those detectors on the embedded space can be computed in one mode. The assertion concerns the selected oscillator with vacuum spectators. It does not require a factorization of the entire neutral space into independent charged modes.

## Sharp position moments on a common domain

Import `TorusSharpBound` for the uniform bounds, `TorusSharpBoundSeries`
for the sum bound, or `TorusSharpBoundLimit` for all results. The namespace
is `ADM.Quantum.Sharp`.

Let \(P,U\) act on a common complex domain, with \(U\) symmetric for the
inner product induced by \(j\) and \(i[P,U]=h\,1,\ h>0\). At the one
launch \(x\) suppose \(\langle jx,jPz\rangle=\langle y,jz\rangle\) for
every \(z\) in the domain. Write \(A=(\|y\|+\|jPx\|)/h\) and assume the
real moments \(m_n=\langle jx,jU^nx\rangle\) are nonnegative and decreasing
in the weak sense.

* `moment_step` uses a single power. It yields
  \((n+1)^2m_n^2\le A^2 m_{2(n+1)}\), even without the sign and
  monotonicity assumptions. Thus `moment_bound_explicit` gives
  \((n+1)^2m_n\le A^2\), including when \(m_n=0\).
* `moment_series` proves the stronger bound
  \(\sum_{n\ge0}(n+1)m_n\le2A^2\). The finite test
  \(G_N=\sum_{n<N}U^{n+1}\) has commutator expectation
  \(S_N=\sum_{n<N}(n+1)m_n\) in units of \(h\).
  Each extra power contributes at most \((2n+1)m_n\) to
  \(\|jG_Nx\|^2\) by monotonicity. Hence
  \(S_N^2\le A^2\|jG_Nx\|^2\le 2A^2 S_N\).
  All operator manipulations involve finite polynomials.
* `moment_limit` proves \((n+1)^2m_n\to0\) by comparing with the last
  half of each weighted partial sum.

For `normalize a M U`, the operator \((U+a\,1)/M\) with real \(a\) and
\(M>0\), replace \(h\) by \(h/M\). The theorems `normalized_bound_explicit`,
`normalized_series` and `normalized_limit` use the original commutator and
adjoint witness with moments of the normalized position.

These are necessary conditions for a sharp action on the specified domain.
A particular compressed observable or a proposed dilation is excluded only
when its actual moment law violates them. The argument uses neither global
self-adjointness of \(P\) nor an injectivity assumption on \(j\).

## Automatic regularity of the smeared coordinate

Import `TorusSharpSmooth` in `ADM.Quantum.Sharp`. For \(s\le t\), the equal-mass Gaussian densities \(K(x,s)\) and \(K(x,t)\) change order at \(x=(s+t)/4\). Recentring the two half-line integrals gives `kernel_distance`,
\[
 \int_{\mathbb R}|K(x,s)-K(x,t)|\,dx
 =2\int_{(s-t)/4}^{(t-s)/4} K(x,0)\,dx.
\]
The centered density is at most \(\sqrt{2/\pi}\), so `kernel_distance_le` bounds this integral by \(\sqrt{2/\pi}|s-t|\) in either order. For continuous real \(f\) with \(|f|\le C\), `smear_regular_bound hf hC s t` therefore gives
\[
 |(\mathrm{smear}\,f)(s)-(\mathrm{smear}\,f)(t)|
 \le C\sqrt{2/\pi}\,|s-t|.
\]
`smear_regular hf hC` packages the resulting global Lipschitz bound. The argument uses no derivative, monotonicity, or limiting value of \(f\).

## A finite global maximum of the Gaussian-smeared coordinate

Import `TorusSharpPeak` in namespace `ADM.Quantum.Sharp`. The kernel has mass one and center \(t/2\). For bounded continuous real \(f\), `smear_translate` gives
\[
 (\mathrm{smear}\,f)(t)=\int K(x,0) f(x+t/2)\,dx .
\]
Dominated convergence proves continuity and preserves the limits at both ends. For a bounded \(K_0\)-Lipschitz input, `smear_lipschitz_half` gives the constant \(K_0/2\).

Suppose \(f(x)\ge d\) for \(x\ge R\) and \(f(m)>d\) for some \(m>R\). Put \(g(x)=K(x,0)(f(x)-d)\) and \(b(x)=\min(1,\max(0,2(x-R)))g(x)\). Then \(A=\int b>0\) by continuity and \(B=\int |g|<\infty\). For \(t\ge0\), `Peak.lower` proves
\[
 tA-B\ \le\ e^{t^2/2-2tR}\big((\mathrm{smear}\,f)(t)-d\big).
\]
Indeed the tilted integrand is \(e^{2t(x-R)}g(x)\). To the left of \(R\) it is at least \(-|g(x)|\), while on the right it dominates \(t b(x)\). Thus `smear_overshoot` proves strict overshoot for every sufficiently large \(t\), even before assuming any limits.

With \(d>0\) and limits \(d,-d\) at \(+\infty,-\infty\), `peak` gives a finite \(t_0\) with \((\mathrm{smear}\,f)(t_0)>d\) and \((\mathrm{smear}\,f)(t)\le(\mathrm{smear}\,f)(t_0)\) for every \(t\). The proof gives no uniqueness of the maximum. Any conclusion about a canonical momentum requires a separate operator argument.

## The clipped shear exceeds its asymptotic reading

Import `TorusSharpClip` in `ADM.Quantum.Sharp`. The function `clipped a k x` is the existing `TorusAtlas.Clip.single a (k*x)`, with \(a,k>0\). The bound `clipped_le` follows from the radial estimate, and `clipped_lipschitz` uses the global derivative bound `Osgood.shear_clip_cap`.

Write \(y=kx\). The positive-side output is at least \(a/2\) for \(y\ge a/2\), strictly larger for \(a/2<y<a/\sqrt2\), and equal to \(a/2\) for \(y\ge a/\sqrt2\). In the transition region, \(0<4(y/a)^2-1<1\), so the smooth transition is strictly below one and the denominator is strictly below \(4(y/a)^2\). Oddness gives the negative plateau.

`clipped_peak ha hk` applies `peak` at the threshold \(x=a/(2k)\) with the explicit interior witness \(x=3a/(5k)\). It proves the Gaussian average attains a global maximum at a finite coordinate with value strictly above \(a/2\). This statement concerns the actual smoothed clipping function. Its implication for candidate momentum operators requires the separate domain and commutator arguments.

## Gaussian moments at a Lipschitz peak

Import `TorusSharpLower` and open `ADM.Quantum.Sharp`. The module depends directly
on `TorusSharpBase`.

For continuous `0 ≤ F ≤ 1`, `integrable_power` proves integrability of each
weighted power and `moment_antitone` proves that the moments decrease weakly.

Assume also that `F` is `K`-Lipschitz and `F t₀ = 1`. Let `δ = 1 / (2(K + 1))`
and let `m > 0` be the minimum of `gauss²` on `[t₀, t₀ + δ]`.
On `[t₀, t₀ + δ/(n + 1)]`,
Bernoulli's inequality gives `F(t)^n ≥ 1 − n(1 − F(t)) ≥ 1/2`. Thus the
moment is at least `mδ / (2(n + 1))`. The theorem `peak_moments` rules out
a uniform bound after multiplication by `(n + 1)^2`.

## Gaussian endpoint obstruction

Let \(F:\mathbb R\to[0,1]\) be continuous, and write
\(m_n=\int F(t)^n\,\mathrm{gauss}(t)^2\,dt\). The squared wave amplitude has
density \(\mathrm{gauss}(0)^2 e^{-t^2/2}\). All claims are in
`ADM.Quantum.Sharp`. They use only the positive tail and allow \(F\) to
approach one without attaining it at any finite coordinate.

* `TorusSharpTail` proves `tail_moments_of_rate`. If
  \(1-F(t)\le B e^{-\alpha t^2}\) eventually for fixed \(B>0\) and
  \(\alpha>1/4\), the sequence \((n+1)^2m_n\) is unbounded.
  `tail_moments` specializes to \(\alpha=1/3\).
* The proof tests \(n=\lfloor e^{\alpha t^2}/(2B)\rfloor\).
  Bernoulli’s inequality gives \(F(x)^n\ge1/2\) throughout \([t,t+1]\).
  The lower bound then grows as a positive constant times
  \(\exp(2\alpha t^2-(t+1)^2/2)\).
* At \(\alpha=1/4\), `tail_series` in `TorusSharpTailSeries` rules out \(\sum_n(n+1)m_n<\infty\). On any long
  compact interval far enough along the tail one finite cutoff \(N\) gives
  \[
  \sum_{k<N}(k+1)F(t)^k\,\mathrm{gauss}(t)^2
  \ \ge\ \frac{\mathrm{gauss}(0)^2}{16B^2}.
  \]
  Only a finite sum is interchanged with integration.
* `tail_excludes_ccr` and `tail_excludes_normalized_ccr` combine the
  critical series obstruction with the common-domain commutator estimate
  for a sharp position or its positive affine normalization. The original
  momentum needs an adjoint witness only at the measured vector.

The critical assertion uses the weighted series and makes no claim of an
unbounded scaled individual moment at equality. The results are necessary
tests for a proposed realization with the stated law. They leave slower
deficit rates open.

## Gaussian tail at an exact plateau

Import `TorusSharpPlateau` in `ADM.Quantum.Sharp`. Let \(f\) be continuous, \(|f|\le C\), and \(f(x)=d\) for every \(x\ge R\). On \(x\le R\) and \(u\le t\), the kernel ratio satisfies
\[
 K(x,t)/K(x,u)=e^{(t-u)(2x-(t+u)/2)}
 \le e^{(t-u)(2R-(t+u)/2)}.
\]
The deviation \(d-f\) vanishes elsewhere and has absolute value at most \(2C\). Integrating gives `plateau_compare`. Choosing \(u=2R\) gives `plateau_shifted`,
\[
 |d-\mathrm{smear}(f,t)|\le 2C e^{-(t-2R)^2/2}\qquad(t\ge2R).
\]
Choosing \(u=0\) gives `plateau_bound`. Hence `plateau_tail` gives the requested \(B e^{-t^2/3}\) bound with \(B=2C+1\) whenever \(t\ge\max(0,12R)\).

For \(d>0\) and left limit \(-d\), `plateau_max` proves that the smoothed signal stays at or below \(d\) everywhere or attains a global maximum strictly above \(d\). `smear_max` needs only the two limits. Neither result assumes overshoot in the original function. The implications for commutator domains are separate.

## The positive metric cone and sharp canonical shears

The five marked shear coordinates are bounded on every admissible spatial metric.
Each sharp canonical shear has arbitrarily large positive and negative
expectations on finite translation-neutral states. This mismatch already occurs
at fixed nonzero quantum units. It concerns a global identification of observables.

### Geometry

Write \(A_{jk}=\operatorname{avg} q_{jk}\) and
\(B_i=\texttt{TorusModuli.matrix}(e_i)\). The actual marked coordinate is
\(3(B_i:A)/\operatorname{tr} A\). The normalization is the ratio of two averages.
For each real spatial vector \(v\), positivity of \(q\) implies \(v^T A v\ge0\).
Testing coordinate vectors and their sums and differences gives
\[
 |A_{jk}+A_{kj}|\le A_{jj}+A_{kk},\qquad
 |B_i:A|\le R_i\operatorname{tr} A,
 \qquad R_1=\sqrt6/3,\quad R_{i\ne1}=\sqrt2/2.
\]
The index is zero-based. The constants are the largest absolute eigenvalues of
these normalized basis matrices. The inequalities use only real rank-one tests.
In particular, the skew part drops out. `TorusSharpConeMetric` proves positivity
and strict positivity of the averaged trace using the configuration-space
Sylvester theorem. It bounds `Homogeneous.reading` by \(3R_i\) and transfers
that bound to the shear coordinate of every atlas point in its ball. The
marking fixes the measuring directions as in `TorusHomogeneousRead`.

### Physical expectations

In `ADM.Quantum.Sharp.Free.Cone`, `adjacent_large` exhibits unit states
\((|\mu\rangle\pm|\mathrm{up}_k\mu\rangle)/\sqrt2\) in the actual physical
finite-particle core. At occupancy \(n\) their means of \(Q_k\) are
\(\pm\sqrt{n+1}/2\). Thus `uniform_gap` proves arbitrarily large **mean** error
for any nonzero multiple of \(Q_k\) against any positive matrix of expectations
with a common upper trace bound on unit states. No operator products between
different metric components are required. `fixed_trace` specializes this
obstruction to sesquilinear forms on the core with trace three times the
physical inner product. `physical_gap` treats forms on the ambient neutral space.

### A scale without a common upper bound

Let \(S\) be a symmetric endomorphism of the whole finite-particle core commuting
there with the one measured \(Q_k\). Let \(s[x]=\mathrm{Re}\langle jx,jSx\rangle\)
be one third of the trace of the positive matrix of expectations \(G[x]\).
`variable_zero` proves \(S=0\) if, for some fixed finite \(C\ge0\) and real
\(r\ne0\), every core vector obeys
\[
 |r\,\mathrm{Re}\langle jx,jS Q_k x\rangle-B_i:G[x]|\le C\,s[x].
\]
`variable_trace` gives the exact form identity case. Indeed, geometry bounds
the absolute weighted shear form by \(K s[x]\), with
\(K=(C+3R_i)/|r|\). Testing on \(Q_k x\pm Kx\) gives
\(s[Q_k x]\le K^2 s[x]\). Positivity on \(x-Sx\) gives
\(2\|jSx\|^2\le W(x)=s[x]+s[Sx]\), and \(W(Q_k x)\le K^2 W(x)\).
If \(Sx\ne0\), its highest occupied coefficient in slot \(k\) propagates one
level upward, multiplying its squared modulus by \((n+1)/4\). After sufficiently
many steps this factor exceeds \(2K^2\), contradicting the upper bound by
\(W/2\). This uses no uniform operator bound on \(S\).

The variable-trace argument relies on preservation of the algebraic core by
the scale and on its commutation with the selected shear. It does not cover
a general unbounded scale on a different domain, noncommuting scale orderings,
or alternative nonlinear metric coordinates. Nor does this exclude agreement
on low occupations, a semiclassical family, or the positive clipped construction.
