# Can the free scalar covariance rescue the cubic correction?

**One inverse total energy is insufficient in three spatial dimensions.**
With covariance \(1/(2\omega_k)\), the squared norm in the zero-total-momentum
three-particle sector grows linearly in the frequency cutoff after division
by the total energy. For the corresponding forced mode equations there is
no Bochner-integrable Hilbert trajectory on any interval of positive length.
The latter statement holds for arbitrary initial data.

These are tests of an explicit free comparison model. The ADM calculation
fixes the local ground correction described in WhiteCubic.md. The use of
a translation-invariant massive dispersion, the Fourier colouring and the
forced free mode equations are additional assumptions. In particular this
calculation does not derive a free Hamiltonian on an arbitrary curved
geometry from the constraints.

## Exact exponents

Let \(m>0\), \(p=(k,l)\in\mathbb Z^3\times\mathbb Z^3\), \(j=-k-l\) and
\[
 \omega_k=\sqrt{m^2+|k|^2},\quad E_p=\omega_k+\omega_l+\omega_j,\quad
 L_p=1+\log(1+E_p),\quad C_k=(2\omega_k)^{-a}.
\]
For \(a,b\ge0\), \(s\in\mathbb R\), and \(c\ne0\), define the ordered amplitude
\[
 A_p = c\sqrt{C_k C_l C_j}\,E_p^{-b}L_p^{-s}.
\]
Here \(a\) is a covariance exponent. Both \(b\) and \(s\) act on the
amplitude before squaring. Theorem profile_test proves
\[
 \exists\psi\in\mathrm{HalfFock.Space}\quad
 \forall p,\quad\langle K_p,\psi\rangle=6A_p
 \quad\Longleftrightarrow\quad
 3a+2b>6\quad\text{or}\quad 3a+2b=6\ \text{and}\ s>1/2 .
\]
\(K_p\) is the vacuum raised by the three normalized plane waves. The
factor \(6\) comes from the six permutations of an ordered triple, with
the correct multiplicities for equal momenta. The constructed vector is
the limit of its finite Fourier sums and has squared norm \(6\sum_p|A_p|^2\).
The necessity proof tests all vectors in the ambient Hilbert space.

At \(a=b=1\) a further inverse energy power \(\rho\) suffices precisely
for \(\rho>1/2\), with the endpoint \(\rho=1/2\) requiring \(s>1/2\).
Theorems weaker_profile and weaker_limit implement the extra weight on
the same coefficients and construct the resulting vector. This is one
precise sense in which the unresolved correction admits a weaker norm.
It does not assert the original Hamiltonian is self-adjoint in that norm.

## Counting all Fourier triples

Use level \(\ell(k)=\lfloor\log_2\max(1,|k|_\infty)\rfloor\), and shell
\(n=\max(\ell(k),\ell(l),\ell(j))\). Write \(r=2^{-a}\). A product of
covariances is comparable to \(r^{\ell(k)+\ell(l)+\ell(j)}\), the energy
to \(2^n\), and the logarithmic factor to \(1+n\), with constants allowed
to depend on the fixed positive mass.

* For a lower bound choose \(k,-l\) independently in
  \([2^n,2^{n+1})^3\). Exactly \(64^n\) pairs belong to this patch of
  shell \(n\), and each covariance product is bounded below up to a
  constant by \(r^{3n}\).
* For an upper bound choose one maximal leg. Its contribution is \(r^n\).
  The other two labels determine it by momentum conservation. Allowing
  both labels to vary freely up to level \(n\) bounds the shell sum by
  \(3r^n(\sum_{\ell(k)\le n}r^{\ell(k)})^2\). This includes arbitrarily
  unbalanced triples and the zero mode. For \(8r>1\) it is bounded by a
  constant times \((64r^3)^n\). If \(8r\le1\), increasing \(r\) to
  \(1/5\) already gives a convergent majorant for the permitted \(b\).

Theorem dyadic_iff also handles arbitrary nonnegative shell factors when
\(1/8<r\le1\). In the power-law case the series test reduces to
\(\sum_n 2^{(6-3a-2b)n}(1+n)^{-2s}\). At \(a=b=1,s=0\), free_rate
bounds the squared norm above and below by positive multiples of \(2^n\)
for the cutoff where every component of each leg has absolute value
strictly below \(2^{n+1}\). The matching lower bound applies to any
vector reproducing the finite coefficients.

## Why time oscillations cannot cure the problem on an interval

Write \(u_p(t)=\langle K_p,\psi(t)\rangle\). Impose only the scalar test
equations
\[
 i u_p'(t)= E_p u_p(t)+6g(t)\sqrt{C_k C_l C_j}\,E_p^{-b} L_p^{-s}.
\]
No strong vector derivative or operator domain is assumed. The source is
separable in time and momenta. Integrating between two interior times
relates two genuine Hilbert vectors, \(i(\psi(v)-\psi(u))\) and
\(\int_u^v\psi(t)\,dt\). The energy is bounded below by a positive
constant, so dividing the first vector's tested coefficients by \(E_p\)
gives another vector. The difference represents the source with exponent
\(b+1\) and coupling \(\int_u^v g(t)\,dt\). If this fails the criterion,
every such integral must vanish. Theorem switching_zero concludes that
a continuous switching function is identically zero in the interior.
For \(a=1,b=s=0\), no_free_trajectory gives the unsmoothed source case.

For constant nonzero coupling the converse holds. The response amplitudes
are \((e^{-itE_p}-1)A_p\) with \(b+1\) in place of \(b\). If the divided
kernel passes the test, continuous_solution gives a strongly continuous
trajectory from zero and uniform-in-time Hilbert convergence of the
finite sums. Theorems trajectory_iff and weakened_trajectory_iff give
the sharp interval tests. The argument does not exclude an isolated
special time at which some oscillatory numerators vanish.

## The actual spatial weight

The finite map colour multiplies each retained real Fourier quadrature
by \(\sqrt{C_k}\). Both signs and the constant wave are included. Its
construction uses the original smooth-field averages. For the exact
ground increment \(\Delta_z\), groundPoly_apply proves that the polynomial
at level \(n\) evaluates to \(\Delta_z(\mathrm{colour}_n h)\).
In the tested sector the three plane-wave factors multiply to \(1\).
Thus the spatial weight enters through exactly
\(\mathrm{cubicFactor}(B)\mathrm{avg}(\nu_z)\), nonzero whenever
\(B.m>0,\ B.b\ne0\). Here \(B.b\) denotes the interaction coupling,
distinct from the energy exponent above.

Theorems ground_cutoff_diverges and no_ground_trajectory give the two
obstructions for this actual source after the specified colouring.
Arbitrary subtractions invisible to the third Hermite sector are allowed.
No assertion about a nonzero-total-momentum sector is needed for a
negative result. Positive constructions here concern only the tested
sector. More general changes of the source, a different dispersion law,
and nonperturbative cancellation across orders are outside these tests.

## Lean entry points

Import ColouredCubicGround for the whole development or ColouredCubicDynamics
for the translation-invariant model alone. The namespace is
ADM.Quantum.HalfFock.ColouredCubic. The 19 modules were individually
checked in Lean 4.24 with trust level zero and warnings as errors.
All 70 axiom reports contain only standard logical axioms.
