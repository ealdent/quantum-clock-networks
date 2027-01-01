# A local oscillator response of the stationary Gaussian readings

Use `ResponseOscillator` and `OscillatorMix` as roots. Most declarations are in
`ADM.Quantum.HalfFock.Oscillator`. The bridge to old tests is in
`ADM.Quantum.Stationary.Response`.

## Where the new assumptions enter

Take the limiting CCR and the response equations as input. With
\(B(f,g)=I[fg]\) the normalized torus average, the conventions are

\[
[Q_f,P_g]=iB(f,g),\qquad i[G_L,Q_f]=P_{Lf},\qquad
i[G_L,P_f]=-\kappa Q_{Lf}.
\]

The quadratic observation on an abstract positive domain is independent of any
representation beyond its one-field vectors. For \(B(f,f)=1\), write
\(q=Q_f\Omega,\ p=P_f\Omega\). Symmetry and the seed commutator give
\(\langle q,p\rangle-\langle p,q\rangle=i\). Stationarity of the
symmetrized product gives \(\|p\|^2=\kappa\|q\|^2\). Consequently
\(\kappa>0\) and \(s=\|q\|^2\ge 1/(2\sqrt\kappa)\).
See `Pair.stationary`, `Stationary.bound` and `Pair.Implements.ground`.
With \(m=\sqrt\kappa\), a symmetric nonnegative unit-lapse implementer
fixing the vacuum forces \(mq+ip=0\) since this vector would have
eigenvalue \(-m\). This selects \(s_0=1/(2m)\). Ground positivity is an
additional physical condition.

## A realization on the original polynomial algebra

Set \(\alpha=\sqrt{s_0}\). In the standard variance-one HalfFock space,
\(a_f=d_f,\ a_f^\dagger=M_f-d_f\), where \(M_f\) multiplies by the field.
On every polynomial,

\[
 Q_f=\alpha M_f,\qquad P_f=i m\alpha(M_f-2d_f),\qquad G_L=m\,d\Gamma(L).
\]

After rescaling the polynomial argument by \(\alpha\), the momentum acts as
\(-i(\partial_f-mx_f)\). See `scaled_momentum`.
The local number map kills constants and commutes through a creation
operator with extra term \(a^\dagger_{Lf}\). A graph on creation words is
symmetric, so equal polynomial expressions have the same image.
`OscillatorCovariance` proves that these generators commute and that
spatial transport acts on the fields by the half-density Lie derivative
and on the lapse by \(X\cdot\partial L\).

The local unitaries multiply each creation label by \(e^{imL}\). They
preserve the polynomial core, add under composition and fix the vacuum.
On degree \(n\) orthogonal excitation layers the uniform displacement
\(\tau\) acts by \(e^{imn\tau}\). The closure of the polynomial generator
is positive and self-adjoint. Surjectivity of \(1+G_1\) on polynomials
identifies the graph closure with the Friedrichs operator. Its precise
domain consists of the vectors having a strong derivative along the
uniform clock group. The Heisenberg sign here is **positive** \(iG_1\).
See `energy_closure`, `energy_test`, `clock_derivative_iff` and `evolve_pulse`.
The last identity establishes the full bounded Weyl covariance using
the already proved Gaussian field core, so exponentiation of a formal
Lie algebra has no role as an assumption.

`Response.vacuum_response` combines this construction with an old
normalized, geometric-order-positive joint functional for every
`Critical u`. The old normal constraints still map to zero by
`project_normal`. The response describes an enlarged algebra. No
claim of autonomous proper time on the old quotient follows.

## Sharp laws and variance mixtures

The characteristic function and twisted inner product kernel are

\[
 \chi_{\kappa,s}(f,g)=
 \exp[-s(B(f,f)+\kappa B(g,g))/2],\qquad
 K(X,Y)=e^{i(B(f,v)-B(g,u))/2}\chi_{\kappa,s}(Y-X)
\]
for \(X=(f,g),Y=(u,v)\).
`positive_iff` proves positivity of every finite matrix precisely for
\(\kappa>0\) and \(s\ge s_0\). Three small bounded pulses already force
the bound by a right derivative in squared amplitude. At equality the
ordered Gaussian Weyl operators give the kernel on the original Hilbert
space. For larger \(s\), tensor the vacuum action with two independent
commuting coordinate phases of variances \(s-s_0\) and \(m^2(s-s_0)\).
`Noise.action_add` and `Noise.gram` implement every pulse on one
common Hilbert space. Only three slots of the auxiliary reference product
are used. `Response.extends_iff` matches all characteristic series
of the old sharp profile. `Response.many_extensions` proves the
nonuniqueness under stationarity alone.

`Mix.classification` strengthens the test to every probability law
\(\mu\) over nonnegative variances. The averaged characteristic function
must be defined by genuine integrals, including for negative \(\kappa\).
The averaged kernel is positive exactly when \(\kappa>0\) and
\(\mu([s_0,\infty))=1\). This conclusion requires no polynomial moments.

The support condition comes from the continuum of test directions.
Attach \(\sqrt t\) times a different normalized orthogonal spectator
coordinate to each copy of a probe, with \(t>0\). The off-diagonal entries
gain \(e^{-ts}\). Arbitrarily many copies force the off-diagonal block to
be positive. The right derivative of its three-pulse test gives

\[
 0\le \int e^{-ts}(s a^2+s\kappa b^2-ab)\,d\mu(s).
\]

The damping uniformly controls the derivative even for unbounded
variance. Take \(a=m,b=1\) and write \(z=s-s_0\).
The elementary bound \(z e^{-tz}\le 1/t-\max(-z,0)\) implies
\(\int\max(s_0-s,0)\,d\mu\le 1/t\) for every \(t>0\). At zero
frequency the same argument forces support above every integer.
For a negative squared frequency a two-pulse test forces the variance
to vanish almost everywhere, which is itself incompatible with the CCR.

For the existing `Moments.HasMoments` laws, `Response.ground_mixture`
selects the vacuum functional on all the old tests if the unit profile
matches the positive ground implementation. The classification is about
a specified response law. The old polynomial moments alone need not
determine a unique measure.

## A finite clock protocol

Use dimensionless quadratures \(\sqrt m Q_f,P_f/\sqrt m\) for a
normalized profile. Their two relative loops in the order
\(UVU^{-1}V^{-1}\) give \(e^{-i\sin(m\tau)}\) and
\(e^{-i\cos(m\tau)}\). The phases do not change any probability on an
uncontrolled branch. With equal coherent reference and signal branches,
the two \(+y\) probabilities are
\((1-\sin(\sin(m\tau)))/2\) and \((1-\sin(\cos(m\tau)))/2\).
`Noise.protocol` and `read_period` show independence from the
incoming unit vector, excess noise and common local origin, and exact
identification modulo \(2\pi/m\) from those probabilities.

`Readout.decode` applies arcsine to \(1-2p\) clipped to
\([-\sin 1,\sin 1]\). For \(n>0\) shots per setting with the stated
binomial count marginals, `Readout.risk` and `Readout.failure`
bound mean squared error of the two cyclic coordinates by \(8/n\) and
probability of Euclidean error at least \(\epsilon>0\) by
\(8/(n\epsilon^2)\). The two batches may be correlated.
The probe requires controllable coherent branches, repeated preparations
and identified events. The bound estimates the sine and cosine pair,
with no global unwrapping of time.
