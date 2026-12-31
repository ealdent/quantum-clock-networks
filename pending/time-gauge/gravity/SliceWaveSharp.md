# Sharp local form cost on the three-torus

A free scalar with mass one attains the inverse-resolution power in the
three-dimensional locality bound. The state can be the same vacuum at every
epoch, site and resolution. This checks sharpness of the power for a
positive-energy theory. The constants need not be optimal. The example
does not identify a gravity observable with this field.

The entry point is `SliceWaveSharp.lean`, namespace `ADM.Slice.WaveSharp`.
Two comparisons are proved in Lean.

| Construction | Locality outside the cone | Compression | Cost |
|---|---|---|---|
| `Particles.wave` | The operators commute on the common, invariant, dense finite-particle domain. | Exact unbounded zero-mode quadrature on the neutral core. | Θ(1/δ) on each fixed nonzero neutral core vector. |
| `Bounded.lift` | The commutator has zero matrix elements between all neutral vectors. | Exact bounded, self-adjoint, time-dependent meter on the entire neutral Hilbert space. | Θ(1/δ) in operator norm and on the fixed vacuum. |

## Common field and translation action

Use the torus of period \(2\pi\) with normalized Haar measure, and
\(0<\delta\le1\). The smearing is a product of three functions
\((\pi/\delta)\mathbf1_{[-\delta,\delta]}\) centered by translation.
It has integral one, half-width \(\delta\) on each axis and Euclidean
support radius at most \(\sqrt3\,\delta\). Write \(b_k\) for the product
Fourier coefficient of the centered box, \(s_k=|b_k|^2\),
\(\omega_k=\sqrt{1+|k|^2}\) and
\[
 a_{t,x}(k)=\frac{b_k}{\sqrt{2\omega_k}}e^{i(\omega_k t+k\cdot x)},
 \qquad m_k=|a_{t,x}(k)|^2=\frac{s_k}{2\omega_k}.
\]
The code fixes translation signs by the displayed phase. Parseval gives
\(\sum_k s_k=(\pi/\delta)^3\), with \(s_k\le1\) and \(s_0=1\).
`budget` sums dyadic shells up to frequency \(1/\delta\) and uses
Parseval on the tail. It gives
\[
 S_\delta=\sum_k m_k\le C^2/\delta^2,\qquad
 C=\sqrt{256/3+\pi^3}.
\]

`cone_zero` and `skew_local` prove the antisymmetric kernel vanishes if
\[
 \max_i|\sin((x_i-y_i)/2)|>\delta+|t-r|/2.
\]
This is exactly the project's half-chord convention. In the separating
coordinate, Fourier transformation in the other two leaves a one-dimensional
Klein–Gordon equation with positive effective squared mass. The initial
velocity is the box autocorrelation, zero on the whole past interval by
disjoint support. The proof uses the project’s characteristic solution and
cone estimate on finite trigonometric sums, then uniform convergence of the
initial data and absolute summability of the final series. It does not
differentiate the infinite series or require a smooth box boundary.

`Particles.H` is bosonic Fock space in the occupation basis over
\(\mathbb Z^3\). The dense domain `D` bounds particle count by some finite
\(N\) depending on the vector. Each sector admits arbitrary square-summable
wave packets, including infinite momentum support. The time action has phases
\(e^{-it\sum_k n_k\omega_k}\). `law`, `energy_coeff`, `lower_energy` and `gap`
give a strongly continuous unitary group, the diagonal generator on its
strong derivative domain, nonnegative energy, and a unit gap above the
stationary vacuum. Spatial translation phases are \(e^{id\cdot\sum_k n_k k}\).
`fixed`, `space_period` and `space_joint` identify the full invariant
subspace \(E\) with total momentum zero and inclusion \(J:E\to H\).
It includes all neutral spectator configurations.

## The local field

`field` is the norm limit on each domain vector of the smeared creation
plus annihilation sums, mapped into the \(N+1\) sector bound. In particular
\(\|\Phi(a)\psi\|^2\le(4N+2)\|\psi\|^2\sum|a_k|^2\). The adjoint and
commutator identities pass through pairings on the same domain.
`wave_local`, `space_move`, `time_move` prove locality and covariance of
\(\Phi(a_{t,x})\). Compression retains precisely the mode of momentum zero,
with creation coefficient \(\zeta_t=e^{it}/\sqrt2\).
`signal_form` gives \(i\sin(t-r)\langle u,v\rangle\) for the reduced
skew form. At \(\delta=|t-r|\), `Particles.exact_match` instantiates
`LocalForm.Match` with \(L=3/2\), both errors zero.
The reduced operator here acts on the dense neutral core.

`sharp_on_core` uses the local-form lower bound at times \(r,r+\delta\)
and the upper bound on either factor. `sharp_vacuum` gives, for every site,
every time and \(0<\delta\le1/(6\pi)\),
\[
 \frac{\sqrt{(2/\pi)/(2(6\pi)^3)}}{\delta}
 \ \le\ \|\Phi(a_{t,x})\Omega\|=\sqrt{S_\delta}
 \ \le\ \frac{C}{\delta}.
\]
Only positive resolutions are being compared. The proof gives no bounded
point-field limit.

## A bounded comparison with the precise form hypotheses

For every \(k\), \(V_k:E\to H\) inserts one quantum without the bosonic
square-root weight. These are isometries with mutually orthogonal ranges
of total momentum \(k\). Let \(U=J^\dagger V_0\), \(D=1-UU^\dagger\) and
\[
 M_t=\zeta_t U+\bar\zeta_t U^\dagger,\quad
 T_{t,x}=\sum_{k\ne0} a_{t,x}(k)V_k,\quad
 A_{t,x}=J M_t J^\dagger + T_{t,x}D J^\dagger + J D T_{t,x}^\dagger .
\]
The resolution index is implicit. The reduced meter is independent of it.
The defect \(D\) projects onto states with no zero-mode quantum, including
the vacuum. `Bounded.meter_comm`, `speed_comm`, `fast` prove
\([M_r,M_t]=i\sin(t-r)D\) and \([M_r,\dot M_r]=iD\) with norm one.
Both clocks evolve under the same positive-energy group restricted to
their respective spaces. `time_lift`, `space_lift`, `exact_reading`
give covariance and \(J^\dagger A_{t,x}J=M_t\).

The omitted zero mode in \(T\) supplies exactly the negative of the
reduced skew form on \(Dv,Dw\) outside the cone.
`action_form`, `compress_local`, `localOn` thus imply
\(J^\dagger[A_{r,x},A_{t,y}]J=0\), and
`LocalForm.LocalOn inc space meter action (3/2) 0 0 S v` for every
time set \(S\) and every \(v\in E\). `budget_all` uses
\(\|A_{t,x}\|\le(2+2C)/\delta\).
`ground_eq`, `vacuum_cost`, `op_cost` identify the vacuum vector output
exactly with the unbounded wave and give the two-sided cost.

There is a strict distinction between the two locality statements.
`not_local` proves that when \(\sin(t-r)\ne0\) and \(\delta\) is small
enough, even outside the cone the bounded commutator acting on \(JU\Omega\)
is a **nonzero vector**. Its neutral projection vanishes. The proof shows
that equality of the two operator products there would force the norm of
the nonzero-mode tail on the vacuum to be \(1/\sqrt2\), contradicting the
inverse-resolution lower bound.

## Further bounded, operator-local comparison on the vacuum (paper proof)

The next argument is separate from the Lean results. It gives exact
operator locality for bounded observables and the fixed-vacuum form test.
It does not assert exact operator compression to \(M_t\).

Put \(d=|t-r|>0\), choose a large fixed \(A\), take box radius \(R=Ad\le1\)
and set \(\lambda=cR\) with fixed small \(c>0\). In the next formulas the
coefficients and \(S\) use resolution \(R\). On the same Fock space use
\[
 B_{t,x}=e^{\lambda^2 S/2}\,\sin(\lambda\Phi(a_{t,x}))/\lambda .
\]
The Fock Weyl relation is used in the convention
\(\Phi(f)=a^*(f)+a(f)\), before the alternative factor in formula (41)
of [Dereziński, §6.1, Theorem 21](https://arxiv.org/pdf/math-ph/0511030#page=25).
The antisymmetric kernel computed above is the symplectic form. The two
Weyl groups therefore commute whenever the half-chord exceeds
\((A+1/2)d\). Thus \(B\) is bounded, self-adjoint, covariant, exactly
operator-local in this sense, and \(\|B\|\le e^{c^2 C^2/2}/(cR)\).

The vacuum expansion of \(e^{i\lambda\Phi(f)}\) has \(n\)-particle term
\(e^{-\lambda^2\|f\|^2/2}(i\lambda)^n f^{\otimes n}/\sqrt{n!}\).
This follows by differentiating the norm-convergent exponential vector
series in \(\lambda\) and applying the creation and annihilation formulas.
Taking the sine leaves odd sectors and the prefactor cancels the Gaussian.
The one-particle term alone gives the matching lower power for
\(\|B\Omega\|\). Projection to total momentum zero is independent of site.
For \(t-r=d>0\), the projected skew form divided by \(i\) is
\[
 \sum_{n\ {\rm odd}} \frac{2\lambda^{2n-2}}{n!}\,I_n,\qquad
 I_n=\sum_{\sum k_i=0}\Big(\prod_i m_{k_i}\Big)
                      \sin\!\Big(d\sum_i\omega_{k_i}\Big).
\]
For reversed times the sign reverses. The \(n=1\) term is exactly
\(\sin d\). We show the others together are nonnegative. Constants below
are independent of \(d,A,c\).

* Since \(\omega_k m_k=s_k/2\le1/2\), using
  \(|\sin u|\le |u|\) and eliminating in turn the index carrying the
  frequency gives \(|I_n|\le nd S^{n-1}/2\). The sum of the absolute
  contributions from \(n\ge5\) is at most
  \(d\sum_{j\ge4}(c^2 C^2)^j/j!=O(c^8d)\) for \(c\le1\).
* For \(I_3\) take \(p,q,-p-q\) with each component of \(p,q\) of magnitude
  at most \(1/(4R)\). There are at least a constant times \(R^{-6}\)
  pairs. All three frequencies are at most \(2/R\). The box coefficients
  have \(s_k\ge(2/\pi)^6\) there by the product sinc formula, obtained by
  integrating each interval, with the zero-frequency factor set to one.
  For \(A\ge4\) the sine argument is at most \(6/A\le\pi/2\).
  Using \(\sin u\ge 2u/\pi\), and retaining just one of the three
  frequencies in the numerator, each summand is at least a positive
  constant times \(dR^2\). Their total is at least \(c_0dR^{-4}\).
* On triples giving a negative sine, the frequency sum exceeds \(\pi/d\).
  Whichever index is eliminated in the first bound, its frequency is at
  most the sum of the two remaining ones by the triangle inequality.
  One of those two therefore exceeds \(\pi/(4d)\). Since
  \(\sum_{\omega_k>\pi/(4d)}m_k\le (2d/\pi)(\pi/R)^3\), the entire
  negative part of \(I_3\) is at most a constant times
  \(d S\,dR^{-3}=O(dR^{-4}/A)\).

Fix \(A\) large enough to retain half the cubic lower bound. The positive
cubic contribution is then at least \(c_0 c^4d/6\). Choose \(c\) small
enough that the higher terms cost less. This proves the exact one-sided
fit in `LocalForm.Match` for \(G=M\) on the vacuum, with both errors
zero and \(L=A+1/2\), uniformly at all sufficiently close unequal times.
In particular \(J^\dagger B_{t,x}J\Omega\) has the correct one-particle
part and a controlled extra skew contribution.

There is also vector convergence for this compressed vacuum.
The squared norm of its excess over \(M_t\Omega\) is the sum over odd
\(n\ge3\) of
\(\lambda^{2n-2}\sum_{\sum k_i=0}\prod m_{k_i}/n!\).
Dyadic counting below frequency \(1/R\) and the unweighted Parseval bound
above it give \(\sum m_k^{3/2}=O(R^{-3/2})\).
For a fixed sum of three indices, apply Hölder with exponents \(3,3,3\)
to \((m_p m_q)^{1/2}(m_q m_k)^{1/2}(m_k m_p)^{1/2}\).
Each pair of indices ranges freely, giving a triple convolution bound
\((\sum m_k^{3/2})^2\). Summing the other indices costs \(S^{n-3}\).
The squared excess is \(O(\lambda^4 R^{-3}e^{\lambda^2 S})=O(R)\).
Neither this convergence nor positivity of the cubic term follows merely
by taking a bounded function of the field before compression.

## Verification

The Lean 4.24.0 checks use the study verifier and a matching Mathlib build.
The additional import is `Mathlib.Analysis.Fourier.AddCircle`. Partial
Mathlib caches may also need `Mathlib.MeasureTheory.Group.FundamentalDomain`,
`Mathlib.MeasureTheory.Measure.Haar.Quotient` and
`Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic` from the same
revision. The explicit axiom checks on the audited results report only the
standard axioms of propositional extensionality, choice and quotient soundness.
