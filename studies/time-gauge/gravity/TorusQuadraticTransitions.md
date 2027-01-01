# What survives if we read only some gravitational waves?

A vanishing overlap with a proposed state of the entire universe does
not decide what a bounded apparatus can detect. The question here is
whether the apparatus can distinguish two evolutions by measuring a
specified set of gravitational modes. Import `TorusQuadraticTransitions`
and open `ADM.Quantum.Osgood.Quadratic`.

Fix a matched frame on the nonlinear vacuum chart, a shear width, and a
clock window \(|t|\le a\). Use \(X_t\) for its full nonlinear propagator,
\(V_t\) for the [clipped quadratic evolution](TorusQuadraticBridge.md),
and \(L_{A,t}\) for `localU`. The last one uses only wave pairs in the
finite set \(A\), with their actual clips. All three act on the joint
translation-neutral subspace. No tensor factorization of this subspace
is assumed.

A bounded physical operation \(P\) is `Supported A` when it has an
ambient bounded extension commuting with every occupation matrix unit
outside \(A\), including the shear slots. This includes the
[transition operators and projectors](TorusQuadraticLetters.md).
Dependence on the full neutral sector alone would not imply this
condition. Support here refers to Fourier modes. Even a single one of
them extends across the entire spatial torus.

## A passive apparatus

For every such \(P\) the following equality is exact, at each positive
\(h\) (`forget`).
\[
 V_t^*P V_t=L_{A,t}^*P L_{A,t}.
\]
The [disjoint generators](TorusQuadraticSplit.md) commute at **different**
times, so the product rule and uniqueness of Schrödinger evolution
factor \(V_t\) into a spectator unitary and \(L_{A,t}\).
The spectator commutes with \(P\). Its action on the state can be
large. No overlap with the spectator vacuum needs to be estimated.

For unit-ball vectors \(x,y\) of at most \(N\) particles and any such
contraction \(P\), `passive_error` and `particle_rate` give
\[
 \big|\langle X_t x,P X_t y\rangle-
       \langle L_{A,t}x,P L_{A,t}y\rangle\big|
 \le 2\{C h [\ell(\ell^3+N)]^{19}\}^{1/36},\qquad
 \ell=-2\log h\ge1 .
\]
For \(x=y\) and an effect this bounds the change in detection probability.
It also applies to the effect of any event in a supported POVM, so no
outcome-count factor is needed. The estimate is uniform in the choice
and size of \(A\), the apparatus, the occupied frequencies, and the time.
`experiment` states convergence when the expression in braces tends
to zero. The particle bound can then grow with decreasing \(h\).

## Several readings

Define \(D_t(P)=X_t^*P X_t\) and \(d_t(P)=L_{A,t}^*P L_{A,t}\).
If \(y\) is a comparison target, `transfer_finite` proves
\[
 \|D_t(P)x-y\|\le\|d_t(P)x-y\|+
                    \|(X_t-V_t)x\|+\|(X_t-V_t)y\|.
\]
Only the input and target occur on the right. In `successive`, choose
a comparison sequence \(y_0,\ldots,y_n\) in the particle ceiling.
Then the final error of a chain of contractions is bounded by its
initial error plus the sum of the discrepancies
\(\|d_{t_j}(P_j)y_j-y_{j+1}\|\) and \(n\) times the two-vector tolerance.
The actual intermediate states may occupy arbitrarily many modes.
This is a bound on ordered products. It gives no rule for state update
unless a measurement operation is specified.

## A separate, time-dependent calibration

If the apparatus can be set at a known clock reading, `adapt` uses
\(L_{A,t} P L_{A,t}^*\). This operation remains supported on \(A\)
(`ambient_eq` and `adapt_supported`), preserves the contraction bound,
and has exactly the conjugated matrix elements (`adapt_form`).
`transition` shows that the nonlinear pullback of the adapted
matrix unit sends the physical \(\nu\)-ket to the physical \(\mu\)-ket
up to a vanishing norm error, uniformly for any two neutral wave
occupations below a fixed particle ceiling, with no frequency bound.
The diagonal case gives an adapted projection.

This calibration requires \(t\) as input and cannot establish that a
single apparatus reads an unknown clock time. It shows what processing
of just the observed modes suffices to recover a known target. The
passive estimate above uses the same apparatus in both evolutions and
is independent of this calibration. Neither assertion replaces the
finite clipped Hamiltonian by the free Weyl Hamiltonian, restores
spacetime locality at positive \(h\), or treats arbitrary background
geometries.
