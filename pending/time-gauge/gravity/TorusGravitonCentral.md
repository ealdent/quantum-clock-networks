# A locality boundary for the gravitational meters

Import `TorusGravitonCentral`. All results below live in
`ADM.Quantum.Osgood.Pair.Central`. The Hilbert space is the physical
zero-total-momentum space `Sample.Hilbert`.

## The test algebra

`Supported S A` says that \(A\) commutes with every matched-pair matrix
unit `restricted i k l` at sites \(i\notin S\). A site comprises both
circular signs of one polarized wave. The five homogeneous shear modes
are unrestricted. `Local` allows any finite \(S\). `QuasiLocal` is the
operator-norm closure. These classes are closed under adjoints, finite
products, complex linear combinations and include the identity.

This definition is deliberately permissive. For example, outside the
selected sites the matched-pair units do not connect unequal occupations.
No converse identifying this commutant with strict tensor locality is used.
The following inclusions are proved.

* `Tensor.supported` covers the compression of any bounded full Fock
  operator whose occupation matrix is a finite-mode matrix times the
  identity on all other modes. The proof works even when the operator
  itself changes total momentum. `compress_supported` needs only commutation
  with the one-mode matrix units in both spectator signs.
* `supported_cylinder` covers the actual physical `cylinderOp` for every
  bounded measurable real translation-invariant finite-mode symbol.
* `built_restricted`, `Built.event` and `Built.jointEvent` handle the physical
  pair matrix units and finite detector effects. `Built S A` uses the double
  commutant of the selected pair units. Its use on the meter side of
  `Built.commutes` matters, since two arbitrary `Supported` operators on
  disjoint sets need not commute.

## Centrality

`reader_tail` and `phaseMeter_tail` give exact eventual commutation with
even moving tests supported off the corresponding bands. `Local.meters`
gives both identities for every fixed local test. The estimates use only
the lower bounds \(n\) and \(n^5\) on the frequencies in the two bands.

For every fixed quasi-local \(A\), `reader_central` and
`phaseMeter_central` give

\[
 \|[R_n,A]\|\longrightarrow0,\qquad \|[P_n,A]\|\longrightarrow0.
\]

`detector_central` is uniform over **all** resolutions and events of
`Joint.event`, including any deterministic decoding. The proof first
bounds effect norms by one from the quadratic form inequalities. Then
\(\|[D,A]\|\le2\|A-B\|\) for a contraction \(D\) commuting with \(B\).
The estimates also apply along `level h` by `level_limit`.

## Separating time and signed launch rate

`cross_bound` proves, for unit \(x,y\), a self-adjoint \(D\), and
\(A\) commuting with \(D\),

\[
 |a-b|\,|\langle x,Ay\rangle|
 \le\|A\|\bigl(\|(D-a)x\|+\|(D-b)y\|\bigr).
\]

`moving_off` permits moving uniformly bounded tests with exact eventual
commutation. `close_off` extends the conclusion for fixed tests to the
norm closure by approximating the matrix element *after* taking this
bound on each local test. This argument does not multiply the test
approximation error by the growing gain \(4n^5\). No convergence in
operator norm of the amplified commutator is asserted.

`Incoherent l x y` means \(\langle x_j,A y_j\rangle\to0\) for every
fixed quasi-local \(A\). Both applications allow any filter `l` and
`N` tending to infinity, including `level` as \(h\downarrow0\).
The vectors must be eventually unit. The norm residuals in the following
statements are assumptions about the input families.

* `time_off` uses residuals of `reader` at `Sample.signal t` and
  `Sample.signal u` for distinct elapsed log scales.
* `rate_off` uses residuals of `amplifier n • phaseMeter n` at
  `phaseSignal s c n t` and `phaseSignal s' d n t`. At the same nonzero
  elapsed scale and distinct signed launch rates, `rate_gap` proves a
  persistent signal gap using `drift_uniform`. It needs nonzero \(c,d\).
  No distinction of launch rates at the common initial time follows.

## Superpositions and unrestricted measurements

`Incoherent.weighted_mixture` allows varying complex amplitudes
\(p_j,q_j\) with \(|p_j|^2+|q_j|^2=1\). The normalized superposition
of \(p_j x_j+q_j y_j\) is eventually well-defined. For every fixed
quasi-local test, its expectation differs from the corresponding mixture
by a quantity tending to zero. The diagonal expectations may vary with
\(j\) and need no limit.

For the equal superposition, `Incoherent.unrestricted` gives a moving
rank-one projection onto the superposition, with probability one there
and an asymptotic advantage \(1/2\) over the equal mixture.

A stronger distinction holds if both branches escape every fixed
particle-number cutoff. `Incoherent.nonlocal_projection` constructs
**one fixed orthogonal projection** \(P\) and a strictly decreasing
\(h_n\to0^+\) along which

\[
 \langle \psi_n,P\psi_n\rangle -
 \tfrac12\bigl(\langle x_{h_n},Px_{h_n}\rangle+
                   \langle y_{h_n},Py_{h_n}\rangle\bigr) \to \tfrac12,
 \qquad
 \psi_n=\frac{x_{h_n}+y_{h_n}}{\|x_{h_n}+y_{h_n}\|}.
\]

The proof extracts simultaneous disjoint total-occupation shells for
the two branches, with truncation errors tending to zero. Projection
onto the closed span of the shell-truncated superpositions agrees on
each shell with its rank-one interference test. Stability of the gap
then gives the result for the original inputs. In particular the
projection lies outside `QuasiLocal`.

`state_nonlocal` supplies the escape premise from the existing matched
vacuum evolution for both times nonzero, given the above incoherence.
The projection depends on the two state families and the extracted
sequence. No uniform test over all \(h\), arbitrary unknown hypotheses,
or bounded detector resources is claimed.
