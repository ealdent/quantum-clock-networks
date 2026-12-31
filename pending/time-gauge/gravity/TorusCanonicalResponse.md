# One series of finite preparations for a continuum of readings

A calibrated comparison has a physical cost. Even at the reference
reading the required symplectic shear extends to arbitrarily high
frequencies. A single unitary on the original Fock space cannot perform
that change of variables on every mode. The question here is which
experiments survive when both the number of modes and the preparation
change with \(\hbar\).

Use the vacuum chart, the fixed positive shear widths and the matched
wave widths of [the installation theorem](TorusCanonicalInstall.md).
Write \(X_t^h\) for the regulated nonlinear clock at log-scale offset
\(t\), and \(D_A(t)\) for the phase-continuous calibration on the finite
set \(A\) of wave sites. All the following operators act on the
translation-neutral Hilbert space. The actual two-reading map is

\[
 W^h_{rt,A}=D_A(t)^* X_t^h (X_r^h)^* D_A(r).
\]

It includes physical preparation at \(r\) and decoding at \(t\).
The comparison \(V^h_{rt,A}\) replaces the middle evolution by the
quadratic dynamics on \(A\) with regulated spectators. For every
bounded instrument supported on \(A\), `comparison_local` gives the
exact cancellation
\[
 (V^h_{rt,A})^* P V^h_{rt,A}=U_{rt}^* P U_{rt},
 \qquad
 U_{rt}=\mathrm{light}(t)\mathrm{light}(r)^* .
\]
Spectator evolution still acts on vectors. This proof never drops it
from a state-vector distance.

## Two different uniformities

`scale_exists` picks finite \(S(h)\) eventually containing each fixed
finite set as \(h\downarrow0\). The choice works for **all** compact
input sets, both readings in the chart window and all matched frames.


* `Fits.uniform_limit` gives convergence of
  \((W^h)^* P W^h x\) to \(U_{rt}^* P U_{rt} x\) in vector norm,
  uniformly for \(P\) in any norm-compact subset of the completed
  instrument algebra. First approximate that set by a finite net of
  local instruments. The ideal output for each such instrument on the
  compact input set is again compact.
* `Fits.unit_ball` allows **every** contraction supported on \(S(h)\),
  including an arbitrary \(h\)-dependent one. The conclusion is
  convergence of matrix elements, uniformly on compact sets of bras
  and kets. This uses the mismatch on the bra and the ket only. Those
  contractions can take a fixed input into a noncompact set.

The proof diagonalizes on a countable dense set of inputs. The
difference of two isometries has Lipschitz constant at most two.
A finite net then gives the assertion on every compact set. No growth
rate, monotonicity, operator-norm limit or convergence of the bare
calibration unitaries follows. See [endpoint disjointness](TorusCanonicalEndpoint.md)
for the obstruction affecting the uncalibrated dynamics.

## The preparation itself may escape

[Neutral encoding](TorusCanonicalEncode.md) moves weight to ever higher
momenta. Applying a fixed-compact-set result directly to those states
would leave a gap. `tracks_exists` repeats the diagonal argument on the
**source** of a prescribed sequence of isometries \(J_n\), testing the
mismatch at \(J_n x\) at level \(n\). For any finite real cost function
\(b(n)\), the level \(N(h)\to\infty\) can also satisfy
\(h b(N(h))\to0\). The proof slows the growth of the level. A physical
energy estimate would additionally require a bound on the energy of
the states by the chosen cost.


In `Layout` the level \(n\) specifies a finite list of occupations,
the reserve size \(n\), and a finite set of sites containing the
encoded list, including its compensating quanta. Both lists exhaust
their respective countable index sets. `runs_exist` produces one
schedule independent of the bounded operators to be read. For an
operation \(P\), reference vector \(y\) and input \(x\),
`abstract_gap` uses
\[
 \|W^* P W x-y\|\le \|V^* P V x-y\|+
 \|P\|\,\|(W-V)x\|+\|(W-V)y\|.
\]
Take \(x=J_n x_0\) and \(y=J_n y_0\) with \(y_0\) the free target.
[Free propagation](TorusCanonicalRadiation.md) bounds the first term.
The other two come from the same schedule on two compact sets in the
source. `Runs.readout_limit` allows any uniformly bounded, strongly
continuous compact family of operations, with the tolerance uniform
in that family, \(r,t\), matched frames and compact input sets fixed
before the limit. [The phase convention](TorusCanonicalConvention.md)
specifies how to express a geometrically defined field in this basis.

The endpoint calibration depends on the readings. A different
[stationary protocol](TorusCanonicalStationary.md) builds the time
dependence into a physical pointer and fixed detector instead.
