# Instantaneous calibration is singular even at launch

Import `TorusCanonicalSingular`. Statements live in
`ADM.Quantum.Osgood.Quadratic.Canonical.Escape`.

Write \(k_i=(-4/c)e^{-s}\,\mathrm{siteFreq}(i)\), with \(c\ne0\). Let
\(P_S=\mathrm{Singular.clear}(S)\) test the joint vacuum of both traveling
directions of every site in a finite set \(S\), retaining all spectators.
This operator is a bounded neutral letter, as proved by `probe_letter`
for the wedges used below. For any calibrated unitary \(U\) active on a
superset of \(S\), with physical restriction \(W\), `exact_vacuum` gives

\[
 \langle 0,W^*P_SW0\rangle
 = \prod_{i\in S} \left(1+\sinh^2 t + \frac{1}{4 k_i^2}\right)^{-1}.
\]

Lean states the real part and writes the hyperbolic sine using exponentials.
At launch the single-site excitation probability is exactly
\(1/(1+4k_i^2)\) by `single_launch`.

## Proof and size of the effect

The two inverse annihilation equations at each active pair give the
coefficient relation \(a y_{\mu+LR}+b y_\mu=0\). Adding the equations
cancels the occupation-dependent square roots. A coefficient with only
one direction present vanishes. Summing over all spectators and using
\(|a|^2-|b|^2=1\) proves `Equations.vacancy` and `exact_product` without
statistical independence. The latter allows arbitrary regular neutral
input empty on \(S\).

The weaker inequality \(p(\mu+LR)\ge p(\mu)/(1+4k_i^2)\) for each
spectator occupation \(\mu\) missing both directions already suffices.
`product_bound` sums disjoint insertions. `no_mass` excludes any nonzero
summable nonnegative law obeying this condition outside a fixed finite
exceptional set. `no_prepared` requires no number domain. `no_global`
excludes a single admissible full-space implementation of the rows,
even with site-dependent times.

Take \(S_n=\mathrm{Pair.wedge}(n)\). Its \(n^{12}\) sites have frequencies
between \(n^5\) and \(4n^5\). For
\(C=1+64((-4/c)e^{-s})^2\), `vacuum_bound` gives vacancy probability at
most \(e^{-n^2/(2C)}\), uniformly in time. On every fixed neutral vector
\(v\), `estimate` bounds the norm of the output of the calibrated vacancy
projection by

\[
  \|v-P_{S_n}v\| + e^{-n^2/(4C)}\|v\|.
\]

Both terms vanish. `weak_escape` also gives weak convergence of the
calibrated physical vectors to zero on the net of all finite active sets.
These statements tolerate arbitrary phase choices.

## Operational conclusion

`action_probe` and `closed_probe` identify the tests with the actual
`geometry s c t` action and its norm completion. Their original readings
converge strongly to the identity, their calibrated readings strongly to
zero. `central` proves eventual commutation with every fixed local
instrument. `letter_disjoint`, `disjoint`, `disjoint_reverse` and
`closed_disjoint` exclude any nonzero bounded intertwiner.
`intertwiner_price` bounds its norm by any eventual uniform error budget on
the wedge tests alone.

`separates` gives an expectation gap tending to one for arbitrary normalized
Fock ensembles, represented by vector families with squared norms summing to
one. `no_normal`, `no_vacuum` and `no_vector` express the obstruction on
all local instruments. `no_diagonal_part` even excludes a nonzero ordinary
occupation measure dominated on the tested events. The finite calibrations
and the abstract algebra automorphism remain available. Nothing here
asserts failure of finite-window simulation or a loss of the calibration
law at fixed cutoff.
