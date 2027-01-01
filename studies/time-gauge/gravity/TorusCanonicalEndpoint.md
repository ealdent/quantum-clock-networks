# Disjointness at arbitrary distinct endpoints

Import `TorusCanonicalEndpoint`. The public namespace is
`ADM.Quantum.Osgood.Quadratic.Canonical.Endpoint`.

For a chart window `w` and distinct readings \(p,q\), `disjoint` proves
that a bounded operator \(R\) on the full charge-zero Hilbert space
satisfying \(R P=\mathrm{closedDynamics}(w,p,q)(P)R\) for every completed
local instrument \(P\) must vanish. `disjoint_reverse` covers the reverse
direction. Hence `no_unitary` rules out any unitary implementation there.
`closed_price` strengthens this to \(\|R\|\le\epsilon\) under intertwining
error at most \(\epsilon\) on the unit ball. The candidate may lie outside
the instrument algebra.

## Endpoint coefficient and bounded probes

For \(\Delta=\mathrm{waveAngle}(k,t)-\mathrm{waveAngle}(k,r)\),
`transfer_re` proves

\[
 \Re\,\mathrm{transferB}(k,r,t)
 =-\sinh(t-r)\cos\Delta+\frac{e^t+e^r}{2k}\sin\Delta .
\]

This follows by taking the alternating determinant of the two endpoint
rows after removing the common launch shear. For \(|t-r|\ge\delta>0\)
and \(|r|,|t|\le a\), put \(b=\sinh(\delta)/4\). Once
\(|k|\ge e^a/b\), `transfer_double` gives modulus at least \(b\) at
\(k\) or \(2k\), since one cosine has modulus at least \(1/2\).
This includes opposite endpoint times.

The deterministic `band n` uses positive axial frequencies \(n+1\)
through \(2n\) and their doubles. `exact_product` derives the probability
of joint vacancy on any active subset \(S\),

\[
 \prod_{i\in S}\bigl(1+|\mathrm{transferB}(\mathrm{gain}_i,r,t)|^2\bigr)^{-1}.
\]

The inverse transformation is applied to the evolved vacuum on the
invariant total-number domain. The two annihilator equations give the
factorization via `Escape.Equations.vacancy`. Only the resulting bounded
neutral projections enter the disjointness argument. The probability on
the band is at most \((1+b^2)^{-n}\) for all sufficiently large \(n\),
uniformly over separated endpoints. `uniform` transfers this decay to
strong convergence of the evolved projections to zero on compact sets of
incoming vectors. The original projections converge strongly to identity.
Thus `defect` shows that the difference of the two intertwining terms
converges strongly to \(R\).

## Actual nonlinear evolution

`weak` applies `TwoPoint.local_limit` to one sufficiently remote fixed band,
chosen before taking \(\hbar\downarrow0\). Matrix elements of the actual
nonlinear evolution between the two readings tend to zero uniformly on
compact sets of incoming and test vectors, all matched frames and all
endpoints separated by \(\delta\). `compact_zero` allows any compact output
operator. `separation` gives

\[
 \|y-z U_\hbar(r,t)x\|^2\longrightarrow\|x\|^2+\|y\|^2
 \qquad (|z|=1)
\]

with the same uniformity. Every finite-Planck evolution remains unitary.
No conclusion is drawn here for endpoint gaps tending to zero or for
families of incoming or target vectors escaping all compact sets.
