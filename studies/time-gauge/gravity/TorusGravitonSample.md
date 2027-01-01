# A single-copy reading from a graviton clock

The Lean namespace is `ADM.Quantum.Osgood.Pair.Sample`. Import
`TorusGravitonSample` for `clock` and `TorusGravitonSampleFixed` for the
window-independent decoder and a converse.

## Inputs

On the translation-neutral Hilbert space let \(K_h\) be a self-adjoint
contraction for each \(h>0\), independent of the unknown time. Let
\(x=\psi_h(t)\) have unit norm, and assume
\[
 r_h(t)=\|K_hx-y(t)x\|\longrightarrow0,\qquad y(t)=-\tanh t,
\]
uniformly on \(|t|\le T\). These are the hypotheses of `Prepared`. The
application must supply the operator, dynamics and residual estimate.
Small error in the mean of \(K_h\) alone would be insufficient.

## Measurement and exact noise

Set \(P=(1+K_h)/2\), \(Q=(1-K_h)/2\). At integer resolution \(n>0\),
one physical system is measured once with \(n+1\) effects
\[
 E_k={n\choose k}P^kQ^{n-k},\qquad 0\le k\le n.
\]
`povm` proves self-adjointness, positivity and sum equal to the identity.
For positivity, \(P,Q,PQ\) are positive by contractivity and
\(4PQ=1-K_h^2\). Commutativity then lets each pair of equal factors
be removed by evaluating the remaining quadratic form on a transformed
vector. `complex_born` identifies the probability with
\(\langle x,E_kx\rangle\). The binomial coefficients describe effects
on this one Hilbert space. No independent preparations enter the proof.

For the outcome \(Y=2k/n-1\), `raw_mean` and `loss_eq` give
\[
 \mathbb E Y=\langle x,K_hx\rangle,\qquad
 \mathbb E(Y-y)^2=\|(K_h-y)x\|^2+\frac{1-\|K_hx\|^2}{n}
\]
for every real target \(y\). The second identity follows from exact first
and second factorial moments. Taking \(y=\mathbb E Y\) gives the variance.

## Calibration

`decode T` clips the observed value to the image of \([-T,T]\) and
inverts \(-\tanh\). Its error at time \(t\) is at most
\(\cosh^2(T)|Y-y(t)|\). Thus `risk_bound` and `failure_bound` give
\[
 \varepsilon^2\Pr(|\hat t-t|\ge\varepsilon)
 \le \mathbb E(\hat t-t)^2
 \le \cosh^4(T)\big(r_h(t)^2+1/n\big).
\]
`clock` uses \(n=1+\lfloor 1/h\rfloor\), so \(1/n\le h\).
`Reads.failure_uniform` proves uniform convergence of the one-copy
failure probability to zero at every fixed positive tolerance.
`Prepared.failure_uniform` accepts any divergent resolution schedule.

`Prepared.fixed` uses the same effects with a decoder that requires no
time window. It inverts the signal on its range and returns zero on
saturated endpoints. For this decoder the probability bound holds
with \(\min(\varepsilon,1)^2\) on the left and \(\cosh^4(T+1)\)
on the right (`fixed_bound`). Only the proof uses the larger window.
All these convergence statements are local uniformity in time.

`time_overlap` also gives
\[
 |t-s|\,|\langle\psi_h(s),\psi_h(t)\rangle|
 \le \cosh^2(T)\big(r_h(s)+r_h(t)\big).
\]
This yields orthogonality in the limit, uniformly for pairs separated by
any fixed positive gap.

## Limits

`certain_failure` shows that any measurement with \(m\) outcomes and a
deterministic decoder has failure probability one at some time in
\([-T,T]\) if \(m\varepsilon\le T\). Two of the \(m+1\) grid times at
spacing \(2\varepsilon\) would otherwise share a reading strictly closer
than \(\varepsilon\) to both. The growing alphabet is essential for
arbitrarily accurate single-copy readout. The specific choice of
resolution is sufficient and carries no optimality claim.

This constructs a mathematical POVM on the reduced space. It supplies
neither a laboratory implementation nor a prescription for repeated
measurements on the disturbed state. The evolution and calibration are
inputs. A preferred time from the constraints remains open.
