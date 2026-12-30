# Sharp limits and the directional cost of a clock displacement

The conventions and hypotheses are those of [GRAV-LIMITS](GRAV-LIMITS.md). Both priors are the positive exponential law. Fix the interaction and a critical reference in the stationary construction. Write \(S_w b\) for the scalar cylinder at gravitational parameter \(w\), \(\Omega\) for the joint polynomial, and \(J\) for its physical Hilbert embedding. The convergence requirement uses *every* original representative.

## Bounded cost

The following three conditions are equivalent for a prescribed action \(V\) on joint polynomials and a real number \(B\).

1. There is a weakly convergent incoming net, with cost \(\le B\) cofinally.
2. There is one sequence of empirical polynomial insertions converging strongly on every representative, with cost \(\le B\) at every step.
3. For all polynomials \(p\),
   \[
   (Vp)(t)(w)=g(t)(w)\,p(t,w),\qquad g=V1,\qquad \|g\|^2\le B.
   \]
   The equality holds for almost every \(t\) and then almost every \(w\).

The typed statement \(V:\mathbb C[T,\theta]\to\mathcal H\) requires precisely that all these products lie in the physical space. No bounded multiplier or operator norm is assumed. Every such multiplier has one sequence of empirical sizes \(n_i>i\) whose costs converge to \(\|V1\|^2\) **from below or at equality**. Any lower cap is eventually exceeded by every convergent weak net, by testing the seed.

In Lean, use `Incoming.cap`, `Incoming.lower`, `Diagonal.capped`, `capped_iff` in the namespace `ADM.Quantum.GravJoint.Local`. The one-variable density argument in [GravInsertionShield](GravInsertionShield.lean) applies a unitary dilation by a factor of three to the ideal \((1+T)^m\mathbb C[T]\). This produces a bounded nowhere-zero exponential times a polynomial weight. Dilation permutes the polynomial arguments bijectively, so density follows by orthogonality. Tensor totality then gives density for the product of the two weights. To approximate all products at once, approximate \(D_i g\) by \(J(D_i p_i)\) with error tending to zero for \(D_i=(1+T)^i(1+\theta)^i\). Every fixed polynomial is eventually dominated by a fixed multiple of \(D_i\). The empirical sampling size can then be chosen from the approximant alone by the squared error bound in [GravInsertionMultiplier](GravInsertionMultiplier.lean). Scalar rescaling tending to one enforces the exact cap. The zero-cost case uses zero insertions.

## No cost cap

`strong_classification` and `weak_classification` in [GravInsertionClassification](GravInsertionClassification.lean) say that the possible limits of nets are exactly complex-linear actions obeying
\[
 V(\theta p)(t)(w)=w(Vp)(t)(w).
\]
Equivalently, the columns \(V(T^j)\) can depend arbitrarily on both variables, with all gravitational powers square integrable. The graph condition retains its full unbounded-multiplier meaning. The weighted approximation above in the gravitational coordinate approximates each column and all its gravitational powers. For a polynomial column, extraction of the \(T^j\) coefficient is already in the strong closure by the scalar insertion construction, moving powers of \(\theta\) to the input. Finite sums and pointwise limits give the result. The indexed family in this proof is a nontrivial filter on the original test space obtained by pulling back the product topology.

## A directional obstruction even without a cost cap

Fix any smooth unit scalar smearing \(f\), let \(D_f\) differentiate the cylinder in that direction, and let \(L_k=F_f^{2k}/(2k-1)!!\), with \(L_0=1\). Derivatives here act **before** the quotient. For scalar Gaussian polynomial expectation \(W\), set \(R_k=W(L_k b)\), \((\Delta R)_k=R_{k+1}-T R_k\). Gaussian integration by parts gives the exact identity
\[
 (2m-1)!!\,(\Delta^m R)_0=T^{2m} W(D_f^{2m} b).
\]
This identity is proved in `HalfFock.Insertion.jet_identity`. A sufficiently high vanishing directional derivative kills the entire difference row. Multiplying each difference by the same bounded, nonzero weight \(h(T)\) with \(Th(T)\) bounded allows passage through weak limits. The statements `Incoming.stopped` and `Incoming.dilation_degree` give a finite-order recurrence whenever one directional degree is bounded cofinally. A nontrivial corrected dilation violates it in every smooth unit direction.

The stronger `finite_jet_price` and `Incoming.dilation_derivative` in [GravInsertionPrice](GravInsertionPrice.lean) show that for each \(m\ge1\), weak convergence to the corrected dilation \(U_s\), \(s\ne0\), on just the \(m+1\) representatives \(L_0,\ldots,L_m\) forces
\[
  \big\|J W(D_f^{2m} S_{\bullet} b_i)\big\|\longrightarrow\infty .
\]
Here \(JW\) means the joint packet obtained by polynomial evaluation in \(w\) after the scalar expectation. This conclusion still applies when the incoming family is a net and the derivative cost is probed in only one direction.

To see the mechanism, put \(\lambda=e^{3s/2}\). The weighted difference signal after multiplication by the double factorial converges weakly to
\[
 (2m-1)!!\, h(T)^m(\lambda-1)^m T^m\, U_s J1.
\]
An insertion produces \(h(T)^m T^{2m}\) times the derivative packet. The missing \(T^m\) makes a bounded derivative norm impossible near zero variance. For a proof without dividing an unbounded operator through a limit, use the bounded map
\[
 Z_b=b^{-(2m+1)}h(T)^{2m}\operatorname{scale}(2\log b),\qquad b>0.
\]
The norm of the transformed insertion signal is at most \(b^{2m-1}\) times the derivative packet norm. A cofinal bound would imply that the transformed target tends to zero in norm as \(b\downarrow0\). Its explicit fiber formula instead converges pointwise to a nonzero vector at every positive variance, contradicting almost-everywhere convergence of a subsequence. This test uses only a norm on an averaged derivative, distinct from the original incoming cost.

[GravInsertionWords](GravInsertionWords.lean) supplies the unique surface profile for any finite word combination, so the same statements apply to their effective insertions. All realizations here are required to respect the physical identification only in the limit. These results do not provide a generator chosen by the constraints, a laboratory cost model, or a physical time flow.
