# Hilbert space of normalized occupation coefficients

Import `SplitRealization`. In `ADM.SplitWick.Realization`, for arbitrary mode indices \(\beta\) and components \(\kappa\), the geometric Hilbert space is

\[
 H(\beta,\kappa)=\ell^2\!\left((\beta\times\kappa)\to_0\mathbb N,\mathbb C\right).
\]

An occupation vector \(n\) assigns nonnegative multiplicities to the modes, with only finitely many nonzero values. Its [factorial weight](SplitWickGram.lean) is \(w(n)=\prod_a n(a)!\). The [embedding](SplitRealization.lean) \(J\) acts by

\[
 (Jp)(n)=\sqrt{w(n)}\,[X^n]p.
\]

The theorem `J_inner` identifies the ordinary square-summable inner product with the polynomial Gram form. The strict positivity of every weight gives `J_injective`. The polynomial \(zX^n/\sqrt{w(n)}\) maps to the single coordinate of amplitude \(z\) at \(n\). Finite sums of these coordinates approximate every vector in norm, which proves `J_dense` without a countability assumption on the modes.

The theorem `realizes β κ` supplies [Recovery.Realizes](SplitRecoveryMoments.lean) for `J β κ`. The target has a complete complex inner-product space instance. This fixes the geometric state space and polynomial embedding independently of the cutoff dynamics. Existence of self-adjoint generators or unitary groups requires a separate argument.
