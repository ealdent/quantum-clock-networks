# Reconstructing the scale and signed rate from tensor modes

Consider a single time in the reduced Gaussian tensor model, with scale factor \(a>0\) and coefficient \(c\ne0\). The convention of [HJOrbit.lean](HJOrbit.lean) is \(H=-c/4\), so \(c<0\) means expansion and \(c>0\) contraction. For real frequencies \(k_j\to+\infty\) take the complex widths

\[
W_j=\frac{ca^3}{8}y_{D_j}\!\left(\frac{4k_j}{|c|a}\right),
\qquad p=\operatorname{sgn}(c)i,\qquad
\rho_p(d)=\frac{|d-p|}{|d+p|}.
\]

In Lean the two conditions \(p^2=-1\) and \(c\,\mathrm{Im}\,p>0\) specify \(p\). The samples may be discrete, and the cubic datum \(D_j\) may vary with the sample.

## What the variance measures

If \(D_j\to p\), then [HJWidthScale.lean](HJWidthScale.lean) proves

\[
\frac{W_j}{k_j}\longrightarrow \frac{i a^2}{2},\qquad
k_j\,\frac{1}{2\,\mathrm{Im}\,W_j}\longrightarrow \frac{1}{a^2}.
\]

These are `width_leading` and `variance_leading`. In the normalized oscillator Gaussian, the second expression is the frequency times the position variance. Both limits are independent of the sign and magnitude of \(c\). The leading variance suffices to recover \(a\).

## What the phase adds under faster decay

Assume \(c\,\mathrm{Im}\,D_j>0\) eventually and \(k_j\rho_p(D_j)\to0\). This stronger ultraviolet condition already implies \(D_j\to p\). In [HJWidthSigned.lean](HJWidthSigned.lean), `width_subleading`, `width_real_limit` and `width_mixed_limit` prove

\[
W_j-\frac{i a^2 k_j}{2}\longrightarrow \frac{ca^3}{8},
\qquad \mathrm{Re}\,W_j\longrightarrow \frac{ca^3}{8},
\qquad k_j\,\frac{\mathrm{Re}\,W_j}{2\,\mathrm{Im}\,W_j}
\longrightarrow \frac{ca}{8}.
\]

The real part is the quadratic phase coefficient for a wave proportional to \(\exp(iW_j x^2/2)\). It drops out of the position density. Recovering this information requires the full complex width or equivalent phase-sensitive data. In particular these signed estimates do not follow from the leading variance.

[HJWidthRecovery.lean](HJWidthRecovery.lean) supplies estimators using only \(k_j,W_j\),

\[
\widehat a_j=\sqrt{2\,\mathrm{Im}\,W_j/k_j},\qquad
\widehat c_j=8\,\mathrm{Re}\,W_j/\widehat a_j^3.
\]

`readScale_limit` needs only \(D_j\to p\). Under the faster decay assumption, `joint_limit` proves \((\widehat a_j,\widehat c_j)\to(a,c)\). Thus the signed Hubble parameter in this convention is recovered as \(-\widehat c_j/4\) in the limit. `widths_identify` compares any two admissible families with fast decay at their respective roots. Eventual equality of complex widths along the same nontrivial sample filter forces equality of both parameters, even if their signs and scale factors were unknown initially.

These are conditional asymptotic statements in the reduced model. A general \(O(1/k)\) reflection bound allows exact equal-time imitation at a different rate. The proofs do not derive the faster decay from gravity, bound finite-frequency measurement errors, or establish a global field-space state.
