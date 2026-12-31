# Superpositions resolved by one measurement

Use `ADM.Slice.Branch` and import `SliceBranchBorn` for the event estimates or `SliceBranchBornVariation` for the full outcome law. The objects `Sample.ev`, `Sample.event` and `Sample.prob` refer to the existing binomial POVM on the neutral Hilbert space. The estimates apply separately at every choice of resolution, detector, states and coefficients.

## A separating event

Take unit vectors \(x,y\), complex coefficients with \(|\alpha|^2+|\beta|^2=1\), and \(z=\alpha x+\beta y\). Suppose a self-adjoint effect \(0\le A\le1\) accepts \(x\) with probability at least \(1-\varepsilon\), and \(y\) with probability at most \(\varepsilon\). Write \(p_A(v)=\operatorname{Re}\langle v,Av\rangle\) and \(\widehat z=z/\|z\|\). Then `separated` and `sample_tight` prove
\[
 \big|\|z\|^2-1\big|\le2\sqrt\varepsilon,\qquad
 |p_A(z)-|\alpha|^2|,\quad |p_A(\widehat z)-|\alpha|^2|
 \le \varepsilon+\sqrt\varepsilon .
\]
`normalized` is total and sends zero to zero. For \(\varepsilon\le1/16\), `normalized_ready` proves \(\|z\|^2\ge1/2\) and \(\|\widehat z\|=1\). No assumption on branch orthogonality or relative phase is needed.

The two off-diagonal entries for \(A,1-A\) have modulus at most \(\sqrt\varepsilon\) by \(A^2\le A\) and Cauchy–Schwarz. Their sum controls the overlap. The normalized interference estimate avoids a denominator. If \(p=p_A(\widehat z)\), \(\mu_A=|\alpha|^2p_A(x)+|\beta|^2p_A(y)\) and \(d_A=p_A(z)-\mu_A\), then \(p-\mu_A=(1-p)d_A-pd_{1-A}\). This preserves the constant after normalization.

## Failure and the full outcome distribution

* `sample_both` gives \(p_F(z)\le2\varepsilon\) for any common failure event with \(p_F(x),p_F(y)\le\varepsilon\), by positivity and the parallelogram identity. `sample_both_normalized` gives \(4\varepsilon\) when \(\|z\|^2\ge1/2\).
* `sample_sub` bounds the off-diagonal entry of any subevent of the separator by \(\sqrt\varepsilon\). Splitting any other event into its intersection and difference with the separator gives `sample_cross` and `sample_mix`. The latter bounds its normalized probability error relative to the weighted classical mixture by \(2\sqrt\varepsilon\).
* `sample_variation` bounds the sum of absolute outcome-law differences by \(4\sqrt\varepsilon\), equivalently total variation at most \(2\sqrt\varepsilon\) for a unit normalized state. `sample_statistic` gives an expectation error at most \(4B\sqrt\varepsilon\) for any real statistic bounded in absolute value by \(B\).

The uniform mixture conclusion concerns all events of the same POVM. It does not assert loss of interference for unrelated measurements. Separation must come from the dynamics and calibration in the application.
