# One ideal field sample and the variance coefficient

Take one sequence of simultaneous real mode amplitudes \(y_n\), indexed by
\(n=0,1,\ldots\) with physical mode number \(k=n+1\). The model in
HJSampleProduct.lean draws independent \(\xi_n\sim\mathcal N(0,1)\) and sets
\(y_n=\sigma_n\xi_n\). The sequence law is a countable product of centered
Gaussians of variances \(\sigma_n^2\), including a point mass when a scale
vanishes. Independence is an assumption of the field model. Individual
Gaussian densities by themselves do not imply it.

## What the field identifies

Suppose \((n+1)\sigma_n^2\to L\). The statistic uses only the observed modes,

\[
 T_N(y)=\frac{1}{N}\sum_{n=0}^{N-1}(n+1)y_n^2 .
\]

In ADM.Quantum.HJ.Sample, HJSampleLaw.lean proves that \(T_N\to L\) almost
surely under the law of the observations (recover). A single measurable
function, estimate, is the limsup of these averages. Its distribution is
exactly \(\delta_L\) (estimate_law). Only paths along which the mean converges
are needed for this conclusion. The full-measure events of convergence to
different limits are measurable and disjoint, so the corresponding sequence
laws are mutually singular (singular).

HJSampleStrong.lean computes the integrability and expectation of
\(\xi_n^2\) from the Gaussian second moment. Mathlib's strong law for
pairwise independent variables then gives a probability-one set on which
\(N^{-1}\sum_{n<N}\xi_n^2\to1\). HJSampleCesaro.lean bounds the tail
multipliers \((n+1)\sigma_n^2\) above and below by constants arbitrarily
close to \(L\). Each finite prefix contributes a fixed correction divided
by \(N\). The comparison is deterministic and needs no pointwise bound on
the noise. Consequently the very same noise set works for every admissible
scale, as formalized in all_scales_ae and noise_all_scales.

## Why finite measurements are different

If two models have the same pattern of zero variances on a finite set of
modes, their marginals there have the same null sets (marginal_ac in both
directions). This follows by decomposing a finite product one coordinate
at a time. Every nondegenerate Gaussian has the same null sets as Lebesgue
measure, and common degenerate coordinates have the same point mass.

Thus even an arbitrary function of those finitely many amplitudes cannot
have two distinct almost sure answers (finite_exact). HJSampleFinite.lean
also treats acceptance defined by any countable union of measurable tests
of finite subsets. If the zero patterns agree everywhere, such an
acceptance event has probability zero in one model exactly when it does
in the other (detected_null in both directions). This covers a decision
that can certify acceptance after a variable finite number of readings.
It permits statistical discrimination with nonzero error.

The ideal limit identifies \(L\). Identifying a clock parameter also
requires that its map to \(L\) be injective on the allowed parameter range.
The result supplies neither a convergence rate nor a proof of independence
or exact measurement for a nonlinear gravitational state.
