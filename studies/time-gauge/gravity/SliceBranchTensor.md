# Comparing a physical packet measurement with two Einstein metrics

The namespace is `ADM.Slice.Branch.Tensor`. At each h let P be the sharp
branch projection **at launch**. For two real readings r,l define

    diagonal(P,r,l) = r P + l (1−P).

For arbitrary complex coefficients z,v, let ξ be the normalized sum of z
times the first localized input and v times the second. Write U for the
actual neutral continuum evolution from launch to t. The theorem
`compare` proves

    ‖A(h,t) U ξ − U diagonal(P,r(t),l(t)) ξ‖ → 0

uniformly for all coefficients and |t| ≤ D as h decreases to zero. The
zero input uses the project's zero normalization convention. For
nonzero coefficients jointly, the norm of their unnormalized sum is at
least (|z|+|v|)/4 eventually, so normalization remains well conditioned.

The assumptions are the launch split supplied by `Branch.common`, the
usual window, wave bounds and localized families, bounded contrast
|r(t)−l(t)| ≤ C and vanishing uniform residuals for A on each evolving
arm. Only the time-zero conclusion of the split is used. If both initial
projection errors and both evolving residuals are at most ε ≤ 1/4,
`estimate` bounds the error by 4(1+C)ε. The unitary need not commute
with the projection. The projection is applied before propagation.

* `symbol` obtains both residuals from the propagation theorem for any
  bounded translation-invariant detector with continuous symbol, on a
  common subinterval. Its two values are the symbol evaluated on the
  canonical phase-space labels of the two trajectories.
* `shear` applies this to each of the five bounded shear meters.
* `metric` identifies the launch-axis reading with a trace-free spatial
  contraction of each spacetime metric divided by one third of its
  spatial trace. The calibration includes the chart radius. The
  denominator is exp(2(s+t)) and is positive. The estimate holds for
  independent gauges and spatial points. For separated launch speeds
  `ratio_gap` bounds the difference below by the first calibrated
  speed times |t|/2.

This is strong comparison on the prepared planes during the common
classical segment. It supplies neither an operator-norm approximation
on the full Hilbert space nor a construction of unrestricted
four-dimensional quantum Einstein dynamics. The subspace estimate
preserves coherence and requires no intervening branch measurement.
