# Finite sign vote on two prepared branches

In `ADM.Slice.Branch.Vote`, let F be the event of a nonnegative raw
binomial reading, ties included. Let P be the spectral cut of the same
self-adjoint meter. Both depend on the meter calibration and quantum
scale. Only F also depends on the finite resolution.

`limit` takes the `Reads` and `Split` conclusions of `Branch.common`,
the atlas window and wave bounds, and any two localized packet families.
For **every** resolution tending to infinity as h decreases to zero,
one threshold in h works simultaneously for both launch times r,t in
[-D,D] and all complex amplitudes. With x and y the two evolved packets
and z the normalized sum of arbitrary multiples of x and y,

    ‖F x − x‖, ‖F y‖, ‖F z − P z‖, ‖F z − F² z‖  →  0.

`synchronous` specializes to one preparation normalized before a single
shared evolution. The normalization convention sends a zero input to zero.

## Proof

* `arms` uses only the two pure inputs to the joint detector. Correctly
  decoded events lie on the correct side of the sign threshold. Positivity
  and contraction of F and I−F convert error below ε² into norm error
  below ε.
* `plane_bound` controls the full unit ball in the two-packet span. If
  F and P have action errors at most ε ≤ 1/4 on the arms, and
  ‖αx+βy‖ ≤ 1 for unit x,y, then ‖α‖ ≤ 1+ε(‖α‖+‖β‖) and
  ‖β‖ ≤ 1+‖α‖. Thus ‖α‖+‖β‖ ≤ 6. The errors of F−P and F−F² on
  either arm are at most 2ε, giving a bound of 12ε throughout this ball.
  This also handles amplitude and phase choices varying with h.
* `coherent_bound` applies that estimate after normalization. No rate
  comparison between resolution and h is required.

The statements concern the effects acting on these prepared states.
They give no uniform operator-norm convergence on the whole neutral
Hilbert space and prescribe no state update for the measurement.
