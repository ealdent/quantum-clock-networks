# Two readings on one graviton state

Import `TorusGravitonSequence`. All declarations below are in
`ADM.Quantum.Osgood.Pair.Sequence`. The Hilbert space is the full
translation-neutral occupation space used in `TorusGravitonSampleFixed`.

## Input and operation

`Tracks T K U` asks for a bounded self-adjoint meter at each positive
(h) and unitary motion (U_h(t)) from a common reference. For each
fixed unit vector (x), the residual

\[
r_h(x)=\sup_{|t|\le T}\|K_h U_h(t)x- y(t) U_h(t)x\|,
\qquad y(t)=-\tanh t
\]

must tend to zero as (h\downarrow0). Lean states this with uniform
inequalities on the window. Only the undisturbed trajectory is tested.
The physical application supplies these data from the gravitational
model. Here (T\ge0) is known.

Use the calibrated pulse (W=e^{i\pi/4}e^{-iK_h/2}) constructed by the
bounded constant-Hamiltonian propagator. The two operations are

\[
M_+=(W+W^*)/2,\qquad M_-=(W-W^*)/(2i).
\]

`arm_sa`, `arm_iso`, and `Instrument.kraus` give self-adjointness and
exact completeness (\sum_j M_j^*M_j=1). Under (\|K_h\|\le1),
`arm_lower` gives (M_j\ge(\sqrt{2}/2-1/2)I). Contractivity is only
needed for this positivity of the arms themselves. The effects are
positive for any Kraus family. The operations receive no clock time.
The comparison amplitudes for eigenvalue (y) are cosine and sine of
(\pi/4-y/2). Each arm's error in norm is at most half the meter
residual by `arm_error`.

A word (b) acts by its successive arms in recorded order, written
(M_b). Probe (n) times at each of two unknown epochs (s,t). The
unnormalized final branch in `outgoing` is

\[
M_{b_2} U_h(t)U_h(s)^{-1} M_{b_1} U_h(s)x .
\]

Its squared norm is the joint Born probability (`pair_prob`). One
state passes through both measurements and the intervening evolution.
The inverse in this formula expresses the propagator between endpoints.
No observer needs to compute it or know either endpoint. The proof
assumes access to the calibrated instrument and treats a burst as
repetitions at a common epoch. It does not derive an actuator, a cost
in physical duration, or the timing of interventions.

## Error and disturbance

For (m) probes at arbitrary specified times in the window,
`run_close` bounds the norm of the vector of all branch errors by
(d=m r_h(x)). The comparison is the ideal product of the scalar
amplitudes times the original state in the launch frame. The proof
telescopes through complete instruments, whose direct sums are
isometries. There is no premise of independent outcomes for the
physical probes.

* `Instrument.Close.gentle` gives record probability L¹ error at most
  (2d), hence total variation at most (d). The error in the mean
  of any final contraction after forgetting the record is at most
  (2d). The joint estimate allows the contraction to depend on the
  whole record. These bounds hold after any final unitary.
* Conditioning on an event of actual probability (p>0) costs up to
  (4d/p) in a contraction's expectation. For **fixed** (m),
  `Tracks.fixed` gives every word probability at least
  (20^{-m}/2) for small enough (h), and conditional disturbance
  tending uniformly to zero. For growing counts the result controls
  the unconditional law and postselections of nonvanishing probability.
  No uniform small disturbance of increasingly rare branches is claimed.

Assign signs (+1,-1) to the bits. The ideal mean is
(\sin(-\tanh t)). The estimate `vote` clamps the empirical mean,
inverts sine on ([-1,1]), then uses the bounded inverse signal
calibration. Its sensitivity bound is (L=2\cosh^2 T).
The estimator `difference` subtracts the first vote from the second.
For (n>0) and (\epsilon>0), `difference_risk` and `failure` give

\[
\Pr\{ |\widehat\Delta-(t-s)|\ge\epsilon\}
\ \le\ 4 n r_h(x) + \frac{4L^2}{n\epsilon^2}.
\]

If (|t-s|\ge\epsilon), wrong sign including a tie is covered by
the same event (`wrong_subset`). Either order of the times is allowed.
The sign refers to the supplied orientation of the evolution parameter.

## Quantifiers and limits

`Tracks.at_count` works for every (n>8 L^2/(\delta\epsilon^2)),
for each fixed input and all sufficiently small (h).
`Tracks.repeatable` gives a **single** schedule (N(h)\to\infty)
chosen before the input, tolerance and error probability. For every
fixed unit (x) and every (\epsilon,\delta>0), eventually
`Repeated` controls the signed error and sign failure by (\delta)
and the record and disturbance bounds uniformly over up to (2N(h))
probes at arbitrary times. The schedule uses a diagonal choice on a
countable dense set of neutral unit vectors. Direct-sum isometry
transfers the errors with cost at most twice the launch-state distance,
independent of probe count. The schedule is existential and the
small-(h) threshold can depend on the input. There is no operator-norm
convergence on the full sphere, no statement about unbounded windows,
and no selection of a clock orientation by the measurements.
