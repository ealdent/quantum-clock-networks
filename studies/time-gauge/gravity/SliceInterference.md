# What phase information can the metric clock reveal?

Import `SliceInterference`. The namespace is `ADM.Slice.Interference`.

For each vacuum launch with \(T>0\), `experiment` chooses \(d=T/16\)
and a normalized \(\xi\) supported on \([0,d/2]\). Write \(U\) for the
history translation and
\[
\psi_\pm=(\xi\pm U(d)\xi)/\sqrt{2}.
\]
These states are orthogonal. Both lie in the inner launch window
\([-T/8,T/8]\). By `clock_rate`, each has the same positive lower bound
on its shear-clock probability slope for \(|t|\le T/4\).
`Family.center_einstein` applies on the entire support.

`diagonal_mean` gives exactly the equal classical mixture of the two
separated arms for every bounded multiplication observable.
`measurable_diagonal` covers bounded measurable symbols, including event
indicators. `metric_diagonal` applies to all metric and inverse entries at
all times. `clock_ensemble` gives the same conclusion for the binary clock
probability. `branch_mean`, `branch_weight` and `sequential` apply to every
fixed finite outcome branch of multiplication Kraus operators with arbitrary
translations in between. The unnormalized probabilities agree before any
conditioning, including zero-weight branches.

The additional observable
\[
F_d=\tfrac12 I+\tfrac14(U(d)+U(-d))
\]
is a positive contraction by `fringe_self` and `fringe_bounds`. Its Born
probabilities are \(3/4,1/4,1/2\) for the plus state, minus state and mixture
respectively. `fringe_time` shows that this same measurement works after
every common translation.

At the known launch support, take \(P\) to be multiplication by the indicator
of \([0,d/2]\). The operator
\[
\Pi_d=\tfrac12(I+U(d))P(I+U(-d))
\]
is self-adjoint and idempotent. `fuse_split` proves that it fixes the plus
state and kills the minus state, for every normalized arm of the given
support. `fuse_probability` also gives probability \(1/2\) on each isolated arm.
It requires coherent recombination across separate regions. These two extra
observables are available on the assumed history Hilbert space. Their
implementation by gravitational measurements has not been established.
