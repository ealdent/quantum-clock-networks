# Two unshifted vacuum launches

Import `SliceMultiVacuum` and open `ADM.Slice.Multi`. The three files build in order
`SliceMultiVacuumBase`, `SliceMultiVacuumMetric`, `SliceMultiVacuum`.

`vacuum q₁ q₂ b` uses the two actual Einstein segment frames, with the same
atlas, gauge, shear slot and marked coordinates. The input trajectories have their
own launch parameters and durations. `vacuum_ricci` gives the vacuum Ricci
equation with \(\Lambda=3c^2/16\) separately on each branch.
`same_initial` proves equality of the spatial blocks at launch.

On \(|t|\leq\min(T_1,T_2)\), `horizontal_mem` places the horizontal jet at every
spatial point in the common open domain. `horizontal_connected` joins any two
such slices on every finite test set. For a complete orthogonal algebraic
partition and nonzero constraint scale, `horizontal_evaluate` therefore identifies
the solution evaluations throughout the slab.

## Metric contrast

Assume `Distinct.Separated q₁ q₂`, meaning that the second initial speed is
less than one eighth of the first. `Distinct.launches` supplies such pairs.
`probe_scale` and `probe_shear` recover \(e^{2(s+t)}\) and that scale times
the calibrated shear pointer from two spatial contractions. `spatial_gap`
bounds the absolute difference of the shear contractions from below by
\[
  e^{2(s+t)}\,\operatorname{speed}(u,a,j,p_1)\,|t|/2 .
\]
This holds for either sign of time, independent spatial points and independent
gauges. `metric_ne` gives the positive-time, common-gauge specialization.
By `coincident_times`, equality of metric components even at different sample
times within their respective slabs forces both times to vanish. This is a
claim in marked coordinates. It does not decide equivalence under arbitrary
spacetime diffeomorphisms.

## Three off-shell tests

For the binary weights \(Q,1-Q\) and nonzero \(h\), `vacuum_iff` proves
that exact closure of the three one-site tests with zero shift and lapse pairs
\(1,2+\sin x_i\) is equivalent to \(Q^2=Q\). No positivity or self-adjointness
is required for this algebraic criterion. `vacuum_failure` is its negative direction.

`vacuum_witness` fixes any fiber vector detected by \(Q-Q^2\). At every
noninitial time in the common slab, arbitrarily close slopes above the event
\((t,0)\) yield an admissible affine surface and a coordinate test detecting
the anomaly. `nearby_tilts` keeps the witness surface connected to the launch
on the one-site domain. The test is off shell. The result places no anomaly
on a vector annihilated by all constraints and asserts no vacuum equation for
an average of the two metrics.
