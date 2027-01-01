# Compact translated Einstein data and a physical shear clock

Import `SliceFamily`. The namespace is `ADM.Slice.Family`.

## Geometry and common domain

Given an immersion jet \(((t,x),L)\), `retime f hφ d` evaluates the old coefficients at
\(((\varphi(t+d),x),L)\). This defines a family of metrics. Its immersion differential
remains \(L\). In particular the definition introduces no factor of \(\varphi'\)
in the lapse, metric or normal. `joint_n`, `joint_up`, `joint_g` and
`joint_scalar` give joint smoothness on the respective open domains.
`retime_scalar` and `retime_normal` identify the inverse and normal.

For any jointly open family and compact parameter set \(K\), `common_open`
applies the tube lemma to \(K\times\{z\}\). The resulting open set is exactly
the intersection of all jet domains. `restrictFrame` retains the metric,
unit normal and raising map there. `restrict_scalar` checks the inverse on
covered events.

For \(T>0\), `cut T` is the identity on \([-T/2,T/2]\), vanishes outside
\((-T,T)\), and always satisfies \(|\varphi|\le T\). Write
\(d(\eta)=\max(-2T,\min(2T,\eta))\). Then `cut_index` gives
\[
\varphi(t+d(\eta))=\varphi(t+\eta)\quad (|t|\le T/2)
\]
for **every** real \(\eta\). The family is smooth in the real parameter \(d\).
The map \(\eta\mapsto d(\eta)\) need only be continuous.
`frames b q hT` implements this construction on the original segment.
`commonFrame b q hT d` uses \(d\in[-2T,2T]\). Every horizontal jet at
every real time lies in the common domain. `frames_g_smooth` and
`frames_scalar_smooth` give global smoothness in both parameter and event.

## Multiplication and translation

`lower` and `upper` evaluate the common frames directly at \((t,x)\).
`lower_shift`, `upper_shift`, `normal_shift` and `up_shift` identify the
translated scalar data. `meter_metric` and `meter_inverse` identify the
operators with the exact `Shift.view` of one fixed real bounded function on
\(L^2(\mathbb R,d\eta)\). The actual spatial field is `spacetime` and its
covariant matrix is `tensor`. `spacetime_inverse` and `spacetime_graph`
give the pointwise inverse identities and graph commutation for each common
frame. `tensor_view` and `spacetime_view` retain each spatial point separately.
The auxiliary `field` and `block` repeat a single chosen point in space.

## A finite-width experiment

For a homogeneous vacuum launch, `clock_eq` identifies one fixed linear
contraction of the nine spatial components at every point. `clock_gap`
bounds its operator separation below by a positive constant times elapsed
coordinate time. `component_ne` gives an individual separating component
for each pair. `clock_packet` proves uniform calibration by narrowing packets.

To isolate the changing shape, `shear_ratio` divides this contraction by one
third of the spatial trace and subtracts the identity. `trace_left` proves
the required cancellation by a bounded inverse. `shear_fits` proves local
realizability with the same spacetime field. The detector is independent of
the gauge and has norm at most \(1/4\).

`effect q` is the fixed binary effect \(I/2+\mathrm{shear}(0)\).
The probability lies in \([1/4,3/4]\) for normalized states. For **any**
normalized state supported in \([-T/8,T/8]\), and \(-T/4\le r\le t\le T/4\),
`probability_rate` proves
\[
\Pr_t-\Pr_r \ \ge\ \mathrm{Readout.speed}\,(t-r).
\]
The proof integrates the pointwise rate against the same initial Born density.
`examples` supplies a finite packet, for both branch signs, every initial
scale and all five shear choices, with an arbitrarily small nonzero kick.
Strict separation of probabilities does not imply perfect discrimination in
one shot.

On this whole packet support `center_einstein` establishes literal equality
of metric germs to translated Einstein germs and supplies the original
vacuum Ricci equation at each translated event. Globally `common_ricci`
evaluates curvature of the original solution at the sampled event. The
smooth terminal continuation carries no vacuum claim on its transition
region. These modules establish a history representation of a prescribed
Einstein trajectory. They do not derive the trajectory from quantized
metric generators or identify the history Hilbert space with the neutral
wave Hilbert space.
