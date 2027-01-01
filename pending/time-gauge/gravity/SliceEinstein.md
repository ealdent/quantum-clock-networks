# Immersion frames on moving torus spacetimes

Import `SliceEinstein`. The embedding `ADM.Slice.horizontal t` sends \(x\)
to \((t,x)\) in the covering coordinates. The remaining names below belong
to `ADM.Slice.Einstein`.

## Geometry and time orientation

Let \(b\) be a gauge for an atlas \(u\). For a path \(\gamma\),
`ambient b γ` is the periodic line element used in the atlas curvature
calculation, packaged as a continuous bilinear form at each event. With
spatial metric \(q\), signed lapse \(N\), and shift \(S\), it evaluates to
\[
 g((r,v),(s,w))=-N^2rs+q(v+rS,w+sS).
\]
A family of proofs \(h_r\) of `RegularAt b γ t` for each time in
\((-\epsilon,\epsilon)\) gives the frame `frame b γ ε hr`. Regularity of
the scalar metric components implies smoothness in operator norm by a
finite basis expansion. This construction uses the full line element,
including spatial variation and shift.

The orienting direction is \(T=(1,0)\). Even when \(g(T,T)\) is nonnegative,
\(n=|N|^{-1}(1,-S)\) is a unit normal with \(g(T,n)=-|N|<0\).
`jet_mem` and `normal_eq` use this algebraic witness for the open immersion
domain. `pullback` and `up_eq` identify the spatial metric and raised index
with the actual atlas tensors at each point. `time_derivative` proves
\[
 \partial_t E_t=|N|n+D E_t(S)=(1,0).
\]
The absolute value selects increasing coordinate time. The sign convention
for the lapse in the atlas equations is unchanged.

`bracket_shift` identifies the inverse metric in the shift part of the
surface deformation bracket. In `clock_bracket` the clock lapse and shift
are frozen at the test time. The other deformation is differentiated
along the actual family \(r\mapsto E_r\). This is an identity for surface
variations on the fixed spacetime. It does not assume dynamical lapse
and shift functionals remain constant across different solutions.

## Einstein specialization

For any `Motion.Moving.Segment` proof `q`, use `segmentFrame b q`.
`segment_regular` discharges regularity from the chart ball and smooth
trajectory. `segment_jet` and `segment_time` work throughout the closed
observation interval. If the three translation charges vanish at launch,
`segment_einstein` applies the existing Noether propagation and spacetime
Ricci calculation to this same frame, giving \(\mathrm{Ric}=(3c^2/16)g\)
on the open time interval. This is a conditional result for existing
segments. It adds no general solution-existence or quantum-constraint claim.
