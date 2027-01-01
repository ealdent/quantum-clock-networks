# Quantitative limits of a metric representation of the shear clock

Use `import SliceMeter` in namespace `ADM.Slice`. The physical Hilbert space
is the translation-neutral sector of the full clipped torus model. The
clock is the same bounded shear contraction `Motion.Readout.meter` used
in `SliceTravel` and `SliceSpeed`.

## Exact fits

For a fixed launch, wave frame and shear width, `meter_countable` gives
one threshold on h. For each sufficiently small positive h and **every**
pair of candidate fields \(G,g\), the times \(t\in[-T,T]\) at which
`Fits G g t` holds for the Heisenberg shear reading form a countable set.
The set can depend on the fields and on h. The threshold is independent
of the fields. `meter_countable_family` allows choosing a candidate at
each time from any countable collection. It makes no assertion about
an unrestricted choice of unrelated spacetime fields at every time.

The proof uses `Fits.countable` and the nonzero commutator at every time
from `speed_commutator`. The test includes the original graph law and
the admissible spatial readings in `Fits`.

## Competing detectors

Write \(Y_h\) for the shear meter, \(x_h(t)\) for the propagated packet,
and \(v>0\) for `Readout.speed`. Fix any \(0<L<v\). For every localized
initial family, `meter_packet_gap` proves
\[
 \frac{L}{2}|t-r|
 \le \max_{s\in\{r,t\}}\|(Z-Y_h)x_h(s)\|
 \le \|Z-Y_h\|.
\]
Here Z is any bounded self-adjoint detector satisfying `Geometric` on the
interval with endpoints r and t. Z may depend on h and the interval.
The same small-h threshold works for both time orientations, all pairs
in the closed observation segment and all those detectors. No minimum
separation is needed. `meter_gap` gives the operator bound without
mentioning a preparation. `meter_not_geometric` excludes the meter itself
on every nondegenerate subinterval.

The stronger packet bound uses the constant expectation of Z between
the endpoints and the strict increase of the measured shear expectation.
The latter follows from the uniform velocity limit. At least one endpoint
must show the discrepancy on the actual propagated input.

## Absolute calibration

For every \(h>0\), `calibration_gap` gives
\[
 \max_{s\in\{r,t\}}\|Zx_h(s)-P(s)x_h(s)\|
       \ge \tfrac12 v |t-r|,
\]
where P is the classically calibrated normalized shear. This requires
only a normalized initial vector, the launch and the geometricity of Z.
`no_exact_calibration` excludes two distinct exact endpoint eigenreadings.
No measurement noise model, ancilla or estimation procedure is assumed.

`einstein_meter` supplies curved vacuum launches with nonzero tidal
curvature, normalized propagated preparations and `MeterLimits` with
\(L=v/2\) common to every wave frame and shear width. It applies to either
sign of the nonzero branch, every initial logarithmic scale, each shear
direction and arbitrarily small nonzero kicks. The result constrains
the proposed local geometric representation. The reduced dynamics and
its bounded detector remain well defined.
