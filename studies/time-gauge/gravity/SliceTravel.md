# A moving bounded shear in the Einstein sector

`ADM.Slice.einstein_travel s hc` takes \(c\ne0\) and any initial log
scale \(s\). It produces a window supporting all five shear directions.
For each direction and any positive kick tolerance there is a nonzero
kick below that tolerance, a duration \(T>0\), and a homogeneous vacuum
solution on the segment with
\(\mathrm{Ric}=(3c^2/16)g\) and nonvanishing tidal tensor. The normalized
spatial shear strictly increases. The theorem supplies a normalized
initialized, propagating quantum family for the same trajectory for
every frame and positive shear width.

## Meter and estimates

Take \(Y_h=\) `Motion.Readout.meter a ρ j h` on the translation-neutral
Hilbert space. It is a self-adjoint contraction independent of observation
time. It is the previous bounded anti-Wick quantization of
`Osgood.shearDetector`, scaled by the chart radius and dilated by
\(\sqrt h\). With \(A_h=\) `Sharp.Free.path β ρ w h`, write
\(X_h(t)=\) `view A_h h Y_h t` and
\(\dot X_h(t)=\) `velocity A_h h Y_h t`.

`travel_exact` proves `Travels` with \(L=\) `Readout.speed u a j p`
divided by two and \(C=\max(1,|-4/c|\,w.\mathrm{major})\). For all
sufficiently small \(h>0\),
\[
  \|X_h(T)-Y_h\|\ge LT,\qquad
  \exists v\in[0,T],\quad
  \|[X_h(v),\dot X_h(v)]\|\ge \frac{L^2}{2C}h .
\]
`travel` packages both positive constants. `travel_norm` gives just the
displacement. `travel_separated` gives the same estimates with \(T\)
replaced by \(|t-r|\) and the witness between \(r\) and \(t\),
simultaneously on all subintervals of \([-T,T]\) having any prescribed
positive minimum length. The threshold in \(h\) can depend on that
minimum, the frame and width. The witness time can depend on \(h\).

`view_gap` applies both Heisenberg readings to one input. The two small
Schrödinger errors are controlled by the existing full propagation
theorem via `Readout.strong`. `path_bound` bounds the generator on the
full neutral Hilbert space by \(C\). A maximum of the speed on each
subinterval and `velocity_bound` give the phase-independent
double-commutator estimate. No quantum mode truncation is used.

## What is identified

`shear_symbol` holds on any inner slot of the atlas, including data with
waves. The classical detector value on the canonical label equals
\[
  a^{-1}\,\frac{\operatorname{avg}\langle e_j,q\rangle}
                    {\operatorname{avg}\langle \delta,q\rangle/3},
\]
where \(e_j\) is the fixed homogeneous traceless basis tensor.
`moving_slot` shows strict motion of both this metric reading before
division by \(a\) and the actual atlas coordinate. This symbol equality
does not identify the quantum meter with a specified operator expression
built from local metric readings. A local representation obstruction
using such a relation needs that separate operator-level link.
