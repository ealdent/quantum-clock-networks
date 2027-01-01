# Reading two vacuum geometries from the same canonical variables

Import `SliceBranchSymbolTrack`. All new names live in
`ADM.Slice.Branch.Geometry`. The construction uses the homogeneous
Einstein launches of `SliceMultiVacuum`, with a common atlas, launch
axis and background. It allows different momenta, trajectories, durations
and gauges. The coordinate tensors refer to the specified horizontal
slices and marked torus axes.

## The detector

`data` takes the ten real shear coordinates from the five complex
canonical labels, sets the nonzero Fourier modes to zero and supplies a
scale indication `τ.read`. Clipping at the chart radius puts every label
in `compactSet s a`, including labels with no summable wave tail. For
these launches `data_exact` proves that clipping and discarding waves
leave the exact input unchanged whenever the scale indication is correct.

Any `Reading u` continuous on the atlas ball now defines a single
`Osgood.Detector`. Its symbol is globally continuous, uniformly bounded
on all labels, and invariant under all three residual translations.
`Reading.quant` uses the same dilation by \(\sqrt h\) as the physical
anti-Wick dynamics. `Reading.quant_sa` and `Reading.quant_norm` prove
self-adjointness and a norm bound independent of \(h\), the calibration
and the widths.

`Kind.reading` has three choices at each ordered pair of axes.

* `metric` reads the actual covariant spatial entry of the vacuum frame.
* `inverse` reads the \(i\)-component obtained by the hypersurface
  bracket's `Frame.up` on the \(k\)-th coordinate covector.
* `curvature` reads the extrinsic curvature. Writing \(L=Pq\) for the
  restored canonical momentum contracted with \(q\), the reading is
  \(q(L-\tfrac12\operatorname{tr}(L)I)/\sqrt{\det q}\).
  `connection_entry` identifies it with the signed normal Koszul
  coefficient \(\Gamma^{\perp}{}_{ik}\) on the actual Einstein path.

`Kind.same` proves spatial constancy on homogeneous data including the
nonlinear momentum correction. Consequently `Kind.realize` identifies
each detector at the origin with the corresponding frame component at
**any** spatial point. `inverse_spatial` is an exact pointwise identity of
the classical symbols before quantization.

## Two calibrations

With known scale offset \(t\), `fixed_both` realizes all three tensors
on the full common interval. No separation hypothesis is needed.
`spatial_at` and `inverse_at` also show that the scale input
can be set to zero when the output is multiplied by \(e^{2t}\) for the
metric or \(e^{-2t}\) for its inverse.

With distinct kicks, `common q₁ q₂ ρ` instead infers \(t\) from one
label. Each strictly increasing shear pointer has a continuous inverse
extended constantly at its ends. The shear momentum blends the two
calibrations continuously and selects the correct one on two separate
plateaus near launch. This detector uses the two known launch models,
with no time or selected branch supplied at evaluation. `common_both`
proves exact reconstruction on a common positive interval. The proof
does not assume that the plateaus persist past that interval.

## Quantum comparison

Apply `obtain ⟨D,H⟩ := calibrated q₁ q₂ hp` for \(p_1\ne p_2\).
`H.pos`, `H.inside`, `H.reads`, `H.split` and `H.flags` give one positive
interval with all clock and calibration properties.
`H.track w hb β ρ ψ χ hψ hχ δ hδ` uses the established wave bounds and
initial localization of the two packet families. Let \(P_h\) be the
initial sharp branch projection, \(U_h(t)\) the physical propagator,
and \(\Psi_h\) a normalized superposition prepared from the two families.
For each of the 27 entries, with classical values \(F_1(t),F_2(t)\),
the theorem proves

\[
\left\|\widehat F_h U_h(t)\Psi_h -
 U_h(t)\big(F_1(t)P_h+F_2(t)(1-P_h)\big)\Psi_h\right\|<\delta .
\]

One small-\(h\) threshold works for every ordered entry, every pair of
complex amplitudes, all \(|t|\le D\), and independent choices of gauges
and spatial points on the two histories. The proof uses
`Branch.Tensor.symbol` on the actual nonlinear evolution and exact
component identities on each trajectory.

This is a packet norm estimate. It does not establish an operator
identity on the full Hilbert space, exact inverses of quantized metric
matrices, a simultaneous measurement of noncommuting entries, or
reconstruction of arbitrary inhomogeneous histories.
