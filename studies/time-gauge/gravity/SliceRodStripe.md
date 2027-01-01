# Signed relative clock on a vacuum stripe

Import `SliceRodStripe` and open `ADM.Slice.Rod.StripeClock`. The inputs are the marked transverse plane, the branch and chart, a measurement window, and the fixed mode frame and widths. The sensor uses neither the unknown time nor the launch amplitude. Decoding uses the calibrated curve.

## What is measured

Write \(\Delta A=A_{11}-A_{22}\) in the zero-based torus coordinates, with the stripe along coordinate zero. At chart scale \(r\), `pos_metric` and `mom_free` identify
\[
 X=e^{-2r}\Delta q,\qquad K=e^{2r}\Delta(P-Z).
\]
Here \(P-Z\) is the free part of the shifted canonical momentum. The constant metric trace cancels from \(X\). Both signals retain **all** TT modes and both quadratures. The weaker compact chart controls point evaluations after clipping. `X_turn` and `K_turn` transfer the exact finite translation law by continuity.

For each clipped label the density of the spatial origin is
\[
 D(y)=1+\kappa(K(y)-\langle K\rangle),\qquad
 \kappa=(1+2|B|)^{-1},
\]
where \(B\) is a fixed bound on \(|K(0)|\) over labels. `origin` and `pin_at` prove normalization and \(0<D(y)<2\) on every orbit. `relative` identifies the relative reading at offset \(x\) with \(\langle D(y)X(y+x)\rangle_y\). `relative_gap`, `detector_eq` and `sensor_label` give the signed signal on the observation interval,
\[
 f(t)=g H\kappa\langle K(y)[X(y)-X(y+\pi e_0)]\rangle_y,
\]
with fixed positive normalization \(g=\mathrm{gain}(\mathrm{detector})\). The orbit origin changes with the same label as the metric. The joint score is invariant under residual translations, including at stabilizers. `compressed` and `normalize` identify its observable at quantum scale \(h\) with \(g\) times neutral compression of the density-weighted oriented contrast, with the same \(\sqrt h\) dilation in both factors. This is one anti-Wick quantization of their product.

## Calibration and inference

At launch \(X=0\), \(K=2H e^{3s}p\cos y_0\). The exact Hamiltonian velocity gives \(\dot X=4\,\mathrm{factor}(p)p\cos y_0\), so the derivative of the origin density contributes zero. `calibration` and `slope_pos` give
\[
 f(0)=0,\qquad f'(0)=16g\kappa H^2 e^{3s}
   \frac{6}{6+p^2/2}\frac{p^2}{2}>0.
\]
`local_clock` supplies a two-sided interval independent of \(h\), with lower secant slope at least \(f'(0)/2\). This reads signed time for either sign of \(p\), without distinguishing those signs.

`clock` assumes a smooth Hamiltonian `Moving.Segment` with the stripe initial condition, \(0<|p|\le 1/40000\), a positive observation horizon, `LocalBounds` and the weighted velocity control `Speed`. It yields the Einstein equation with \(\Lambda=3H^2\), opposite launch Weyl signs, `Corresponds`, an initialized neutral family and `Moving.Reads` on each smaller interval. `small_windows` supplies the window uniformly for all such developments at sufficiently small radius. Existence of this inhomogeneous Hamiltonian development and its velocity control remain inputs.

`Reads` uses a single finite POVM of degree \(\lfloor h^{-1}\rfloor+1\) on the propagated packet. For every localized input family at the launch, every fixed continuous postprocessing and every positive tolerance, the Born probability that either signed time or the postprocessing exceeds that tolerance tends uniformly to zero as \(h\downarrow0\). The existing `Moving.Reads.weyl` applies directly. The result is local in the marked reduced chart and makes no global time or finite-\(h\) exactness claim.

Lean replay order is `SliceRodStripeBase` (imports `SliceRod` and `TorusMovingInhomogeneous`), `Fields`, `Rate`, `Origin`, `Meter`, `Signal`, then `SliceRodStripe`, with the same prefix on each suffix.
