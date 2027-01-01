# A spatial metric entry at one marked point

Work in `ADM.Slice.NeutralPoint`. Fix a chart with its clipping window, frame β and width ρ. For a raw label z, `value_ambient` identifies the component at x with the spatial block of the ambient metric built from the actual clipped data at
\[
 r(t)=\operatorname{Clip.time}(s,a,s+t),\qquad z_{\rm in}=\sqrt h\,z.
\]
The marked axes and scale are fixed. An arbitrary curve of clipped labels is a family of metric samples. The vacuum Einstein evolution is used separately through a certified launch.

## Compression and spatial averaging

`metric_turn` proves that the three character rotations implement the three coordinate translations. At finite cutoff this follows from equivariance of the clipped labels and the decoded chart metric. Continuity on the compact weakened chart and uniform cutoff convergence give the identity on the full, infinite phase space.

Let J include the translation-neutral states in full Fock space. Write T for anti-Wick quantization and qᵢₖ for the spatial metric entry. For every h, t, x and i,k, `point_eq_average` proves
\[
 J^*T(q_{ik}(t,x))J
 = T\left(\frac{1}{(2\pi)^3}\int_{[0,2\pi]^3}q_{ik}(t,y)\,d^3 y\right)\big|_{\rm neutral}.
\]
In fact `orbit_compress` holds for every continuous bounded real symbol. For neutral vectors the Husimi quadratic form is unchanged by character averaging. Complex polarization gives equality of operators. The point symbol need not preserve the neutral sector before compression.

This equality concerns individual operators. Compression need not preserve a product because an intermediate state can leave the neutral sector. Also, the left side has lost all dependence on x. It cannot distinguish point locations or prove that separated regions admit independent observables.

## The shear and a single entry

With fixed traceless basis Eⱼ, the local scalar is
\[
 \frac{1}{a\exp(2r(t))}\sum_{i,k}(E_j)_{ik}\,q_{ik}(t,x).
\]
`marked_formula` and `marked_compress` identify its compressed anti-Wick operator with the original bounded shear meter. The denominator is known from the scale at the slice. It equals the spatially averaged trace divided by three, times a, and involves no division by a local fluctuating metric. `shear_eq` proves the same result as a linear combination of compressed entries. In the 01 polarization j=2, symmetry gives `entry_eq` with gain √2/(a exp(2r(t))).

`evolved` applies the full interacting neutral propagator in the Heisenberg picture to the compressed entry at the query time, including its scale. For a launch of polarization 2 with momentum p, write A for the evolved 01 component at (0,x) and B for its value at (t,y). For any positive L below the calibrated speed, `entry_floor` gives
\[
 L |t| h \le a |p|\left(\frac{\sqrt2}{a\exp(2(s-a))}\right)^2\|[A,B]\|.
\]
The threshold for h works simultaneously for every x,y and every signed t in the closed launch interval. `entry_conflict` uses existence of launches to obtain a nonzero interval from a window with wave bounds. These are available for sufficiently small radii by `Motion.small_windows`. The inequality transfers the pulse test through an exact operator identity. It concerns the launch slice paired with another slice, with no claim of noncommutation between arbitrary pairs of later slices. A spacelike or microcausality interpretation would require further localization assumptions.
