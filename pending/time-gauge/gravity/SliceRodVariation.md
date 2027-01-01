# A spatially varying metric in the clipped chart

Import `SliceRodVariation` in `ADM.Slice.NeutralPoint`. For each frame
and width, each window of radius \(a\), and every \(h>0\), the single
label `Rod.label β ρ a h` works for every time. Write
\(r=\mathrm{time}(s,a,s+t)\) for the chart's clipped log scale.
`Rod.profile` gives the exact entry
\[
   q_{01}(x)=e^{2r}\,b\cos(x_2),\qquad
   b=\frac{a}{4(1+\|\mathrm{Rod.mode}\|)}>0 .
\]
In particular `spatial_contrast` gives \(q_{01}(0)-q_{01}(\pi e_2)=2e^{2r}b\).
`spatial_variation_fixed` and `spatial_variation` provide the strict
inequality and the requested existential witness.

The wave vector is \((0,0,1)\). Its symmetric polarization has entries
\(01,10\) equal to one and all others zero. It is transverse and trace
free. `Rod.frame_mode` expands it using both of the chart's polarizations
and the cosine phase, independently of the basis choice. Its scaled
coordinate lies in the inner region where clipping is the identity.
`Rod.decode` verifies inverse encoding, including the factor \(1/\sqrt h\).
The rescaled label is allowed to depend on \(h\).

The free canonical momentum coordinate is zero. `Rod.vacuum` checks the
vacuum constraints for the reconstructed ADM data at each specified scale
via the vanishing residual charge. This is a family of constraint data.
No statement identifies it with a single trajectory, or the unaveraged
pointwise entry with a translation-invariant quantum observable.
