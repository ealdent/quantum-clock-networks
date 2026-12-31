# Separated planes give the same shear reading

On the vacuum torus an average of the quantized spatial metric entry \(q_{01}\) over a whole plane gives the same shear reading at every first coordinate. This remains true after thickening each plane to a slab. The supports can stay a fixed positive distance apart as both the time difference and the Planck parameter approach zero.

These are the actual covariant metric entries in the chosen transverse chart. Distance means the largest half-chord of the marked torus. The slabs wrap two cycles. The result concerns neither small contractible regions nor a gauge-independent speed of propagation.

## Why the plane is enough

The [classical calculation](SlicePlaneSymbol.md) uses \(\sum_i\partial_i q_{i1}=0\). Integrate over angular coordinates 1 and 2. The last two derivatives integrate to zero by periodicity. The remaining derivative of the plane integral is zero, so this integral equals the spatial mean on every clipped label.

[`quantize_arc`](SlicePlaneQuantize.lean) exchanges angular and anti-Wick integration in arbitrary matrix elements, using the bounded symbol and the integrable product of two Bargmann amplitudes. [`strip_restrict`](SlicePlaneTransport.lean) intertwines the full and reduced dynamics. Writing \(A_t(x)\) for the full evolved entry, \(J\) for the physical embedding and \(G_t\) for the reduced reading, we get
\[
 Y_t(b)=\int_{[0,2\pi]^2} A_t(b,y,z)\frac{dy\,dz}{(2\pi)^2},
 \qquad Y_t(b)J=JG_t
\]
at every \(b\), and \(Y_t(b)\) itself is independent of \(b\).


## Two distinct tests

* [`separated`](SlicePlaneSeparation.lean) allows arbitrary nonnegative integrable weights of mass one in the remaining coordinate. Take centers \(b,b+\pi\) and radii \(d,e\) in \((0,\pi/2)\). The [distance](SlicePlaneGap.lean) between samples is at least \(\cos((d+e)/2)>0\). [`band_ok`](SlicePlaneBand.lean) gives simple rectangular examples. For the resulting operators \(Y,Z\) at epochs \(r,t\), [`Reads.product`](SlicePlaneSlab.lean) gives \([Y,Z]J=J[G_r,G_t]\). The physical input therefore detects the product with no intermediate projection. There are \(C,D>0\) such that for all sufficiently small \(h>0\) and **every** distinct pair \(|r|,|t|\le D\), some physical unit vector \(v\) gives \(|\langle Jv,[Y,Z]Jv\rangle|>Ch|t-r|\). The [qubit experiment](SlicePointer.md) turns this matrix element into a frequency.
* [`antipodal`](SlicePlaneAntipodal.lean) keeps a fixed pair of **points** over a punctured time neighborhood. For every interior \(r\), one physical unit vector \(v\) and displacement \(z\) with \(z_0=\pi\) give
  \[
   |\langle Jv,[A_r(y+z),A_t(y)]Jv\rangle|>Ch|t-r|
  \]
  for all \(y\) and all sufficiently close unequal \(t\). The vector, displacement and neighborhood can depend on \(r,h\). [`fixed_pair`](SlicePlaneSignal.lean) lets the first component of the displacement be chosen arbitrarily after the vector.


The first test uses the [physical response](SliceReduction.md) directly. The second uses its time derivative, samples a point whose response exceeds the threshold on the chosen plane, then takes the time difference sufficiently small. Simultaneous translation leaves physical matrix elements unchanged. The earlier volume estimate shrank the guaranteed spatial distance with \(h\). Transversality removes that dependence for this entry.

The required input is the atlas window with `WaveBounds`, a transverse frame and the chosen widths. No matter clock, independent degrees of freedom localized on the two slabs, or free graviton approximation enters the proof. Since both integrations give the same global shear, these operators cannot be treated as independent local detector controls.
