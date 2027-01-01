# Six signed directions at a common jet

Import `SliceSignedReconstruct`. It depends on `SliceSignedReconstructSix` and `SliceSignedReconstructBase`, all in `ADM.Slice.Signed`.

Fix a smooth family \(F_\xi\), a common spacelike jet \(z\), and a reference label \(\xi_0\). In its splitting, let \(r_\xi\) be the normal coefficient of \(n_\xi\), \(u_\xi=\ell(\operatorname{pull}_0 n_\xi)\), and \(m_\xi=\ell(\operatorname{up}_\xi\ell)\). The signed band `geometry H hz ξ₀ hl` has rate \(r_\xi\) and ordered endpoints
\[
\frac{u_\xi}{r_\xi}\ \pm\ \sqrt{\frac{m_\xi}{r_\xi^2}}.
\]
Here \(\ell\ne0\). A unit normal cannot be tangent to the common spacelike plane, so \(r_\xi\ne0\). Its sign can vary with \(\xi\).

`geometry_six_iff` shows that equality of these triples in the six directions \(e_i^*+e_j^*\), \(i\le j\), is precisely equality of the ambient metric at the event and the marked normal at the jet. The diagonal directions recover the spatial part of the normal. Polarization of the six quadratic readings then recovers the spatial inverse metric. `sixBands_iff` and `sixBands_iff_family` lift this to sharpness for every continuous function constant on the corresponding joint fibers. `sixBands_reference` proves independence of the reference label. Retaining the marked normal matters when identical ambient metrics admit opposite orientations.

For pointwise sufficiency, `normal_factor` factors the mixed vertical derivative into \(r_\eta\) times the derivative with the chosen reference normal. The second factor is the existing continuous label derivative `H.dN`. Substitution in `Acts.bracket` gives a multiple of the readout product defect. `test_of_normal_sharp` shows that sharpness of the single first factor kills it. `test_of_sharp` and `test_of_sixBands` specialize this to the joint data, for every \(\ell\) including zero and every affine mark and fiber vector. The conclusion concerns the centered test at this jet. It makes no assertion of closure in a neighborhood from data at one point.
