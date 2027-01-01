# Tilted integer triangles in the tensor cubic

Import `EinsteinRotated` and open `ADM.Quantum.HJ.TensorCubic.Rotate`. For integers \(n\ge1\), \(j\ge0\), put \(r=\sqrt{n^2+j^2}\). The Lean theorem `samples_all n j hn` gives a `Triad` \(g\) with \(V(g)\ne0\) and
\[
   (k_a,k_b,k_d)=(3r,4r,5r).
\]
`samples n j hn hj` is the version restricted to \(j^2\le n\) for sampling applications. The stronger `samples_bound` specifies the three rays and gives
\[
 8\,V(g)^2 \;\ge\; \left(\frac{697}{100}r^2\right)^2 .
\]
The chosen basis indices may vary with the triangle.

## Geometric argument

Take \(p=3(n,-j,0)\), \(q=4(j,n,0)\), and \(d=p+q\). All three are forward in the torus convention, including the case \(j=0\). Rotation by the orthogonal matrix
\[
 O=\begin{pmatrix}n/r&j/r&0\\-j/r&n/r&0\\0&0&1\end{pmatrix}
\]
followed by dilation by \(r\) maps the reference momenta \((3e_1,4e_2,-3e_1-4e_2)\) to \((p,q,-d)\).

* `rot_kernel` proves orthogonal covariance of the actual Einstein cubic coefficient by transforming all three indices of each connection factor and cancelling the contracted rotation matrices. `rot_pair` preserves the polarization norms. These identities are purely algebraic.
* `Scales.tt` proves transversality and tracelessness of \(OAO^\mathsf{T}\) at the new momentum. `angular_rot` gives the factor \(r^2\) from the two spatial derivatives. `tilted_vertex` uses the torus integral `vertex_closed` on this new integer triple. The rotated cosine polarizations therefore give exactly \(697r^2/100\).
* `choose_scaled` uses `projection_three` to select a component in the fixed real polarization basis. `reflect_cos` changes the closing momentum from \(-d\) to \(d\) for the cosine wave. The lower bound is for the actual `TensorCubic.V` of that component.

This argument does not assume that \(O\) acts on the torus. The lattice condition is checked on the three new momenta themselves. The result supplies nonzero spatial cubic coefficients at the stated frequencies. Recovering a time profile also requires a separate uniqueness theorem for the time transform.
