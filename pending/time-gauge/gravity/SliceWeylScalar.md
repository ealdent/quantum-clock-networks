# Massless scalar propagation for tidal kernels

Import `SliceWeylScalar` in `ADM.Slice.Tidal.Scalar`. The spatial period is \(2\pi\). The definitions `Momentum`, `phase` and `angle` are those of `ADM.Slice.WaveSharp`. Write
\[
\omega_k = \sqrt{\sum_i k_i^2},\quad
S_k(t)=\begin{cases}t& k=0,\\ \sin(\omega_k t)/\omega_k& k\ne0.\end{cases}
\]

For each axis let \(a_i\in\ell^1(\mathbb Z;\mathbb C)\) satisfy
\(\sum_n a_i(n)e^{inz}=0\) whenever \(\delta<|\sin(z/2)|\).
`cone_axes` and `cos_axes` prove that both series
\[
\sum_{k\in\mathbb Z^3} \left(\prod_i a_i(k_i)\right)
 e^{i k\cdot(x-y)}\, F_k(t)
\]
sum absolutely to zero when
\(\delta+|t|/2 < \max_i |\sin((x_i-y_i)/2)|\),
with \(F_k(t)=S_k(t)\) or \(\cos(\omega_k t)\), respectively.
`cone_zero` and `cos_zero` are the identical-axis versions.

The proof cuts across one separating coordinate. For a positive transverse squared mass, finite Fourier sums solve the existing characteristic equation. The cone estimate controls their values using only initial data on the past interval. Uniform convergence there proves the zero. Continuity in the squared mass then gives the zero-mass case, dominated by \(|S_k(t)|\le |t|\). In particular, deleting the zero mode would omit \(t\prod_i a_i(0)\) and \(\prod_i a_i(0)\) in the respective sums. Absolute summability justifies regrouping the other axes. The strict inequality persists in a time neighborhood, so the derivative vanishes there. Termwise differentiation costs no extra spatial moments because the multiplier derivative is bounded by one.

`causal_line` and `cos_line` give the corresponding one-dimensional result for all effective squared masses \(\mu\ge0\). `product_sum` works in any finite dimension. `kernel_deriv` also holds for nonseparable summable data. The support hypotheses are inputs. No boundary equality or tensor-field locality is asserted here.
