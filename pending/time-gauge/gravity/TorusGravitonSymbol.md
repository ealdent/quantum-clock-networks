# One pair of opposite gravitational waves in the nonlinear Hamiltonian

Import `TorusGravitonSymbol` in `ADM.Quantum.Osgood.Pair`. The two upstream imports are `TorusGravitonBase` and `TorusFluctShear`.

Fix a chart window `w : Window u a` at background scale \(s\), a homogeneous width \(\rho\), and a site \(i\) specifying a nonzero wavevector representative and one transverse traceless polarization. Write \(k=\mathrm{siteFreq}(i)\), \(m=\beta.\mathrm{unit}\), \(\hbar=m^2\) and \(x=z_{\mathrm{left}(i)},y=z_{\mathrm{right}(i)}\). `Matched s β` fixes the width \(b=e^s\sqrt{k/2}\). Let \(K_t\) be the actual clipped `clockK` symbol. Erasure \(z_0\) sets both of these complex labels to zero, and \(E_0\) is `Noise.energy` at \(z_0\).

`expansion` proves, for all matched frames with \(m\le1\), all \(|t|\le a\) and every countable complex label,

\[
 \left|K_t(z)-K_t(z_0)-\hbar\left[A_t(|x|^2+|y|^2)+2B_t\operatorname{Re}(xy)\right]\right|
 \le (1+|x|^4+|y|^4)\,C\left(m^{9/4}+m E_0^{5/8}\right),
\]
\[
 g=(-4/c)e^{-s} k,\qquad A_t=\tfrac g2(e^t+e^{-3t}),\qquad
 B_t=\tfrac g2(e^t-e^{-3t}).
\]

The constant \(C\ge0\) is independent of \(m,t,z\). It can depend on the chosen site and window. `expansion_all` drops the upper bound on \(m\). The sharper `precise` replaces the right side by \(C((mZ)^{9/4}+mZ E_0^{5/8})\) for \(Z=\max(|x|,|y|)\). In particular the error is zero at the erased pair.

## How the terms arise

1. `point_freeze` identifies erasure with deleting both standing quadratures at that site, including after radial clipping. `energy_split` proves the exact energy lost is \((1+k^2)|q_i|^2+4e^{-4(s+t)}|p_i|^2\) for the clipped physical coordinate planes. Thus `spectator_nonnegative` and `spectator_le` give \(0\le E_0\le E\). `spectator_left`, `spectator_right` and `spectator_update` prove independence under arbitrary replacements at either or both labels. These are pointwise statements.
2. `line_mem` restores the two planes along one straight segment inside the chart. `oscillator_line` integrates the derivative of the central quadratic Hamiltonian exactly. `increment` controls the residual by the established nonlinear derivative estimate, with a constant uniform over **all** sites at this stage. Its bound is \(C\,\mathrm{sizeTT}^{5/4}(|q_i|^2+|p_i|^2)^{1/2}\). `mass_power` separates the other modes using the energy at the erased point.
3. In physical units the raw quadratures are
   \[
   q_i=\tfrac m b(\operatorname{Re}(x+y),\operatorname{Im}(x-y)),\qquad
   p_i=mb(\operatorname{Im}(x+y),-\operatorname{Re}(x-y)).
   \]
   `matched_form` evaluates \((-4/c)(e^{s+t} k^2 |q_i|^2/4+e^{-3(s+t)}|p_i|^2)\) on these raw coordinates. The product in the interference term is \(xy\) without conjugation. The sign follows from the opposite signs of the cross terms in `positions_eq` and `momenta_eq`.
4. `compress_sq` reduces the physical two-dimensional radial clip to the scalar clip on the radius with threshold \(a\,\mathrm{envelope}(i)\). `compress_error` and `clip_error` control its contribution globally, allowing arbitrarily large values of \(x,y\). This step introduces dependence on the fixed wavevector. The proof gives no uniform high-frequency rate.

This is a pointwise estimate on a Hamiltonian symbol. It supplies no operator dynamics or probability bound by itself. For bounded selected labels, a pointwise spectator energy \(o(m^{8/5})\) would make the remainder \(o(\hbar)\). Passing to quantum matrix elements requires controlling the corresponding weighted spectator term.
