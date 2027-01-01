# The scalar correction in the moving homogeneous comparison

Import `TorusMotionGauge`. All public results are in `ADM.Quantum.Motion`. This is the kinetic part of the comparison. The metric \(Q=(g\,z).q\) is spatially constant and \(J=Q^{-1}\). Write \(B\) for an arbitrary smooth tensor, \(D_f=\operatorname{correction}(J,f)/2\) and \(U=B-D_f=\operatorname{reduce}(J,B,f)\). The norms \(L,W,M\) are the normalized torus \(L^2\) norms of scalar, vector and tensor data. In the quantitative estimates the entries of \(Q-I\) are bounded by \(1/256000\).

## Exact identities and approximation

For every \(\eta>0\), `gauge_choose` gives a smooth mean-zero \(f\) such that
\[
 L(Q:U-\langle Q:B\rangle)\le\eta,\qquad
 L(Q:U)\le|\langle Q:B\rangle|+\eta.
\]
This uses finite trigonometric approximation. No smooth selection as the metric varies is assumed. `gauge_kin` holds for **every** \(f\) and keeps the divergence term exactly.
\[
 \langle \operatorname{kin}_Q(B,B)\rangle =
 \langle \operatorname{kin}_Q(U,U)\rangle+
 \langle\operatorname{div} B\cdot\nabla f\rangle .
\]
Neither symmetry nor a divergence constraint is required on \(B\). This form is unweighted. For the atlas's homogeneous `kappa`, multiply the identity by the spatial constant \(w_Q\) using `low_w_value`. At two different endpoints that constant must also be varied.

## Quantitative estimates

Write \(v=W(\operatorname{div} B)\), \(g_f=W(\nabla f)\), \(u=M(U)\), \(k=\langle \operatorname{kin}_Q(B,B)\rangle\). The checked inequalities are
\[
 \tfrac14 u^2-\tfrac12 L(Q:U)^2-vg_f\le k\le 4u^2+vg_f,\qquad
 M(B)\le37u+2L(Q:B),
\]
\[
 |\langle F:B\rangle|\le324 H^1(F)(u+g_f),\qquad
 g_f^2\le -2\langle f\Delta_J f\rangle .
\]
See `gauge_lower`, `gauge_upper`, `gauge_recover`, `gauge_weak` and `gauge_gradient`. The weak bound uses one integration by parts on the trace-adjusted Hessian and is valid for arbitrary tensor tests. `gauge_poincare` gives \(L(f)\le g_f\) for mean-zero \(f\). For the centered trace residual above `gauge_hessian_bound` gives \(M(\nabla^2 f)\le 2(L(Q:B)+\eta)\).

## Controlling a finite change of homogeneous data

Fix **one** \(f\) across the step. Use \(D_f\) and \(D'_f\) built from the corresponding inverse metrics. If all entries of \(Q'-Q\) have magnitude at most \(n\), define
\[
 d=M(B'-B)+11664 n M(\nabla^2 f).
\]
`gauge_reduce_delta` and `gauge_kin_secant` prove
\[
 M(U'-U)\le d,\qquad
 |k'-k|\le810\big(nu^2+d(2u+d)\big)+W(\operatorname{div}(B'-B))g_f .
\]
In `gauge_kin_uniform`, let \(C,\delta,m,y\) be nonnegative. If \(n=C\delta\), \(M(B),M(\nabla^2 f)\le Cm\), \(M(B'-B),W(\operatorname{div}(B'-B))\le C\delta m\), and \(u,g_f\le Cy\), then
\[
 |k'-k|\le\operatorname{gaugePrice}(C)\,\delta m(y+\delta m).
\]
The sharper bounds on scale \(y\) are required only at the initial point. This avoids paying two factors of the larger scale \(m\) in the first derivative. Independently, `gauge_null_derivative` shows that for a fixed tensor \(D_f\) formed at the initial point, its averaged kinetic energy has derivative zero there along any nearby homogeneous metric path whenever that derivative exists. It follows by the minimum principle and the kinetic nonnegativity theorem for divergence-free mean-zero tensors.

The estimates do not by themselves bound the curvature remainder, establish the hypotheses for atlas increments, or prove propagation of the quantum packet. Spatial constancy of the reference metric is essential to the correction argument.
