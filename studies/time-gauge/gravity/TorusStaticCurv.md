# Curvature along static anisotropic metric lines

Import `TorusStaticCurv` and use `ADM.Quantum.TorusStaticCurv`. The generic results through `bounds_of_metric` are available from `TorusStaticCurvMetric` without importing the static atlas path.

## Coefficient and sign

Write \(q_0\) for the spatially constant metric at the base point of the path, \(b=q_0^{-1}\), \(D=\sqrt{\det q_0}\,b\), and let \(X\) be the symmetric increment. Define

\[
 C_{aij}=\tfrac12(\partial_i X_{aj}+\partial_j X_{ai}-\partial_a X_{ij}),
 \qquad G^k{}_{ij}=\sum_a b^{ka}C_{aij}.
\]

The coefficient `coeff (z 0) X` is

\[
 \left\langle \sum_{k,i,j,l} D^{ij}
    \bigl(G^k{}_{il}G^l{}_{kj}-G^l{}_{kl}G^k{}_{ij}\bigr) \right\rangle .
\]

Here \(\langle\cdot\rangle\) is the normalized torus average. The coefficient has the sign of the integrated scalar curvature. Its negative enters the reduced energy. There is no factor of two in the quadratic coefficient.

For any path of admissible configurations with \(q(t)=q_0+tX\) near zero, `expansion` gives the exact equality
\(\mathrm{action}(z(t))=t^2\,\mathrm{coeff}(z(t),X)\) there, with a factor continuous at zero. `action_limit` gives the two-sided punctured limit of the quotient. Spatial constancy means that all first spatial derivatives vanish. The proof uses the integrated Einstein connection identity, followed by the actual region-line jets of the inverse and volume. No separate time regularity, scalar-field behavior, or Fourier cutoff is assumed. The scalar slot drops out by `geometry_eq` and `coeff_congr`.

## Estimates

Set \(E=\langle\sum_{k,i,j}(\partial_k X_{ij})^2\rangle\). The lemmas `energy_eq` and `energy_pair` expose the component and tensor forms. When `LatticeAtlas.Free X` holds, symmetry and flat trace-freeness remove the connection trace. Two square sums cancel after swapping indices. Integration by parts turns the remaining mixed terms into squared column divergences, which vanish by the flat divergence condition. Thus `quadratic_eq` gives exactly \(-E/4\) at flat space.

If both \(b-I\) and \(D-I\) have every entry bounded in absolute value by \(n\le 1/9\), `error_bound` bounds the absolute deviation from the flat coefficient by \(3200n E\), even before imposing the TT conditions. The proof separates the three changed factors and uses the square root of the local gradient sum as a common pointwise bound. It never divides by the gradient, so homogeneous directions are included.

* For \(n\le 1/25600\), `sharp_bounds` gives \(E/8\le-\mathrm{coeff}\le 3E/8\). The constants are sufficient and have not been optimized. `bounds` uses the convenience predicate `Near` with \(n=10^{-6}\) and gives the requested upper bound \(E/2\).
* An entrywise bound \(r\le1/12\) on \(q-I\) bounds \(b-I\) and \(\sqrt{\det q}-1\) by \(4r\), and \(D-I\) by \(10r\). The theorem `bounds_of_metric` therefore needs only \(r\le1/256000\) to give \([E/8,E/2]\).
* On `Osgood.Static.shape`, `shape_expansion` and `shape_limit` require the base state to satisfy `Ball`. They allow arbitrary directions `x p`. The limiting coefficient is `coeff (center u e r) (frame x)`. Since `center_cap` bounds the metric error by \(3\lVert e\rVert\), `center_bounds` gives the two-sided estimate for \(\lVert e\rVert\le1/768000\). The smallness check concerns only the base state.

The [project verifier](../verify.py) includes these modules. The incremental Lean 4.24.0 checks used `--trust=0 -DwarningAsError=true` and reported only `propext`, `Classical.choice` and `Quot.sound`. See the [combined Hessian argument](TorusStatic.md).
