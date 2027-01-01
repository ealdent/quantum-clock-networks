# What the ultraviolet condition selects for one scalar mode

Let \(d=\lim_{z\downarrow0}(Y(z)-z^2)/z^3\) be finite. Assume that
\(Y\) is a differentiable solution of \(3Y-zY'=z^2+Y^2\) at every
positive real \(z\). Boundary uniqueness gives \(Y=y_d\) there, with
\(\operatorname{Im}d\ne0\).

[HJUVSelection.lean](HJUVSelection.lean) proves that \(Y(z)/z\) has a
finite limit as \(z\to+\infty\) precisely for \(d=i\) or \(d=-i\).
The limits along \(z=n\pi\) and \(z=n\pi+\pi/2\) are \(-1/d\) and \(d\).
Equality forces \(d^2=-1\). Conversely both choices converge to \(d\).
Requiring \(\operatorname{Im}(cY(z)/4)>0\) for every \(z>0\) selects
\(d=i\) for \(c>0\) and \(d=-i\) for \(c<0\). This excludes the even
branch of the integer-power gradient series.

For varying boundary data the conclusion is weaker. Define
\[
T=\frac{\cos z+d\sin z}{\sin z-d\cos z},\qquad V=y_d(z)/z.
\]
[HJUVRotation.lean](HJUVRotation.lean) proves for \(a=\pm i\) that
\[
 |T-a|\,|\sin z-d\cos z|=|d-a|.
\]
In particular the absolute reflection coefficient
\(|(T-i)/(T+i)|\) equals \(|(d-i)/(d+i)|\) in the upper half-plane.
Whenever either distance to \(a\) is at most \(1/2\), the other is at
most twice that distance, uniformly in \(z\). These formulas use
nonzero denominators.

[HJUVSample.lean](HJUVSample.lean) uses \(V=T/(1+T/z)\) and
\(T=V/(1-V/z)\). Along **any** \(z_n\to+\infty\),
\[
 y_{d_n}(z_n)/z_n\to a \quad\Longleftrightarrow\quad d_n\to a
 \qquad (a=\pm i).
\]
The proof gives eventual nonsingularity in both directions. For
example \(d_n=i+1/(n+1)\) differs from \(i\) at every mode and gives
the same positive ultraviolet limit. The asymptotic condition alone
therefore leaves the lower modes free. This is a result for the
normalized scalar Hessian equation. It supplies no field-space vacuum
or physical inner product.
