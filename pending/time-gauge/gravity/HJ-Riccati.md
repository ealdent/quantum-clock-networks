# Boundary data for the normalized scalar mode

For \(z\in\mathbb R\), consider \(3y-zy'=z^2+y^2\). For any
\(d\in\mathbb C\), put
\[
 A_d=\cos z+d\sin z,\qquad B_d=d\cos z-\sin z,\qquad
 u_d=A_d-zB_d,\qquad y_d=\frac{z^2 A_d}{u_d}.
\]
[HJRiccati.lean](HJRiccati.lean) proves \(u'_d=zA_d\), real
analyticity and the differential equation wherever \(u_d\ne0\).
At the singular initial point \(u_d(0)=1\) and
\[
 \lim_{z\to0}\frac{y_d(z)-z^2}{z^3}=d.
\]
Thus the common leading term \(z^2\) leaves one complex parameter.

[HJRiccatiUnique.lean](HJRiccatiUnique.lean) and
[HJRiccatiBoundary.lean](HJRiccatiBoundary.lean) prove that this
parameter determines **every differentiable solution with a finite
cubic limit** on an open positive interval reaching zero. For such
a solution \(Y\), set \(E_d=Yu_d-z^2 A_d\). Then
\[
 z E_d'=(3-Y)E_d,\qquad E_d u_{d+1}-E_{d+1}u_d=z^3.
\]
The quotient \(E_d/E_{d+1}\) is locally constant where defined and
tends to zero at the left endpoint when the cubic limit is \(d\).
The determinant identity prevents simultaneous zeros, so \(E_d=0\)
extends throughout the interval. In particular, \(u_d\) cannot vanish
there. A solution on the entire positive axis exists exactly when
\(\operatorname{Im}d\ne0\).

[HJRiccatiBranches.lean](HJRiccatiBranches.lean) proves that local
evenness selects \(d=0\). [HJRiccatiPole.lean](HJRiccatiPole.lean)
locates a pole \(p\in(\pi/2,\pi)\) on that branch and proves
\(\lim_{z\to p}(z-p)y_0(z)=p\). No finite one-sided limit exists.
Uniqueness excludes any differentiable solution on \((0,\pi)\)
with that same zero cubic limit.

For comparison, \(y_{\pm i}=z^2/(1\mp iz)\). All nonreal choices
avoid real poles. For \(z>0\),
\[
 \operatorname{Im} y_d(z)=\frac{z^3\operatorname{Im}d}{|u_d(z)|^2},
 \qquad
 \operatorname{Im}\!\left(\frac{c}{4}y_d(z)\right)>0
 \ \Longleftrightarrow\ c\operatorname{Im}d>0
 \quad(c\in\mathbb R,\ \operatorname{Im}d\ne0).
\]
This sign leaves a half-plane of choices for nonzero \(c\). The
nonreal solutions change the cubic data and lose evenness in \(z\).
With \(z^2=16\varepsilon k^2/c^2\), they introduce a term of order
\(\varepsilon^{3/2}\) for fixed nonzero \(k,c\). This single-mode
analysis gives no field-space convergence or vacuum selection.
