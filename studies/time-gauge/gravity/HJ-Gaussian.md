# A normalized dynamical Gaussian for one real tensor oscillator

Use a continuous positive scale factor \(a:\mathbb R\to\mathbb R\)
and a fixed real mode number \(k\). Let the complex width satisfy
\[
 K'=-2a^{-3}K^2-\frac{ak^2}{2}.
\]
For \(b(t)=\operatorname{Im}K(t)>0\), the wave is
\[
 \psi(t,x)=
 \left(\frac{b(t)}{\pi}\right)^{1/4}
 \exp\!\left(\frac{iK(t)x^2}{2}
       -i\int_0^t\frac{b(s)}{a(s)^3}\,ds\right).
\]
The lower limit fixes a constant phase convention. The evolution
uses continuity of \(a\) and the width equation at all real times,
with positive \(b\) required at the observation time. The oscillator
case takes \(k>0\). Only \(k^2\) occurs in the equation.

[HJGaussian.lean](HJGaussian.lean) defines the positive fourth root
by two square roots and proves the spatial derivatives and density
in `dx`, `dxx` and `norm_sq`.
[HJGaussianDynamics.lean](HJGaussianDynamics.lean) uses
\(b'=-4a^{-3}\operatorname{Re}K\,b\) and the fundamental theorem
of calculus. The theorems `dt` and `schrodinger` establish
\[
 \partial_t\psi=(iK'x^2/2-a^{-3}K)\psi,\qquad
 i\partial_t\psi=-a^{-3}\partial_x^2\psi+\frac{ak^2x^2}{4}\psi.
\]
Both derivatives are actual real-variable derivatives with values
in \(\mathbb C\).

[HJGaussianMoments.lean](HJGaussianMoments.lean) proves
`square_integrable` and `integrable_moments` on the real line.
The theorems `normalized`, `mean_zero` and `moment_two` give
\[
 \int_{\mathbb R}|\psi|^2\,dx=1,\qquad
 \int_{\mathbb R}x|\psi|^2\,dx=0,\qquad
 \int_{\mathbb R}x^2|\psi|^2\,dx=\frac{1}{2b(t)}.
\]
The two moment formulas follow by integrating derivatives of the
density and of \(x\) times the density, with integrability proved
first. The spatial derivative supplies the momentum second moment
\(\int |\partial_x\psi|^2\,dx=|K|^2/(2b)\) in `kinetic_moment`.
All results concern one real oscillator. They provide no
infinite-mode measure or Hilbert space of gravitational states.
