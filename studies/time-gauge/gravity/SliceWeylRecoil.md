# A uniform exterior signal for planar recoil

Import `SliceWeylRecoil` in namespace `ADM.Slice.Tidal.Recoil`. Write

\[
e_n=\frac{|n|+2}{\sqrt{n^2+2}}-1,\qquad
K=1+\sum_{n\in\mathbb Z}(e_n/e_0)^2,\quad
c=\frac{1}{4\pi K},\quad b=\frac{\sqrt2-1}{2}.
\]

For any `Smear.Profile δ` with coefficients \(0\le a_n\le1\), `signed_exterior` proves there is a displacement \(x\) with \(|\sin(x/2)|>c\) and
\(\sum_n e_n a_n\cos(nx)>b\). The constants `distance` and `height` work simultaneously for every such profile. The displacement can depend on the profile.

The proof uses normalized Haar measure on the circle of period \(2\pi\). The bound \(0<e_n\le2/\sqrt{n^2+2}\) gives a square summable sequence. The probe \(F\) with coefficients \(e_n a_n/e_0\) has mean one. Its normalized profile uses radius one, for which the support restriction is vacuous. Evaluating its convolution with itself at zero and using evenness proves \(\int F^2\le K\). On \(S=\{F>1/2\}\), the inequality \(F\le F^2/(4K)+K\) follows by squaring \(F-2K\). Thus \(F\le1/2+F^2/(4K)+K1_S\) everywhere, and `high_mass` gives \(\mu(S)\ge1/(4K)\). The angular ball of radius \(1/(4K)\) has measure \(c\), strictly smaller. The chord inequality \(|\sin(x/2)|\ge\operatorname{dist}(x,0)/\pi\) gives the separation.

When \(\delta<c\), the unsubtracted cosine series with multiplier \(1+e_n\) has the same value at that exterior point, since the original probe vanishes there. This is `signed_full_exterior`. Theorems `exterior` and `full_exterior` package the absolute-value bounds with existential constants. Theorem `profile_le` verifies the hypothesis for the explicit smear, and `full_combined` gives the signed result directly for its squared coefficients under \(2\delta<c\).

This is a Fourier multiplier test on the lattice line \((n,1,1)\). Identifying the multiplier in a given quantum observable and checking the other factors in its commutator are separate steps.
