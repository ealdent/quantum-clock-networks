# Compact fourth-order tidal smear on a circle

Import `SliceWeylSmear` and open `ADM.Slice.Tidal.Smear`. The modules in dependency order are `SliceWeylSmearBase`, `SliceWeylSmearWindow` and `SliceWeylSmear`. They use the existing zero-mass scalar wave kernel in `SliceWeylScalar` and the box autocorrelation in `SliceWaveSharpCorrelation`.

For $0<\delta\leq1$, `profile hd hu : Profile δ` has explicit coefficients

$$
 a_n=|\widehat B_{\delta/2}(n)|^2
       \operatorname{sinc}(|n|\delta/4)^4,\qquad
 \operatorname{sinc}(u)=\frac{\sin u}{u},\qquad \operatorname{sinc}(0)=1 .
$$

Here $B_r$ is the normalized indicator of the closed arc of angular radius $r$ for Haar probability on the circle of period $2\pi$. The coefficients are real, even and nonnegative. The zeroth coefficient is one. On the initial arc the real part of the first Fourier character is at least $1/2$ by the circle chord estimate. Consequently the first coefficient is strictly positive.

`window_support` applies the already verified massless one-dimensional velocity propagator for duration $t>0$, divided by $t$. This multiplies by $\operatorname{sinc}(|n|t)$ and increases the half-chord support bound by at most $t/2$. Starting with bound $\delta/2$, four steps with $t=\delta/4$ give bound $\delta$. The estimate $|n|\,|\operatorname{sinc}(|n|t)|\leq1/t$ gives absolute summability of the fourth moment using just summability of the initial box power spectrum.

For `p : Profile δ` the conclusions `p.power_sum hj` and `p.power_zero hj x hx` hold for every natural $j\leq4$ and $\delta<|\sin(x/2)|$.

$$
 \sum_{n\in\mathbb Z}|n|^j a_n<\infty,\qquad
 \sum_{n\in\mathbb Z} n^j a_n e^{inx}=0 .
$$

The differentiated sums use uniform summable envelopes at each order and differentiation of the zero function on the open exterior. No assertion is made about a boundary derivative beyond order four. The support is that of the Fourier synthesis of the power coefficients. The construction concerns one spatial coordinate.

All three modules passed serial `lean --trust=0 -DwarningAsError=true -j2` with printed dependencies limited to `propext`, `Classical.choice` and `Quot.sound`.
