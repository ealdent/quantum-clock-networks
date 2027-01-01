# One geometric probability after the field tests

The [forward field measurements](GowdyVolumeUVForecast.md) leave the freedom to change the phase at each signed scale momentum $k$. In the same balanced-sector model, one additional exact probability per chosen interval decides whether this freedom changes any physical ray.

## Specification

Take a reference unitary propagation $D$ obeying the one-pair laws. A competing continuous unitary propagation $E$ agrees with its binary field statistics for every normalized input over the short forward windows in `Forecast`. For the interval from $a$ to $b$ use the reference to prepare
$$
 X=D(b,a)(f\otimes\Omega),\qquad f(k)=\pi^{-1/4}e^{-k^2/2}.
$$
Here $\Omega$ is the radiation vacuum. [Lean checks](GowdyVolumeUVVolumeUnique.lean) normalization and the reference output $D(a,b)X=f\otimes\Omega$. The input depends on the reference and the endpoints, and is fixed before evaluating the candidate.

Measure the original log-volume coordinate $q$ in the stated Fourier convention. Accept with probability $e^{-q^2}$ conditional on the outcome. The width is one in these units. Equivalently the total acceptance probability on a normalized state $Y$ is
$$
 A(Y)=\int_{\mathbb R} e^{-q^2}\,\|(\mathcal F Y)(q)\|^2\,dq.
$$
[`calibrated_iff` and `accept_range`](GowdyVolumeUVOneTest.lean) prove the clock assignment is fixed, $0\le A\le1$, and
$$
 A(E(a,b)X)=A(f\otimes\Omega)
 \quad\Longleftrightarrow\quad
 \exists\,z\in\mathbb C,\ |z|=1,\ \forall Y,\ E(a,b)Y=zD(a,b)Y .
$$
One probability means an ensemble probability. A single binary outcome cannot certify equality.

## Why the test works

The [remaining relative unitary](GowdyVolumeUVPacketImage.lean) multiplies each momentum fibre by a scalar $c(k)$ of modulus one. For this input the candidate output is $y\otimes\Omega$ with $y(k)=c(k)f(k)$. Define
$$
 d(k,l)=f(k)f(l)-\operatorname{Re}(\overline{y(k)}y(l)),\qquad
 w(t)=\frac{e^{-t^2/4}}{2\sqrt{\pi}} .
$$
We have [two pointwise inequalities](GowdyVolumeUVGaussianIneq.lean), $d(k,l)\ge0$ almost everywhere and $f(k)f(l)\le2w(k-l)$. By [Fourier inversion of the acceptance function](GowdyVolumeUVGaussianRead.lean), the acceptance deficit integrates $w(k-l)d(k,l)$. The [fidelity deficit](GowdyVolumeUVGaussianFid.lean) integrates $f(k)f(l)d(k,l)$. Hence [the quantitative bound](GowdyVolumeUVGaussian.lean)
$$
 1-|\langle f\otimes\Omega,E(a,b)X\rangle|^2
 \ \le\ 2[A(f\otimes\Omega)-A(E(a,b)X)].
$$
Exact agreement forces $y=zf$. Since $f$ is nonzero almost everywhere, the multiplier is that same scalar on all inputs. A small deficit controls the output on the test preparation. It does not bound the operator norm on wave packets concentrated far out in the tails.

The reference-dependent preparation and ideal field tests are substantive assumptions. This is an identifiability result within the reduced quantization. It neither selects a counterterm from first principles nor establishes full quantum gravity.
