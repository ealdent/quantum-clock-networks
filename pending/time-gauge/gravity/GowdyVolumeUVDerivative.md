# The regular radiation vacuum has a nonzero velocity

Use the [canonical shear](GowdyVolumeUVShear.md) at both endpoints. Put $\nu=n+1$ and let $|1_n\rangle$ mean one right mover and one left mover at $\nu$, with every other oscillator in the ground state. For **every signed** $k\ne0$ and every initial log area $A$, the full infinite product satisfies the following strong derivative in the radiation Hilbert space.

$$
\left.\partial_b S_{\rm reg}(k;A,b)\Omega\right|_{b=A}
 = k\,T_A,\qquad
 T_A=-\frac{i e^{-A}}{32\pi}\sum_{n\ge0}\frac{|1_n\rangle}{n+1}.
$$

Lean gives [the limit of the partial sums and the derivative](GowdyVolumeUVDerivative.lean), and [orthogonality and the exact norm](GowdyVolumeUVDerivativeNorm.lean)
$$
\langle\Omega,T_A\rangle=0,\qquad
0<\|T_A\|^2=\left(\frac{e^{-A}}{32\pi}\right)^2\sum_{n\ge0}\frac1{(n+1)^2}.
$$
The positive finite series is left unevaluated in the proof.

## Passing through the infinite product

Convergence at each fixed time alone would give no derivative. The [short spinor estimate](GowdyVolumeUVSmoothBoundBase.lean) controls the reciprocal of the first component. It implies a [complex overlap estimate](GowdyVolumeUVSmoothBound.lean) uniform in $0<|k|\le K$, for $b$ near $A$,
$$
|1-\langle 0,S_{{\rm reg},n}(k;A,b)0\rangle|
\le C(A,K)\,(b-A)^2/(n+1)^2.
$$
The [norm of the omitted tail](GowdyVolumeUVTailDeriv.lean) on each fixed finite tensor word is therefore at most $\epsilon |b-A|$ for all sufficiently large cutoffs. The [finite derivatives](GowdyVolumeUVFiniteDeriv.lean) and [common limit of slopes](GowdyVolumeUVDerivativeLimit.lean) give [strong differentiation](GowdyVolumeUVDerivativeProduct.lean). The argument applies to [every finite word of squeezed rays](GowdyVolumeUVDerivativeWord.lean).

This calculation prepares the vacuum in the regular variables at $A$. The [linear loss of vacuum probability](GowdyVolumeUVCusp.md) used the vacuum in the previous variables. Preparation and the choice of scale detector must both be specified when comparing the two.
