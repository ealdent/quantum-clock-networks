# What changes when the momentum is sheared?

A time-dependent shear removes the pair creation term of order one in frequency. It also moves the coordinate conjugate to scale momentum. Both effects are needed when asking whether the [detector reversal](GowdyVolumeUVSingle.md) depends on a choice of field variables.

## Full one-form

Start with the [scaled variables](GowdyVolumeUVSum.md). For each real mode of frequency $\nu>0$ put
$$
 \alpha_\nu(b)=\frac{e^{-b}}{8\pi\nu},\qquad
 g=k\alpha_\nu,\qquad
 \Pi=P+gQ,\qquad
 \bar G=G+\tfrac12\sum_{\text{real modes}}\alpha_\nu Q^2 .
$$
Set $\alpha_0=0$. Each nonconstant mode contributes
$$
 H'_\nu=\frac{2\pi\nu e^b}{k}(\Pi^2+Q^2)+\frac{g}{4}Q^2.
$$
The [path identity](GowdyVolumeUVChartForm.lean) is
$$
 \sum P\,dQ-k\,dG-H\,db=\sum\Pi\,dQ-k\,d\bar G-H'\,db.
$$
It holds on finite trigonometric spaces with arbitrary variation of $k\ne0$. The [ADM version](GowdyVolumeUVChartADM.lean) keeps the global $-3k/4$, the homogeneous kinetic term and the circle translation charge. The shear may be treated as time dependent at fixed momentum. Once different momenta interfere in a scale measurement, dropping the shift of $G$ would change the observable.

## Coefficients, phases and the full tower

For a cosine and sine pair write $D=Q_c^2+Q_s^2$ and $w=8\pi\nu/k$, so $g=e^{-b}/w$. The [formal oscillator identity](GowdyVolumeUVAffine.lean) gives
$$
 H_{\rm reg}=\frac{w e^b}{2}(N_++N_-)+\frac g4(D-1),\qquad
 D-1=N_++N_-+B_+^\dagger B_-^\dagger+B_+B_-.
$$
The [vacuum energy](GowdyVolumeUVChartPair.lean) left after the earlier zero-point subtraction is $g/4$ per pair. Its integral is $\theta=(g(a)-g(b))/4$, exactly the [tower phase correction](GowdyVolumeUVChart.lean). The centered shear removes the vacuum part of $D$ in its generator. The energy and endpoint terms have different factors of two. The finite one-form calculation and this ordering convention fix the accounting, without claiming a unique finite energy convention.

The [unitary shear](GowdyVolumeUVPush.lean) is constructed directly on the squeezed-state labels. The [centered operator](GowdyVolumeUVDressBase.lean) multiplies it by $e^{-ig/2}$. Its vacuum overlap differs from one by at most $g^2/4$, giving a [convergent infinite product](GowdyVolumeUVDress.lean) $C(k,b)$ that is a strongly continuous group in $k$. The [transformed tower](GowdyVolumeUVShearTower.lean) satisfies
$$
 S_{\rm reg}(k;a,b)=C(k,b)\,S(k;a,b)\,C(k,a)^* .
$$
This is an equality on all radiation vectors. The [spinor equations](GowdyVolumeUVShearEvolve.lean) and [one-pair strong derivative](GowdyVolumeUVShearGenerator.lean) verify the action of $-iH_{\rm reg}$ on squeezed rays. The off-diagonal coefficient on the vacuum is now $-ig/4$, which decays as $1/\nu$. The nonsummable change of the zero point has not been interpreted as a finite geometric displacement.

For the fixed-background canonical-momentum question see [Cortez, Mena Marugán and Velhinho, Appendix B](https://arxiv.org/pdf/gr-qc/0702117#page=12). The extra comparison here varies the signed global momentum and keeps its conjugate coordinate.
