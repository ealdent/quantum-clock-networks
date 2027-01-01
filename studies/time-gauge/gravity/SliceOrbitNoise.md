# What a commuting measurement must lose

Fix a moving vacuum solution (`Motion.Launch`), its clipping window and wave bounds. Write \(Y\) for its initial dimensionless shear and \(R(t)\) for the evolved operator in [the pulse experiment](SliceKick.md). Let \(0<L<\mathrm{speed}\). The same positive upper threshold on \(h\) works for all the following experiments (`Kick.detection`, using [the velocity estimate](SlicePulseRate.md)).

| Target \(R\) | Lower bound \(W\) on the absolute change of its mean |
|---|---|
| \(R(t)\) | \(L\lvert t\rvert\) |
| \(R(t)-R(s)\) | \(L\lvert t-s\rvert\) |
| \(\dot R(t)\) | \(L\) |

Both times range over the full closed launch interval. All commutators here are against \(Y\). The initial vacuum and its pulsed version suffice for these changes of the mean.

## Why a single ensemble suffices

For \(v_r=\exp(i r apY/h)\Omega\) let \(e_r(S)=\mathrm{Re}\langle v_r,Sv_r\rangle\), \(\Delta(S)=e_1(S)-e_0(S)\), \(M(D)^2=\int_0^1\|Dv_r\|^2dr\). The variable \(r\) is the fraction of the pulse applied to the initial vacuum. With the inner product linear in its second slot, differentiating in this parameter gives the exact identity (`ray_identity`)
\[
 \Delta(S)=\frac{ap}{h}\int_0^1 \mathrm{Im}
   \langle v_r,(YS-SY)v_r\rangle\,dr .
\]
No derivative of the semiclassical remainder enters this identity.

Let \(J\) be any isometry from the physical space into an apparatus Hilbert space. Take commuting bounded self-adjoint outputs \(A,B\). Write \(C_A=J^*AJ\), \(D_A=AJ-JY\), \(L_A=AJ-JC_A\), and analogously for \(B\) with target \(R\). Let \(d=\sum_{r=0,1}|e_r(C_B)-e_r(R)|\). Only two state preparations enter the bias \(d\), with \(d\le 2\|C_B-R\|\). The exact identity, [compression algebra](SliceLeak.md) and integral Cauchy–Schwarz give (`Detects.first`, `Detects.center`)
\[
 W\le d+\frac{2a|p|}{h}M(D_A)\,
   \left(\int_0^1\|(B-b(r)I)Jv_r\|^2dr\right)^{1/2}.
\]
The centering \(b\) can be any continuous real function. Taking zero allows replacement of the last factor by \(\|B\|\). A zero initial error forces the later reading to have a mean error of at least \(W/2\) in one of the two preparations. For binary readouts with yes probabilities \((1+e_r)/2\), this is a probability error of at least \(W/4\) (`Detects.calibrated`). The binary interpretation presumes the means are in \([-1,1]\), guaranteed for contractions (`yes_range`). The general inequality has no such restriction.

## Exact first moments still cost variance

Suppose \(C_A=Y\). The product bound improves to
\(W\le d+(2a|p|/h)M(L_A)M(L_B)\).
If also \(C_B=R\), then \(d=0\). The two noises obey
\[
 2M(L_A)M(L_B)\ge \frac{Wh}{a|p|},\qquad
 \max(M(L_A),M(L_B))\ge\sqrt{\frac{Wh}{2a|p|}} .
\]
Both are nonzero whenever \(W>0\). Here \(a,h>0\), \(p\ne0\), and `ensemble_variance` identifies \(M(L_A)^2\) with the ensemble mean of
\(J^*A^2J-(J^*AJ)^2\). This is the excess of the recorded second moment over the second moment of the compressed operator. A sharp apparatus can thus produce noisy physical data. Identifying only the two compressed first moments would miss this possibility.

`Kick.history` in [SliceOrbitNoiseHistory.lean](SliceOrbitNoiseHistory.lean) applies these bounds to a fixed positive normalized measurement of a compact family of geometries. The two-site and affine-mark tests on embedded lifts make the initial spatially averaged shear commute with **every** continuous function of the same history label under that measurement. The later statistic can be chosen arbitrarily. The theorem takes the measurement and the embedding after \(h\) and \(t\) are specified, so neither needs to be fixed in the limit. Physical calibration remains a separate premise. No error for a general apparatus follows from a historical label alone.

## Relation to measurement uncertainty

Joint measurement bounds from dilation and intrinsic noise have a substantial literature. See [Polterovich, `2](https://arxiv.org/abs/1206.3707) for the unsharpness principle and [Busch, Lahti and Werner](https://arxiv.org/abs/1312.4393) for the interpretation and limitations of noise-operator errors. These estimates concern the specified pulse ensemble. In particular \(M(D_A)\) is a norm of a vector difference. It need not equal the error of any operational comparison of two independently sampled outcome distributions. The endpoint probability statement uses only expectations in separate experiments. What fixes the right scale for this particular problem is the uniform nonzero vacuum Einstein response to the pulse, including the short-time velocity bound, together with calibration of the spatial metric. The argument supplies a lower bound, with no optimality or finite-sample claim.
