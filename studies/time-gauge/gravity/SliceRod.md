# Measuring spatial offsets with the gravitational field

Import [SliceRod](SliceRod.lean) and open `ADM.Slice.Rod`. All statements concern the marked vacuum chart with its bounded continuation. The mark fixes the axes. Translations remain a constraint. We can read a relative position on the physical Hilbert space and still have a nonzero unequal-time commutator at maximally separated arguments.

## What is measured

Let \(q_x(z)\) be the \(01\) spatial metric component at \(x\) reconstructed from the label \(z\) at the specified log scale. Write \(d z\) for the translation action and \(d\mu(d)\) for normalized Haar measure on the three-torus. An [origin](SliceRodBase.lean) assigns a bounded continuous nonnegative function \(p\) to the labels with
\[
 \int p(d z)\,d\mu(d)=1\qquad\text{for every }z.
\]
The same rule applies at all offsets in a reading, including on orbits with stabilizers. A symmetric geometry needs no unique distinguished point. The [invariant score](SliceRodBase.lean) is
\[
 S_p q_x(z)=\int p(d z)q_x(d z)\,d\mu(d).
\]
Here \(p\) can depend on the entire gravitational configuration. It weights **possible origins**, independently of the quantum input vector. With anti-Wick quantization \(T\), physical embedding \(J\) and full propagator \(U_t\) from the reference slice, the [operator](SliceRodMeter.lean) is
\[
 R_t^p(x)=J^*U_t^*T(p q_x)U_t J .
\]
`Origin.reduce` replaces the compressed symbol by its invariant score. This is a bounded self-adjoint observable on translation-neutral states. Products in the theorem below are taken **after** compression.


## A reference with a measurable contrast

Take \(p=1+\lambda(q_0-\bar q)\) with \(\bar q\) the spatial average and \(\lambda=(1+2|B|)^{-1}\), where \(B\) bounds \(|q_0|\) over labels. Translation covariance gives that same bound at every point, so \(0<p<2\). [`auto_score`](SliceRodAuto.lean) and [`contrast`](SliceRodCorrelation.lean) give
\[
 S_p q_x=\bar q+\lambda(\overline{q\,q(\cdot+x)}-\bar q^2),\qquad
 S_p q_0-S_p q_x=\tfrac{\lambda}{2}\overline{(q-q(\cdot+x))^2}.
\]
This detects separation while giving identical scores at \(x\) and \(-x\). The [single-mode witness](SliceRodVariation.md) satisfies the reconstructed vacuum constraints and distinguishes \(0\) from \(\pi e_2\) for each frame and width. It supplies data on each scale separately. We do not assume these data form a single evolving solution.

Two different quantum tests follow.

* [`metric_contrast`](SliceRodScale.lean) gives a strict expectation gap at each \(h>0\). We use the vacuum at the read time, transported back to the preparation slice. The proof uses positivity and [full support of the vacuum measure](SliceRodVacuum.md). There is no uniform size estimate for this vacuum gap.
* [`gap_pos` and `concentrate_gap`](SliceRodLimit.lean) give \(L>0\) and \(\|(\Delta_h-L)\psi_h\|\to0\) as \(h\downarrow0\). Here \(\Delta_h\) is the difference of the two readings at the measurement slice. Fix the reference in classical units, \(p_h(z)=p_1(\sqrt h\,z)\). The unit states \(\psi_h\) are translation-neutral packets centered on the balanced wave orbit. This preparation tests one fixed scale and does not by itself estimate time.


## What changing the origin cannot remove

Integrate \(R_t^p(x)\) over \(x_1,x_2\) at fixed \(x_0\). The [plane identity](SlicePlaneSeparation.md) removes the spatial argument of the raw metric by transversality. The weight factors out of both angular averages. Orbit normalization then removes it from the invariant symbol. Hence [`physical_plane`](SliceRodMeter.lean) recovers exactly the same physical shear \(G_t\) on every plane for every origin rule.

Under the chart and `WaveBounds` assumptions there are \(C,D>0\) such that, for all sufficiently small \(h>0\) and **each** pair of distinct \(r,t\in[-D,D]\), there is one physical unit input \(v\) with the following property. For **all** origins \(p,q\) and all first coordinates \(b,e\), some \(x_0=b,y_0=e\) satisfy
\[
 |\langle v,[R_r^p(x),R_t^q(y)]v\rangle|>C h|t-r|.
\]
See [`both`](SliceRodBoth.lean) and [`obstruction`](SliceRod.lean). Fixing \(b=\pi,e=0\) forces the maximum half-chord distance of one. The state is chosen before the references. The sites may depend on them. For the same reference at both times, even a configuration-dependent choice of origin in this class cannot enforce exact spacelike commutation for all offsets.

This result is specific to the calibrated marked metric, rigid translations and bounded orbit densities. The arguments measure offsets from a global reference. The theorem gives no superluminal protocol or constraint on every dynamical frame. Compare [Goeller, Höhn and Kirklin on dynamical frames](https://arxiv.org/abs/2206.01193) and [Donnelly and Giddings on the support of gravitational dressings](https://arxiv.org/abs/1607.01025). The hypotheses and algebras differ.
