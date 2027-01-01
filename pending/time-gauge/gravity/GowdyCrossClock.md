# The free mean stops being a clock

[`Fold.collision`](GowdyCrossFold.lean) gives global, periodic, Ricci-flat solutions for which the spatial average of $\phi$ repeats a whole interval of readings. **Fixing both the shift charge and the dilation charge at arbitrary values does not prevent this.** The result concerns the classical mean, not every possible quantum observable.

## What changes in the Hamiltonian

Write $\tau=\log T$, $m=\langle\phi\rangle$, $W=e^{2\phi}/T^2$, with brackets denoting the uniform circle average. [Local conservation](GowdyCrossNoetherLocal.lean) gives two [conserved integrals](GowdyCrossNoetherCharge.lean),

$$
N=\int(T\phi_T-T W\psi_T\psi)\,dx,\qquad
J=\int T W\psi_T\,dx.
$$

The [mean equation](GowdyCrossNoetherMean.lean) becomes

$$
2\pi m'=N+\int T W\psi_T\psi\,dx,\qquad
m''=T^2\langle W(\psi_T^2-\psi_x^2)\rangle .
$$

In the original field coordinates use $p=\epsilon LT\phi_T$ and $M=\epsilon LT W\psi_T$. Put $h=\phi-m$, $p'=p-\langle p\rangle$, $b=e^m\psi$ and $I=e^{-m}M$. At fixed area and scale the [ADM pairing](GowdyCrossMoment.lean), after its boundary term, becomes

$$
P\,\delta m+\int(p'\,\delta h+I\,\delta b)\,dx,
\qquad D=\int I b\,dx,\quad P=\int p\,dx-D=\epsilon L N .
$$

[The log-time Hamiltonian](GowdyCrossMomentEnergy.lean) in these coordinates, before multiplying by the orientation sign, is

$$
\frac{(P+D)^2}{4\pi L}+H_{\rm fields}(L,T;h,p',b,I).
$$

[`Moment.expansion`](GowdyCrossMomentCharge.lean) isolates the extra term $PD/(2\pi L)$. The cyclic variable has a conserved canonical momentum, but its velocity depends on the other variables. The result retains one common translation constraint. It distinguishes the original first field from its time-dependent oscillator normalization, which changes the Hamiltonian by an explicit term.

## A counterexample at every pair of charges

Set $L=T=\epsilon=1$ on the initial slice and choose any momentum conjugate to $\log L$. Take

$$
\phi=\phi_T=0,\quad \psi=A\sin x,\quad \psi_T=B\sin x+C.
$$

The [data](GowdyCrossFoldBase.lean) satisfy the translation constraint. The [global Cauchy theorem](GowdyCrossCauchy.md) supplies the entire vacuum development. At $x=0$ its mixed curvature is nonzero for $A\ne0$. The [exact calculation](GowdyCrossFoldRates.lean) yields

$$
N=-\pi AB,\qquad J=2\pi C,\qquad
m(0)=m'(0)=0,\qquad
m''(0)=\frac{B^2-A^2+2C^2}{2}.
$$

[Choosing amplitudes](GowdyCrossFoldTune.lean) gives any prescribed $N,J$ and any strictly negative acceleration. For $N\ne0$ the acceleration can even be prescribed anywhere on the real line. In the negative case, every neighborhood of $\tau=0$ contains two distinct areas with the same mean, one on a rising branch and one on a falling branch. [`DoubleReadings.no_decoder`](GowdyCrossFold.lean) rules out any single-valued area calibration based solely on the mean, even one fitted to the individual history. The opposite velocities distinguish the two branches if a velocity measurement is added.

An [independent family](GowdyCrossNoether.lean) from the dual of a polarized wave has both charges zero and works at arbitrary positive scale and initial time.

The clock failure does not invalidate the area coordinate. It does preclude importing a free mean evolution into this interacting model without addressing the $D$ term.
