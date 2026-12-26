# What can hide between two tests?

[Study 26](README.md) · [Cut test](Splicing.md) · [Independent integrations and stationary checks](checks/splicing.py)

Suppose a clock passes the tests of [Splicing](Splicing.md) on the grid $0=x_0<\cdots<x_n=1$. How far can the true endpoint map be from the one predicted by the visible coupling? The answer has a first-order amplitude scale inside a gap and a second-order phase scale when the state returns. **A test of populations alone can miss the entire endpoint error.**

## 1. Worst-case bounds

Write $P'=KP$, $P(0)=I$ for the prediction from the bare frame. Let $Z$ be the observed overlap of the fully controlled history with the bare history, so $Z(x_j)=U_j$ at each tested cut. Use
$$
\theta(V,U)=\sup_{\|u\|=1}\arccos\operatorname{Re}\langle Vu,Uu\rangle,\qquad
B(m)=\pi-\sqrt{\max(0,\pi^2-m^2)}.
$$
Here the two maps being compared are isometries. In particular $\|V-U\|=2\sin(\theta/2)$. An overall phase is only physical with an appropriate reference. The examples can put the phase on one input and leave a second input alone.

Let $h_j=x_{j+1}-x_j$, $M\ge\|T\|$ and $\eta(x)$ be distance to the closest tested cut. For any unit input $u$,
$$
\begin{aligned}
1-\|Z(x)u\|^2&\le\sin^2(\min(M\eta(x),\pi/2)),\\
\theta(P(1),U_1)&\le \min\left(\pi,\ \sum_{j=0}^{n-1} B(Mh_j)\right),\\
\|P(1)-U_1\|&\le (M^2/\pi)\sum_j h_j^2 .
\end{aligned} \tag{1}
$$
The first bound concerns the conditional column at a reading. Integrate it against $\mu$ for a probability in the whole normalized history. The second bound is exact as a universal bound. A construction below attains it for each schedule whenever $\sigma\max h_j\le1$, including **all** schedules at $\sigma\le1$. For larger cells the upper bound survives. We have not proved sharpness for every fixed large $\sigma$ and coarse grid.

For fixed $n$, equal spacing minimizes the angle bound. With equal gaps the answer is $\min(\pi,n B(M/n))$. It falls strictly below a full sign reversal exactly when
$$
M^2<\pi^2(2n-1).
$$
For large $n$ it is $M^2/(2\pi n)+O(M^4/n^3)$ at fixed $M$. The result concerns the largest possible discrepancy consistent with **passing the spectral and weight tests**. If one has additionally measured the complex $U_j$, one can of course compare those maps directly with the prediction.

## 2. The missing norm pays for the error

At a typical interior reading use isometric frames $L,J,V,I'$ for $\Phi_0,\Psi_0,\Phi_1,\Psi_1$. The equal overlaps $L^\dagger V=J^\dagger I'=Z$ give
$$
\|(V-LZ)u\|^2=\|(I'-JZ)u\|^2=1-\|Zu\|^2.
$$
Use the two equations (5) of [Splicing](Splicing.md) together. Then
$$
2(Z'-KZ)=L^\dagger T(I'-JZ)-J^\dagger T(V-LZ),\qquad
\|(Z'-KZ)u\|^2\le M^2(1-\|Zu\|^2). \tag{2}
$$
The average here is important. A single equation would leave a term even on the visible frame that need not be skew-adjoint.

On one gap rescale to $0\le t\le1$. Let $z(t)=P^\dagger Z u$ there, $m=Mh_j$. It is a curve in the closed unit ball with unit endpoints and
$$
\|z'\|^2\le m^2(1-\|z\|^2).
$$
Test it against any unit vector $y(t)$ on a great circle of speed $w$. For $f=\operatorname{Re}\langle y,z\rangle$, orthogonality of $y'$ to $y$ gives
$$
|f'|\le w\sqrt{\|z\|^2-f^2}+m\sqrt{1-\|z\|^2}
\le\sqrt{w^2+m^2}\sqrt{1-f^2}.
$$
Thus $\arccos f$ is Lipschitz with constant $\sqrt{w^2+m^2}$. Apply the chain rule to $\arccos(q f)$, $0<q<1$, integrate the bound, and take $q\uparrow1$. This works also for absolutely continuous paths. With $y$ constant equal to the nearer endpoint it proves the leakage estimate.

For the endpoint angle $\theta=\arccos\operatorname{Re}\langle z(0),z(1)\rangle$, take the **shorter arc from $z(0)$ to $-z(1)$**. It has speed $w=\pi-\theta$. When $\theta=\pi$ the test vector is constant. When $\theta=0$ the result is immediate. The scalar overlap goes from 1 to $-1$. Therefore
$$
\pi\le\sqrt{(\pi-\theta)^2+m^2},\qquad \theta\le B(m).
$$
The spherical triangle inequality gives (1), using also $2\sin(\theta/2)\le\theta$ and $B(m)\le m^2/\pi$. The shape $\sqrt{\theta(2\pi-\theta)}$ also appears in the [isoholonomic inequality for closed pure-state paths](https://arxiv.org/pdf/2412.12013#page=2) and [cyclic quantum systems](https://arxiv.org/abs/2506.10215). Here the derivation starts with a contractive overlap, without a prescribed horizontal lift or an initial hypothesis of a cyclic evolution.

Equal spacing follows without taking derivatives at the singular point. Any $m_j\ge\pi$ incurs the full cap. Otherwise let $m_j=Mh_j$, $\bar m=M/n$. Expanding $(\pi-B(m_j))^2=\pi^2-m_j^2$ gives
$$
2(\pi-B(\bar m))\Big(\sum_j B(m_j)-nB(\bar m)\Big)
=\sum_j(m_j-\bar m)^2+\sum_j(B(m_j)-B(\bar m))^2 .
$$
This also proves strictness below the cap for nonuniform gaps at $M>0$.


## 3. A stationary model attaining the bound

**The hidden channel.** Start with the canonical visible doublet, one input. Add a separate pair of components on each open gap $(l,r)$ with the same interior weight $\rho$, no atoms and the same first-order expression. Use a zero left trace for the first component and a zero right trace for the second. The derivative on the former domain is onto by taking a primitive from $l$, with zero kernel. Its adjoint has the latter domain. These dark pairs have no stationary zero mode. The coordinate $X$ acts by multiplication on all components.

For completeness, they have absolute gap at least $\sigma$ when $\sigma(r-l)\le1$. Pass to the unweighted current $v$ by multiplying by $\sqrt\rho$, and write $w=R'/R$ for the shape in [Continuum](Continuum.md). The adjoint derivative becomes $-v'+wv$ with $v(r)=0$. Since $w'=\sigma^2-w^2$ and $w(l)\ge-\sigma$,
$$
\begin{aligned}
\int_l^r \big(|-v'+wv|^2-\sigma^2 |v|^2\big)
&=\int_l^r |v'|^2+w(l)|v(l)|^2\\
&=\int_l^r \left|v'+\frac{v(l)}{r-l}\right|^2+
 \left(w(l)+\frac1{r-l}\right)|v(l)|^2\ge0 .
\end{aligned}
$$
Use real and imaginary parts and density of smooth functions with the indicated trace. The derivative and its adjoint have the same nonzero singular spectrum.

**How to hide a phase.** In each gap, allow the visible and dark copies to mix by the same unitary matrix $O$ on both components. In rescaled position $t$, prescribe $O'=\Omega O$ starting at the identity, where for $0\le m\le\pi$ and $w=\sqrt{\pi^2-m^2}$,
$$
\Omega(t)=
\begin{pmatrix}
0&-m e^{-2iwt}\\
m e^{2iwt}&0
\end{pmatrix}.
$$
The first column is
$$
z=e^{-iwt}\left(\cos(\pi t)+i(w/\pi)\sin(\pi t)\right),
\qquad y=e^{iwt}(m/\pi)\sin(\pi t).
$$
It starts at $(1,0)$ and ends at $(e^{i B(m)},0)$. The other column is $(-\bar y,\bar z)$. For concatenation multiply on the right by the incoming diagonal phase matrix, carrying the accumulated visible phase into each next gap. At every tested cut the copies are unmixed. Both visible components have continuous traces across cuts, and the separate dark boundary conditions are preserved. Apply the endpoint visible phases also to the atoms.

Conjugation by $O$ therefore preserves the domain and gives $D_1=D_0+T$ with
$$
T=-\Gamma\Omega/h_j
$$
on that interval and zero on the atoms. The commutator acts on the two derivative components, $\Omega$ on the copy index. They commute and are skew-adjoint, so $T$ is Hermitian. Its norm is $m/h_j$ on the cell. The bare visible compression gives $K=0$. Stopping the control at any **tested cut** amounts to continuing with a constant diagonal multiplier beyond it. Thus the full spectrum, kernel size and both endpoint weights pass all tests even though the output has acquired a phase.

For target angles $0\le\theta_j\le B(Mh_j)$ choose $m_j=\sqrt{\theta_j(2\pi-\theta_j)}\le Mh_j$. Reduce the angles proportionally if their sum would exceed $\pi$. This realizes the entire capped sum in (1). A second uncoupled input converts the phase to a relative phase. A real rotation out and back, with angular speed at most $M$ in the actual coordinate and angle $\min(M\eta,\pi/2)$, attains the leakage bound. Sharpness of the angle and leakage bounds need not occur on the same path.

**A further cut can see the excursion.** Stopping inside a pulse, the zero-mode first column continues with constant visible and hidden amplitudes until the end of that cell. If the hidden amplitude there is nonzero, subsequent cells with no control keep just the visible value. The old right atom weight is multiplied by $|z|^2$ before normalization. The left atom is unchanged before normalization, so their ratio fails the test. The example has an observable failure mode, despite having exactly the required spectrum at all the original settings.

## 4. Proof record

* [TransportPath](formal/TransportPath.lean) and [FrameLeak](formal/FrameLeak.lean) give (2) and rescale a cell. [ArcBound](formal/ArcBound.lean), [Moving](formal/Moving.lean), [Reference](formal/Reference.lean), [Crossing](formal/Crossing.lean) and [Excursion](formal/Excursion.lean) prove the speed limits, including singular endpoints. The Lean calculus version uses continuous paths differentiable on open cells. The absolute-continuity extension above uses the a.e. chain rule and fundamental theorem.
* [Sphere](formal/Sphere.lean), [Grid](formal/Grid.lean), [Spacing](formal/Spacing.lean) and [WorstGrid](formal/WorstGrid.lean) prove angular addition, the finite-grid bounds, the spacing cost, pulse allocation and the exact reversal threshold.
* [Pulse](formal/Pulse.lean) and [SharpPulse](formal/SharpPulse.lean) verify the complex equations, normalization and attainment. [Drift](formal/Drift.lean) and [HiddenCell](formal/HiddenCell.lean) verify the smooth real gap calculation. The self-adjoint domains, convergence and gluing of the stationary operator are written arguments.
* [Numerical checks](checks/splicing.py) independently integrate the two-channel equations. They also construct a staggered derivative matrix with the atom weights and a left-pinned hidden channel. Its null vector is obtained by singular value decomposition. The discrete gap converges at second order over the tested meshes. Complete pulses preserve its entire singular spectrum and endpoint probabilities, while stopping at the midpoint changes the probabilities. These finite meshes check the mechanism. They lack the positive asymptotic detuning length of the continuum.
