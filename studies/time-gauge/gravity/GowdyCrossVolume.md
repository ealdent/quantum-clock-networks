# What survives when both gravitational polarizations interact

The mean of a wave field can [reverse](GowdyCrossClock.md). The volume of the marked areal slices gives a different answer. For every admissible pair of Cauchy data the [volume evolution theorem](GowdyCrossVolumeEvolution.lean) constructs a global vacuum development, a unique slice at **each** geometric log volume, a stable inverse and equations for both canonical field pairs in that clock.

## Which volume

Use $T>0$, $L>0$, $R=LT$, $b=\log R$ and $\langle f\rangle=(2\pi)^{-1}\int_0^{2\pi} f\,dx$. On the [two-polarization metric](GowdyCross.md) the spatial density per unit coordinate area of the two Killing directions is

$$
\rho=L^{3/2}T e^{(\gamma-\phi)/2}.
$$

At each fixed marked $x$, the vacuum equations give

$$
\frac{d\log\rho}{db}=\frac34+\frac14\Big[(T\phi_T-1)^2
 +T^2\phi_x^2+e^{2\phi}(\psi_T^2+\psi_x^2)\Big].
$$

[The pointwise proof](GowdyCrossVolumeDensity.lean) uses the determinant with its off-diagonal term. Averaging this rate with weight $\rho$ proves the same bound for [the log of integrated volume](GowdyCrossVolume.lean). Uniform averaging gives it for **$G=\langle\log\rho\rangle$**, the log of the geometric mean, which we use below. `Volume.G` in the arithmetic calculation denotes the log of the integral. The canonical $G$ is `VolumeForm.atLogArea`. Neither average depends on the residual spatial translation. The local density uses the chosen coordinate. Logs use fixed reference units.

Both functions map the entire real log-area axis bijectively onto $\mathbb R$, with inverse Lipschitz constant $4/3$. The [homogeneous vacuum](GowdyCrossVolumeSharp.lean) with $\phi=\log T+\mathrm{const}$, constant $\psi$ and $\gamma=(\log T)/2+\mathrm{const}$ attains the bound.

For periodic fields there is an additional identity for the geometric mean,

$$
\frac{d^2G}{db^2}=\frac12\left\langle T^2\phi_x^2+e^{2\phi}\psi_x^2\right\rangle.
$$

[Acceleration](GowdyCrossConvexVolume.lean) is nonnegative. [Convexity is strict](GowdyCrossConvex.lean) unless both wave fields are spatially homogeneous for the whole solution. Vanishing acceleration on one slice alone permits nonuniform momenta. Equal slopes at two distinct times force homogeneity. [Attainment of the minimum slope at one time](GowdyCrossConvexClock.lean) forces the minimum rate throughout.

## Put the clock into the gravitational action

Let $\epsilon=\pm1$ and put

$$
 k=4\pi\epsilon L,\qquad q=\phi+\log L,\qquad
 p=\epsilon L(T\phi_T-1),\qquad M=\epsilon L e^{2\phi}\psi_T/T.
$$

[The pullback of the ADM one-form](GowdyCrossVolumeForm.lean) along smooth variations of solutions, with the stated hypotheses for differentiating the circle integral, is

$$
 \int(p\,\delta q+M\,\delta\psi)\,dx-k\,\delta G-H\,\delta b,
\qquad H=P-\frac34 k+\frac Ck,
$$

$$
 P=\int p\,dx,\qquad C=2\pi\!\int\!
  \left[p^2+R^2(q_x^2+e^{-2q}M^2)+e^{2q}\psi_x^2\right]dx\ \ge0.
$$

In particular the canonical momentum of $G$ is **$-k$**. The [chart calculation](GowdyCrossVolumeFormChart.lean) checks $\{k,G\}=1$ directly. [Matching the measured rate](GowdyCrossVolumeSpeed.lean) gives $dG/db=-\partial_k H=3/4+C/k^2=:D$ with $P,C$ held fixed when differentiating. No scalar field or external clock was added.

## Solve for the new Hamiltonian

Let $-E$ denote the momentum of $b$. At fixed data the constraint $E=H$ has [two roots](GowdyCrossVolumeBranches.lean) when $C>0$,

$$
 k_\pm=\frac23\left(P-E\pm\sqrt{(P-E)^2+3C}\right).
$$

Each branch gives one orientation. At $C=0$ there is only $k=4(P-E)/3$ for $P\ne E$, and no nonzero root for $P=E$. Multiplying the equation by $k$ without removing zero would introduce a spurious solution.

[The differential of a nonzero branch](GowdyCrossVolumeDifferential.lean) is
$\delta k=(\delta P-\delta E+\delta C/k)/D$. Thus the generator in volume time is $k$, with $db/dG=1/D$. [The equations on the actual vacuum](GowdyCrossVolumeMotion.lean) read

$$
\begin{aligned}
 D\,dq/dG &=1+4\pi p/k, &
 D\,d\psi/dG &=(4\pi/k)R^2e^{-2q} M,\\
 D\,dp/dG &=(4\pi/k)[R^2 q_{xx}+R^2e^{-2q} M^2-e^{2q}\psi_x^2],&
 D\,dM/dG &=(4\pi/k)e^{2q}(\psi_{xx}+2 q_x\psi_x).
\end{aligned}
$$

This derivation follows the areal development. It does not establish a new unconstrained initial-data theorem at prescribed $G$. The real-number formula for $k_\pm$ also cannot be applied to noncommuting quantum inputs without a construction.

For an earlier canonical treatment with a residual homogeneous constraint see [Mena Marugán](https://arxiv.org/abs/gr-qc/9704041) [[1]](https://consensus.app/papers/marugán-canonical-quantization-of-the-gowdy-model/w:fda8fc3c-f0d2-4fb1-a528-85014d7fee2e/?utm_source=chatgpt). The variables and claims here refer to this repository's marked vacuum reduction. No priority claim is made.
