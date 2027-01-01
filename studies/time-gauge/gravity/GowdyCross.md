# Two interacting gravitational polarizations

The orbit metric need not be diagonal in any fixed basis. With scale $L>0$, area $R=LT$ and positive time $T$, the line element is

$$
L\left[e^{\gamma-\phi}(-dT^2+dx^2)
+T^2 e^{-\phi}dy^2+e^\phi(dz+\psi\,dy)^2\right].
$$

[Curvature](GowdyCrossRicci.lean) computes the inverse, the connection and the vacuum condition for this metric. The area density has squared gradient $-L/e^{\gamma-\phi}$. This supplies a timelike geometric variable throughout the chosen chart. It does not establish that arbitrary vacuum spacetimes admit such a chart.

## The nonlinear equations

Set $W=e^{2\phi}/T^2$ and $\mathcal L f=f_{TT}+f_T/T-f_{xx}$. Vanishing of every Ricci component is equivalent to the [four equations](GowdyCrossBase.lean)

$$
\begin{aligned}
\mathcal L\phi &= W(\psi_T^2-\psi_x^2),&
\mathcal L\psi &= -2[(\phi_T-1/T)\psi_T-\phi_x\psi_x],\\
\gamma_T &= \tfrac T2[\phi_T^2+\phi_x^2+W(\psi_T^2+\psi_x^2)],&
\gamma_x &= T(\phi_T\phi_x+W\psi_T\psi_x).
\end{aligned}
$$

Constant $\psi$ gives the polarized equations. The [mixed curvature test](GowdyCrossRank.lean) detects a genuinely second direction. At a regular point with $T>0$,

$$
R^0{}_{123}\ne 0\quad\Longleftrightarrow\quad
(\phi_T-1/T)\psi_x-\phi_x\psi_T\ne0.
$$

Then no constant invertible real change of the two Killing directions diagonalizes the orbit block in a neighborhood. This rules out even more changes than those preserving the torus lattice. The converse statement for a single point concerns simultaneous diagonalization of the value and first derivatives only. The [neighborhood test](GowdyCrossRankShape.lean) uses the whole image of $(\psi,T e^{-\phi})$.

A separate construction [integrates the dual](GowdyCrossDual.lean) of a polarized seed $f$ via $\psi_T=T f_x,\ \psi_x=T f_T$. Periodicity requires exactly zero integrated seed momentum on one slice. The [transformation](GowdyCrossMap.lean) $\phi=-\log\cosh f$ preserves both sources for $\gamma$ pointwise. It generates a restricted family. See [Rendall and Weaver](https://arxiv.org/pdf/gr-qc/0103102#page=3) for the Gowdy transformations and [paper record](https://consensus.app/papers/rendall-weaver-manufacture-of-gowdy-spacetimes-with-spikes/w:09100aee-59bc-4d4e-a83c-f861951c5c2e/?utm_source=chatgpt).

## Hamiltonian and gravitational constraints

For orientation $\epsilon=\pm1$, [the integrated ADM one-form](GowdyCrossADMExact.lean) includes the second canonical term $\int M\,\delta\psi$ with $M=\epsilon L e^{2\phi}\psi_T/T$. With $q=\sqrt R\,\phi$ the extra terms in the area Hamiltonian are

$$
\epsilon\int_0^{2\pi}\left(\frac{R e^{-2q/\sqrt R}M^2}{2L^3}
+\frac{L e^{2q/\sqrt R}\psi_x^2}{2R}\right)dx.
$$

The calculation retains the endpoint derivative and the momentum conjugate to $\log L$. The [converse](GowdyCrossADMConverse.lean) recovers all vacuum equations from the area evolution including the scale equation and local constraint. For periodic $C^2$ wave histories and any prescribed scale momentum on one slice, [`Slice.completion_iff`](GowdyCrossADM.lean) gives a unique periodic vacuum completion on $T>0$ precisely when the canonical field equations hold and **one** total translation charge vanishes,

$$\int_0^{2\pi}(p q_x+M\psi_x)\,dx=0.$$

The two charges can cancel each other. Imposing zero separately on each polarization would exclude data. This is classical reduction in a fixed symmetry class. The polarized quantum propagator does not supply the nonlinear quantum evolution.
