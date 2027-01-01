# Two gravitational waves from a single slice

[`Canonical.cauchy_iff`](GowdyCrossVacuum.lean) is a global initial value theorem in the marked [Gowdy metric](GowdyCross.md). Fix scale $L>0$, initial orbit area $R>0$, orientation $\epsilon=\pm1$ and any real momentum conjugate to $\log L$. Choose two $C^2$ configurations $q,\psi$ and two $C^1$ momenta $p,M$. These conditions are equivalent.

* All four functions are $2\pi$-periodic and $\int(p q_x+M\psi_x)\,dx=0$ over the circle.
* There is a periodic $C^2$ vacuum development for **every** $T>0$ with these data at $T=R/L$. It obeys the canonical area evolution and is unique among vacuum developments with those data and scale momentum in this chart.

The definition of [development](GowdyCrossDevelopment.lean) tests the Ricci tensor of the metric. It does not assume the wave equations or that an area propagator exists. Uniqueness is equality of the three functions on the open positive-time half-plane.

## Why the evolution cannot end at positive time

Write $P=\phi-\log T$. The unknowns in the [first-order system](GowdyCrossChar.lean) are

$$
U_\pm=(A_\pm,B_\pm)=(P_T\pm P_x,\ e^P(\psi_T\pm\psi_x)).
$$

Along the corresponding rays,

$$
(\partial_T\mp\partial_x)U_\pm =
-\frac{U_++U_-}{2T}+B_\mp(B_\pm,-A_\pm).
$$

The last term is orthogonal to $U_\pm$. That cancellation controls the nonlinear evolution even when the waves are large.

1. [Local existence](GowdyCrossExistence.lean) integrates the system on the two families of lines. For $T\ge a>0$ and component bound $B$ at the initial time $s$, the iteration stays within $B+1$ for strip width at most $1/[(1/a+2(B+1))(B+1)]$. The [weighted estimate](GowdyCrossEnvelope.lean) and [Picard argument](GowdyCrossPicard.lean) give a contraction factor of $1/2$ for the functions divided by $2\cosh(2K(T-s))$, with $K$ a Lipschitz constant of the source. This also solves the linearized problem on arbitrary compact positive-time strips.
2. [Characteristic energies](GowdyCrossEnergyIdentity.lean) satisfy $(\partial_T\mp\partial_x)|U_\pm|^2=-(|U_\pm|^2+U_+\cdot U_-)/T$. If both initial squared norms are bounded by $B_0$, [cone estimates](GowdyCrossEnergy.lean) bound them by $B_0$ in the future and $s^2B_0/T^2$ in the past. [Stability](GowdyCrossEnergyStability.lean) gives uniqueness. [Gluing](GowdyCrossGlue.lean) therefore reaches every compact positive interval.
3. [Differentiating the solution](GowdyCrossSmooth.lean) uses spatial translates and a solution of the linearized problem to control the difference quotient. The line equations then give the time derivative. [Recovery](GowdyCrossRecover.lean) reconstructs the two $C^2$ fields and checks their derivatives. [`Char.solve`](GowdyCrossGlobal.lean) now needs only the periodic data.
4. [Inverting the momenta](GowdyCrossData.lean) puts canonical data into this theorem. [Completion](GowdyCrossADM.lean) recovers the final metric function, including its integration constant.

## A test that requires both polarizations

In [`travelling_vacuum`](GowdyCrossTravelling.lean) set $R=L=\epsilon=1$, $q=\psi=\sin x$, $p=\cos x$ and $M=-\cos x$. The translation charges are exactly $\pi$ and $-\pi$. Their sum vanishes, so the metric exists at every positive area for each choice of scale momentum. At $(T,x)=(1,0)$ the mixed curvature $R^0{}_{123}$ is nonzero. A constant orbit basis cannot diagonalize this solution even locally.

Global areal evolution for toroidal Gowdy gravity is classical. See [Moncrief, Annals of Physics 132 (1981)](https://www.sciencedirect.com/science/article/pii/0003491681902700) and the [review by Ringström](https://link.springer.com/article/10.12942/lrr-2010-2). This Lean derivation with explicit canonical input, constraint and scale gives no extension or singularity theorem at $T=0$, no statement about maximality or [strong cosmic censorship](https://consensus.app/papers/ringström-strong-cosmic-censorship-int3gowdy-spacetimes/w:f537d27a-a728-4be9-99be-a315be50b5a1/?utm_source=chatgpt), and no quantum Hilbert space for the interacting field.
