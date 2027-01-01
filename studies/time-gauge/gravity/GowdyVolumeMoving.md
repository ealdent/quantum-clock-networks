# A canonical change that matters after quantization

Do the [slowdowns on the field lattice](GowdyVolumeAccel.md) predict a failure of the classical convexity of mean log volume? There is a way to prevent them without changing the classical vacuum or its clock. This makes the slowdown a test of the regulator.

## Same classical one-form

Keep the marked area, scale momentum and log-volume observable of [the two-field reduction](GowdyCrossVolume.md). Write $b=\log(LT)$ for log area. Use
$$
 r=q-b=\phi-\log T,\qquad \delta q=\delta r+\delta b.
$$
The [integrated ADM identity](GowdyCrossVolumeMovingForm.lean) follows on smooth families of solutions under the same differentiation hypotheses as the original identity. The $P=\int p\,dx$ contribution cancels, since
$$
 \int(p\,\delta q + M\,\delta\psi)\,dx-k\,\delta G-H\,\delta b
 =
 \int(p\,\delta r + M\,\delta\psi)\,dx-k\,\delta G-(H-P)\,\delta b .
$$
The [density calculation](GowdyCrossVolumeMovingBase.lean) gives
$$
 H-P=-3k/4+(\mathcal T+e^{2b}\mathcal V)/k,
\quad
 \mathcal T=2\pi\int(p^2+e^{-2r} M^2)\,dx,\qquad
 \mathcal V=2\pi\int(r_x^2+e^{2r}\psi_x^2)\,dx .
$$
Both polarizations and their nonlinear coupling remain. The time variable and the meaning of $G$ are unchanged.

## A lattice with convex clock evolution

Put the finite field grid on $r$ before forming the centered differences. The [operator identity](GowdyVolumeMovingBase.lean) and its [restriction to cyclic states](GowdyVolumeMovingModel.lean) give $P_{\rm new}=0$ and $C_{\rm new}(b)=\mathcal T_N+e^{2b}\mathcal V_N$, with both terms positive semidefinite. The radiation operators $C$ agree at $b=0$. The generators there still differ by $P$. The evolution uses the repository's $i\partial_b=H$ convention, with $\hbar$ in the field momenta.

For a normalized input $x=kz$ in the signed-scale representation, with $x,z$ square integrable, bounded momentum support and finite absolute first volume moment of $x$, write $g_a(b)$ for the mean log volume after launch at $a$. Its [second derivative](GowdyVolumeConvexClock.lean) integrates the nonnegative expectations of $2e^{2b}\mathcal V_N$ on the evolved $z$. The speed is at least $3/4$. Moreover, for $N,m\ge3$, nonzero first field step and nonzero $\hbar$, [`physical_clock_strict`](GowdyVolumeConvexRotor.lean) proves **strict convexity on the entire real line**.

An isolated zero of the acceleration is possible. A flat interval would require support in the largest $\mathcal T_N$-invariant subspace inside $\ker\mathcal V_N$, namely $\bigcap_{j\ge0}\ker(\mathcal V_N\mathcal T_N^j)$. On the rotor, the first two tests already suffice. The potential forces support on spatially constant configurations. A [single displaced field value](GowdyVolumeConvexKinetic.lean) detects each surviving coefficient after applying the kinetic term. This argument also works in the physical cyclic subspace.

## One test in the same physical preparation

Launch at $a=0$ so $r=q$ on that slice. Let $p_j(b,c)$ be the probability of $G>c$ in chart $j$. For $N\ge2$, $m\ge3$, positive steps and $\hbar>0$, [`distinguish`](GowdyVolumeDiscriminate.lean) constructs a normalized product packet in **any** prescribed nondegenerate closed momentum interval. For every sufficiently small $s>0$ there is one threshold $c$ with
$$
 p_q(-s,c)+p_q(s,c)<p_r(-s,c)+p_r(s,c).
$$
Prepare independent copies and choose either area with equal weight. The average success probabilities differ. The proof compares the two midpoint inequalities and [integrates the centered tails](GowdyVolumeDiscriminateBase.lean). It requires neither an unbounded detector nor two measurements on one copy. The threshold can depend on $s$ and all regulator parameters. At other launch areas equal numerical labels no longer identify the same classical field value.

These tests distinguish two finite quantizations. They do not identify which one, if either, has the correct continuum limit. In particular, a different unitary identification of preparations and observables would need its own test.
