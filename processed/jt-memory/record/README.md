# Which gravitational phases actually write an old memory?

**A phase can change a completely random memory's local statistics by converting an existing correlation into a readable sign.** A different kind of correlation leaves the memory blind at every coupling strength. A separate question is whether the observer can retain any other useful information in the same displayed bit. There is a sharp bound on this, and examples with both functions working at once.

This is a deduction from a specified gravitational phase law. The law, admissibility of both candidate states, and any physical access to a phase-sensitive sign require justification in each realization. None of the bounds uses an elapsed interval or a prepared reference state.

## 1. Interface with the gravitational model

Call the two matter or gravitational alternatives $A=0,1$ and write $Z_A$ for their signs $+1,-1$. Let the two internal levels of the memory be eigenstates of $X_M$. The report $Z_M$ interchanges the levels. Here $X,Y,Z$ are Pauli matrices. Suppose the exact or effective relation between two descriptions is
$$
U=\sum_{j=0,1}|j\rangle\langle j|\otimes e^{i\gamma_j} R_j,\qquad
R_j=\exp(-i\theta_j X_M/2).
$$
The angle is the phase of the negative internal eigenvalue minus that of the positive one, modulo $2\pi$. It is supplied by the model. Its mean over the two alternatives is physically relevant to a *fixed* display. There is no assumed correction pulse. A leg convention specifies where the projection and report are located relative to each other. The state comparison is $\rho$ against
$$
\mathcal D(\rho)=\tfrac12(\rho+X_A\rho X_A).
$$
This resolves the sign of the superposition between the two $Z_A$ alternatives and discards the result. A projection in $Z_A$ is invisible here for every source. If $X_A$ itself violates the physical constraint, this is no experiment until compatible alternatives have been identified. Nor does the construction test a projection of the absolute geometric clock merely because $A$ affects gravity.

For *any* joint state let $F_j=\langle j|\rho|j\rangle$, $F=F_0-F_1$. Other registers can be traced away if untouched. Both blocks become $(F_0+F_1)/2$ in the projected state. Thus the memory-only difference is exactly
$$
\Delta_M=\tfrac12(R_0 F R_0^\dagger-R_1 F R_1^\dagger).
$$
This identity holds even for arbitrary conditional unitaries. Blindness for every report is equivalent to $[F,R_1^\dagger R_0]=0$. A maximally mixed independent memory is always blind. So is the [earlier source](../../jt-autonomy/control/README.md) $(I+cZ_A+bX_A Z_M)/4$ because $F=cI/2$, despite its 80% old record when $b=3/5$.

In the displayed phase law, put $z=\langle Z_A Z_M\rangle$, $w=\langle Z_A Y_M\rangle$. Define $x=\theta_0$, $y=\theta_1$. The signed difference of $Z_M$ means, including arbitrary old correlations, is
$$
s=\tfrac12\{z(\cos x-\cos y)+w(\sin x-\sin y)\}.
$$
The optimal probability of selecting the right candidate from that bit under equal priors is $1/2+|s|/4$. Optimizing over all binary memory effects instead gives
$$
P_M^*=\tfrac12+\tfrac14\sqrt{z^2+w^2}\,|\sin((x-y)/2)|.
$$
Indeed the component of $F$ parallel to $X_M$ cancels, and the two rotated transverse vectors differ by the chord of their circle. A report parallel to this difference attains the norm. Only the fixed display is used below.

## 2. Two nonblank routes

**The previous parity source.** Use the [two-ray density](../../jt-autonomy/imprint/README.md) in logical notation,
$$
\rho=\tfrac14(I+c Z_A Z_M)(I+b X_A X_M),\qquad |b|,|c|<1.
$$
The commuting products give the four positive eigenvalues $(1\pm c)(1\pm b)/4$. Both local states are exactly $I/2$. The old $X_M$ sign agrees with $X_A$ with probability $(1+b)/2$ in the source convention. The unread projection removes $c$. The fixed $Z_M$ decision assigning plus to the unprojected state has score
$$
P=\tfrac12+\tfrac c8(\cos x-\cos y).
$$
It is invariant under reversal of both phases. For $b=c=3/5$ and phases $0,\pi$ modulo $2\pi$ it gives **65%**, attaining the global binary-discrimination limit on this source. In detail, $\rho-\mathcal D\rho$ has eigenvalues $\pm c(1\pm b)/4$ with independent signs up to relabeling, so its trace norm is $|c|$. Conjugation leaves $X_M$ itself unchanged. The old $X_M$ sign and new $Z_M$ report are incompatible observables, and $X_A$ may be disturbed. This is no simultaneous two-bit record. The logical density can be imported without assuming that the physical gravitational law resolves a particular ray. A law depending only on the fixed total boost of the original code has $x=y$ and fails.

**Recovering the exact earlier marginal.** Allow a second old bit $B$ inside the observer and use
$$
\sigma=\tfrac18(I+cZ_A+b X_A Z_M)(I+t Z_B Z_M),
\qquad c^2+b^2<1,\quad |t|<1 .
$$
The factors commute. Block positivity follows from eigenvalues $(1\pm\sqrt{b^2+c^2})(1\pm t)/8$. The trace is one and tracing out $B$ recovers the earlier source exactly. The observer has a preexisting $Z_B,Z_M$ agreement probability $(1+t)/2$. Each local bit is completely random. The joint state contains an explicit correlation resource. The memory $M$ by itself remains blind, but $Z_B Z_M$ has signed score
$$
P=\tfrac12+\tfrac{ct}8(\cos x-\cos y).
$$
For $b=c=t=3/5$ and $0,\pi$ this is **59%**. A perfect old agreement would approach the full 65% and would supply a definite parity. The example uses no such certainty. The old correlation can be consumed. A decoupled $B$ requires its own physical justification. A passive internal degeneracy would suffice.

**Spread and errors.** For either displayed score let $d$ be its nonnegative coefficient $c$ or $ct$. Choosing representatives near $0,\pi$, the inequality $1-\cos u\le u^2/2$ gives
$$
P\ge\tfrac12+\tfrac d4-\tfrac d{16}\big[x^2+(y-\pi)^2\big].
$$
One may average this pointwise bound when residual labels are shared by both alternatives, the logical source is independent of them, the relation acts fiberwise and the display ignores them. It requires no sharply tuned point in a continuum. A trace distance error at most $\delta$ on each predicted state costs at most $\delta$ in the score. Loss of overlap with unobserved geometry can be decisive. For example, if the two internal energy components leave different unobserved pure states, their off-diagonal phase is multiplied by the corresponding overlap. Orthogonal states erase that branch's fringe. A classical phase along a trajectory alone does not guarantee unit visibility.

## 3. Can the very same displayed sign retain an unrelated fact?

Let $B$ now denote a binary truth outside the readout, untouched in either candidate. Let $Q$ be any sharp binary report pulled back through the physical relation, $V$ the binary unitary defining the unread projection, and $B$ commute with both. These letters denote self-adjoint involutions. No tensor decomposition or initial independence is needed. Write
$$
C=(Q+VQV)/2,\quad D=(Q-VQV)/2,\quad
\beta=\langle BC\rangle,\quad s=\langle D\rangle .
$$
The old agreement in the projected candidate is $(1+\beta)/2$. The new discrimination score is $1/2+|s|/4$. Since $C^2+D^2=I$ and $CD+DC=0$, the witnesses $BC\pm D$ square to identity. Therefore
$$
\boxed{|\beta|+|s|\le 1.}
$$
Keeping the old sign 90% correct in both candidates caps the new score at 55%. These conditions differ from the [four definite calibration test](../../jt-autonomy/control/README.md). The present bound is for actual old records of a spectator.

Sharpness even at a fixed phase law can be checked with $x=\alpha,y=-\alpha$, $V=X_A$, $Q=\cos\alpha\, Z_M+\sin\alpha\, Z_A Y_M$, $B=Z_B$, and
$$
\rho=\tfrac18[I+t(\cos\alpha\, Z_B Z_M+\sin\alpha\, Z_A Y_M)].
$$
The two products anticommute. For $0<t<1$ this density is strictly positive, has maximally mixed single-bit marginals, and yields $\beta=t\cos^2\alpha$, $s=t\sin^2\alpha$. The old agreement is the same on both candidates. The sum approaches one. The signed discrimination reverses with the coupling in this construction.

### A stronger frontier with no chosen phase sign

Take the fixed $Z_M$ display, $V=X_A$ and an old truth $Z_B$ with $\langle Z_B Z_A\rangle=0$. Require one decision rule for either orientation $U$ or $U^\dagger$, and use the equally weighted orientation average. Any lower guarantees in *both* orientations also hold in that average. The odd sine terms cancel. With
$$
a=(\cos x+\cos y)/2,\quad f=(\cos x-\cos y)/2,\quad
r=\langle Z_B Z_M\rangle,\quad c=\langle Z_A Z_M\rangle,
$$
one obtains $\beta=ra$, $s=cf$. The two cosines imply $|a|+|f|\le1$. The joint probabilities of $Z_B Z_M,Z_A Z_M$ are $(1\pm r\pm c)/4$, since their product is $Z_B Z_A$. Thus $|r|+|c|\le1$. Applying the arithmetic–geometric mean inequality twice gives
$$
\boxed{\sqrt{|\beta|}+\sqrt{|s|}\le1.}
$$
For any $0\le a\le1$ take $x=0$, $\cos y=2a-1$, $r=t a$, $c=t(1-a)$ and
$$
\rho=\tfrac18(I+r Z_B Z_M+c Z_A Z_M),\qquad 0<t<1.
$$
The state has full support, $A,B$ are independent, and $M$ is exactly random. Both orientations individually give $\beta=t a^2$, $s=t(1-a)^2$, approaching the frontier. Choosing $a=1/2$, $t=24/25$ gives an old agreement of **74%** in the source and **62%** in both readout candidates, plus **56%** success for the new distinction using that very same sign. This construction is diagonal in the $Z$ basis. It demonstrates conversion of existing correlations under a specified incompatible projection. A classical disturbance that produced the same statistics would be indistinguishable.

### Exact match to the gravitational boundary law

The [dynamical brane model](../boundary/README.md) gives a physical instance of both phase pairs, conditional on its spin and access assumptions. Our $X_M,Z_M$ correspond to that section's $Z_M,X_M$ respectively. The orientation convention for the imaginary part has no effect here. For the 65% and 59% cases use its mass increments 4 and 3. The 59% source changes the marker mass distribution under projection, so that example needs coherent access to both distributions even at fixed total boundary energy. For the two-record example change the marker increment to 13 while retaining the memory increment 3 and giving the spectator exactly degenerate levels. The spectator can instead be any untouched old sign with the specified joint state. Its value defines retention statistics, and is never used in guessing the projection.

Let $y=m_0+3/2$, $k^2=3y^2-1$ with $k>0$, and $d=y+13$. The brane reflection phase ratio for memory levels is $q_j=F(y+13j,-ik)/F(y+13j,ik)$, with $F(w,z)=(w-1+z)(w+z)(w+1+z)$. The real and imaginary parts of $F(d,ik)$ are
$$
R=d(d^2+2-9y^2),\qquad J=3k(d^2-y^2).
$$
At $j=0$ the imaginary part vanishes. At $j=1$ the function $R-J$ has opposite signs at $y=2$ and $y=3$, since $2865-663\sqrt{11}>0$ and $2832-741\sqrt{26}<0$. A zero between them has positive baseline tension and nonzero denominators. Thus **$q_0=1$ and $q_1=-i$**. The real parts give precisely the two-record angles' cosines, also for the conjugate comparison. This derives the required point from the stationary reflection equation. There is no retiming or rotation of the display. The 56% example has the same distribution over all marker and memory rest masses with and without projection, since the nonidentity terms contain the transverse memory operator. These scores use one energy fiber. Narrow common packets approach them by continuity.

## 4. Physical access and persistence

The internal energy basis matters. If the two descriptions have an uncontrolled common relative rotation of the displayed sign, uniform averaging over that offset removes the transverse signal even at maximum phase separation. A device observing only effects commuting with $X_M$ is blind for every source. If the two energies differ and one requires an exact energy-invariant report on this memory alone, all the advertised transverse signs are excluded. An asymptotically vanishing gap can freeze a relative phase when its integral converges, but freezing by itself does not supply the readout.

A possible charge-preserving encoding uses two constituents of equal splitting. In their equal-total-energy sector $|+,-\rangle,|-,+\rangle$ let the two states be the logical $X_M$ eigenvectors and their exchange be logical $Z_M$. This exchange commutes with total energy. For constituent angles $p_j,q_j$ the logical phase is $\theta_j=p_j-q_j$. A universal common shift cancels exactly. Thus two identical constituents with identical exposure cannot solve the problem. Differential exposure and physical access to the exchange observable must be derived separately. The encoding supplies a criterion for a stationary report, not a general gravitational mechanism.

[Memory.lean](Memory.lean) checks the operator witnesses, score and tolerance identities, differential cancellation, and sharp tradeoff reductions. [Blocks.lean](Blocks.lean) verifies source blocks, positivity, pinching and the two spectator calculations. [Brane.lean](Brane.lean) proves existence of the required real brane parameters and the exact complex phase ratios. [check.py](check.py) conjugates the full matrices with exact rational real and imaginary components. The continuum, physical, spectral and state-to-operator identifications beyond these reductions are written arguments.
