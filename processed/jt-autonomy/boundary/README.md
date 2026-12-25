# The near-horizon gravitational phase as a passive comparator

**A known gravitational interaction can convert certain existing correlations into a readable matter signal. It fails on the previous 65% example in its natural momentum encoding.** A different fully mixed local memory with a different joint correlation can work. This is evidence for a particular mechanism in a semiclassical scattering regime. No derivation here puts that scattering regime inside the original fixed-corner diamond.

## 1. Exactly which interaction comes from gravity?

Use opposite-sign *directions* of positive Kruskal momenta $p,q$ of two quanta near a two-dimensional black-hole horizon. Take $\hbar=1$. In the eikonal approximation the leading gravitational effect is a phase on their joint wavefunction,
$$
(S\psi)(p,q)=e^{i\kappa pq}\psi(p,q).
$$
[Maldacena, Stanford and Yang, §6.1, equations (6.48)–(6.49)](https://arxiv.org/pdf/1606.01857#page=20) reduce the nearly anti-de Sitter JT action to two shock displacements $x,y$ with action
$$
-2Cxy-xq-yp=-2C(x+p/(2C))(y+q/(2C))+pq/(2C).
$$
The translation of the integration variables leaves a momentum-independent normalization and the phase with $\kappa=1/(2C)$ in their units. [The Schwarzian calculation, equations (1.1), (1.5) and §5](https://arxiv.org/pdf/1804.09834#page=3) gives $\kappa=\beta/(4\pi C)$ in its convention and a large-$C$ match to the shock phase. We use the phase, without transferring a numerical coupling between conventions.

This interaction is not a pulse with a duration we optimize. Its phase is fixed by the momenta and gravitational coupling. The product $pq$ is unchanged by a boost $p\mapsto rp,\ q\mapsto q/r$. The wavefunctions below use $dp/p,dq/q$, and all signs of the coupling give the same tests for the specified real logical states.

**Where temporal structure could enter.** The sources derive an asymptotic scattering relation using a horizon, boundary conditions and particular kinematic limits. They already distinguish asymptotic legs and their physical interpretation. We use the two-sided relation $\psi_B=S\psi_A$ as a conditional input and never derive a sequence of operations or an arrow. The inverse relation uses $S^\dagger$. Scattering is an extension of the finite-diamond problem. The phase approximation alone does not establish a comparable gate in a general closed JT region, a unitary scattering apparatus at a finite cutoff, or compatibility with an additional fixed dilaton gain. Invariance under common boosts here is not a proof of that last condition.

**Symmetry mismatch in a proposed transplant.** On the two *oppositely* boosted Kruskal momenta, $pq$ is invariant. A common affine rescaling of two distances **from one tip** instead rescales both conjugate momenta the same way. If the two Kruskal momenta were simply substituted for those two conjugate momenta, $p,q\mapsto rp,rq$ would replace $S_\kappa$ by $S_{r^2\kappa}$. For any fixed nonzero $\kappa$ and $r\ne1$ these are distinct operators on the positive continuum. Thus there is no automatic commutation with the proposed **sum** of the two affine dilation generators. In a representation with $G=i\hbar\partial_s+K$, one could dress a fractional-frame phase as $S(s)=e^{isK/\hbar}S e^{-isK/\hbar}$ so it maps solutions to solutions. That mathematical construction would require a physical derivation of its geometry dependence. It does not follow from invariance under the opposite boost.

## 2. An exact obstruction for the earlier source

Use two marker labels $j=0,1$ and two memory labels $l=0,1$ represented by momentum pairs $(p,2p)$ and $(q,2q)$. At fixed $p,q$ the phase matrix is diagonal, with entries $\exp(i2^{j+l}\theta)$, $\theta=\kappa pq$. This is a direct integral description. Normalizable packets are treated below.

For an arbitrary two-bit density matrix let $R_j=\langle j|\rho|j\rangle$ be the unnormalized conditional memory matrices. Compare $\rho$ with the unread projection onto marker $X_A$,
$$
\mathcal P(\rho)=(\rho+X_A\rho X_A)/2 .
$$
Here $X$ exchanges two labels and $Z$ assigns $+1,-1$. The memory difference seen through the shock is
$$
\Delta_M=\tfrac12\big[V_0 (R_0-R_1)V_0^\dagger-V_1(R_0-R_1)V_1^\dagger\big],\qquad
V_j=\operatorname{diag}(1,e^{i2^j\theta}) .
$$
This follows by tracing the marker. The scalar phases on the two blocks cancel and both conditional matrices of the projected candidate equal $(R_0+R_1)/2$.

For the [earlier relative marker](../../jt-observer/exchange/Relative.md),
$\rho=(I+cZ_A+bX_A Z_M)/4$, the difference $R_0-R_1=cI_M/2$ is scalar. **All logical memory tests give exactly 50% success at equal priors** for any such controlled phase, even at maximal interaction. The result extends to any $R_0-R_1$ diagonal in the memory momentum labels. A projection resolving the marker's momentum labels themselves leaves the $R_j$ unchanged and is also invisible for every source. If the observer can see only the memory momentum populations it is blind for every $\rho$ in both comparisons. These statements concern a logical bit. Coherences between distinct residual momenta in a packet carry additional observables outside that bit.

More generally with $z=(R_0-R_1)_{01}$, $\Delta_M$ has zero diagonal and off-diagonal modulus $|z||\sin(\theta/2)|$. Its positive eigenvalue equals this modulus, so the optimal memory-only score at fixed phase is $1/2+|z||\sin(\theta/2)|/2$. The off-diagonal entry must be a pre-existing correlation of the relevant kind if the memory is completely mixed. An independent maximally mixed memory cannot work.

## 3. A working source, with no blank memory

Take
$$
\rho=\frac{I+cZ_A X_M+b X_A X_M}{4},\qquad 0<c,\quad b\ge0,\quad c^2+b^2<1 .
$$
Both logical marginals are exactly $I/2$. Since the two nonidentity terms anticommute, the joint eigenvalues are $(1\pm\sqrt{c^2+b^2})/4$, twice each. Both bits and their joint state have full support. The old memory sign $X_M$ predicts the marker sign $X_A$ with probability $(1+b)/2$. The projection removes $c$ while preserving $b$ and both marginal states.

Read **the same $X_M$**, without a separate signal-dependent rotation. The unprojected mean is $m=cD(\theta)/2$ where $D(t)=\cos t-\cos(2t)$, and the projected mean is zero. Indeed the conditional matrices are $(I+(-1)^j cX_M)/4$ and the phase rotates $X_M$ through $2^j\theta$ in the two blocks. Guess unprojected on minus, projected on plus. With equal prior probabilities,
$$
P_{\rm bit}=\frac12-\frac c8 D(\theta).
$$
At $\theta=\pi$ this is $1/2+c/4$, the optimal memory-only score. For $b=c=3/5$ the old record is 80% accurate and the decision score is **65%** in the monochromatic limit. No gain is available with $\kappa=0$. The result persists under $S\leftrightarrow S^\dagger$. The gravitational coupling converts a pre-existing correlation into a memory marginal. It does not create that resource from a completely unorganized state.

There is a sharp price for using the same test. For any joint state with $c=\langle Z_A X_M\rangle$ and $b=\langle X_A X_M\rangle$, anticommutation and nonnegative variance give $c^2+b^2\le1$. At resonance the report contrast is exactly $-c$, irrespective of other state components. Thus a perfect old record of this particular sign excludes the signal in this same report. Changing which observable is read may evade the bound.

**Packets.** Write the positive momenta as $2^jp_0e^\xi,2^lq_0e^\zeta$ with the two offsets in narrow intervals of widths less than $\log 2$. Use the translated packet shapes as the two labels. The residual density operator can be mixed, full support within those intervals and the same across logical labels, with arbitrary correlation of the two offsets. A logical measurement identifies equal offsets between the two cells and acts trivially on residual variables. Therefore only their joint *probability distribution* enters the average of the above formulas. No momentum eigenstate is needed. No orthogonal blank register is used. The logical source is assumed independent of the offsets. The support and phase information are restrictions on the proposed source, not a preparation protocol.

For $|\theta-\pi|\le\epsilon$ the score is at least $1/2+c(2-3\epsilon)/8$ since $D$ is 3-Lipschitz. Reversing the sign of $\theta$ leaves every cosine unchanged. These are exact inequalities **within the phase model**. No error estimate on omitted gravitational corrections is assumed. A trace-distance error at most $\delta$ on each candidate can cost at most $\delta$ in the score.

## 4. Removing the absolute momentum convention

The sharp two-cell bit grants the observer coherent exchange between identified cells. As a control consider instead the boost-invariant dilation $T|p\rangle=|2p\rangle$ on each positive momentum half-line. This is a translation by $\log 2$ in log momentum, unitary in the measure above. It commutes with arbitrary dilations. Define the smooth two-answer marker measurement by the real and imaginary parts of $T_A$. Their squared sum is identity. Its unread channel is
$$
\mathcal L(\rho)=\tfrac12(T_A\rho T_A^\dagger+T_A^\dagger\rho T_A).
$$
This smooth loss of coherence in the dilation-generator basis is a **different** hypothesis from a sharp $X_A$ projection. The memory report uses the bounded effect $(I+\operatorname{Re}T_M)/2$, a function of the memory's own dilation generator. Neither instrument picks a fixed momentum origin. The source still selects ratios, a relative phase and an invariant product. A strictly classical detector of momentum counts would be insufficient.

On two neighboring cells $\operatorname{Re}T_M$ compresses to $X_M/2$. The marker translations take its labels to cells with momenta multiplied by 2 or $1/2$. Thus the means of $\operatorname{Re}T_M$ through the gravitational phase are
$$
m_{\rm coherent}=\tfrac c4 D(\theta),\qquad
m_{\rm smooth}=\tfrac c8[D(\theta/2)+D(2\theta)] .
$$
At $\theta=\pi$, $D(\pi)=-2$, $D(\pi/2)=1$, $D(2\pi)=0$. The score is $1/2+5c/32$, or **19/32** for $c=3/5$. For the same packets it is bounded below by $1/2+c(5-27\epsilon/2)/32$. With $\epsilon\le 1/10$, both the sharp and smooth comparisons beat chance. The report is a binary effect on the observer's own mode. This is not a proof that the mode can manufacture another durable, readable copy.

## 5. Does a privileged leg carry the answer?

Every formula compares the joint state and its dephased alternative in one specified observable convention. If the dephasing is instead on a disjoint marker *in the report convention*, the memory cannot see it. A choice of relative location of the two observables is necessary. Reversing the sign of the gravitational phase is a different operation from changing that relative location.

One additional check removes a preferred leg from the statistics. For a fixed graph of the relation let $V\psi=(|A\rangle\psi+|B\rangle S\psi)/\sqrt2$ and compare
$$
\Omega(\rho)=\tfrac12 V\rho V^\dagger+\tfrac12 VS^\dagger\rho S V^\dagger
$$
to $\Omega(\mathcal P\rho)$ or $\Omega(\mathcal L\rho)$. The two summands anchor the same source specification to opposite legs. This is a stationary two-label representation of the relation, not an additional degree of freedom derived from gravity. Both components satisfy the same graph constraint. Ignoring the labels gives $\rho/2+(S\rho S^\dagger+S^\dagger\rho S)/4$. The direct memory means agree in the two raw models and the two phase signs give identical report means. Every excess score above chance is therefore halved. No leg needs to be identified as earlier. This check does not remove the horizon and asymptotic assumptions used to obtain $S$ itself.

Finally, $\mathcal P$ and $\mathcal L$ each admit a reversible description using a hidden, already mixed fair bit to choose between the displayed unitaries. The evidence concerns specified missing coherences. It cannot identify fundamental collapse or the creation of time.

[Shock.lean](Shock.lean) verifies the reduction of the quadratic phase, scalar blindness and score identities, reversal, invariant momentum product, complementarity reduction and the packet bounds. [check.py](check.py) tests 86 full-support logical models and 946 exact phase and dilation comparisons. The physical scattering approximation, operator reductions and detector access are written arguments.
