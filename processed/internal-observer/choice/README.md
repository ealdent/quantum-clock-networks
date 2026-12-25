# How much choice survives an outside record?

**A local controller can switch exactly between two certified alternatives if and only if everything beyond its reach has the same quantum state in both.** One imperfect witness suffices to forbid any deterministic change of the action probabilities that stays entirely in their two-dimensional span. A controller can still change a phase, leave the span, act jointly on the witness, or select a subset of outcomes.

That conclusion concerns a record included in the very alternatives being compared. There is no inference that a controller with a separate ready configuration could never act. Adding such a configuration changes the test. The second half therefore studies a different question. Can one static, locally coupled law bind a coherent choice to many witnesses? Yes, with a cost in the spectral gap. An explicit construction attains the scaling even with strongly correlated witness errors.

All results are finite-dimensional. A local map below compares two configurations of a law. Its physical availability, timing and direction are **not** inferred. No record starts blank. There is no assumption that locations in a string are successive moments.

## 1. The local choice test

Split the world into the controllable part $L$ and the untouched part $R$. Fix two normalized pure solutions $\psi_0,\psi_1$ of the **same** constraint. A readable binary action marker in $L$ distinguishes them exactly. The rest of $L$ is unrestricted and can include the working system. $R$ includes every inaccessible record and reference. Write the coefficient matrices of the solutions as $Z_0,Z_1$ with rows on $L$ and columns on $R$. In the conjugate basis convention for $R$,

$$
 Z_0^\dagger Z_0=\rho,\qquad Z_1^\dagger Z_1=\sigma,\qquad
 Z_0^\dagger Z_1=0 .
$$

The last equality follows from the local marker. It is stronger than global orthogonality. A channel on $L$ is any trace-preserving quantum operation. This class gives the controller generous powers. Any restriction from actual dynamics can only narrow the possibilities.

For source $\psi_0$, let $a,b$ be the output probabilities of projection on $\psi_0,\psi_1$ and $\ell=1-a-b$ the probability of failing their joint test. These are probabilities for a mathematical test of the whole configuration. A particular internal agent need not have global access to it.

### Exact changes

A channel on $L$ leaves $\rho$ fixed. If $\ell=0$, the output is supported in the two-dimensional span. Its outside state is $(1-b)\rho+b\sigma$, because the cross term vanishes. Consequently

$$
 b(\rho-\sigma)=0.
$$

The proof applies with the roles interchanged. If $\rho\ne\sigma$, **every** local channel preserving this whole span fixes both rays. In any decomposition into operation matrices $K_j$, the vectors $(K_j\otimes I)\psi_i$ must each be parallel to $\psi_i$, since their outer products sum to the rank-one projector onto that ray. The induced channel preserves the action probabilities and multiplies the off-diagonal element by a scalar of modulus at most one, by Cauchy–Schwarz (/ˈkoʊʃi ʃwɔrts/). In particular, a local symmetry of a law with precisely this solution space cannot flip the bit.

Conversely, if $\rho=\sigma$, write $Z_i=V_i\sqrt{\rho}$ with $V_i$ isometries on the support of $\rho$. Their images in $L$ are orthogonal. A unitary exchanging those images by $V_0v\leftrightarrow V_1v$ swaps the rays and squares to the identity. The same construction represents **every** two-by-two unitary on the alternatives. Preserving their span need not imply commuting with a more detailed Hamiltonian on other sectors.

This has an extension to a protected unknown input. If two orthogonal solution subspaces have a distinguishing local bit and **every** normalized state of either subspace has the same prescribed outside state for that bit, the outside marginal of any accepted state is again the same convex combination. Thus the obstruction holds even when the agent may change the input within a subspace. Arbitrary extra solutions without this property can evade the test.

### Selective success is different

If unsuccessful outcomes may be discarded, the largest possible probability of a **perfect** local switch is

$$
 s_*=\max\{s\ge0:s\sigma\le\rho\}.
$$

The inequality means $\rho-s\sigma$ is positive semidefinite. It is necessary since the unnormalized outside state of the failures is that difference. For sufficiency, define $A Z_0 v=\sqrt{s} Z_1 v$ on the image of $Z_0$. The inequality makes this well-defined and norm nonincreasing. Extend by zero on the orthogonal complement. The two operation matrices $A$ and $\sqrt{I-A^\dagger A}$ give the required test. Hence $s_*=0$ if the target support is not contained in the source support. Otherwise $s_*=1/\|\rho^{-1/2}\sigma\rho^{-1/2}\|$ with inverse on the source support. This compares conditional ensembles. It supplies no means to choose which outcome occurs or to store an extra success bit for free.

## 2. Exact price of leaving the two alternatives

Here is a stronger test than asking whether the switch can be perfect. At a prescribed **unconditional** transferred probability $b$, how little failure is possible, even allowing arbitrary local channels?

Set $Y=\sqrt{\rho}\sigma\sqrt{\rho}$, $F=\operatorname{Tr}\sqrt{Y}$, and

$$
 h(r)=\operatorname{Tr}\sqrt{\rho^2+r^2Y}\qquad (r\ge0).
$$

Then the feasible range is $0\le b\le F^2$, and

$$
 \boxed{\displaystyle
 \ell_{\min}(b)=1-b-\left[\inf_{r\ge0}\big(h(r)-r\sqrt b\big)\right]^2 .}
 \tag{1}
$$

A unitary acting on $L$ alone attains this minimum for each $b$. A fresh physical ancilla is unnecessary. This optimizes one source ray at a time. A single unitary need not optimize every input.

**Proof.** Purify the channel output by stacking its operation matrices acting on $Z_0$. Denote the resulting coefficient matrix by $Z$. This is bookkeeping for an upper bound. Trace preservation says $Z^\dagger Z=\rho$, hence $Z=W\sqrt\rho$ with $W$ isometric on its support. Choose unit vectors in the extra factor aligned with the respective projections onto $\psi_0,\psi_1$. The two lifted targets $T_0,T_1$ then have real overlaps $x=\sqrt a$, $y=\sqrt b$ with $Z$, the original individual Gram matrices, and $T_0^\dagger T_1=0$. For a zero overlap any unit vector works.

Let $C=(T_0+rT_1)\sqrt\rho$. Its polar decomposition is $C=V M^{1/2}$, $M=\rho^2+r^2Y$, positive definite on the support of $\rho$. In an eigenbasis of $M^{1/2}$ with eigenvalues $d_i>0$ on that support,

$$
 x+ry=\operatorname{Re}\operatorname{Tr}(C^\dagger W)
 =h(r)-\frac12\sum_i d_i\|V_i-W_i\|^2\le h(r).
 \tag{2}
$$

Here $V_i,W_i$ are columns. Equality is attainable **without** the extra factor. Use $T_i=Z_i$ and $W=V=C M^{-1/2}$. Since $W$ and the polar isometry of $Z_0$ have the same domain and target, a unitary on $L$ relates them by completing orthonormal bases. The overlaps are real and nonnegative, explicitly

$$
 x(r)=\operatorname{Tr}(\rho^2 M^{-1/2}),\qquad
 y(r)=r\operatorname{Tr}(Y M^{-1/2}).
$$

Both are continuous for finite $r$. As $h(r)/r\to F$ and $0\le x(r)\le1$, equation (2) gives $y(r)\to F$ and bounds all feasible $y$ by $F$. Continuity starting at $y(0)=0$ attains every intermediate $y$. At any such point (2) maximizes $x$ at that $y$. For the endpoint, take a convergent subsequence of optimizing unitaries as $r\to\infty$ by compactness. The limiting overlap $x_*$ obeys $x_*\le\inf_r(h(r)-rF)$. Conversely $h(r)-rF=x(r)+r(y(r)-F)\le x(r)$, giving the other inequality on the subsequence. This proves (1), including $F=0$.

The underlying maximization of purification overlap is the familiar fidelity principle, also called Uhlmann's theorem (/ˈuːlmən/). See [Quantum Information Theory, theorem 6.12](https://qi.rub.de/files/qi-book-draft.pdf#page=107). Equation (1) keeps both accepted probabilities in the optimization.

### Three regimes

Let $P$ project onto the support of $\rho$ and $\tau=\operatorname{Tr}(P\sigma)$.

| Outside support | Small transferred probability $b$ |
|---|---|
| $\tau=0$ | No positive $b$ is possible |
| $0<\tau<1$ | $\ell_{\min}=(1/\tau-1)b+O(b^2)$ |
| $\tau=1$ | $\ell_{\min}=C b^2+O(b^3)$ |

For a pure outside source the middle formula is exact on the whole feasible interval, since $h(r)=\sqrt{1+\tau r^2}$. In the third line, with $\lambda_i>0$ the source eigenvalues on $P$,

$$
 C=\frac12\sum_{i,j\in P}\frac{|(\sigma-\rho)_{ij}|^2}{\lambda_i+\lambda_j}.
$$

Thus an arbitrarily small record difference forbids an exact local switch, yet a small population transfer can have much smaller failure. The coefficient vanishes exactly for identical outside states in this regime.

**Expansion.** On $P$ write $M^{1/2}=\rho+r^2D+r^4E+O(r^6)$. This series exists near zero since the derivative $X\mapsto\rho X+X\rho$ of squaring there has positive eigenvalues $\lambda_i+\lambda_j$. Squaring gives $\rho D+D\rho=Y$ and $\rho E+E\rho=-D^2$. Hence $\operatorname{Tr}D=\tau/2$, $\operatorname{Tr}E=-\kappa/2$ with $\kappa=\operatorname{Tr}(\rho^{-1}D^2)$. Differentiate the square relation and trace after left multiplication by $M^{-1/2}$ to obtain $h'=y$. Then $y=\tau r-2\kappa r^3+O(r^5)$, $x=h-ry=1-\tau r^2/2+3\kappa r^4/2+O(r^6)$. Substitute into $1-x^2-y^2$. For $\tau=1$, $C=\kappa-1/4$ gives the displayed expression using $D_{ij}=\sqrt{\lambda_i\lambda_j}\sigma_{ij}/(\lambda_i+\lambda_j)$.

### A bound from a readable report alone

A witness may know only the distributions $p_i,q_i$ of one outside test in the two alternatives. Any such test gives, for $\alpha,\beta\ge0$,

$$
 \alpha\sqrt a+\beta\sqrt b\le
 \sum_i\sqrt{p_i(\alpha^2p_i+\beta^2 q_i)} .
 \tag{3}
$$

Resolve the untreated outside test into orthogonal outcome sectors, e.g. by stacking the square roots of its positive effects. This preserves inner products. The tested output has sector norms $\sqrt{p_i}$ because its outside state is unchanged. The two lifted targets within each sector are orthogonal by the local bit and have norms $\sqrt{p_i},\sqrt{q_i}$. Applying Cauchy–Schwarz within each sector proves (3).

It is sharp given only those distributions. Take solutions $|c\rangle\sum_i\sqrt{p_{c,i}}\,|i\rangle_{L'}|i\rangle_R$ with $p_0=p,p_1=q$ and $L'$ controllable. At label $i$ reflect the bit by the matrix with rows $(u_i,v_i),(v_i,-u_i)$, where $(u_i,v_i)$ is the normalization of $(\alpha\sqrt{p_i},\beta\sqrt{q_i})$. A zero pair may be replaced by $(1,0)$. The resulting local involution saturates (3). For any extra controllable system with unknown state $\phi$, replace the solutions by their products with $U_c\phi$ and conjugate the reflection by the controlled $U_c$. The same comparison then includes different physical actions on a common unknown input. One static realizing constraint is the projector onto the complement of the span over $c,\phi$. It may be highly nonlocal.

Let $D_{\rm TV}$ be total variation distance, the largest probability difference of a report event. Group outcomes into this event and its complement. For binary distributions $(u^2,v^2),(w^2,z^2)$, $(uw+vz)^2+(u^2-w^2)^2\le1$ follows from the two-dimensional determinant identity and $|uz+vw|\le1$. Equation (3) with $(\alpha,\beta)=(0,1)$, then with $(\sqrt{1-t},\sqrt t)$ for $t=b/(1-\ell)$, yields

$$
 b\le\left(\sum_i\sqrt{p_iq_i}\right)^2\le1-D_{\rm TV}^2,\qquad
 \ell\ge t^2D_{\rm TV}^2\quad(\ell<1).
$$

For the second bound the grouped distributions are $p$ and $(1-t)p+tq$, and the left side of (3) is $\sqrt{1-\ell}$. For a symmetric 99% accurate witness, $b\le4(0.01)(0.99)=0.0396$. Three such witnesses conditionally independent given the action give $b\le0.0396^3=0.000062099136$ by multiplying the overlaps. Perfect correlations among their errors can reduce them to the information of a single witness.

### A sharp mixed-state test for the four-position display

Apply the same outside-marginal argument to the [independent action audit](../audit/README.md). Fix an original command, fault and calibration tag. Its equilibrium display is correct with probability $p$ and takes each other value with probability $w=(1-p)/3$. A controller may change the command, touching neither the fault nor the display. Let $b$ now denote the probability the **command** differs. Compare the resulting joint distribution of command and display to the law with these same command probabilities and the prescribed equilibrium display statistics conditional on each command.

The old correct display value still has probability $p$. In the comparison law it has probability $(1-b)p+bw$, because the fixed fault permutes the commands bijectively into actions. Thus the joint distributions differ in total variation by at least

$$
 b(p-w)=\frac{4p-1}{3}\,b\approx0.88483\,b
$$

at the audit's numerical operating point $p\approx0.91361926$. Equality for these two observables is possible by a random mixture of command permutations alone, independent of the display. In each changed-command row the old and prescribed distributions just exchange entries $p,w$. This does not imply optimality on the rest of the quantum state.

Even with a full-rank ensemble, **an exactly recalibrated local switch is impossible at fixed fault whenever $p>1/4$**. The comparison conditions on the original command. Merely keeping the unconditional ensemble distribution fixed, or allowing the fault to change together with the command, would be a weaker test.

## 3. Can one law support a coherent choice and many reports?

The preceding test fixed two already recorded alternatives. This one starts with **one** normalized eigenvector $\psi$ of a finite Hermitian $H$ and asks how strongly a local constraint can select its coherence over a mixture. A static state with a readable action bit can have exactly the same record probabilities as such a mixture.

Let $A$ be a binary action observable, and let $m$ separate binary report observables commute with one another and $A$. Use their joint distribution in $\psi$. Let $W$ count the ones, and let $\epsilon$ be the average probability a report disagrees with $A$. The errors can be arbitrarily correlated. Assume $H$ changes $W$ by at most $k\ge1$ in any matrix element. Terms acting on at most $k$ of the reports suffice, with no bound on the number of additional systems.

Use a low band $W\le h$, a high band $W\ge m-h$, $h=\lfloor m/4\rfloor$, and split the intervening counts into $r=\lfloor(m-2h-1)/k\rfloor\ge2$ consecutive bands of at least $k$ counts each. Write $\Pi_j$ for the bands in count order $j=0,\ldots,r+1$, $\psi_j=\Pi_j\psi$, $p_j=\|\psi_j\|^2$, $P_L=p_0$, $P_R=p_{r+1}$, and $\delta=\sum_{j=1}^r p_j$. The subscripts here refer to low and high counts only. Every middle outcome has at least $h+1$ wrong reports, so

$$
 \delta\le \frac{m\epsilon}{h+1}\le4\epsilon,\qquad
 P_L\ge\Pr(A=0)-\frac{m\epsilon}{h+1},\quad
 P_R\ge\Pr(A=1)-\frac{m\epsilon}{h+1}.
$$

The matrix of $H$ is block tridiagonal. Define $B_j=\|\Pi_j H\Pi_{j+1}\|$ and $B=\max_j B_j$. A statement about a gap must specify this strength scale. Bounded individual terms alone need not bound the norm of their sum.

### A competing mixture for every banded test

Set $f_0=f_1=0$, $f_r=f_{r+1}=1$, and interpolate linearly between bands $1$ and $r$. For each band choose a two-component unit vector

$$
 n_j=(\cos(\pi f_j/2),\sin(\pi f_j/2)),\qquad
 v_c=\sum_j n_{j,c}\psi_j,\qquad
 \Omega=\sum_{c=0}^1|v_c\rangle\langle v_c|.
$$

This is a comparison density matrix. The two labels refer to a convex decomposition, with no additional physical registers. All joint action and report probabilities agree **exactly**. No coherence remains between the extreme bands. The two components exclude opposite extremes. With the component index used as an estimate of $A$, its average error is at most $m\epsilon/(h+1)$, since disagreement requires at least $h+1$ wrong reports.

For every Hermitian test $O$ changing the count by at most $k$, put $B_O=\max_j\|\Pi_j O\Pi_{j+1}\|$. Then

$$
 \left|\operatorname{Tr}(O\Omega)-\langle\psi,O\psi\rangle\right|
 \le2B_O\delta\left[1-\cos\frac{\pi}{2(r-1)}\right]
 \le\frac{\pi^2 B_O\delta}{4(r-1)^2}.
 \tag{4}
$$

Indeed each cross term is multiplied by $n_j\cdot n_{j+1}$, and the two outer bonds are unchanged. The sum of $\sqrt{p_jp_{j+1}}$ over the inner bonds is at most $\delta$ by the arithmetic-geometric mean inequality. This proof requires no eigenvector premise. It applies simultaneously to all such tests, including $H$. The replacement need not be exactly stationary. A collective measurement touching many reports can still detect coherence.

### Gap and exact splitting

Assume $P_LP_R>0$. If $\psi$ has the lowest energy $E$, let $\Delta$ denote the smallest excess energy on its orthogonal complement, zero if the ground vector is degenerate. Then

$$
 \boxed{\displaystyle
 \Delta\le \left(\frac1{P_L}+\frac1{P_R}\right)\frac{B\delta}{(r-1)^2}.}
 \tag{5}
$$

For a real band function $g$ set $G=\sum_j g_j\Pi_j$. The real symmetric matrix $K_{ij}=\operatorname{Re}\langle\psi_i,(H-E)\psi_j\rangle$ has zero row sums. Expanding the squared differences gives the exact identity

$$
 \langle G\psi,(H-E)G\psi\rangle=
 \sum_{j=0}^r c_j(g_{j+1}-g_j)^2,\qquad
 c_j=-\operatorname{Re}\langle\psi_j,H\psi_{j+1}\rangle .
$$

A step at a single bond shows $0\le c_j\le B_j\sqrt{p_jp_{j+1}}$. The left side is at least $\Delta\operatorname{Var}_p(g)$ by subtracting the projection onto $\psi$. For $g_0=0,g_{r+1}=1$, completing the square around the mean bounds the variance below by $P_LP_R/(P_L+P_R)$. Using the preceding ramp $g=f$ proves (5). Optimizing over all such functions with increments proportional to $1/c_j$ gives the stronger numerator $1/\sum_j c_j^{-1}$ in place of $B\delta/(r-1)^2$. If a coefficient vanishes, take the step there.

In particular **one vacant middle band** gives an exact split of a ground vector. The two projections on either side have zero excess energy and are ground vectors by positivity. If $\psi$ belongs to a larger protected subspace with projector $P_*$, the bound on the gap above the whole subspace still applies when $P_*G\psi=\langle G\rangle\psi$ for the trial function. Otherwise the orthogonalized vector could be another authorized solution.

For an excited eigenvector, one vacant band alone can fail. The three-site adjacency matrix has zero mode $(1,0,-1)$, while each endpoint by itself fails the equation. Two consecutive vacant bands suffice because no component on either occupied side then connects across the intervening cut. More generally let $\Delta_E$ be the smallest absolute energy separation on $\psi^\perp$. The squared norm of $(H-E)G\psi=[H,G]\psi$ for the ramp is at most $4B^2\delta/(r-1)^2$. Each of the two directed block shifts has squared norm on $\psi$ at most $B^2\delta/(r-1)^2$, as its output bands are disjoint. Thus

$$
 \Delta_E^2\le\left(\frac1{P_L}+\frac1{P_R}\right)\frac{4B^2\delta}{(r-1)^2}.
$$

### Conditional independence improves the scaling

If the reports are independent conditional on $A$ and every conditional error is at most $\eta\in(0,1/2)$, split just once at $W\le\lfloor m/2\rfloor$. Let the two probabilities be $u,v>0$. Only a strip of width $k$ counts on each side can contribute across the cut. In that strip at least $m/2-k$ reports are wrong. With $s=(1-\eta)/\eta>1$, the probability of this strip is bounded by

$$
 \beta=s^{k-m/2}(1-\eta+\eta s)^m
 =s^k(2\sqrt{\eta(1-\eta)})^m .
$$

This follows by bounding the expectation of $s$ to the power of the error count, separately in each action. Let $B_\times$ be the norm of the coupling across the cut. The off-diagonal matrix element is bounded by $B_\times\beta/2$ by the arithmetic-geometric mean. The step test has variance $uv$, so $\Delta\le B_\times\beta/(2uv)$. An exact deletion of the cross block changes any banded expectation by at most its cross norm times $\beta$. The exponential estimate requires control of $uv$ and the interaction scale.

## 4. A bounded local construction attaining the gap scaling

This also tests whether the previous bound rules out every static coherent controller. Take odd $m\ge3$, $t=(m+1)/2$, a separate controller $A$, $m$ binary reports, and an optional working system in an arbitrary unknown state $\phi$. Pick any unitaries $U_0,U_1$. Use the words $w_j=1^j0^{m-j}$ for $0\le j\le m$, and $a_j$ equal to their central bit. They specify **spatial configurations**. Set

$$
 p_0=p_m=(1-d)/2,\qquad p_1=\cdots=p_{m-1}=s=d/(m-1),
 \quad 0<d\le(m-1)/(m+1).
$$

The intended ground subspace consists of

$$
 \Psi(\phi)=\sum_{j=0}^m\sqrt{p_j}\,|w_j,a_j\rangle U_{a_j}\phi .
$$

The action marker is fair. Report $i$ disagrees with it with probability $s|i-t|\le d/2$, and the average error is $d(m+1)/(4m)$. Each report individually has full rank. For $i<t$ the branch $A=1$ forces its value to 1 while the $A=0$ branch includes 0 with positive probability. For $i>t$ the roles reverse. At $t$ the perfect marker makes the reduced report a fair mixture. There is no supply of initially pure memory cells. The state nonetheless has highly special joint correlations. A plausible physical reason for those correlations is a separate question.

### Local law

Choose $\gamma>0$. Penalize every adjacent substring $01$ and any mismatch of $A$ with bit $t$, each by energy $\gamma$. To specify the remaining positive terms, for each $i=1,\ldots,m$ condition on the neighboring bits being $1,0$, using fixed **boundary conditions** $1$ at the left and $0$ at the right outside the chain. Within that block compare the amplitudes $y_0,y_1$ of bit $i$ being 0 and 1. At $i=t$ use only the matched pairs $(0,0),(1,1)$ of bit and marker. Add the positive quadratic form

$$
 \gamma s\left\|\frac{V_i y_0}{\sqrt{p_{i-1}}}
                  -\frac{y_1}{\sqrt{p_i}}\right\|^2,\qquad
 V_t=U_1U_0^\dagger,\quad V_i=I\ (i\ne t).
$$

Each term has norm at most $2\gamma$ and touches at most five subsystems counting the worker as one. Only the middle exchange acts on both marker and worker. It does not commute with the action bit. The two conjugate couplings are part of one Hermitian operator. The construction supplies no rule for which is physically applied.

The allowed word subspace is invariant since the only off-diagonal moves there join $w_{i-1}$ and $w_i$ with the appropriate marker. Its orthogonal complement costs at least $\gamma$ by the diagonal penalties and positivity. In the allowed space write the vector at $j$ as $\sqrt{p_j}\, U_{a_j} f_j$ with possibly vector-valued $f_j$. The full quadratic form and norm become

$$
 \gamma s \sum_{i=1}^m\|f_i-f_{i-1}\|^2,\qquad \sum_j p_j\|f_j\|^2.
$$

Only constants have zero energy. This proves the asserted ground space and handles all logical inputs, including entanglement with a reference. No projection onto a selected initial state occurs.

### The spectral gap and the least cost of erasing endpoint coherence

The gap above that entire space satisfies

$$
 \frac{4\gamma s}{m}\le\Delta_*\le\frac{4\gamma s}{m(1-d)}.
$$

For each real coordinate, variance is bounded by one quarter of the squared range by testing the midpoint as center. The squared range is at most $m$ times the sum of squared differences. Sum over real and imaginary coordinates for the lower bound, also using $4s/m\le1$. For the upper bound, $f_j=j/m$ has mean $1/2$, variance at least $(1-d)/4$, and energy $\gamma s/m$. In these states the band weights are independent of $\phi$, so projecting the ramp back onto the ground space returns its mean times the same state. Across any single count cut, the allowed neighboring blocks have norm at most $\gamma$. For the whole Hilbert space a count cut can receive contributions from many defect locations. One can apply (5) directly on the invariant word subspace since both the state and the ramp stay there. The example achieves order $\gamma d/m^2$ for bounded $d$ away from one. This sharpness concerns the effective couplings on the relevant invariant subspace.

There is a second exact optimum. Among density matrices supported on the matched words with probabilities $p_j$ and zero entire cross block from $0$ to $m$, the minimum energy is

$$
 \boxed{2\gamma s\,m\left(1-\cos\frac{\pi}{2m}\right).}
$$

To see this, purify the density matrix and remove the controlled $U_{a_j}$ in each word. The resulting conditional vectors $b_j$ on worker and purifying factor are unit vectors, with $b_0\perp b_m$ by the zero block condition. The energy is $2\gamma s\sum_i(1-\operatorname{Re}\langle b_{i-1},b_i\rangle)$. Regard these as real unit vectors and let $\theta_i$ be their successive angles. Their sum is at least $\pi/2$ by the spherical triangle inequality, which follows by resolving vectors along and perpendicular to the middle vector and applying Cauchy–Schwarz. Shrink angles proportionally until their sum is $\pi/2$. This only decreases the cost. Convexity of $1-\cos\theta$ on $[0,\pi/2]$ gives the lower bound by equal angles. It is attained by $b_j=\phi\otimes(\cos(\pi j/(2m)),\sin(\pi j/(2m)))$. Tracing the two-component tag implements exactly the comparison mixture. Even holding every word probability fixed, the energy penalty for losing endpoint coherence has the same inverse-square scaling.

## 5. Interpretation and checks

The earlier [trigger calculation](../../clock-emergence/activation/trigger/README.md) counted contacts needed by a specific three-label coherent code with copied flags. The present obstruction uses only an untouched witness and a readable local bit. The spectral estimate uses the number of reports an interaction can alter, allows additional systems, and allows correlated errors. The [earlier copy example](../../jt-classical/copies/README.md) illustrates why full-rank individual reports do not exclude special global correlations. For prior work on gap bounds from well-separated distributions see [Dakić and Radonjić, Physical Review Letters 119, 090401 (2017)](https://arxiv.org/abs/1606.07712). No priority claim is made.

[Choice.lean](Choice.lean) checks finite real-coordinate projection bounds, the zero-transfer condition, support and saturation algebra, the polar overlap loss identity, a supporting-point optimization step, the binary error disk and leakage bound, and the mixed display variation estimate. [Bands.lean](Bands.lean) checks the zero-row-sum energy identity, exact cut and eigenvector splitting conditions, the scalar ramp gap estimate, and the two-tag comparison for finite symmetric compressions. The quantum reductions, polar factor construction and limiting arguments, series expansion, probabilistic tail estimate, physical realization and gap sharpness proofs are written mathematics outside Lean.

[check.py](check.py) uses rational arithmetic. It checks 180 optimizing points for noncommuting two-level outside states against 14,400 local comparisons. It verifies the wall moves including invalid configurations, the two spectral inequalities by exact positive-definiteness and trial tests in 15 examples, rational comparison tags, 180 independent-error tail bounds and the excited-state exception. Run `python3 -B check.py` or use the parent verification script. These checks do not establish an experiment, a physical sequence, an agent deciding freely, or a direction of time.

