# A collapse test made of the matter on one light ray

**A material observer can distinguish some changes to the field while staying in one sector of the proposed geometry clock.** An example uses a coarse measurement of a local scalar current. Another, smooth version has finite cost in the second moment of its conjugate current. A two-bit observer with both bits individually maximally mixed can score at least 62.5% on either comparison at equal prior odds. This requires an explicit bound on field fluctuations, some predictable correlation in the memory, and a specified reversible relation to the field. A separate field-only test gives sharp thresholds for what can be inferred with unknown signals.

This is a material measurement. Nothing here requires projection onto a value of the geometric clock, a timed jump, or a collapse interpretation of a loss of interference.

## 1. Define all observables inside the diamond

Take an interior subinterval of one null ray, away from its ends. By [Chandrasekaran, equations (2.7) and (2.10)](https://arxiv.org/pdf/2611.34924#page=9), in his scalar-field normalization the smeared current obeys
$$
J(f)=\int f\,d\phi,\qquad
[J(f),J(h)]=\frac{i\hbar}{2}\int f h'\,dq\ I .
$$
Use the fractional affine label $q=u/u_*$ in the [proposed reduction](../../jt-clock-review/README.md). The integral giving the commutator is unchanged by a common orientation-preserving reparametrization with the test functions pulled along. This fixed-geometry fact is distinct from the matter-dependent correction to the conjugate momentum under changes of geometry. The reduction and its quantum implementation are assumptions. The original paper uses a different ray coordinate.

For any nonzero smooth real $f$ of compact support there, set
$$
A=J(f),\qquad B=J(q f),\qquad [A,B]=ic I,\qquad
c=\frac{\hbar}{4}\int f^2dq>0 .
$$
Integration by parts gives the factor $1/4$. Two more disjoint subintervals supply commuting copies if needed for memory. We assume a regular representation of the exponentiated canonical commutation relations, as in a regular scalar field representation for these modes. Then the finite set of pairs has the usual Schrödinger representation up to multiplicity. Only these finite subalgebras need split this way. No split of the entire field theory across spatial regions is assumed.

In the fractional description all operators below are built from these modes alone, independent of $s=\log(u_*/L)$. In the affine description an operator $O$ becomes $U_s O U_s^\dagger$ with $U_s=\exp(isK/\hbar)$. This maps the solution $e^{-igs/\hbar}U_s\psi$ into $e^{-igs/\hbar}U_sO\psi$. Thus every bounded effect and each bounded operation below stays in the same reduced gain fiber, as a statement about the fiber representation. This does not require it to commute with $K$ on matter alone. Equivalently the affine constraint is the unitary transform of $i\hbar\partial_s$ and bounded constant matter operators commute with all the latter's spectral projections. We never differentiate an unbounded field on a sharp projected vector. A geometry-only pinching diagonal in $s$ leaves these dressed effects unchanged wherever the pinching is defined.

These tests grant coherent access to specified smearings on the interior of a null boundary. The labels depend on the tip and corner. It is an extra physical capability to compare the modes or couple them within one apparatus. This calculation does not construct a pointlike worldline, a finite propagation mechanism or a reason the coupling is selected.

## 2. Two different collapse laws on the same field

Compare the same candidate joint state with its nonselectively measured alternative. Include all measurement outcomes. No lesser bound on how long the interaction lasted enters this definition. Let $w>0$ have the units of $A$, and put
$$
W_n=e^{i wB/(cn)},\quad F_n=(I+\operatorname{Re}W_n)/2,\quad
v=\text{an upper bound on }\langle(wB/c)^2\rangle
$$
in the unpinched hypothesis, including the reference state to which the candidate channel is applied. The bound is a calibration on the proposed source class. Imposing it on the collapsed output as well can rule out the alternative by assumption. Use equal prior odds for all the guessing scores below. In the $A$ representation $W_n$ translates by one $n$th of a width, with sign set by convention.

**Projective.** Color the intervals $[kw,(k+1)w)$ alternately even and odd. Project onto the two colors with projectors $P,Q$. The map $\mathcal D(\rho)=P\rho P+Q\rho Q$ is repeatable on its colors. Since a full width exchanges the colors, $\mathcal D^*(W_1)=0$. The output can have infinite $B$ second moment because of discontinuities at boundaries. This idealization is not needed for a positive test.

**Smooth.** Use two self-adjoint measurement operators
$$
M_0=\cos(\pi A/(2w)),\qquad M_1=\sin(\pi A/(2w)).
$$
Their squares sum to identity and their signs are part of the instrument. These are unsharp outcomes, with no repeatability requirement. In the $A$ kernel the summed map multiplies the coherence of $x,y$ by $\cos(\pi(x-y)/(2w))$. Therefore
$$
\mathcal S^*(W_n)=\cos(\pi/(2n))\,W_n,\qquad
\mathcal S^*(W_1)=0.
$$
The map equals a half-and-half mixture of conjugations by $e^{\pm i\pi A/(2w)}$. Thus it adds exactly $\pi^2/4$ to the dimensionless second moment by shifting $wB/c$ by opposite amounts $\pi/2$. This is a finite moment cost, without a claim about every gravitational energy or field domain.

Both laws leave any function of $A$ unchanged in expectation. Every observer confined to that commuting algebra is blind. Both laws also admit a reversible explanation for their nonselective effect. For the projective example mix identity and $P-Q$ equally. For the smooth example use the two opposite shifts. A maximally mixed, independent control bit suffices for either simulation if inaccessible to the test. Even an unequivocal detection of these effects cannot single out fundamental collapse.

## 3. An internal register that can report the difference

Use the two extra local current pairs for memory. For each, an alternating-interval sign operator serves as Pauli $Z$. The unitary that exchanges each even interval with the next odd interval at the same offset serves as Pauli $X$. These operators exist in its one-pair von Neumann algebra since the exchange is a sum of translations restricted by spectral projections. They square to one and anticommute. Their multiplicity degrees are unrestricted.

Define the report $C=X_1 X_2$ and the signal-dependent readout
$$
R=\frac{I+Z_1}{2}+\frac{I-Z_1}{2}W_1,\qquad D=R^\dagger C R .
$$
Here $R$ is unitary. In the first bit's $Z$ basis the only nonzero blocks of $D$ are $X_2 W_1$ and $X_2 W_1^\dagger$. Thus both candidate channels annihilate $D$ in the Heisenberg picture. The anticommutator satisfies
$$
(CD+DC)/2=\operatorname{Re}W_1.
$$

This is a comparison of joint states in the same readout convention. The two descriptions are $\rho$ and $\mathcal D(\rho)$, or $\mathcal S(\rho)$, tested by $D$. Equivalently, the material report is $C$ on $R\rho R^\dagger$ and $R\mathcal D(\rho)R^\dagger$ or its smooth counterpart. No succession or trigger is inferred from the formulas. The alternatives specify **which observable is dephased relative to the readout**. Dephasing the field directly in the $C$-report frame would be invisible to that register because $C$ commutes with the field. The distinction cannot be silently supplied as an order of events.

Let $\chi=\langle C\rangle_\rho$, $d=\langle D\rangle_\rho$ and $m=\langle\operatorname{Re}W_1\rangle_\rho$. For *arbitrary* old correlations of field, registers and other systems, nonnegative variance and $\cos x\ge1-x^2/2$ give
$$
(d-\chi)^2\le\langle(D-C)^2\rangle=2(1-m)\le v.
$$
The collapsed alternative gives zero mean report. Guessing coherent on $+1$ and collapsed on $-1$ therefore achieves
$$
\boxed{\ p_{\rm success}\ge\tfrac12+\tfrac14(\chi-\sqrt v).\ }
$$
For $\chi\ge3/4$ and $v\le1/16$ the guarantee is $5/8$. The joint memory state $(I+\tfrac34X_1X_2)/4$ has eigenvalues $7/16,7/16,1/16,1/16$ and marginals $I/2$. It meets the bound with any independent field of the stated spread. The estimate allows correlations as well. The joint bias is a resource. No bit is assumed to have a definite value. For a completely mixed independent pair $d=0$ in both models. An actual durable copy of the reported parity is a further physical demand.

The compressed sharp instrument and the smooth instrument can involve sharp interval operators on memory in this example. The smooth field alternative controls the field's $B$ cost only. A [smooth shear on two material modes](Smooth.md) achieves the same $5/8$ guarantee with full-rank memory and uniform marginal phases. It keeps all the selected mode second moments finite. A finite-energy implementation of these controls in the full gravity theory has not been established.

## 4. Sharp thresholds for an observer with direct access to bounded field tests

How much must be known about the field for one *fixed* test to work uniformly? Allow the observer to measure any bounded effect of the local current pair, without requiring storage of its answer in the two given bits. Let the uncertainty set be **all** normal states with $\langle(wB/c)^2\rangle\le v$ on the unpinched side, $v>0$. On the other side take the image of this set under the specified channel. A uniform advantage means a single effect and a strictly positive gap guaranteed over both sets. The same positive results hold with the same unknown state used for the two alternatives.

| Candidate alternative | Uniform strictly positive gap exists exactly when |
|---|---:|
| Alternating intervals, projective | $v<\pi^2$ |
| Smooth two-answer instrument | $v<\pi^2/4$ |

These are thresholds for the indicated state classes and access. They are not universal detector efficiencies.

### Projective case

The raw expectation of $\operatorname{Re}W_n$ is at least $1-v/(2n^2)$. On the pinched side it is at most $\cos(\pi/(n+1))$ for every state including mixtures and entanglement with other modes.

To prove the second bound, split each width into $n$ equal cells. A shift of one cell either stays inside a width or crosses to a different color. The latter terms vanish. For each width and fixed offset inside a cell take $a_i$ to be the norm of the wavefunction on cell $i$, allowing multiplicity-valued vectors, and $a_n=0$. By Cauchy–Schwarz the surviving real overlap is at most
$$
\sum_{i=0}^{n-1}a_i a_{i+1}
\le \cos(\pi/(n+1))\sum_{i=0}^{n-1}a_i^2 .
$$
For the last inequality, put $s_i=\sin(i\pi/(n+1))$. On each interior link bound twice the product by $a_i^2s_{i+2}/s_{i+1}+a_{i+1}^2s_{i+1}/s_{i+2}$. At the ends use $s_0=s_{n+1}=0$ to omit missing links. The recurrence $s_i+s_{i+2}=2\cos(\pi/(n+1))s_{i+1}$ gives the result. Equality holds for $a_i=s_{i+1}$. Integrate the bound over offsets, sum over widths and extend by linearity to mixed states.

Guessing coherent for the effect $F_n$ gives success at least
$$
\frac12+\frac{1-\cos(\pi/(n+1))-v/(2n^2)}4 .
$$
Since $2n^2(1-\cos(\pi/(n+1)))\to\pi^2$, a positive gap exists whenever $v<\pi^2$. Near the threshold the guaranteed advantage can be small. For $v\ge\pi^2$, take the normalized wavefunction $\sqrt{2/w}\sin(\pi x/w)$ on $0<x<w$, zero elsewhere. It is continuous with square-integrable weak derivative, hence in the form domain of $B^2$, with moment exactly $\pi^2$ in the chosen units. It lies entirely in one color and is unchanged. A mixture with its translate by $w$ gives both colors equal weight and is also unchanged. Neither a smarter field observable nor more calibrated memory can give a positive gap on that common state. This converse assumes the admitted states include such packets. They can be approximated in the form norm by smooth compactly supported functions if necessary.

### Smooth case

Here the upper bound on the output mean is $\cos(\pi/(2n))$, by the exact multiplier. Substituting this bound gives the same argument with limit $\pi^2/4$. For the converse put $k=\pi/2$ and let $\omega$ be a centered packet with second moment $e k^2$, where $0<e<1$. Its image has second moment $(1+e)k^2$. For $v>k^2$ sufficiently small $e$ gives an exact common state between the two classes. At $v=k^2$ the raw candidate
$$
(1-e)\mathcal S(\omega)+e\,\omega
$$
has moment exactly $k^2$ and differs in every effect probability from the collapsed candidate $\mathcal S(\omega)$ by at most $e$. Thus a positive uniform separation of the two classes is impossible. The same-source version needs care. A common state between classes alone would not prove its converse.

**Same-source refinement.** For smooth collapse, if the performance criterion pairs a single identical unknown source under both hypotheses and asks only for a uniform equal-prior score, there is no finite threshold. One can choose $t>0$ so small that $t^2 v<2$ and $0<kt<\pi$. The expectation of $\cos(twB/c)$ then has a guaranteed positive lower bound while its alternative is multiplied by $\cos(kt)<1$. This gives a uniform paired score greater than $1/2$ even if the classes overlap. It does not give an absolute decision threshold on the observed probability without a source calibration. The projective converse is unchanged because there is a genuine fixed point. For any regular state even without a supplied finite bound, continuity near $t=0$ gives a smooth-channel witness dependent on the state. A state-specific witness and a universal guarantee are different claims.

## 5. Verification and scope

[Ray.lean](Ray.lean) proves the finite chain inequality for every length, including the trigonometric weights, the limit and existence of a successful finite test below the projective threshold. It checks the scalar advantage, the noncommutative projection identity, the parity inequality from the variance bound, and the numerical $5/8$ guarantee. [check.py](check.py) tests the exact shift and parity algebra on finite cycles, path compression for several widths and the smooth kick moment calculation. Finite cycles implement translations here, without claiming an exact finite-dimensional canonical commutator. The field representation, continuum reduction, operator-domain qualifications, converse examples and gravitational interpretation are written arguments.

A gain-preserving physical *comparison of candidate states* is weaker than a gravity theory that predicts a stochastic event. Neither this witness nor the numerical advantage supplies an arrow, a rate, an explanation of a preferred instrument, or proof that a record caused time.
