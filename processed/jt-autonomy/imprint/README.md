# The dilaton already contains a test. Can a material register read it?

**The gravitational constraint supplies a joint observable with no inserted exchange gate.** It is possible to reproduce the 65% score while keeping the total matter boost charge exactly fixed. An observer allowed to use the dilaton itself as a display could read the signal. An observer with access only to the free scalar currents at the apparent sampling sites can be exactly blind. I give both the positive construction and a sharp obstruction to replacing one kind of access with the other.

## 1. Cancel the dependence on endpoint data

Use the fractional affine coordinate $q=u/u_*$ with $0<q<1$ on one light ray, and the normalization of [Chandrasekaran, equations (2.5) and (2.10)](https://arxiv.org/pdf/2611.34924#page=8). The null equation is $\Phi''=-T$ with $T=(\partial_q\phi)^2$. We adopt its renormalized distributional version with the same stress subtraction across hypotheses. A known state-independent subtraction can be removed from thresholds. A different gravitational constraint would require a new calculation.

Take a real smooth test $h$ supported inside the ray, equal to 1, or to $q$, on a neighborhood of the marker region. Let it taper smoothly to zero on its two sides. The JT equation implies
$$
\boxed{D_h=-\int_0^1 h''(q)\Phi(q)\,dq=\int_0^1 h(q)T(q)\,dq .}
$$
This follows by integrating the derivative of $h'\Phi-h\Phi'$ or by distributional duality. It holds on every admitted configuration. In particular:

- The two intervals on which $h''$ is nonzero can be disjoint from the marker. The middle of the ray contributes to the stress side of the identity.
- Adding an arbitrary affine function to $\Phi$ leaves $D_h$ unchanged. All dependence on the two integration constants cancels. This removes the endpoint problem of an [uncompensated gain probe](../continuum/README.md) under its stated representation assumptions.
- In the fractional frame $D_h$ is a matter observable. Its affine form is the same observable transported with the matter. It preserves the [proposed sharp gain](../../jt-clock-review/README.md) whenever that representation exists. It is **blind to pure dephasing of the geometric reading**. The trade for canceling the homogeneous terms is that it cannot measure them.

The field response is built into the equation. No signal is assumed to have traveled between the two sampling regions. Since both sides represent the same observable on the physical space, they must not be counted as two independent copies of a record.

## 2. The original 65% source, detected by gravity

Use the earlier marker $A$ and old bit $M$,
$$
\rho=\tfrac14(I+cZ_A+bX_AZ_M),\quad c=b=3/5 ,
\qquad \mathcal P_A(\rho)=\tfrac12(\rho+X_A\rho X_A).
$$
The two states have the same memory marginal $I/2$ and the same 80% accuracy for predicting $X_A$ from $Z_M$. Their difference is $cZ_A/4$.

Here is an explicit **finite mode** realization of the stress test. Use the [restricted scalar symplectic form](../../jt-observer/record/README.md) on smooth compact profiles inside the marker band. In the position coordinate $\xi=\log q$ take
$$
\phi=f Q+\dot f P ,
$$
with a nonconstant smooth compact bump $f$ and dot denoting differentiation in $\xi$. The symplectic coefficient is proportional to $\int(\dot f^2-f\ddot f)d\xi=2\int\dot f^2d\xi>0$. Normalize the canonical variables with the appropriate sign. The weighted stress for $h=q$ there is
$$
\int q(\partial_q\phi)^2dq
=\int(\dot f Q+\ddot f P)^2d\xi .
$$
The cross coefficient vanishes by integration by parts. Rescale the canonical pair inversely to bring the two positive diagonal coefficients to equality. In the quantized truncation the result is $\nu(n+1/2)$ with $\nu>0$. Separate disjoint profiles give independent copies. The clock label does not appear in this calculation.

Restrict the marker oscillator to number states 0 and 1 and put $M$ in a disjoint mode outside the support of $h$. Treat this as the signal code, not an assertion that the full conformal field has two energy levels. All four code eigenvalues of $\rho$ are positive. The projection is defined on the code, with any unitary involution extension on its unused complement. Then
$$
D_h=\nu(n_A+1/2),\qquad 1_{\{D_h<\nu\}}=(I+Z_A)/2
$$
on the code. The exact yes probabilities are $4/5$ and $1/2$. Equal prior success is $13/20$. This is the optimal test because the positive part of $\rho-\mathcal P_A(\rho)$ has trace $c/2$.

The calculation derives a dilaton signature of the lost marker population. The projection changes the matter's mean boost in this example. Could the entire result just be a change of total charge? The next control rules that explanation out for a related test.

## 3. Equal total charge, both bits fully mixed, no privileged side

Give the two rays identical mode spaces. For each of two distinguishable mode bands $A,M$ put exactly one excitation in either the left or the right copy. Choose disjoint translates of the same profiles in $\xi$ so that all four weighted stress coefficients are $\nu$. In this truncated sector $K=\sum_{\rm rays}\int qT$ is constant including the zero point term. Each bit names a ray. Neither bit has an empty value. The joint state and the proposed reading will be independent of a simultaneous exchange of ray names.

On the four allowed alternatives consider
$$
\rho_{c,b}=\tfrac14(I+c Z_AZ_M)(I+b X_AX_M),\qquad |c|,|b|<1 .
$$
The two Pauli products commute. The four eigenvalues are $(1\pm c)(1\pm b)/4$ with independent signs. Both reduced states are $I/2$. The old $X_M$ value agrees with $X_A$ with probability $(1+b)/2$. Resolving the exchange phase $X_A$ and ignoring the outcome changes $\rho_{c,b}$ to $\rho_{0,b}$. Either candidate has the **same exact total boost**, the same one-bit distributions and the same phase agreement. The operation acts within the equal-charge code. Holding the independent gravitational gain fixed poses no additional obstacle in the proposed reduction.

Choose $h=q$ on both bands of the right ray and subtract the constant zero point term $d_0$. On the code,
$$
N_R=(D_h-d_0)/\nu=n_{A,R}+n_{M,R},\quad
N_L+N_R=2,\quad
\boxed{(N_R-1)^2=(I+Z_AZ_M)/2 .}
$$
The squared expression is the same using the other ray. It says that the marker and observer excitation are on the same side, regardless of its name. It is a binary spectral test of **one** smeared dilaton observable. The two yes probabilities are $(1+c)/2$ and $1/2$. Again the optimum score is $1/2+|c|/4$, since the lost term has trace norm $|c|$. At $c=b=3/5$ it is 65% with strictly positive joint eigenvalues. The global relabeling is a symmetry of the state and test. If a separate rule projects onto the invariant subspace of the simultaneous flip $X_AX_M$, the normalized restriction there still gives the same score but has only a two-dimensional physical code. In that case separate absolute side labels need not be observables.

This particular control has no running boost clock on the code. It refutes the inference that interference sensitivity requires either a net boost change or a nontrivial relative orbit. It cannot be used as evidence for clock motion. Its phase projection is on a material alternative, not on the absolute value of $u_*$. The apparatus need not exchange two bits to *define* this test. The scalar marginal of the observer still does not change. An independent reading of that marginal is powerless.

The oscillator reductions quantize a finite symplectic restriction of the field. They are not projections of the fully renormalized stress tensor onto an assumed invariant finite sector. The next tests avoid that truncation.

## 4. Continuum test and a genuine projection

In a regular free-current representation use the usual self-adjoint smeared stress $H=T(h)$, $h=1$ on a compact interval $I$ and zero outside the ray, with a smooth taper. Smooth smeared stress is standard under the conformal field assumptions of [Fewster and Hollands, §§3 and 5.1](https://arxiv.org/pdf/math-ph/0412028). Assume a common dense domain for the identities and finite moments used below. The distinction between a free-field construction and a full quantum gravity representation remains important.

Let $J(f)=\int f\partial_q\phi$ with nonconstant $f$ smooth and compact in $I$. The current commutator in the source paper gives
$$
D_\lambda=e^{-2i\lambda J(f)/\hbar},\qquad
D_\lambda^\dagger H D_\lambda=H+\lambda B+\lambda^2 I,\quad
B=2J(h f') ,
$$
where we normalize $\int h(f')^2=1$. Indeed the current shifts by the real function $\lambda f'$ and the scalar subtraction is unchanged. The operator $D_\lambda$ is used to specify state alternatives algebraically, not as a driven pulse in the observer.

For the smooth two-outcome instrument with operators $\cos(2\lambda J(f)/\hbar)$ and $\sin(2\lambda J(f)/\hbar)$, the average is the equal mixture of the two opposite displacements. Consequently **the mean $D_h$ shifts by $\lambda^2$ for every admitted source**, including arbitrary old memory correlations. The fact that this signal could be a reaction to extra energy is precisely why §3 is a useful separate control.

One can also compare a literal unread projection whose two eigenspaces are specified without any discontinuous cuts in the current amplitude. Take the oscillator parity $R$ of a single canonical pair made from $J(f),J(qf)$, which have nonzero central commutator. Equivalently use the ordinary parity in the regular one-pair representation with the identity on its multiplicity space. Then $R=R^\dagger$, $R^2=I$ and $RD_\lambda R=D_\lambda^\dagger$. Thus
$$
V_\lambda=D_\lambda R=V_\lambda^\dagger,\qquad
V_\lambda^2=I,\qquad
\mathcal P_\lambda(\rho)=(\rho+V_\lambda\rho V_\lambda)/2
$$
is the unread measurement of the two projectors $(I\pm V_\lambda)/2$. This is a projection of **displaced mode parity**, different from the bare two-bit projection of §2. The parameter is part of the specified collapse hypothesis. No claim is made that JT selects it.

Consider the fixed binary gravitational test $D_h>\lambda^2/2$. Suppose the reference source satisfies
$$
\langle H^2\rangle_\rho\le M,\qquad
\langle H^2\rangle_{R\rho R}\le C,\qquad
\langle B^2\rangle_{R\rho R}\le D .
$$
These are calibration bounds, with no independence assumption. On the raw source the probability $p$ of crossing the threshold is at most $4M/\lambda^4$. In the $V_\lambda$ branch let $q_1$ be that probability. The second moment about $\lambda^2$ is at most $2C+2\lambda^2D$, by the squared norm inequality for $H+\lambda B$ on the reflected state. Hence $1-q_1\le 4(2C+2\lambda^2D)/\lambda^4$. Guess projected on crossing. With equal priors,
$$
\boxed{
P_{\rm success}=\tfrac12+\tfrac14(q_1-p)
\ \ge\ \tfrac34-\frac{M+2C+2\lambda^2D}{\lambda^4}.}
$$
For example $M+2C+2\lambda^2D\le\lambda^4/10$ suffices for 65%. The 75% limit is optimal for any two-projector unread measurement since half of the alternative is the original state. This limiting statement varies the collapse law, not the waiting time or sensitivity of an experiment on a fixed unknown law. Large stresses may fall outside a given gravitational regime. The existence of a uniformly bounded class does not imply that the actual universe lies in it.

## 5. The apparent locality of the test is misleading

Let the observer have access only to matter currents supported in the two outer bands where $h''$ is nonzero. Include arbitrary commuting spectator records. Call their bounded algebra $\mathcal C$. Every member commutes with the current pair supported strictly in $I$ because the commutator is proportional to $\int f g'$. This remains true after taking the operator closure. Thus every such report is exactly blind to the projection and the smooth alternative of §4, for arbitrary old correlations. The two bands lie on the same null ray. The argument uses this current commutator, not a claim that all such separated regions are spacelike.

There is a stronger result. For a finite threshold $t$ let $E=1_{(-\infty,t]}(D_h)$ be nonzero. Under the same regularity assumptions,
$$
\boxed{\inf_{C\in\mathcal C,\ 0\le C\le I}\|E-C\|=\tfrac12.}
$$
Indeed $\|E D_\lambda\psi\|$ tends to zero on the common dense finite-moment domain. The moment of $H$ about $\lambda^2$ on the displaced vector is at most $2\|H\psi\|^2+2\lambda^2\|B\psi\|^2$, and the squared distance to the low spectral region grows as $(\lambda^2-t)^2$. Contraction extends convergence to every vector. Choose a unit vector in the range of $E$. Its yes probability is one and that of its displaced counterpart tends to zero. The two vectors have identical expectations on all of $\mathcal C$. Any approximation errs by at least half the difference on one of the two. The constant effect $I/2$ attains the bound. This is an operator-norm statement with no energy ceiling. It uses a family of states to test the algebra, not a schedule of experimental kicks.

Thus a threshold that is written using only gravitational samples at the edges of the marker band cannot be realized, or uniformly approximated better than a fair coin, by the available free matter at those same sites. The nonlocal dependence comes from solving a constraint. No independent material copy follows from the Green function. A probe coupling directly to $\Phi$ would require a separate derivation. In particular, the fixed metric in this minimally coupled JT model does not respond to the stress as a dynamical metric detector would in a different gravity theory.

## 6. The converse failure and a continuum equal-charge control

**Not every matter coherence affects gravity.** In a representation with scalar sign symmetry $J\mapsto-J$, all stress operators and their bounded spectral effects commute with that sign. The unread projection onto even and odd scalar parity leaves all such gravitational statistics unchanged, even on states coherent between parities. A projection onto the sign of a *displaced* mode in §4 has different physics. Bare geometric dephasing, scalar parity dephasing and which-mode dephasing should not be treated as interchangeable.

**An equal-charge control beyond finitely many modes.** Suppose a ray-exchange involution $R_{\rm ex}$ is unitarily realized on the current sector, exchanging the two smeared stresses $H_L,H_R$ and preserving the total boost charge. Assume the rays are physically distinguished, for instance by unequal fixed corner charges, and exchange acts on the matter profiles, leaving those labels in place. This is a conditional representation assumption. If the exchange is a gauge redundancy and every observed effect must be invariant under it, this test is forbidden.

Let $E$ be a nonzero joint spectral event $H_L\in I_{\rm high}, H_R\in I_{\rm low}$ for disjoint intervals. Such events exist, for example, in a product of two identical nontrivial regular current representations with these intervals meeting the spectrum. Take any normal state $\sigma$ supported in $E$, possibly mixed, and let $\tilde\sigma=R_{\rm ex}\sigma R_{\rm ex}$. The supports are orthogonal. Mix them with weights $(1+c)/2,(1-c)/2$. Projecting onto the two eigenvalues of $R_{\rm ex}$ and ignoring the outcome makes the weights equal. A threshold separating the two intervals on the distinguished ray succeeds with probability $1/2+|c|/4$. The total boost distribution, whenever defined and exchange invariant, is identical under the alternatives. This statement is about an invariant distribution, without requiring an exact boost eigenstate. The projection is a comparison of entire matter profiles. Local manufacture of that projection is not assumed or derived.

## Verification

[Focus.lean](Focus.lean) verifies the real-variable integral identity and affine cancellation, the paired shift, and the threshold and moment reductions. [Parity.lean](Parity.lean) checks the four-state density entries, global relabeling, both the marginal and phase projection, the eigenvalue formula, strict positivity, and the exact gravitational score. [Distance.lean](../control/Distance.lean) includes the norm separation step. [check.py](check.py) uses rational grids for the constraint and exact matrices for the code. The current domains, continuum constructions, spectral limits and accessibility of gravitational observables are written arguments, not claims that a fundamental collapse or a laboratory detector has been constructed.
