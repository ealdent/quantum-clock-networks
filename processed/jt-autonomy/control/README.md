# Does the old bit itself learn the answer?

**The JT constraint accepts the previous comparison as an operation in an effective matter model. It does not generate that operation just by fixing a gravitational charge.** In the minimally coupled free model the same transported material bit is blind. The distinction has an exact quantitative test.

## 1. Audit the inference from an allowed operation

Adopt the [proposed sector reduction](../../jt-clock-review/README.md) and the [two-bit example](../../jt-observer/exchange/Relative.md). Write $A$ for a marker, $M$ for a memory and $s=\log(u_*/L)$ for the geometric label. In the proposed sharp-gain theory a section in the affine representation has the form
$$
\Psi_g(s)=e^{-igs/\hbar}U_s\psi,\qquad U_s=e^{isK/\hbar}.
$$
A pointwise unitary $R(s)$ maps *every* such section into the same sector exactly when $U_s^\dagger R(s)U_s$ is independent of $s$ almost everywhere. Indeed the coefficient multiplying each $\psi$ must be constant. The converse is immediate. The statement is about sections, without a sequence of clock measurements.

Consequently **every** constant reduced unitary has an allowed dressed counterpart. Identity, exchange, and a unitary destroying the display all pass. This criterion alone has no power to select the apparatus. Even an exact solution of the operator constraint for the desired gate would leave this gap.

In the equal-splitting model $K=\hbar\omega(n_A+n_M)$, both identity and bare exchange commute with $K$. A function of $K$ is scalar on the degenerate span of 01 and 10. The same is true of any assignment on this block invariant under all changes of basis preserving $K$. Commutation with a sign reversal of one basis vector eliminates the off-diagonals. Commutation with the interchange equates the diagonals. No exchange can be selected by this prescription. In particular, the actual relative factor $U_s U_t^\dagger$ from the section equation is a product of two single-bit phase factors for every pair of labels. Neither the $g$ phase nor selecting two special labels turns it into an exchange. Equal splitting is an effective benchmark, not a spectrum theorem about the continuum scalar.

A sharp gain is only one condition on the model. A choice of spatial access or a genuine interaction can distinguish the two modes and evade the symmetry argument. [Free transport](../free/README.md) analyzes the actual field equation. [Gravitational scattering](../boundary/README.md) tests a different boundary regime. An imposed term coupling 01 to 10 would change the model. Merely choosing such a term and an angle that realizes the desired operation would answer a different question.

## 2. Exact criterion for a usable record

Compare any reference state with its unread binary projection $\mathcal D(\rho)=P\rho P+(I-P)\rho(I-P)$. Write $V=2P-I$. Then $\mathcal D(\rho)=(\rho+V\rho V)/2$. Let $E$ be the effect representing a yes on the actual memory in the **same physical description** as $P$. If the field equations identify a port with a remote mode, pull its observable back through that identification. Do not put a gate into the pullback unless the model supplies it.

Define $\mathcal B$ as the effects commuting with $P$. For every effect $E$,
$$
\boxed{\quad
\sup_\rho\left|\operatorname{tr}E(\rho-\mathcal D\rho)\right|
=\|PE(I-P)\|
=\|[E,P]\|
=\inf_{B\in\mathcal B}\|E-B\| .
\quad}
$$
The supremum is over normal states on the full admitted space. Restricted sources can lower it. To prove the identities, subtract the diagonal blocks of $E$ in the $P,I-P$ splitting. The result has the two adjoint off-diagonal blocks, so its operator norm is the single-block norm and equals the supremum of absolute expectations. The commutator just changes a sign. For every fixed effect $B$, conjugation by $V$ gives $\|E-VEV\|\le2\|E-B\|$. The effect $(E+VEV)/2$ attains the lower bound.

In particular a memory in the commuting material algebra has zero response for **all old correlations**, with no tensor-product or preparation condition. A binary instrument can reveal a difference to the extent that the physical report overlaps an incompatible part of the marker. A mathematical observable of the joint system can have this property even though the material memory itself does not. This is the test applied to the [dilaton signal](../imprint/README.md).

## 3. How much of the earlier bit has to be replaced?

Consider the earlier joint state
$$
\rho=(I+cZ_A+b X_AZ_M)/4,\qquad c,b>0,\qquad c^2+b^2<1 .
$$
The memory alone is $I/2$. It predicts $X_A$ with probability $(1+b)/2$. The candidate resolving $X_A$ has $\rho'=\rho-c Z_A/4$, with the identity on $M$ understood. Under the hypothesis of $X_A$ dephasing the old memory marginal is unchanged.

Take *any* report effect $E$ with probability of a yes on the four sharp basis calibrations 00, 01, 10, 11 equal to $a,u,v,e$, respectively. The old yes answer is $M=0$. Define its worst calibration error
$$
r=\max\{1-a,u,1-v,e\}.
$$
This is a counterfactual property of a device on four possible labels. None of them is the observer's designated state. The same formula works for unsharp readouts and for an effect compressed to the code. Equal priors give
$$
P_{\rm best\;decision}(E)
=\frac12+\frac{c}{8}|a+u-v-e|
\ \le\ \boxed{\frac12+\frac{c r}{4}} .
$$
Only diagonal elements enter because the lost term is proportional to $Z_A$. To get the upper bound use $a\le1$, $u\le r$, $v\ge1-r$ and $e\ge0$. Interchanging the inequalities gives the opposite sign. At $c=3/5$ a 10% error ceiling on each calibration allows at most 51.5% success. The earlier 65% optimum requires worst-case error one, with the two disagreeing labels completely reassigned for the indicated yes convention. This says nothing about when a bit was written or whether a definite classical bit existed in a coherent trial.

**Sharpness as a resource bound.** Rotate only the number-one subspace, with squared off-diagonal amplitude $r$. Read the same old zero projector in this basis. The four yes probabilities are $(1,r,1-r,0)$, saturating the result. This family of possible comparators is supplied as an extremal calculation. It is not derived from the JT action. Conversely, any unitary on this four-state code that conserves the nondegenerate total number sectors must have this probability pattern by the two-by-two unitary identities. Its transfer probability $r$ is the only quantity needed to evaluate it. Either sign of the rotation works equally well.

Even an arbitrary unitary controlled by the marker, diagonal in its $Z$ labels, fails on this particular source if it merely rotates the two-dimensional memory. A sharp one-bit report then has diagonals $(p,1-p,q,1-q)$ and the signed difference vanishes. The same argument works for a general memory effect by equal traces of the two blocks. A new ancilla with exploitable correlations would be extra apparatus. A nonzero interaction phase alone does not guarantee information transfer.

## 4. Reading conventions and cause

If $P$ instead resolves the bare memory *in the report description*, the bare report always commutes with $P$ and the gain is exactly zero. Calling a correlation a memory and then silently inserting a different observable as the answer is the central mistake this test prevents. A change of frame conjugates **both** $P$ and $E$ and preserves all bounds.

Finally, one fair hidden bit can control identity or $V$ reversibly. Tracing the controller gives $\mathcal D$ on every joint reference state. This uses a mixed independent bit, not a blank one. If this implementation and the projection hypothesis make the same state on the available algebra, no observation there can identify the cause.

[Readout.lean](Readout.lean) checks the scalar calibration theorem, equality, symmetry and controlled-phase tests. [Distance.lean](Distance.lean) checks the noncommuting pinching identity, isometry lower bound and calibration reductions. [check.py](check.py) tests exact rational response grids and extremal rotations. The operator norm and physical reduction arguments are written proofs.
