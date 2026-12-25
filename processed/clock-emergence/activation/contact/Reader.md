# How much can a clock measurement preserve?

**Even if a position reader can discard and rebuild the clock, it cannot generally return the system to the allowed space.** In the uniform three-position example with perpendicular axes, a perfect record forces at least 38.56% failure on the link tests alone. For the full unmarked law and a known central origin the minimum failure is 39.97%. Only the clock is accessible. A detector coupling to the switches or carrier changes the problem.

This is a disturbance test on a proposed device. It neither posits that someone turns it on nor describes the temporal duration of an experiment. The energy law and subsystem boundary stay fixed. Adding a measurement coupling to a different law is addressed in the [three-level study](../trigger/README.md).

## 1. An unknown carrier rules out any exact clock-only edit

Use the [tree notation](README.md). Promise a single known sharp-origin sector $W_r\phi$ and demand success on arbitrary carrier input. For a weak test require just the link constraints (1), dropping all pair penalties and all contact constraints. Let $P_{\rm link}$ denote their common zero-space projector. Since the switches are untouched, it suffices for this argument to examine the setting with every switch off and each setting with a single switch on. Every word has positive probability.

Dilate a deterministic clock-only operation to an isometry $J$ retaining its entire environment. In the all-off sector the only allowed position vector is $c=\sum_v\sqrt{\pi_v}|v\rangle$, so $Jc=c\otimes m$. For an edge $e$ let $c_e$ be the unnormalized restriction of $c$ to the side away from $r$. In the setting where only $e$ is on, choose a carrier eigenvector of the link rotation with eigenvalue $\lambda=\pm i$. The carrier remains pure on that ray because the device cannot touch it. The link law leaves just the clock ray
$$
d_e=c+(\lambda-1)c_e .
$$
Thus $Jd_e=d_e\otimes m_e$. The overlap $\langle c,d_e\rangle=1-p_e+\lambda p_e$ with $p_e=\|c_e\|^2$ is nonzero. Isometry forces $m_e=m$. Subtraction gives $Jc_e=c_e\otimes m$. The vectors $c$ and all the $c_e$ span the whole clock. Indeed each vertex amplitude is the incoming subtree vector minus the sum of its outgoing subtree vectors, using $c$ at the root.

**Consequently the device is the identity on the entire clock, with a constant environment.** This holds even if it can relocate position amplitudes arbitrarily. A successful test on half of a maximally entangled carrier pair suffices, since zero leakage of the joint vector implies zero leakage on an input basis. The argument requires exact support, full switch-word availability, a carrier-independent device and no operation on switches. A readout on an excited state or a redesigned stationary space need not obey it.

## 2. Sharp bound for a reader that can rebuild the clock

Calibrate the instrument by presenting position basis states $|v\rangle$ with probabilities $\pi_v$ and asking a separate output pointer to identify $v$. The pointer test uses basis states. The subsequent mathematical disturbance score is evaluated on the **coherent** input $W_r\phi$, without an actual advance measurement of position. These are two requirements on one instrument. The average calibration success is $G$.

Let
$$
V_x\phi=\sum_w\sqrt{\pi_w}|w\rangle T_{w\leftarrow r,x}\phi,\qquad
R_{wk}=\sqrt{\pi_w\pi_k}\,\mathbb E_x
\frac{\operatorname{tr}(T_{w\leftarrow r,x}T_{k\leftarrow r,x}^\dagger)}2,
\quad \lambda_*=\lambda_{\max}(R).
$$
Switch words have uniform weight. The relative product cancels the origin. $R$ is a real symmetric density matrix, the marginal clock state for a completely mixed carrier. It also describes the reader's optimal repair.

**Theorem.** At $G=1$ the greatest guaranteed probability of passing $P_{\rm link}$ is exactly $\lambda_*$. This success is uniform over the unknown carrier, any reference, and every sharp origin. No restriction is placed on the returned clock probabilities.

**Proof.** A perfect position pointer puts distinct basis states into orthogonal pointer sectors, so after the pointer is ignored the returned clock can be described by a density matrix for each input position. Analyze a pure returned clock vector $d$ at position $v$ and average over a decomposition for mixed outputs. In setting $x$ the amplitude obtained by applying $V_x^\dagger$ is
$$
B_{v,x}(d)=\sum_w\sqrt{\pi_w}d_w\,T_{w\leftarrow r,x}^\dagger T_{v\leftarrow r,x}.
$$
On a carrier entangled with an untouched reference the average success is $\mathbb E_x\operatorname{tr}(B_{v,x}^\dagger B_{v,x})/2=d^\dagger R d$. The $v$ factors disappear under the trace, so no conditional repair does better. Some pure carrier input does at most as well as the mixed test. Conversely, return a real unit top eigenvector of $R$ for every position. Each $B_{v,x}$ is now a real combination of determinant-one qubit unitaries, hence has the form $b_0 I+i\mathbf b\cdot\boldsymbol\sigma$ with real coefficients. Its adjoint times itself is scalar. The same value is attained on all inputs.

If the reader must instead leave each basis position in place, the value is $\sum_v\pi_v^2$ for the link test, by using $d=|v\rangle$. The capacity to rebuild the clock is a genuine extra resource.

**Imperfect records.** On the entangled test (and hence as a lower bound on worst-case failure), the link failure $\eta$ obeys
$$
\boxed{\sqrt{\eta}\ \ge\
\max\{0,\sqrt{(1-\lambda_*)G}-\sqrt{(n-1)(1-G)}\}.} \tag{1}
$$
Dilate the guess to orthogonal sectors $P_k$ with one guess per position. Algebraically split the clock isometry on $|v\rangle$ into the term $P_v J|v\rangle$ and the other sectors. In the correct part all the terms have orthogonal guesses. Their squared norms including input weights sum to $G$, and the preceding upper bound applies to each normalized term. Thus the norm rejected from that part is at least $\sqrt{(1-\lambda_*)G}$. In any fixed guess sector at most $n-1$ wrong components add. By Cauchy–Schwarz their squared combined norm is at most $n-1$ times the sum of their squared norms. Summing over guesses and using the reverse triangle inequality proves (1). No claim of sharpness for $G<1$ is made. Refusals may be counted as errors and assigned arbitrary guesses for this bound.

## 3. Three positions

Put the center first and use $iX,iZ$ toward the leaves with $\pi_v=1/3$. Averaging the four relative products gives
$$
12R=\begin{pmatrix}4&2&2\\2&4&1\\2&1&4\end{pmatrix},\qquad
\lambda_*=\frac{9+\sqrt{33}}{24}.
$$
The last two coordinates are symmetric. The antisymmetric eigenvalue of $12R$ is 3. A top eigenvector is proportional to $(4,d,d)$ for $d=(1+\sqrt{33})/2$. Thus perfect calibration costs at least **38.56%** failure, attained on the link test. If $G\ge0.99$, (1) gives failure greater than **22.70%**. Exact basis preservation and perfect recording cost $2/3$ on the link test. The numbers refer to probabilities of failing a projection test, not energy dissipated or elapsed time.

**Full unmarked test, known center.** In center coordinates, after undoing the link matrices the only additional forbidden component is the two-bit sign mode $(-1)^{x_1+x_2}$, by (2) of the [model](README.md). At $v=0$ the decoded amplitude contains no such component. At a leaf $v$ it comes only from the opposite leaf $w$ in $B_{v,x}(d)$. Its coefficient is $d_w(I-U_w^\dagger)(I-U_v)/(4\sqrt3)$, with adjoint times itself $|d_w|^2 I/12$. Thus the best achievable conditional return uses the top eigenvector of $R$ with $1/12$ subtracted from the opposite leaf diagonal. This is again a real matrix, so the maximally mixed upper bound is uniform and attainable. Let $t$ be the largest eigenvalue of
$$
\begin{pmatrix}4&2&2\\2&4&1\\2&1&3\end{pmatrix}.
$$
Its characteristic polynomial is
$(t-4)((t-4)(t-3)-1)-4(t-3)-4(t-4)-8$.
There is a root between $7.11902667$ and $7.11902668$, and the derivative is positive above 7. The exact minimum failure for this full-law test is
$$
1-\frac{\lambda_*+2t/12}{3}=0.3997129\ldots .
$$
A different origin changes the two-bit subtraction. The weaker link bound applies to all of them.

[Reader.lean](Reader.lean) verifies the spectral bound and attaining vector, the scalar disturbance deduction and the tag-overlap step. [check.py](check.py) reconstructs the position matrices from exact qubit products, checks the full-law subtraction at the center, and brackets the numerical statements with rational inequalities. The dilation, spanning and optimization arguments are written proofs.
