# How much can one further measurement reveal?

Two devices can agree on **every complex word through order $2n$**, yet predict different outcomes after $n+1$ binary tests. The largest difference between their entire transcript distributions, measured in total variation, is exactly
$$
                                      2^{-n}.                         \tag{1}
$$
They can attain it with **the same equally spaced Hamiltonian, the same unique ground preparation, the same measurement rank, and no unreachable levels**. They can do so at just two alternating settings. An observer can erase all earlier outcomes and still attain (1) from the final bit. Their internal survival signals have different Taylor coefficients.

There is also a sharp result for [one bit of parity from independent draws](ERASED.md). At length $2n+1$ its total variation distance is at most $4^{-n}$. The **same pair** attains this bound with a fair draw between the same two settings.

These are candidate mathematical results. The length of a product inside an expectation and the number of sequential interventions are different resources. [The prediction criterion](PREDICTION.md) concerns what happens when only **classical probabilities** up to a fixed depth are supplied.

## 1. Which information is being held fixed?

Take a unit vector $g$ and arbitrary labelled orthogonal projections $P_x$ on a complex Hilbert space. Yes acts by $P_x$, no by $I-P_x$. The two inputs and Hilbert spaces may differ. Write $Wg$ for a sequence of such actions in physical order, with the first action on the right. The unconditioned probability of the string is $\|Wg\|^2$. Assume both devices give the same complex number $\langle g,Wg\rangle$ for every product of at most $2n$ yes projections. Linearity includes no and skipped operations.

This implies equality of all the classical probabilities through depth $n$ by taking $W^*W$. It is also implied by equality of **classical** probabilities through depth $2n$ in the unique-ground complete-translation model by [the ordered recovery theorem](RECORDS.md#2-from-real-probabilities-to-complex-products). In that latter case the next probability at $n+1\le 2n$ is already given. The nontrivial upper bound and examples here assume equality of the stated **products**, for example from a specified preparation and calibrated amplitude measurements. Equality of length-$n$ probabilities alone does not supply these products.

For a device let $V_j$ be the closed complex span of all words of length at most $j$ applied to $g$. Thus $V_0=\mathbb Cg$. Write $D_j=V_j\ominus V_{j-1}$ for $j\ge1$, $D_0=V_0$ and $Q_j$ for the projection on $D_j$. These spaces keep track of *which new directions can be reached by another test*. In particular $P_x V_j\subset V_{j+1}$.

## 2. Proof of the transcript bound

The Gram matrix of the words through length $n$ is the same by the hypothesis. Identify $V_n$ of the two devices by matching the words and extending the resulting isometry. This identifies the filtration $V_j$, $j\le n$. On $V_{n-1}$ the two questions agree as maps into $V_n$. This argument does not impose any dimension or dynamical assumptions.

Take a prefix of length $n$ whose common vector is $v=x+y$ with $x\in V_{n-1}$ and $y\in D_n$. In the next yes probability
$$
            \langle v,Pv\rangle=\langle x,Px\rangle+
                  2\operatorname{Re}\langle Px,y\rangle+\langle y,Py\rangle
$$
only the last term can change. It belongs to $[0,\|y\|^2]$. Thus the absolute change of this **joint** probability is at most $\|y\|^2$. The no probability changes by exactly the negative amount.

For either answer operator $A$, the reflection $2A-I$ is an isometry. Consequently
$$
 Q_j A V_{j-2}=0,\qquad
 \|Q_j A z\|\le\tfrac12\|z\|\quad(z\in D_{j-1}).                  \tag{2}
$$
For $j=1$ the first assertion is empty. For the second, subtract $z$ in $2Az-z$ before projecting it into the next space. Iterating (2) gives $\|y\|^2\le 4^{-n}$ **on each prefix**, with no normalization by its probability. Summing over $2^n$ prefixes proves (1). Early stopping, adaptive choice of labels, shared classical randomization and processing the transcript cannot increase this upper bound. An instrument with auxiliary quantum gates between tests is outside this model. Postselection can increase a conditional difference by division by the prefix probability.

## 3. A family that attains the bound

For every integer $n\ge1$ take $2n+2$ energy levels with $H=\operatorname{diag}(0,1,\ldots,2n+1)$, $g=e_0$, $U_t=e^{-itH}$ and questions $U_tP U_t^*$. Put $b_0=g$. For $1\le j<n$ use the two orthogonal vectors
$$
 a_j=(e_{2j-1}+e_{2j})/\sqrt2,\qquad b_j=(e_{2j-1}-e_{2j})/\sqrt2 .
$$
In the final three-dimensional space in ascending energy order set
$$
 a_n=\xi=(1/2,1/\sqrt2,1/2),\quad
 \phi=(1/2,-1/\sqrt2,1/2),\quad
 \psi=(1/\sqrt2,0,-1/\sqrt2).
$$
These are orthonormal. For $1\le j\le n$ let $w_j=(b_{j-1}+a_j)/\sqrt2$. The two seed projections are
$$
 P_\phi=\sum_{j=1}^n|w_j\rangle\langle w_j|+|\phi\rangle\langle\phi|,
 \qquad
 P_\psi=\sum_{j=1}^n|w_j\rangle\langle w_j|+|\psi\rangle\langle\psi|.    \tag{3}
$$
All specified vectors are real at the origin. Both projections have rank $n+1$.

**Indistinguishability.** A test can advance at most one level of the filtration. In coordinates, it connects only adjacent blocks, starting with $g$, then each successive pair, then the last triple. Translates of $a_j$ span its block by distinct energies and nonzero coefficients. Inductively, once $b_{j-1}$ belongs to $V_{j-1}$, $2P b_{j-1}-b_{j-1}=a_j$ belongs to $V_j$. The $V_j$ are translation invariant since all labels are present and $g$ is fixed. Thus each block is exactly $D_j$. Both devices are cyclic. Every word applied to $g$ through length $n$ is identical since the operators differ only **inside** the last block. Splitting a word of length at most $2n$ into a bra and ket proves the claimed product equality.

**Disclosure by one more test.** The half-period unitary $U_\pi$ swaps $a_j,b_j$ with a minus sign for every pair. It swaps $\xi,\phi$ with a minus sign and negates $\psi$. Start at zero and alternate $0,\pi,0,\pi,\ldots$ at every step, regardless of answers. To be in $D_n$ after $n$ steps every step has to advance. At a switch the previous forward vector becomes the new input direction up to sign. Both answers transfer it with magnitude $1/2$. Hence every prefix has component $\pm 2^{-n}U_s\xi$ in $D_n$, where $s$ is the last label. At $s+\pi$ this is the transported $\phi$ direction up to sign. The yes probability in the first device exceeds the other by $4^{-n}$ on **each** branch. Even the total probability of the last yes has difference $2^n4^{-n}=2^{-n}$.

**Physical difference.** The normalized initial yes vector is $w_1$ in both. In the yes basis $w_1,\ldots,w_n,\phi$ or $w_1,\ldots,w_n,\psi$, the compressed generator $h=PHP|_{\mathrm{ran} P}$ is tridiagonal. Diagonals agree, and the first $n-1$ couplings are $-1/4$. The last coupling is zero for $\phi$ and $-1/2$ for $\psi$. The shortest contribution from the final site to a returning walk from site 1 has length $2n$. Therefore
$$
 \langle h_\psi^k\rangle-\langle h_\phi^k\rangle=0\ (k<2n),\qquad
 \langle h_\psi^{2n}\rangle-\langle h_\phi^{2n}\rangle
                =\frac{1}{4\cdot16^{n-1}}.
$$
In $|\langle w_1,e^{-ith}w_1\rangle|^2$ the difference at order $2n$ is $2(-1)^n$ times the last expression divided by $(2n)!$. These are distinct relational histories, independently of the direction convention. The pair correlations already fix a common time scale up to units by [the metric ruler](RULER.md). Reversing the scale does not remove this different even coefficient.

## 4. Disclosure by a single parity bit

For independent questions with common law $\lambda$, the bias of the product of the answers at length $k$ is $\langle g,S^kg\rangle$ for $S=\sum\lambda_j(2P_j-I)$. This self-adjoint contraction has spectrum in $[-1,1]$. If the two devices have the same **biases for that law alone** through degree $k-1$, then
$$
                    |\Delta F_k|\le 2^{2-k},\qquad k\ge1 .       \tag{4}
$$
The Chebyshev polynomial $T_k$ has norm one on this interval and leading coefficient $2^{k-1}$. All lower terms cancel in the difference. This elementary moment bound is classical. The issue is whether actual binary tests on one translated, nonnegative-energy orbit can attain it and the transcript optimum together.

Draw uniformly between $0,\pi$ in (3). Put $X=(P_0+P_\pi)/2$, so $S=2X-I$. At $k=2n+1$ the two vectors $X^ng$ agree. Their top component comes only from the two alternating strings. All other strings would require two successive advances with the same label, since there are only two labels. This is impossible by idempotence. Each alternating string contributes $4^{-n}$ in magnitude, one in $\xi$ and the other in $\phi$. On the final block
$$
                    X_\phi-X_\psi=\tfrac12(\xi\xi^*+\phi\phi^*)-\psi\psi^*.
$$
Thus the difference of the $(2n+1)$st moments of $X$ is $16^{-n}$. Rescaling gives $2^{2n+1}16^{-n}=2^{1-2n}$ in bias and half that in the probability of the retained bit. This proves sharpness.

## 5. How many levels could hide a difference?

Here use the **single orbit** assumption. It supplies a second constraint on the filtration. Each $D_j$ is invariant under the dynamics. For the seed set $B_j=Q_j P|_{D_{j-1}}$. The closed span of the translates of its range is $D_j$, by considering the last letter of each word. Projecting $P^2=P$ from $D_{j-1}$ to $D_{j+1}$ yields
$$
                                B_{j+1}B_j=0.
$$
Only $D_j$ can mediate a two-step advance. Thus every nonempty intermediate block has dimension at least two. It contains a nonzero incoming range in the kernel of a nonzero outgoing map. The same statement for different independent seeds would require additional hypotheses.

If products through $2n$ agree but a probability changes at depth $n+1$, every $D_1,\ldots,D_n$ is nonempty. If $\mathrm{ran}\,B_n$ is dense in $D_n$ then the projection is already fixed on that space. Indeed $P Pz=Pz$ determines its action on $Q_nPz$ by subtraction of the known lower part for $z\in D_{n-1}$. The same argument works for each translate because $D_n$ is invariant. Hence a difference needs $\dim D_n\ge2$. Both Hilbert spaces have dimension at least $2n+1$. In dimension exactly $2n+1$ all these inequalities are equalities and $V_n$ is the entire space. For a fixed label the orthogonal complement of
$$
 V_{n-1}+P V_{n-1}
$$
is one-dimensional. The projection is fixed on the displayed invariant space and can only be zero or one on its orthogonal complement. Equal ranks force the same choice. Therefore (3) has **minimum common dimension** among equal-rank examples. With ranks allowed to differ, replace the last triple by a pair $a_n,b_n$, and add $|b_n\rangle\langle b_n|$ to one projection only. The same half-period protocol still attains both bounds, with dimension $2n+1$.

## 6. A sharp length for determining an entire orbit

Consider the complex amplitudes of all words, with actual time translations fixed. Suppose one realization has finite **cyclic** dimension $d$. No rank, dimension or spectral restriction is imposed on the other, beyond a unitary orbit and an invariant input (a stationary vector, after removing a common energy shift).

**Products through length $d$ suffice.** Let $k$ be the last nonzero increment. If $k=0$, the first moment is zero or one and forces a fixed ray for every outcome that occurs. Otherwise $d\ge 2k$. Products through $2k$ identify the Gram space $V_k$ and the action on $V_{k-1}$. In case $d=2k$, the last block is one-dimensional so the preceding dense-range argument determines the full action on $V_k$, even for a larger competing space. When $d\ge 2k+1$, the products through $2k+1$ identify the compression of every projection to $V_k$. That compression is a projection on the reference. There can be no leakage in the competitor, because $\|Pv\|^2=\langle v,Pv\rangle$ is already the squared norm of its component in $V_k$. Intertwining extends to every product. It also intertwines the unitary group on the reachable space since shifts translate the words and fix the input.

**Length $d$ can be necessary.** For odd $d=2n+1$ use the unequal-rank pair of section 5. For even $d=2n$ retain $n-1$ pairs and make $a_n$ a single final energy eigenvector, with energy $2n-1$ in one device and $2n$ in the other. Retain only the $n$ vectors $w_j$ in the projection. The visible lower words and the maps compressed to $V_{n-1}$ agree, so all products through $2n-1$ agree. At degree $2n$, $\langle X^{2n}\rangle=\|X^ng\|^2$ in the fair two-setting experiment differs by $4\cdot16^{-n}$. The two alternating contributions now cancel or reinforce at the last single level because the final phase is $-1$ or $+1$. Their lower components are identical. Thus (4) is also attained for even $k=2n$. For $d=1$ distinct constant binary tests need one observation.

In particular, in the unique-ground model of [RECORDS](RECORDS.md), **classical sequences through depth $d$ suffice** at aligned translations, sharpening the elementary $2d$ bound there. The lower example for complex words need not give a lower bound of $d$ on sequential depth, since an ordinary probability uses a longer product. Alternation gives lower bounds of $n+1$ for the odd-dimensional family and for the equal-rank pair at $2n+2$. The static parity examples give necessary degrees, with no claim that $d$ symmetric moments always suffice.

### Known spectrum and known rank

For two cyclic devices of common dimension $d\ge2$, with the same spectrum including multiplicities relative to the input energy, and the same measurement rank, the sharp length for complex words drops to $d-1$.

For $d=2n+1$ the common $V_n$ is the whole cyclic space by the dimension count. If $D_n$ is nonzero, the only open case has $\dim D_n=2$ and one unforced direction, resolved by the rank as in section 5. For $d=2n$ the only open case has a one-dimensional last $D_n$. Data through $2n-1$ fix the compression $A_s$ to $V_{n-1}$ and its dynamics. The remaining energy is fixed by subtracting the known multiset. At the seed the missing row $C$ obeys $C^*C=A_0-A_0^2$, so is determined up to a phase, which does not affect the dynamics of the one-dimensional last block. With $C$ fixed, idempotence forces the remaining diagonal and translation fixes every label.

For even $d\ge4$, (3) with $2n+2=d$ proves necessity. For odd $d=2n+1$ use $n$ pairs, replacing $a_n$ with $\cos\theta\,e_{2n-1}+\sin\theta\,e_{2n}$, $0<\theta<\pi/2$. Use only the $n$ projections onto $w_j$ summed together. The data through $2n-1$ are independent of $\theta$. The squared top amplitude at the fair experiment's $n$th power depends on the interference of $a_n$ with $U_\pi a_n$ and varies strictly with $\sin^2\theta$. Every level remains cyclic. In dimension two, different nontrivial overlaps already require the first moment. These claims compare a fixed time unit and origin.

## 7. Checks

[Independent arithmetic](verification/boundary.py) uses the orthogonal basis in which twice each test is integral and the half-turn is a signed permutation. At $n=1,\ldots,10$ it checks every alternating prefix, the exact last-bit gap, both parity degrees, and moments of the compressed histories. Separate complex calculations check 600 schedules at non-grid dates. These finite checks complement the proofs.

## 8. Scope and prior comparisons

There are older, general bounds on when two processes with **specified finite descriptions** are observationally equivalent. [Li and Qiu](https://arxiv.org/abs/quant-ph/0604085) give an equivalence algorithm for quantum sequential machines with a bound in terms of both dimensions. [Riechers and Elliott, Theorem 1](https://arxiv.org/pdf/2509.03004#page=5) compare models through selected histories, futures and one-symbol extensions. The word-spanning and stabilization arguments used above belong to this broader tradition. [Budroni and collaborators](https://arxiv.org/pdf/1302.6223#page=7) give the projector construction from a feasible temporal moment matrix.

The reason a smaller threshold can arise here is the orbit of a **single** seed projection. Its idempotence forces a kernel in every successive map $B_{j+1}$, and the time translates must generate the next layer from the incoming range. The claimed sharp $d$ and $d-1$ lengths are for ordered complex products under the two model classes specified in section 6. The exact worst-case **classical** depth across all cyclic dimensions is a further question. For the full adaptive upper bound (1) see [Products.boundary](ModularTime/ProductHorizon.lean). The per-branch estimate, spectra and minimality arguments above are separate analytic proofs.

