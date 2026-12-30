# How many dates can a state distinguish at its own modular rate?

**A sharper question than whether the state defines a flow** is how well a receiver could tell its readings apart. Suppose the average of the readings fixes the generator itself. On an inclusive, equally spaced grid of $n\ge2$ dates in a modular interval of duration $s>0$, the best possible single-trial success probability in this model is
$$
 \boxed{\quad P_n(s)=\frac{(\sum_{j=0}^{n-1}e^{-jg})^2}{n\sum_{j=0}^{n-1}e^{-2jg}}
 =\frac{\coth(g/2)\tanh(ng/2)}{n},
 \qquad g=\frac{\pi(n-1)}{ns}.\quad}
$$
This optimizes over the state, its finite dimension, hidden mixtures of signals and every measurement of the received system. There is no velocity or energy budget in this result. A single geometric spectrum attains the maximum. Exact calibration on **two different grids** can change the prediction to chance, even with a free choice of spectrum. See [changing the date law](GRIDS.md).

For a duration of one, two dates give $0.69927$ success. At fixed duration, arbitrarily dense sampling gives $nP_n(s)\longrightarrow\coth(\pi/(2s))$. The ratio to random guessing remains bounded even with growing dimension. It approaches one for short durations. A limit on that ratio does not by itself give a limit on Shannon or Holevo information. We derive the latter separately below.

## The extra physical assumption

On the support of a finite reference state $\sigma$ write $K=-\log\sigma$. The modular evolution of a signal in the state convention used here is
$$
 R_t=\sigma^{it}R\sigma^{-it}=e^{-itK}R e^{itK}.
$$
We ask about the special case where $\sigma$ is the **unconditional mean of the actual signals**. In the grid model $d=s/(n-1)$, $R\ge0$, $\operatorname{Tr}R=1$ and
$$
 U=e^{-idK},\qquad R_{td}=U^t R U^{-t},\qquad
 \frac1n\sum_{t=0}^{n-1}R_{td}=\sigma.
 \tag{1}
$$
A reader receives one system, has no date label or extra correlated register and can use any POVM $E_0,\ldots,E_{n-1}$. All attempts count. Its score is $\sum_t \operatorname{Tr}(R_{td}E_t)/n$. The signal $R$ need not be $\sigma$, which would make it constant. Zero eigenvalues of the mean may be dropped since positivity forces every constituent onto its support.

* [Connes and Rovelli](https://arxiv.org/pdf/gr-qc/9406019#page=3) motivate modular flow as a physical time and explain the proportionality to Hamiltonian time in equilibrium. With $\sigma\propto e^{-\beta H}$, a modular duration $s$ corresponds to $\hbar\beta s$ in lab units. A finite state alone does not give seconds.
* [Menicucci, Olson and Milburn](https://arxiv.org/pdf/1108.0883#page=3) explicitly allow preparation of a distinct probe after identifying the reference. [Cadoni, Sanna and Tuveri, sections II–III](https://arxiv.org/pdf/2612.36988v1#page=2) bound the motion of a probe under the reference generator. [Van Neerven and Portal](https://arxiv.org/abs/2306.13774) study thermal time observables. The equality of the mean in (1) is an additional restriction with independent experimental content.
* [HJW steering](https://arxiv.org/pdf/quant-ph/0310001#page=4) gives a stationary realization. If $\sigma$ has eigenvalues $p_i$, the state $\sum_i\sqrt{p_i}|i\rangle|i\rangle$ is annihilated by $K\otimes I-I\otimes K^T$. Measure the second half with effects $(\sigma^{-1/2}R_{td}\sigma^{-1/2})^T/n$. They sum to the identity by (1), and prepare $R_{td}$ with probability $1/n$. The receiver still has to guess the outcome. A phase-sensitive operation is allowed on each side. If the reader must commute with $K$, all the probabilities are date-independent. The purification does not establish a sequence of events, the source of a phase reference or a preferred arrow.

This is a test of a proposed way to obtain different readings from one stationary source. It presupposes the group law, the observable algebra, the sampling rule and a measurement protocol. A violation would reject this combination. It would leave the broader thermal time hypothesis open. See also [the fair binary question with a length budget](ARROWS.md#a-limit-when-the-average-signal-sets-the-clock-rate).

## 1. Solve the problem for each fixed spectrum

In the eigenbasis of $\sigma$ put $z_i=p_i^{id}$. A geometric sum in (1) gives the rule
$$
 R_{ij}\ne0,\ i\ne j\quad\Longrightarrow\quad
 z_i^n=z_j^n,\qquad z_i\ne z_j.
 \tag{2}
$$
All such pairs are allowed by the averaging condition, subject to positivity. Diagonal entries of $R$ equal $p_i$. In particular a generic spectrum with no resonant pair is useless under exact calibration. Equal eigenvalues cannot create a nonconstant reading.

Group equal values of $z^n$ into sectors $b$. In each sector group the eigenvalues by the one-step phase $r$ and sort their square roots in decreasing order within each phase. Call the entry of rank $i$ in this list $a_{bri}$. Pad empty entries with zero. There are at most $n$ phases per sector. The following formula works for a general unitary step commuting with the prescribed mean as well. In that case use its eigenphases in a simultaneous eigenbasis.

$$
 \boxed{\quad \max_{R,E} P(R,E\mid \sigma,U)
       =\frac1n\sum_b\sum_i\left(\sum_r a_{bri}\right)^2 .\quad}
 \tag{3}
$$
For instance two phases with populations $(0.4,0.3)$ and $(0.2,0.1)$ contribute $(\sqrt{0.4}+\sqrt{0.2})^2+(\sqrt{0.3}+\sqrt{0.1})^2$ to $nP$. Using all cross pairs without the rank constraint would overestimate the result. This illustration uses a general commuting step.

**Proof.** All signals are block diagonal across sectors. Compressing each effect to each sector preserves positivity, normalization and the score. Conversely the sector readers combine by direct sum. Padding phases to the $n$ possible roots and adding zero mass cannot change the optimum. A physical reader can be extended arbitrarily on the empty subspace and compressed back.

In one sector write $A=\operatorname{diag}(a_{ri})$. The possible seeds are exactly $R=AXA$ where $X\ge0$ and every diagonal phase block $X_{rr}=I$. Divide by the positive entries of $A$ on their support and add identity on empty coordinates. Equation (2) gives the diagonal block condition. Positivity makes empty rows and columns zero. Conversely the geometric sum verifies (1).

For any reader set $Y=\sum_t U^{-t}E_t U^t$. This matrix is positive and has the same identity diagonal blocks. Conversely any such $Y$ comes from the covariant reader $E_t=U^tYU^{-t}/n$. Its sum is the identity by (2). The contribution to $nP$ is $\operatorname{Tr}(AXAY)$.

For each ordered pair of phases $r,s$, both cross blocks of $X,Y$ are contractions. In Gram form their entries are inner products between two orthonormal families. Thus the nonnegative matrix
$$
 B_{ij}=|X_{ri,sj}|\,|Y_{sj,ri}|
$$
has row and column sums at most one by Cauchy–Schwarz. Every $k$ by $\ell$ prefix has mass at most $\min(k,\ell)$. Write each sorted list as a nonnegative combination of prefixes. This bounds its cross contribution by $\sum_i a_{ri}a_{si}$. The choice $X_{ri,sj}=Y_{ri,sj}=\delta_{ij}$ attains all these inequalities at once. Summing gives (3). The attaining seed is a mixture of pure signals with orthogonal rank flags already inside the system.

**What was already known?** For one copy of each character this reduces to the pure geometrically uniform state formula, including the optimal Fourier measurement. See [Zhou, Chessa, Chitambar and Leditzky, Lemma 14 and Proposition 15](https://arxiv.org/pdf/2501.12376#page=13) and [Chiribella et al.](https://arxiv.org/abs/quant-ph/0403083). General covariant discrimination and robustness of asymmetry for a *given* seed are established [by Piani et al., Theorem 3 and Corollary 1](https://arxiv.org/pdf/1601.03782#page=7). The candidate extension here optimizes **also** over every mixed seed with the specified average, including unequal multiplicities. It then makes that average determine the step.


## 2. Force the step to come from the mean

Fix one rank in one sector. Reorder its $n$ entries by *size*, writing the resulting column as $x_0\ge\cdots\ge x_{n-1}$. Distinct occupied phases in the same sector have
$$
 nd\,(\log p-\log p')\in2\pi\mathbb Z\setminus\{0\}.
$$
Thus $x_{j+1}\le e^{-g}x_j$. Put $v_j=e^{-jg}$. The two lists $v_j$ and $x_j/v_j$ decrease together. Summing $(v_i-v_j)(x_iv_j-x_jv_i)\ge0$ over pairs gives
$$
 \left(\sum x_j\right)\|v\|_2^2\le
 \left(\sum v_j\right)\langle x,v\rangle .
$$
Project onto the line spanned by $v$, square the bound and sum (3) over columns. The total squared column norm is one. In particular
$$
 P(R,E)\ \le\ P_n(s)\left(1-\sum_{\text{columns }x}\min_c\|x-cv\|_2^2\right).
 \tag{4}
$$
Equality with the universal optimum requires every nonempty column to be a complete geometric progression. Up to a permutation the eigenvalue multiset of $\sigma$ must then factor into the normalized $v_j^2$ times auxiliary probabilities. This is a statement about a spectrum. It does not identify a physical tensor split. If $P$ reaches a fraction $1-\eta$ of the optimum the sum of the squared residuals is at most $\eta$.

For attainment take a single column, $p_j=v_j^2/\sum_kv_k^2$ and $|\psi\rangle=\sum_j\sqrt{p_j}|j\rangle$. The phases of $U$ are an $n$th-root progression up to one global phase. The state $R=|\psi\rangle\langle\psi|$ averages to $\sigma$ and the Fourier basis attains (3). A label reversal only changes the orientation of the Fourier basis. Conversely a spectrum with the indicated factorization attains the value by using this construction in each orthogonal auxiliary block.

## 3. The same seeds maximize Holevo information

Here are two written extensions. Let $H$ denote Shannon entropy in nats and $S$ von Neumann entropy. The information score is $\chi=S(\sigma)-S(R)$.

**A fixed grid.** Put $w_{bi}=\sum_r a_{bri}^2$. Then
$$
 \max_R\chi=H(p)-H(w)
 =\sum_{b,i:w_{bi}>0} w_{bi}\,
 H\!\left((a_{bri}^2/w_{bi})_r\right)
 \ \le\ H\!\left((v_j^2/\|v\|_2^2)_j\right).
 \tag{5}
$$
The inequality uses the modular assumption. The first equality also applies to a general commuting step.

To verify the equality, factor a sector of $R$ as a Gram matrix of vectors $a_{ri}u_{ri}$, with $\{u_{ri}\}_i$ orthonormal within each phase on occupied coordinates. Its nonzero eigenvalues coincide with those of $\sum_{ri} a_{ri}^2 |u_{ri}\rangle\langle u_{ri}|$. For each rank-$k$ projector the trace contribution of phase $r$ is at most the sum of its $k$ largest populations. Hence the sorted column masses majorize the sector eigenvalues. The rank-matching construction realizes these masses as eigenvalues. Entropy is minimized there. Summing the sectors and using the entropy chain rule proves the equality. For the inequality the ratios $x_j^2/v_j^2$ are decreasing, so every normalized prefix is at least that of the normalized geometric distribution. Apply entropy monotonicity under majorization. The single-column construction again gives equality. The two scores need different arguments although they have the same optimal preparation.

**Arbitrary dates.** For any probability law on $[0,s]$ with exact modular mean,
$$
 \chi\le-\log(1-q)-\frac{q}{1-q}\log q,\qquad q=e^{-\pi/s}.
 \tag{6}
$$
This dimension-free estimate is an upper bound whose sharpness is open here.

Write $E_i=-\log p_i$ in increasing order and use a Gram representation $\sqrt{p_i}u_i$ for $R$. Two distinct indices with $|E_i-E_j|<\pi/s$ have orthogonal $u_i,u_j$. Indeed their phase arc is shorter than a semicircle, so its average cannot vanish. A repeated eigenvalue obeys the same orthogonality condition.

Partition the ordered list greedily. Assign each item to the first row whose last energy is at least $\pi/s$ below it, opening a new row if necessary. The row weights majorize the eigenvalues of $R$. To see this, fix any rank-$k$ projector $P$ on the Gram space. Put $f_i=\|Pu_i\|^2$. Then $f_i\le1$ and on any sublist of energy diameter strictly below $\pi/s$ their sum is at most $k$. For every prefix the first $k$ greedy rows contain at least as many items as the fractional count $\sum f_i$ on that prefix. Prove this by induction. If the new item goes in one of those rows, the count grows by one. Otherwise each of the $k$ rows has an item in the active window $(E_i-\pi/s,E_i]$ preceding the new item. Use the induction hypothesis on the prefix before the window and the fractional constraint on the window. Since $p_i$ decrease, partial summation gives the same comparison for weights. Taking $P$ on the top $k$ eigenvectors proves the majorization, even if the rows are subsequently sorted by weight.

Consequently $\chi$ is at most the weighted average of the entropies inside rows. In each normalized row the successive populations have ratio at most $q$. The tail from index $m$ is at most $q^m$, by comparison term by term with the whole row. The mean index is at most $q/(1-q)$. Nonnegativity of relative entropy against $(1-q)q^j$ gives (6).

## 4. If the mean is only approximate

Exact equality in (1) is a strong idealization. For a **fixed spectrum** the score under exact calibration can jump as the spectrum is detuned. For example, change the log ratio of the optimal two levels by an arbitrarily small nonzero amount. The only allowed seed at an off-resonant gap is diagonal. Yet the original pure signal still has small mean error and nearly the same score. A tolerance statement should specify whether it concerns this fixed spectrum or the free-spectrum ceiling.

Here is a written robustness estimate for the latter. Let $D(A,B)=\|A-B\|_1/2$. Suppose the mean in (1) is within $\epsilon$ of $\sigma$ and $U$ is still defined by $\sigma$ on its finite support. For an integer $m\ge4$, write
$$
 b_\ell=\frac1m\left(\frac{\sin(\pi\ell/m)}{\pi\ell/m}\right)^2,\qquad
 B_m(\epsilon)=\sum_{\ell\in\mathbb Z} b_\ell\min(1,2n\epsilon|\ell|),
$$
using the continuous value at zero. Define $F_n(g)=(\sum e^{-jg})^2/(n\sum e^{-2jg})$ over $0\le j<n$. Then every measurement satisfies
$$
 P\le F_n((1-1/m)g)+B_m(\epsilon)+\frac{\pi}{2m}
       +\sqrt{\frac{2\epsilon}{1-\pi/m}}.
 \tag{7}
$$
The bound may be clipped at one. For fixed $n,s$ take $\epsilon\downarrow0$ first, then $m\to\infty$. Thus the optimal score with small mean error converges uniformly in dimension to the calibrated ceiling, even when the spectrum is chosen anew at every tolerance.

**Proof.** With $V=U^n$, subtract the mean and its translate by $U$ to obtain $D(VRV^\dagger,R)\le2n\epsilon$. Bin the phases of $V$ into $m$ equal arcs with a uniformly random offset, and remove the off-block terms of $R$. Averaging this pinching multiplies each entry by $\max(1-m|\theta|/(2\pi),0)$ for principal phase difference $\theta$. Its Fourier coefficients are the $b_\ell$ above, nonnegative and summing to one by the absolutely convergent Fourier series at zero. This averaged channel is the mixture of conjugations by $V^\ell$ with these weights. The triangle inequality and iteration bound its effect on any fixed success score by $B_m$. Choose an offset attaining at least the average pinched score.

Within each coarse bin assign the phases of $U$ to the nearest of the $n$ roots of its center. This gives fine blocks. Round the phases to these roots, giving $U'$. Each phase moves by at most $\pi/(mn)$. Replacing $U^t$ by $U'^t$ changes trace distance of an evolved state by at most $t\pi/(mn)$, so the average cost is below $\pi/(2m)$.

Write $\mathcal D$ for fine pinching and $X=\mathcal D(R)-\sigma$. The average over $U$ of $X$ has trace norm at most $2\epsilon$ by contractivity. On each fine block $U'^t$ is scalar and $\|U^t-U'^t\|_\infty\le t\pi/(mn)$. Thus averaging changes $X$ by at most $(\pi/m)\|X\|_1$. It follows that $D(\mathcal D(R),\sigma)\le\epsilon/(1-\pi/m)$.

A state with this small a fine-block error admits a repair. Purify the coarse-pinched state, split the vector into its fine-block components and attach orthogonal block flags. This purifies $\mathcal D(R)$. In each block choose a purification of the corresponding block of $\sigma$ attaining the root fidelity with that component, with a common enlarged auxiliary space and phases chosen positive. Their overlap sums to the root fidelity of the two block diagonals. Remove the flags. Orthogonal system blocks preserve that overlap, while fine pinching the new system state gives $\sigma$. Partial trace followed by coarse pinching still has that property, and costs at most $\sqrt{2\epsilon/(1-\pi/m)}$ in trace distance by the purification distance formula and the fidelity lower bound $1-D$. This construction covers blocks of zero mass on either side.

The repaired state now obeys (1) for $U'$ since coarse coherences have been removed. Distinct fine blocks in one coarse bin had original phases separated by at least $2\pi(1-1/m)/n$ around the circle. Hence their positive square-root populations obey the spacing used in (4) with $g$ replaced by $(1-1/m)g$. This last argument uses the original log probabilities, without treating $U'$ as exactly modular. Apply (3) and (4), and add the losses to obtain (7).

## Verification boundary

The [Lean entry point](ModularTime/Decision.lean) proves the optimum over positive matrices and POVMs in a sorted, padded sector, the upper bound on their finite sum, the geometric construction and the equality condition. [Trial](ModularTime/Trial.lean) explicitly connects this to the Born trace. [Phases](ModularTime/Phases.lean) proves the cancellation criterion and [Temperature](ModularTime/Temperature.lean) the log spacing. [Ceiling](ModularTime/Ceiling.lean) proves the squared residual estimate. Reindexing arbitrary matrices into sectors and interpreting the remote preparation are written steps. The additional entropy, detuning and repair arguments in sections 3–4 are written proofs, open to independent checking. See the [verification map](VERIFICATION.md) and [search record](CONSENSUS.md).

