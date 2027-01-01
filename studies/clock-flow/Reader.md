# Can reading the clock actually start the writer?

[Study 26](README.md) · [What powers the reader?](Supply.md) · [Warm-up with one memory](Latch.md) · [Stationary comparison](Pump.md) · [Finite device](checks/readers.py)

**Yes for an active clock instrument in a specified quantum model. No for a positive-probability Lüders outcome producing an exact permanent change from an initially certain blank under the same closed law.** The two readers can have the same reported effect, the same immediate repeatability, the same post-read clock state and the same state on everything outside the clock. A relative phase in their joint state decides the outcome. This extends the [original clock-record question](../frontiers/CLOCK_PRIORITY.md) to an explicit use of the memory.

The test needs a stationary preparation, one intervention and a way to compare proposals for later readings. It does **not** need independent clock and material dynamics. The law can couple them arbitrarily. It must stay fixed. A mathematical unitary step is supplied. There is no deduction here of why a transition occurs in the first place.

## 1. A limit for every fixed device

Let the normal state $\rho$ of the whole device be invariant under $U$. Include all relevant internal degrees of freedom. A binary effect $M$ for “blank” has initial probability one. The clock intervention has a reported branch with Kraus operators $K_i$ and probability $q=\sum_i\operatorname{Tr}(\rho K_i^*K_i)>0$. Let $b_n$ be the blank probability conditional on this branch, after $n$ further applications of the **original** $U$. Then for every $n$,
$$
\boxed{\quad b_n\ \ge\ c,\qquad
c=\frac{\sum_i|\operatorname{Tr}(\rho K_i)|^2}{q}.\quad} \tag{1}
$$
If $\rho$ is invariant under a whole group, (1) holds at every real displacement. The numerator is the branch version of [Schumacher's entanglement fidelity](https://arxiv.org/abs/quant-ph/9604023).

To prove it, purify $\rho$ by vectorizing $\sqrt\rho$. The unitary $U\otimes\bar U$ fixes this unit vector $\Omega$ because $U$ commutes with $\rho$. Extend the operators by identity on the purifying space. Since $M$ was certain, $\sqrt M\Omega=\Omega$. For each unnormalized vector $z_i=K_i\Omega$,
$$
|\operatorname{Tr}(\rho K_i)|
=|\langle\Omega,(U\otimes\bar U)^n z_i\rangle|
\le \|\sqrt M (U\otimes\bar U)^n z_i\|.
$$
Square, sum and divide by $q$. The unitary on the reference does not affect a device probability. This proof allows mixed initial states, arbitrary degeneracies, and an arbitrary retained or discarded Kraus label. If there are multiple Kraus operators we trace out that label or let the subsequent law act identically on its sectors. A controller which uses it inside the device must be included in the initial state and fixed dynamics.

Consequences include the following.

* For a Lüders operation $K=\sqrt B$, $0\le B\le I$, we have $\operatorname{Tr}\rho\sqrt B\ge\operatorname{Tr}\rho B=q$, so **$b_n\ge q$ at every step**. No slow clock, large laboratory, change of spectrum or interaction inside $U$ removes this bound. For a projective branch the right side of (1) equals $q$ exactly.
* A single certain departure from blank forces $\operatorname{Tr}\rho K_i=0$ on every Kraus component. This is necessary. It is insufficient for an arbitrary device. Identity dynamics, for instance, cannot convert a changed phase on a separate clock into a remote write.
* If the outcome is an exact positive-probability start of a [permanent write](Latch.md), its support is orthogonal to the **whole pure point subspace** of $U$. Indeed for an eigenvector $w$, all overlaps with a shifted seed have the same magnitude. Bessel's inequality on the orthogonal orbit forces that magnitude to vanish. A stationary normal state has purely point-supported range by the [finite-rank argument](Archive.md). Hence every successful branch has left that recurrent part entirely. The unread state must put at least $q$ weight outside it. Any operation taking the initial state to another invariant normal state when unread is excluded. This statement does not require the initial memory to be certain if the conditional seed is certainly blank.

A quantitative check if the assumptions are imperfect is useful. In the pure derivation let $\|U^n\Omega-e^{i\theta}\Omega\|\le\eta_n$ on the purifying extension, and let the initial blank probability be $1-\beta$. Apply Cauchy–Schwarz to the two effects $M,I-M$ and then the triangle inequality over the Kraus labels. This gives
$$\sqrt c\le \eta_n+\sqrt{(1-\beta)b_n}+\sqrt{\beta(1-b_n)}
\le \eta_n+\sqrt{b_n}+\sqrt\beta.$$
This bound uses closeness over the full tested displacement. An error at one step alone need not remain small indefinitely.

## 2. One fixed device attaining (1)

Make the initial state pure on a finite clock $C$ and partner $R$, say $|\omega\rangle$. Attach the blank writer of [Latch](Latch.md) at position zero, with ready vector $\xi$. Use the static Hamiltonian
$$
K=(I-|\omega\rangle\langle\omega|)_{CR}\otimes H_{\rm write}.
$$
Use a data bit 1 in the writer, so that its first controlled flip sets the first memory, the second sets a copy, and the third uses the copy to light a lamp. $H_{\rm write}$ can be zero on unused sectors. The initial state $|\omega\rangle\otimes\xi$ has energy zero. The clock may interact with the rest only through the displayed conditional coupling after the intervention. There are no later settings or required readings.

For any clock-only instrument decompose each unnormalized vector $(K_i\otimes I_R)|\omega\rangle$ into its projection on $\omega$ and an orthogonal remainder. At every positive integer tick the former is idle and blank, the latter written. Their norms give **exactly** $b_n=c$ simultaneously for all these instruments. At and beyond tick three the joint probability of two written copies and a lit lamp is $1-c$. The writer is inaccessible to the clock operation at the instant of reading. All subsequent changes follow from one fixed law. If one wants arbitrary accuracy between ticks as well, use the [majority writer](LatchNoise.md) in the active block for a single flag.

For $c=0$ the conditional mean energy is exactly $\pi\hbar/T$ above the ground, saturating the necessary cost of an exact permanent write. More generally this realization spends $(1-c)\pi\hbar/T$ in the conditional state. A clock measurement here can supply energy or coherence. Any device realizing it with an exact conservation rule must account for those resources. The coupling checks a generally nonlocal projector on $CR$ and the infinite clock has long-range matrix elements. This is an existence model.

## 3. Hold both local states fixed

Here is a sharp comparison. Let $P$ be a clock projection commuting with the initial clock density matrix, and $q>0$ its probability. Require the reported operation to have effect $P$ and the same **conditional clock marginal** as the Lüders reader. The entire complement of the clock automatically has the same immediate conditional state by locality and the common effect. Let $p$ be the largest eigenvalue of the normalized clock density in this outcome.

Then for any such instrument the following bound holds under the hypotheses of §1, and §2 achieves it for a suitable phase-only reader on the finite clock,
$$
\boxed{\quad b_n\ \ge\ q\,\max(0,2p-1)^2.\quad} \tag{2}
$$
The maximum is over the **one largest probability** in that reported sector. At rank one the positive branch is as good as any allowed operation. At $p\le1/2$ the same marginal constraints permit exact initiation. They leave freedom to alter correlations.

For the proof take the conditional Lüders purification $\omega_P=\sum_j\sqrt{p_j}|jj\rangle$ in its Schmidt bases, with $p_1=p$. A commutation assumption on $P$ ensures the vectors on the other side for the selected sector are orthogonal to those for the rejected sector. Each $K_i$ kills the rejected sector, and the conditional clock marginal restricts the output to the selected support. Write $\sigma$ for the postselected joint state on clock and purifying partner. Its two marginals are the Schmidt weights and
$$
c=q\langle\omega_P,\sigma\omega_P\rangle .
$$
For example, this follows by writing each conditional pure branch as $K_i\omega_P$ and projecting onto $\omega_P$. Purify $\sigma$ as $\sum_{jk}|jk\rangle v_{jk}$ with auxiliary vectors $v_{jk}$. Put $w=\|v_{11}\|^2$. The mass in the remaining row and column implies $w\ge2p-1$ and $\sum_{j,k>1}\|v_{jk}\|^2=1-2p+w$. Hence the square root of the last overlap is at least
$$
\left\|\sqrt p\,v_{11}\right\|-
\left\|\sum_{j>1}\sqrt{p_j}\,v_{jj}\right\|
\ge \sqrt{pw}-\sqrt{(1-p)(1-2p+w)} .
$$
If $p>1/2$, the difference is at least $2p-1$. Multiply by the sum of the radicals and use the arithmetic–geometric mean bound on each radical. The difference of squares is $(2p-1)(1+w-p)$ and the sum is at most $1+w-p$. This proves (2) even with a noisy implementation having several Kraus operators.

For attainment apply phases to the selected Schmidt vectors. This leaves each marginal unchanged and gives amplitude $\sum p_j e^{i\theta_j}$. If $p\ge1/2$ assign the largest weight the sign opposite all others. Otherwise the other weights can give a resultant of length $p$. Starting from zero, give each subsequent weight the sign opposing the running sum. Its magnitude stays at most $p$. Rotate all negative signs continuously back to positive. The resultant length reaches $1-p\ge p$, so at an intermediate angle it equals $p$. Place the largest vector opposite it. The phase cancellation technique also occurs in [deterministic dense coding](https://arxiv.org/abs/quant-ph/0403189). The lower bound here includes nonunitary operations and a fixed later memory.

## 4. A numerical prediction with two identical local reports

Use two qutrits in
$$|\omega\rangle=(|00\rangle+|11\rangle)/2+|22\rangle/\sqrt2.$$
Ask whether the first qutrit is in levels 0 or 1. Leave the rejected branch untouched. On success use either $P=\mathrm{diag}(1,1,0)$ or $Z_P=\mathrm{diag}(1,-1,0)$. Each succeeds with probability $1/2$, repeats the same reported outcome with certainty immediately, and gives the same local density $\mathrm{diag}(1/2,1/2,0)$ on each qutrit. All other systems remain blank. Only the joint phase differs.

| Successful reader | Blank at each later tick | Both memories set and lamp lit from tick 3 |
| --- | --- | --- |
| $P$ | $1/2$ | $1/2$ |
| $Z_P$ | $0$ | $1$ |

The predictions are conditional on success. A joint phase probe could distinguish the immediate states. A local observer with access to only one side cannot. No external planner must choose the times at which the copies or the lamp are written. The reader intervention itself is still supplied, and the law uses an underlying clock. The example demonstrates the activation of a clock by a physical operation. It does not make the existence of time depend on an acquisition of knowledge.

**Decisive control.** Apply $\mathrm{diag}(1,1,-1)$ to the first qutrit with no outcome at all. Its expectation in the initial pair is $1/4+1/4-1/2=0$. Neither local marginal changes, yet the writer starts with certainty. Thus an acquired label is unnecessary here. The phase change is sufficient. The successful $P$ and $Z_P$ branches inject different conditional mean energies, respectively $\pi\hbar/(2T)$ and $\pi\hbar/T$. The no-report control matches the latter. This isolates an important confound in attributing the effect to reading a clock. [Including the apparatus](Supply.md) accounts for the timing resource.

[ReaderKick](formal/ReaderKick.lean) proves (1) in the invariant vector representation and the Lüders bound given the scalar inequality. [SameMarginals](formal/SameMarginals.lean) checks the joint mass and norm inequalities for (2). [PhaseCancel](formal/PhaseCancel.lean) constructs cancelling phases for arbitrary finite balanced weights. [ActiveReader](formal/ActiveReader.lean) proves the projection split and conditional score. Purification, the spectral interpretation and the tensor-product realization use the written reductions above. [readers.py](checks/readers.py) diagonalizes a 126-dimensional approximation with a forced reset at seven ticks, checks both readers and the phase-only control on every tested date and compares phase optima with noisy examples.
