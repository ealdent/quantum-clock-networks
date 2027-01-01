# How often can a stationary reader supply the start of a write?

[Study 26](README.md) · [The memory test](Latch.md) · [Leaving stationarity](Pump.md) · [One reader at a time](../frontiers/CLOCK_PRIORITY.md)

The earlier stationary imitation used a different measurement to reveal different branches of a common channel. Ask how likely it can be to reveal an exact, prespecified starting state of a durable record. Here a whole system, **including its memory**, has the same proposed unitary step $U$ throughout. The supplied state matters. Conditional answers to isolated questions give weaker evidence.

## A finite experiment

Suppose the pure state $\psi$ is certainly blank at preparation. For $1\le k<N$ the same effect for blank has probability at most $\epsilon$ on $\psi_k=U^k\psi$. Count $N$ dates, including 0. Suppose a common unread density operator $\rho$ can supply each of these $N$ pure states with success probability at least $q$, possibly by different readings. That is,
$$\rho\ \ge\ q\,|\psi_j\rangle\langle\psi_j|,\qquad 0\le j<N.$$
This condition follows in particular if a normal state of clock and system is invariant under a product step $V\otimes U$ and conditioning on a clock effect supplies just the start with probability $q$. The reduced state commutes with $U$, so conjugate the first inequality. For finite tables the converse for the common unread state alone is the purification argument of the [earlier study](../frontiers/CLOCK_PRIORITY.md).

Then
$$
\boxed{\quad q\le \frac{1+(N-1)\epsilon}{N}.\quad} \tag{1}
$$
No clock dimension enters. When each later test is perfect, an exact start with probability at least 10% rules out eleven dates in this comparison class. This does not exclude a source that **acts** on the material, changes the unread state, or uses an interacting clock instead of the product step.

### Proof and exact finite optimization

For any measurement $\{B_j\}$ for guessing $j$, with effects summing to at most identity,
$q\sum_j\langle B_j\rangle_{\psi_j}\le\sum_j \mathrm{Tr}(\rho B_j)\le1$. In fact the best possible probability $q$ with a freely chosen common unread state is precisely $1/(N P_{\rm guess})$, with equal priors. Compress to the finite span. The discrimination dual minimizes $\mathrm{Tr}X$ subject to $X\ge|\psi_j\rangle\langle\psi_j|$ for each $j$. Divide the minimizer by its trace to obtain the state, or use $X=\rho/q$ in the other direction. Strict feasibility follows from $X=2I$ and uniform effects. This is an application of the [discrimination and steering duality](https://arxiv.org/pdf/1210.3125#page=4). The optimum under an extra requirement of invariance need not coincide for a finite noncyclic list.

Write $\sigma=N^{-1}\sum_j |\psi_j\rangle\langle\psi_j|$ and take $B_j$ to be the rank-one effects of $\sigma^{-1/2}\psi_j/\sqrt N$ on its support. They sum to the support projection. The square roots of their correct probabilities sum to $\sqrt N\,\mathrm{Tr}\sqrt\sigma$. Cauchy–Schwarz gives
$$
q\le \frac{1}{(\mathrm{Tr}\sqrt\sigma)^2}
\le \mathrm{Tr}\,\sigma^2
=\frac{1}{N^2}\sum_{i,j}|\langle\psi_i,\psi_j\rangle|^2
\le\frac{1+(N-1)\epsilon}{N}.
$$
For the middle inequality let $t_j$ be the positive square roots of the eigenvalues, $r=1/\sum_j t_j$. The exact difference is $\sum_j(t_j-r)^2t_j(t_j+2r)$. For the last inequality the positive contraction for blank fixes $\psi$. Cauchy–Schwarz gives $|\langle\psi,U^k\psi\rangle|^2\le\epsilon$ at every tested delay, hence the off-diagonal bound by unitarity. A seed mixed across distinct vectors is not covered by this particular rank-one calculation.

### Equality and finite lookalikes

Equality forces $\sigma$ maximally mixed on its span and all distinct squared overlaps equal to $\epsilon$. Conversely these two conditions suffice for equality with the unread state $\sigma$. For a consecutive orbit the span is invariant if $U^N\psi$ and $\psi$ are equal up to phase. If there is any dependence among the $N$ vectors then the first dependence already gives an invariant span, and $U\sigma U^*=\sigma$ forces this phase return by subtracting the telescoping sums. For $N$ independent vectors the equal-spectrum condition forces orthogonality, but it does **not** force a reset at $N$ unless the common state attaining the bound is also required invariant. In that case the $N$ diagonal weights of $\rho$ must all be $1/N$, so positivity of $\rho-q|\psi_j\rangle\langle\psi_j|$ forces $\rho=\sigma$.

For an orbit with a phase return rephase the step to make $U^N\psi=\psi$. On its cyclic span each eigenspace contributes one line. The frequencies are a subset $S$ of the $N$ roots with equal weights $1/m$, $m=|S|$. Squared overlaps are the discrete Fourier transform of the ordered difference counts of $S$, divided by $m^2$. They are constant off zero exactly when each nonzero residue occurs equally often as an ordered difference. This is the familiar harmonic equiangular tight frame condition. See [Harmonic equiangular tight frames comprised of regular simplices](https://arxiv.org/abs/1903.09177) for related harmonic constructions. The role here is to classify the stationary comparisons saturating (1). For example $N=7$, $S=\{0,1,3\}$ gives $q=1/3$ and $\epsilon=2/9$. Take the blank effect to be the initial ray. An invariant purification entangles the distinct frequencies uniformly with their conjugate clock modes and the conjugate starting ray on the clock prepares the start. The full $N$-cycle gives $q=1/N,\epsilon=0$. No claim of sharpness for each arbitrary $(N,\epsilon)$ is needed.

## No positive-probability seed for indefinite use

For the product-step hypothesis and a normal state, the conclusion is stronger than the limit of (1). Every nonzero eigenspace of the trace-class $\rho$ is finite dimensional and invariant under $U$. Its support therefore lies entirely in the pure point subspace of $U$. A prepared vector of nonzero probability lies in that support. A unitary orbit in the pure point subspace returns arbitrarily close to its initial vector at arbitrarily late integer steps. First approximate by finitely many eigenvectors. For the finitely many phases, differences of arbitrarily separated members of a convergent subsequence of phase tuples approach the identity. The tail approximation is uniform in the step.

Thus **any uniform $\epsilon<1$ is impossible forever**, for every $q>0$. The same recurrence holds in trace norm for a mixed conditional state by finite-rank approximation. This uses a fixed material effect and the unperturbed closed-system orbit. One cannot apply it to a sequence of interventions simply by ignoring the interventions. It does not assume a finite clock, nor does it address distributions of sharp labels of zero individual probability or generalized nonnormal states.

If the **same** normal unread state dominates $q|\psi_j\rangle\langle\psi_j|$ for all dates, the infinite obstruction also holds without an independent step on the reader. For a finite-rank spectral cutoff $P$ of $\rho$,
$$\sup_j\|(I-P)\psi_j\|^2\le\mathrm{Tr}((I-P)\rho)/q.$$
The orbit is totally bounded since the tail goes to zero uniformly. Differences between arbitrarily separated dates in a convergent subsequence give returns to the initial vector. The single-seed experiment needs an extra premise, such as product invariance, to supply all the inequalities.

[LatchArchive](formal/LatchArchive.lean) checks the unread inequality, the square-root measurement reduction from the sum rule, purity gap, equality of the nonzero weights and overlap counting. [latch.py](checks/latch.py) checks all 2,035 nonempty frequency subsets for sizes 2 through 10. Exactly 143 attain the bound. The discrimination duality, operator realization, Fourier classification and trace-class recurrence are written arguments.
