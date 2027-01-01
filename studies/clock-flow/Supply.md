# Does the apparatus have to bring its own clock?

[Study 26](README.md) · [Active reader](Reader.md) · [One-bit theorem](Latch.md) · [Allow errors](DateGuess.md) · [What can be returned?](#returning-the-apparatus-on-success)

The phase-changing reader activated a writer. Where did the ability to start it come from? Add the apparatus, and require the operation to work without favoring one time of use. An exact start then forces an experimentally meaningful timing capability in the input. One can also quantify the price of returning that input for another attempt.

**Result.** If a time-translation covariant branch can supply a blank system destined for an exact permanent write with probability $q$, the original supply, before acting, allows an unambiguous test of **every integer delay** at the same probability. Unambiguous means every conclusive answer is right and an inconclusive outcome is allowed. At $q=1$ the original supply already contains perfectly distinguishable ticks. No state with only discrete spectral support suffices for any positive $q$. A fuel source in a stationary state cannot change this conclusion.

This is a conditional impossibility theorem about making usable timing information from a symmetric input. Covariance presupposes a rule for comparing two times of use. It does not prove such a rule fundamental. The framework builds on [Janzing and Beth's comparison of clocks](https://arxiv.org/abs/quant-ph/0112138), [Gour and Spekkens on reference-frame transformations](https://arxiv.org/abs/0711.0043) and [Marvian and Spekkens on pure-state asymmetry](https://arxiv.org/abs/1104.0018).

## Read the test backwards

Let $S$ be the supply step and $U$ the device step. Absorb all **fixed stationary** ancillas into a normal completely positive trace-nonincreasing map $\mathcal E$ from supply to device. Assume
$$\mathcal E(S\sigma S^*)=U\mathcal E(\sigma)U^*.$$
A conserving joint unitary, stationary extra inputs, a success flag commuting with the free law and discarding the unused systems imply this by commuting the joint step through the experiment. Energy conservation by itself does not make a nonconserving readout free. We do not assume that the steps can be implemented by the preparer.

On the supplied state $\sigma$ let $\mathcal E(\sigma)=q\rho_0$, where $\rho_0$ passes the [exact bit test](Latch.md). Let $P_j$ project on the support of $U^j\rho_0 U^{-j}$. Those projections are mutually orthogonal. Then
$$
D_j=\mathcal E^*(P_j),\qquad
\sum_j D_j\le I,\qquad
\operatorname{Tr}(D_j S^k\sigma S^{-k})=q\,\mathbf1_{j=k}.
$$
This proves the result including mixed states. Conversely, for a **discrete** covariant unambiguous test, reprepare the output $\rho_j$ on result $j$, fail otherwise. This is a covariant subchannel. If the given test has uniform success but lacks covariance, average its translates on $[-m,m]$, shifting the outcome labels along with the system. In a separable representation take a diagonal ultraweakly convergent subsequence of the individual effects. All finite sums remain bounded by identity, normal state expectations are preserved, and the endpoint discrepancy vanishes. The limit gives a covariant test. This converse does not enforce continuous covariance, independently realizable local couplings or energy conservation for a specified battery.

Even the requirement of an exact write can be weakened for the discrete-spectrum exclusion. The input orbit then recurs in trace norm and so must the successful conditional output, since its branch weight is constant and the map is continuous. A fixed positive gap between the initial and all sufficiently late blank probabilities is impossible.

## Sharp pure supply test

For a unit vector $s$ with phase distribution $\mu$ for the step $S$, let $m$ be uniform probability on the unit circle. In the discrete covariant problem the exact largest success probability is
$$
\boxed{q_{\max}=\sup\{q:\mu\ge q m\}
=\mathop{\mathrm{ess\,inf}}_{m}\frac{d\mu_{\rm ac}}{dm}.} \tag{1}
$$
For a mixed state this gives a necessary bound using its spectral distribution. Any positive admixture of a faithful normal state makes unambiguous identification impossible, even if the full distribution is uniform. An effect of zero probability on a faithful input has to vanish. For example in $L^2$ of the circle, take $S$ multiplication by the coordinate and a mixture of all Fourier modes with strictly positive weights. Each mode has uniform spectral probability.

To see necessity dilate the successful branch to a contraction $K$ taking values in the device and an environment. Each $K S^j s$ has squared norm $q$ and device support $P_j$, even if the environment states differ. Hence
$$
q\sum_j|a_j|^2\le \left\|\sum_j a_j S^j s\right\|^2
=\int\left|\sum_j a_j z^j\right|^2 d\mu(z)
$$
for all finite Laurent polynomials. The left side is the same integral against $q m$. Approximate square roots of nonnegative continuous functions uniformly by Laurent polynomials to get measure domination. The mixed necessity follows by taking an inert purification. Conversely under that domination send $S^j s$ to $\sqrt q$ times the $j$th basis vector of a bilateral shift. The inequality makes this linear rule well-defined and contractive on the span. Extend by continuity and zero on its reducing complement. It intertwines the steps, and measuring the basis gives the required covariant conclusive events. No postulated label on the original supply was needed.

For $S=e^{-iH_A T/\hbar}$ with nonnegative supply energy, taking the fractional part as in [the bit theorem](Latch.md) gives
$$
\langle H_A\rangle T\ge q\pi\hbar .
$$
This lower bound on the supply alone holds even with a stationary battery. It is attained by putting probability $q$ in a uniform first band and the rest at zero in a separate idle state. Resolve those orthogonal sectors and transfer the first band to an identical writer by a swap. The swap preserves the continuous energy too. The success label can be a zero-energy degeneracy.

## Returning the apparatus on success

Now include **all** energy resources in $H_A\ge0$. The fresh receiver and unused ports begin at zero energy. Assume additive input and output energy, with the entire total-energy distribution conserved. Use a projectively read success flag commuting with total energy, or include the flag reader in the conserving operation. Commutation of an effect alone does not constrain the energy after a general instrument. Count nonnegative costs in all discarded systems. Require an exact pure writer seed and return the supply in precisely its initial state on success. Purity forces the seed to be independent of the returned supply. Failure may consume everything.

Write $a$ for the mean initial supply energy and $b=\pi\hbar/T$. Energy accounting gives $a\ge q(a+b)$. The minimum for $0<q<1$ is exactly
$$\boxed{\quad a_{\min}=\frac{q}{1-q}\frac{\pi\hbar}{T}.\quad}$$
In fact there is a **least energy distribution**, in the sense of expectations of every bounded increasing function. Let $X$ be uniform on $[0,2b]$. Take independent copies $X_i$ and a count $N$ independent of them with probability $(1-q)q^n$ at $n\ge0$. The least law is that of $X_1+\cdots+X_N$, including zero for an empty sum.

Here are the details. Any successful seed energy is at least its remainder modulo $2b$, which is uniform by the bit theorem. Write $A$ for a draw from the input energy distribution. Total-energy conservation and the flag property express its law as a mixture of the conditional total laws. On success the joint energy dominates the sum of the independent returned and writer energies. On failure it is nonnegative. Thus for every bounded nonnegative increasing $f$,
$$
\mathbb E f(A)\ge(1-q)f(0)+q\,\mathbb E f(A+X),
$$
where the draws on the right are independent. Iterate with $f$ averaged over additional independent increments. Dropping the nonnegative remainder and taking the increasing limit proves the distribution bound. For $q=1$ no normal supply works even if the mean is infinite. Apply the same comparison to the **decreasing** function $e^{-sA}$ for $s>0$. The positive Laplace transform would be at most itself times the strictly smaller than one transform of $X$.

For attainment take the Hilbert sum of $n$-fold tensor powers of the uniform-band writer space, including the empty sector. Charge the sum of their Hamiltonians. In sector $n$ supply $n$ fresh seeds with coherent amplitudes $\sqrt{1-q}\,q^{n/2}$ across sectors, or the corresponding mixture. Swap the last tensor factor into a receiving port with two orthogonal sectors, an idle zero-energy level and the writer space. More precisely exchange each nonempty supply sector times idle with the sector one shorter times active, by the canonical tensor identification. Fix the empty idle state. This direct sum of swaps is unitary and intertwines the full energy group. The active port is the successful flag. Its probability is $q$, and conditioning on it restores exactly the original supply and leaves the writer in its pure start. The displayed energy law is realized. A run of $m$ successes costs probability $q^m$. This is conditional reuse with an unbounded reserve, not a perpetual source of energy.

[LatchSource](formal/LatchSource.lean) proves the orthogonal images and Gram bound from the contracted successful vectors and the bit test. [SourceTest](formal/SourceTest.lean) proves the converse norm bound on finite combinations and phase separation. [Refill](formal/Refill.lean) verifies the cost inequality, iteration of the distribution test, weight normalization and deterministic contradiction. Dilation, Fourier representation, normal limits and physical implementations use the written arguments. [supply.py](checks/supply.py) tests 240 finite spectral filters and 55 finite bank swaps. Its largest supply has a cutoff. It checks the resulting **error** in the return rather than assuming a finite bank can return exactly.
