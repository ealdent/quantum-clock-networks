# How well can a classical source label imitate the controlled clocks?

[Study 26](README.md) · [Exact phase criterion](PhaseLaw.md) · [Related record bound](Answers.md) · [Inventory](lean.tsv)

**The best common classical phase explanation is rejected on about 14.645% of trials when the two settings are equally weighted.** The ideal controlled operations give zero. This number is an exact optimum in a specified comparison. It does not give a probability that a transition happened.

## A test the resident could make

Use the balanced mixture and either the relative half-period shift or the exchange of $|00\rangle$ and $|11\rangle$. Keep a coherent reference arm. In the two arms use the [fixed sharp readouts](SourceSign.md) with opposite and agreeing labels respectively. For each setting use the [projection onto the opposite relative phase](PhaseLaw.md#one-projector-decides-the-comparison). Both ideal states, the best rival states and the tests respect the original constraint. In particular **the tested outputs themselves can be stationary**.

Let $e_Z,e_X$ denote the two rejection probabilities. A single classical source label with arbitrary conditional phases and those fixed readouts can attain exactly the pairs
$$
 (1-2e_Z)^2+(1-2e_X)^2\le 1 .
$$
The least possible mean and least possible worst individual rate coincide at $(1-1/\sqrt2)/2$. Both rates attain it at the same time. A candidate giving zero on the first setting must give exactly one half on the other.

For example, true rates of $10\%$ and $10\%$ exclude this class. Rates of $10\%$ and $20\%$ lie on its boundary. Rates describe distributions. Applying the bound to a sample requires a separate treatment of statistical uncertainty, calibration and selection of trials. Agreement of these two rates does not certify that all other records agree.

## General theorem

Take $m\ge1$ Hermitian unitaries $U_i$ and a density matrix $R$ preserved by each. Assume
$$
 (U_i U_j+U_j U_i)R=0\quad(i\ne j).
$$
The operations can act differently on unoccupied states. The readouts can be arbitrary complete branch families fixed for each setting. Allow any finite distribution of hidden classical labels, correlated arbitrarily with the source and independent of the setting. Each setting can use a different complex phase of modulus one per hidden label, common to all answers in the active arm.

The exact region is $\sum_i(1-2e_i)^2\le1$. The optimum mean and optimum maximum are $(1-1/\sqrt m)/2$. Source invariance is needed for our construction of the whole region. The upper bound on the sum of squares holds without it.

The unit-ball bound for expectation values of anticommuting observables is well established. See [Wehner and Winter, Lemmas 1–2](https://arxiv.org/pdf/0710.1185#page=4). Here the quantities are rejection rates for competing implementations. We keep the visible source fixed, include a hidden decomposition with arbitrary phases, impose anticommutation on its occupied space and give a two-component realization for every allowed point.

## Why one bit suffices

Write $W_d$ for the positive components summing to $R$, and $z_{id}$ for the assigned phases. The projection formula gives
$$
 b_i=1-2e_i=\sum_d\operatorname{Re}(z_{id})\operatorname{tr}(W_d U_i).
$$
For any real vector $x$ put $M(x)=\sum_i x_i U_i$. Anticommutation gives $M(x)^2R=\|x\|^2 R$, also on each component. Apply positivity of the square of $I-M$ separately with coefficients $x_i\operatorname{Re}(z_{id})$ on each component. The resulting inequality is $2x\cdot b\le 1+\|x\|^2$. Set $x=b$.

Conversely, for any $b$ in that ball take just two labels, with phases $+1,-1$ for every setting. Use
$$
 W_\pm=\tfrac12(R\pm M(b)R).
$$
These are positive. Four times either component equals $(I\pm M)R(I\pm M)+(1-\|b\|^2)R$. They sum to exactly the original density. The anticommutator with $U_i$ recovers $b_i$. The equal-coordinate vector $b_i=1/\sqrt m$ attains both optima.

## Verification

* [Support](formal/PhaseDiskSupport.lean), [projection formula](formal/PhaseDiskBias.lean), [operator square](formal/PhaseDiskSquare.lean), [component inequality](formal/PhaseDiskVariance.lean) and [bound](formal/PhaseDiskBound.lean).
* [Construction](formal/PhaseDiskConstruction.lean), [attainment](formal/PhaseDiskTight.lean), [exact region](formal/PhaseDiskDecision.lean), [mean](formal/PhaseDiskMean.lean) and [optimum](formal/PhaseDiskOptimum.lean).
* [The two operations](formal/PhaseDiskClock.lean), [stationary inputs and tests](formal/PhaseDiskStationary.lean) and [the optimal stationary alternative](formal/PhaseDiskPair.lean).
* [Numerical check](checks/phase_region.py) tests arbitrary phases, the complete projection formula, unused dimensions and 75 attainable vectors for one to seven settings.
