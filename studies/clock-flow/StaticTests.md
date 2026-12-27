# How many tests can rule out one stationary state?

[Study 26](README.md) · [The same reader](Readable.md) · [Order from records](Patterns.md) · [Inventory](lean.tsv)

**If no stationary state fits a resident's calibrated probabilities, at most $d^2$ binary tests already reveal the conflict.** Here $d$ is the dimension of the system whose state is being fitted. The list of candidate tests can be infinite. If all subcollections of at most $d^2$ tests fit, possibly with a different state for each subcollection, one and the same stationary state fits everything.

There is a sharp limit on this conclusion. Allow the meaning of each binary test to be reassigned independently. A single neutral qubit in a fixed pure state then reproduces **any** list of individual probabilities, even with sharp questions and with the original system retained intact. The comparison changes when the resident also knows how the questions are related.

## What a resident is given

Suppose a proposal about transitions gives predictions $p_t$ for a set of named binary tests. The static hypothesis says there is one allowed density $R$ and that test $t$ means the specified effect $F_t$ on this same system. Allow an absolute tolerance $\delta_t\ge0$ on each probability. The hypothesis requires
$$
 |\operatorname{tr}(R F_t)-p_t|\le\delta_t \qquad\text{for every }t.
$$
Each $F_t$ lies between zero and identity. The effects need not commute. The label $t$ indexes possible questions, with no temporal ordering. The probabilities may be theoretical predictions. No number of independent preparations or estimate from one notebook is presumed.

The allowed states can be any nonempty compact convex subset of the density matrices. The formal examples include arbitrary families of linear constraints $H_iR=R P_i$. Setting $P_i=H_i$ imposes stationarity. Setting $P_i=0$ imposes support in a common kernel. A known state, extra linear constraints or some known expectation values can further reduce the alternatives. A set restricted to pure states need not be convex.

## A finite witness

For at most $d^2$ chosen questions there are real weights $c_t$ with $\sum_t|c_t|=1$ such that
$$
 \sum_t c_t(p_t-\operatorname{tr}(R F_t))>\sum_t |c_t|\delta_t
 \quad\text{for every allowed }R
$$
**if and only if** the full set cannot fit. This is a statement about one common list of weights, with the same sign of the discrepancy for every candidate.

When independent random choice is available, draw $t$ with probability $|c_t|$ and reverse the answer if $c_t<0$. The weighted discrepancy is the difference of yes probabilities. On the static side this is one effect
$$
 \sum_{c_t\ge0}|c_t|F_t+\sum_{c_t<0}|c_t|(I-F_t).
$$
It conserves any charge respected by all the original effects. Whether the resident can implement the random choice or directly read this effect is an additional physical question. The mathematical certificate requires neither resource.

For the role of linear witnesses in testing calibrated tomography models, see [Moroder et al., Eq. 1 and Proposition 1](https://arxiv.org/pdf/1204.3644#page=2). For statistical regions formed from several constraints see [Wang, Scholz and Renner](https://arxiv.org/abs/1808.09988). We take the tolerances as given. Their statistical coverage, especially after selecting tests from the data, needs a separate argument.

## Proof

1. The density matrices are compact. In finite dimensions they are the continuous image $M\mapsto MM^\dagger$ of the unit sphere for the Hilbert–Schmidt norm. Intersecting with the specified closed linear constraints preserves compactness.
2. Encode a Hermitian trace-one state by the real and imaginary parts of one triangle off the diagonal and all but one real diagonal entry. This real-linear map on ambient matrices is injective on densities and takes values in $\mathbb R^{d^2-1}$.
3. Each test cuts out a compact convex subset of the allowed states. Apply [Helly's theorem for compact convex sets](https://github.com/leanprover-community/mathlib4/blob/f897ebcf72cd16f89ab4577d0c826cd14afaafc7/Mathlib/Analysis/Convex/Radon.lean#L191) in the encoded space. A failure of joint feasibility must appear on at most $d^2$ coordinates. The same proof works in any smaller real dimension admitting an injective linear encoding of the allowed states.
4. On this finite menu the prediction set is compact and convex. The tolerance box is closed and convex. Strictly separate them and evaluate the separating functional at the box endpoint minimizing its value. Dividing the coefficients by the sum of their absolute values gives the displayed witness. Conversely any fitting state satisfies the opposite weak inequality.

## If the tests can be relabelled freely

On the original system the effects $p_t I$ realize all probabilities and preserve every charge. There is also a sharp construction. Append a single neutral qubit in $|0\rangle$ and use the rank-one qubit projector on
$$
 \sqrt{p_t}|0\rangle+\sqrt{1-p_t}|1\rangle.
$$
The joint state has exactly the old marginal, obeys all old constraints tensored with identity, and the projectors commute with **every** observable on the old system. They need not commute with one another.

This construction spends freedom in the questions, one orientation for each rate. It need not match any specified operator identities, joint probabilities or the outputs of independently calibrated devices. It isolates the assumption on which a conflict turns.

## What this decides about passage

If the two proposals agree on every available probability, the resident cannot distinguish them with those tests. If they disagree beyond the fit criterion, the witness rules out a particular combination of a common state, constraints, dimension and test meanings. Even then a control correlated with the state, a different encoding of the tests or a larger stationary universe can change the answer. A transition has not been singled out as the cause.

## Verification

* [Admissible bands](formal/StaticBounds.lean), [finite subcollection](formal/StaticHelly.lean), [signed scores](formal/StaticMargin.lean), [closed box](formal/StaticRegion.lean), [separation](formal/StaticSeparate.lean) and [randomized choice](formal/StaticScore.lean).
* [Compact densities](formal/StaticCompact.lean), [static constraints](formal/StaticStates.lean), [coordinates](formal/StaticCoordinates.lean), [injectivity](formal/StaticRecover.lean), [quantum bound](formal/StaticQuantum.lean) and [one effect](formal/StaticEffect.lean).
* [Free assignments](formal/StaticFree.lean) and [neutral extension](formal/StaticExtension.lean).
* [Numerical check](checks/static_tests.py) exercises the qubit construction and examples in dimensions two through eight requiring every one of $d^2$ questions. Each example uses normalized rank-one projectors, checks every single deletion and attains the error bound of its weighted test.
