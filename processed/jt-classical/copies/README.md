# Three stable signs on one self-gravitating sheet

**Three distinct parts of this observer can carry individually readable evidence. They need preexisting structure.** With the passive contact law, a fully mixed local display can be useful. Adding a pair of completely unrelated, maximally mixed displays does nothing for their individual reports. In the construction below the added pairs already predict an old sign with 80% accuracy. Gravity converts those old correlations into evidence. It does not create three copies from nothing.

The proof uses the [contact model](../contact/README.md) with three material pairs. The central estimates refer to one specified coherent source versus its unread projection, with equal prior probabilities. There is no measurement order, duration, extra pulse or controlled copy operation in the construction. All three pairs contribute to the same gravitational constraint.

| Question | Guaranteed probability |
|---|---:|
| Does the primary sign identify the correct hypothesis? | >64.92% |
| Does either satellite by itself identify it? | >58.95% |
| Does a satellite agree with the primary, under either hypothesis? | >79.68% |
| Does a majority of the three identify the hypothesis? | >63.71% |
| Can any decision rule on the entire state exceed 65%? | No |

A reader may inspect the signs separately. They commute, and querying one leaves the joint sign probabilities unchanged. The small majority gain one might expect from independent trials is unavailable. These are correlated records of one comparison. The whole system remains reversible.

## 1. A full-rank, nonblank source

Call the marker sign $Z_A$, and the three stable display signs $Z_1,Z_2,Z_3$. Each $Z_i$ exchanges the two rotor modes of pair $i$. Write $X_i$ for the sign of the occupied mode. These are Pauli operators on the corresponding two-dimensional codes. Put
$$
S=Z_1,\quad F=X_1X_2X_3,\qquad B_2=Z_1Z_2,\quad B_3=Z_1Z_3 .
$$
The transformation $(z_1,z_2,z_3)\leftrightarrow (s,b_2,b_3)=(z_1,z_1z_2,z_1z_3)$ is bijective. In these coordinates $F$ flips $s$ and leaves both agreements alone. Use
$$
\rho=\frac{(I+cZ_A S)(I+tX_AF)(I+rB_2)(I+rB_3)}{16},\qquad
c=t=r=3/5 .
$$
All four products commute. Their 16 sign combinations occur once each, so all eigenvalues are positive and the trace is one. The state is exactly the earlier [two-bit logical source](../../jt-memory/record/README.md) tensored with two independent mixed parities in these coordinates. It does **not** preserve the two-body $X_A X_1$ marginal in the physical coordinates. The 80%-reliable old $X_A$ record is now carried by the collective sign $F$. Each individual pair is maximally mixed. Neither satellite has an assigned value. Each already has an 80%-reliable record of $S$ in the commuting signs, a specific low-entropy resource.

The alternative is $\rho'=(\rho+X_A\rho X_A)/2$. It sets $c$ to zero without changing any other factor. Both alternatives have the same distribution over all marker and rotor action occupations. Their trace norm difference is $|c|$ by summing the absolute eigenvalue differences in the commuting basis. For any binary effect the difference of yes probabilities is bounded by the sum of the positive eigenvalues, $|c|/2$. Hence the global equal-prior success ceiling is $1/2+|c|/4$, even including flags. This argument presumes the same physical transfer under both hypotheses.

## 2. The gravitational response of all three pairs

Let $a=\pm1$ denote the conserved marker action sign. Its two values have probabilities $1/2$ and select increments $0,0.0586$ respectively. Tracing the marker in a report removes the terms containing $X_A F$. This is exact even if the marker has acquired other phases. The two diagonal blocks, normalized to unit trace, have sign probabilities
$$
p_a(z)=\frac{(1+ca z_1)(1+r z_1z_2)(1+r z_1z_3)}{8}.
$$
Equivalently $z_1$ has mean $ca$ and $z_i=z_1 b_i$ for $i=2,3$ with independent conditional errors $b_i$ of mean $r$. For the projected alternative set $c=0$.

In the active range only the mode signs $X_i$ enter the sheet energy. For identical pair parameters the joint radial transfer at fixed $a$ has eigenphases $\phi_{a,k}$ on strings with $k$ costly modes. The Hamiltonian need not separate across pairs. There are three adjacent differences
$$
(x_a,y_a,z_a)=(\phi_{a,1}-\phi_{a,0},\phi_{a,2}-\phi_{a,1},\phi_{a,3}-\phi_{a,2}).
$$
Changing all their signs has no effect on these results. Choose representatives up to that simultaneous sign. We use the conservative bounds $|x_+|,|y_+|,|z_+|\le0.038$ and $|x_--\pi|,|y_--\pi|,|z_--\pi|\le0.14$. The [radial enclosures](../contact/check.py) cover every spectator occupation for one through six pairs and both specified geometric branches. They use an action gap of $10^{-6}$, baseline $0.001/n-(5/6)10^{-6}$ per pair and all intermediate values of the action. Positivity persists even at the extremal response $-199$ for $n\le6$. The estimates here require the phase bounds, not a chosen time of observation. On the locked region the remaining phases commute with every sign.

For a subset $J$ of pairs, write $Z_J=\prod_{i\in J} Z_i$. In the $X$ basis it flips the occupations in $J$. The incoming normalized marker block is diagonal in the $Z$ basis. Its matrix element connecting occupation strings $b,b\oplus J$ in the $X$ basis equals $2^{-3}\langle Z_J\rangle_a$, by expanding each occupation state in the sign basis. Thus its final sign moment equals the incoming one times
$$
C_{a,J}=2^{-3}\sum_b \cos(\phi_{a,|b\oplus J|}-\phi_{a,|b|}).
$$
This formula uses the exact finite differences. Replacing the many-body phase by a product of one-body rotations would require an extra assumption. Writing $x,y,z$ for the three differences, the factors depend only on the size of $J$,
$$
C_1=\frac{\cos x+2\cos y+\cos z}{4},\quad
C_2=\frac{2+\cos(x+y)+\cos(y+z)}4,\quad
C_3=\frac{\cos(x+y+z)+3\cos y}4 .
$$
Define $D_1=(C_{+,1}-C_{-,1})/2$, $D_3=(C_{+,3}-C_{-,3})/2$, and $E_2=(C_{+,2}+C_{-,2})/2$. For the coherent case,
$$
\langle Z_1\rangle=cD_1,\quad
\langle Z_2\rangle=\langle Z_3\rangle=crD_1,\quad
\langle Z_1Z_i\rangle=rE_2\ (i=2,3),\quad
\langle Z_2 Z_3\rangle=r^2E_2,\quad
\langle Z_1Z_2Z_3\rangle=cr^2 D_3 .
$$
The projected case has identical even moments and zero odd moments. The cosines give $D_1\ge0.994739$, $E_2\ge0.989478$, and $D_3\le1$. Each sign with mean $m$ versus zero gives success $1/2+m/4$ for guessing coherent on plus. The majority sign is $(Z_1+Z_2+Z_3-Z_1Z_2Z_3)/2$. The bounds in the table follow.

In the ideal limit $x_+=y_+=z_+=0$, $x_-=y_-=z_-=\pi$, the satellites still estimate the same old sign with the same 80% reliability. The primary now has different statistics under the two hypotheses. Its satellites carry that difference with independent errors conditional on its value. For the actual phases, even correlations can change slightly. The agreement probabilities alone would be a poor test of record formation since they were already high in the source.

Two controls isolate the resource.

* With $r=0$, every proper satellite-alone score is exactly 50% for all phases. In fact its entire single-pair marginal stays maximally mixed, since the active unitary commutes with $X_i$ and the input is identity on that satellite. After lock the $Z_i$ probabilities remain unchanged even if later diagonal couplings affect the other components.
* A stronger source $\tilde\rho=(I+t X_A F)\prod_{i=1}^3(I+c Z_A Z_i)/16$ repeats the correlation with the marker separately for each pair. All signs now have mean $cD_1$, and the triple mean is $c^3D_3$. Majority scores above **69.68%**. This source already has a larger global distinction. Its conditional product law has a majority with marker correlation $(3c-c^3)/2=0.792$ and its global equal-prior ceiling is 69.8%. Indeed the optimal classical test in the commuting sign basis compares the two opposite product laws by majority, and $X_AF$ has the same independent distribution for both hypotheses. The gain is purchased by stronger prior evidence.

## 3. An exactly diagonal local record and hidden coherence

The locked sign algebra is classical even if the full density operator contains off-diagonal terms. For a stronger reduced-state statement, grant three independent, degenerate, conserved fair chirality labels. A label reverses the initial mode cost ordering of its pair and leaves the locked sign unchanged. This is an additional material symmetry assumption. The labels can be old unbiased bits, independent of the other variables. They are never externally reset or selected. No such labels are needed for the numerical sign probabilities.

For the three-bit string $f$ of labels put $D_f=\prod_i Z_i^{f_i}$. The conditional active transfer is $U_{a,f}=D_f U_{a,0}D_f$, since conjugating by $Z_i$ flips $X_i$. Later sign-diagonal phases also commute with $D_f$. The two marker diagonal blocks commute with all $D_f$ in the source, so the output block is conjugated by $D_f$. Averaging over the unobserved labels kills every off-diagonal matrix element in the joint sign basis, since any differing site yields equal opposite terms. This is exact, works in either orientation, and preserves the populations. The flags can retain a correlation with the hidden coherence. A joint operation using them can undo this averaging. It is not evidence for objective collapse.

For any two sections within a locked connected region, the intervening transfer commutes with every sign projector. The joint indicators also commute. If two projectors on the same sign are opposite, the amplitude connecting them is zero. The record can therefore be interrogated on that region without an intervening sign change. This gives neither protection against arbitrary perturbations nor an infinite observer lifetime. The extent of the region and the presence or absence of a physical end of the sheet are separate questions. The fragments are distinct commuting degrees of freedom on one sheet, not spatially separated witnesses.

## 4. The cost of perfect and imperfect copies

Exact duplicate sharp signs would require zero state weight on every disagreement sector. This is impossible for a finite, closed, full-rank joint state under any reversible transformation if those sectors exist. In dimension $D$ with spectral floor $\lambda>0$, the probability of the agreement of $n$ distinct balanced binary signs is at most
$$
1-D\lambda(1-2^{1-n})
$$
when every sign string has rank $D/2^n$. Every diagonal entry is at least $\lambda$. Sum over the disagreement sector. For a fixed floor alone the bound is attained by putting all weight beyond the floor on the agreement sector. If the physical constraint removes disagreement sectors, the agreement is kinematical. Then these are no longer independent writable bits. An uncounted external low-entropy system would also change the hypotheses.

Here is a sharper entropy price for a **distinct copying task**. Fix a stable source sign and demand a reversible transfer preserving it. Let the conditional memory state on all other writable degrees of freedom have eigenvalues $p_i>0$ in dimension $D$. In a joint readout basis $x$, including unobserved labels, let $y_x=\sum_i a_{ix}p_i$ be the conditional diagonal after the transfer. The squared basis overlaps $a_{ix}$ are doubly stochastic. For each of $n$ targets let $E_j(x)$ indicate a wrong copy of the fixed sign and let $e_j=\sum_x y_x E_j(x)$. Assume that all error strings have the same rank, so the law
$$
q_x=D^{-1}\prod_j 2 e_j^{E_j(x)}(1-e_j)^{1-E_j(x)}
$$
is normalized. Full support ensures $0<e_j<1$. For natural logarithms,
$$
\boxed{\sum_j [\log 2-h(e_j)]\le \log D-H(p)}
$$
where $h$ is binary entropy and $H(p)=-\sum_i p_i\log p_i$. To prove it, multiply $p_i\log q_x+p_i\le p_i\log p_i+q_x$ by $a_{ix}$ and sum both indices. Expand the left logarithm in the product law. The conditional state can have arbitrary old correlations. Averaging over the sign yields the conditional version. Equality is achievable for a product distribution of errors with a uniform hidden label. The cost of arbitrarily many high-fidelity copies is extensive even though the copied sign contains at most one bit of information.

For the encoded three-sign example at ideal phases, the two satellites conditionally have independent error rates $1/5$. Their two preexisting parity biases supply precisely $2[1-h_2(1/5)]\approx0.556$ bits of conditional entropy deficit, with $h_2$ measured in bits. There is no new blank storage in the construction. The general inequality concerns duplication of a fixed existing sign. One cannot apply it to the changing primary sign as though it had been conserved during conversion.

[Registers.lean](Registers.lean) checks the source identities, sign and flag algebra, transfer reductions, stability under commuting operations, and the three-report estimates. [Capacity.lean](Capacity.lean) proves the entropy bound from its finite overlap and factorization hypotheses, the lower spectral floor bound and an aggregate sign inequality. [check.py](check.py) independently tests three-source dense matrices including non-additive phases using exact rational complex arithmetic. The physical model, phase integral estimates, rank and reduction identifications are separate from these algebraic checks.
