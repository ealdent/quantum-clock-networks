# What can any resident detect with repeated questions?

[Study 26](README.md) · [Two local readers](Tag.md) · [Two records](RecordOrder.md) · [Coherent bypass](Bypass.md) · [Proof inventory](lean.tsv)

Suppose two proposals differ about a reversible operation in the universe. Give the resident unusually generous access to every operation that preserves a specified list of charges. **If any experiment below can see a difference, comparing two answers to a single yes/no question already has a chance of revealing it.** One proposal gives exactly zero probability of disagreement. In the other the probability is positive. This is a criterion for some statistical difference. The resident may still obtain matching answers, even on many trials.

The same positive statistic can be a single static measurement on the original stationary state. There is also a stationary density for the entire pair of records, phases included. So a witness against an identity operation in a calibrated apparatus cannot establish that any transition occurred from present evidence alone.

## Specify the comparison

Use a finite Hilbert space. Write $H_i$ for the Hermitian charges. They need not commute with each other. Let $\mathcal A$ consist of all matrices commuting with every $H_i$. Let $R\in\mathcal A$ be the stationary density of the specified system. It may have zero eigenvalues. Proposed unitaries $U,V$ and all control matrices are in $\mathcal A$. Take $V=I$ to ask whether using the proposed operation can differ from leaving the slot empty.

A proposed experiment has a finite number $n$ of occurrences of the unknown $X$, the same number on every coherently added path. A matrix for an outcome is a finite sum of terms
$$
 B_n X B_{n-1}X\cdots X B_0,\qquad B_j\in\mathcal A.
$$
The controls stay the same when $U$ replaces $V$. They may depend on both candidates. A family $F_b(X)$ must satisfy $\sum_b F_b(X)^\dagger F_b(X)=I$ for every permitted $X$. The label $b$ can include a complete branch of a protocol with classical feedback. Matrix multiplication and addition also permit sums over intermediate labels of finite neutral memories. The definition even allows polynomials without a supplied circuit. The witness below has a direct circuit. This avoids needing a converse physical realization theorem for the whole class.

Keep the **full** output, including the system and every relative phase between labels. Its $(b,c)$ block is
$$
 F_b(X)R F_c(X)^\dagger .
$$
The ordered experiment is a hypothesis about the apparatus. The input to the comparison, the final density, and the criterion below are finite matrices without a time parameter. The order of use is supplied in the hypothesis. No part of this argument derives the existence of a slot, an independent control, a ready record or a repetition from the density alone.

## Exact test

Set $Z=V^\dagger U$. The following are equivalent.

1. All the normalized experiments have identical output densities at $U$ and $V$, for all $n$.
2. For every $B\in\mathcal A$,
   $$
   (ZB-BZ)R=0 .
   $$
   This is a linear test in $B$. A basis of solutions of the charge equations suffices.
3. No sharp question $P\in\mathcal A$ can get different answers across $Z$. Here $P=P^\dagger=P^2$. Use the projectors $P,I-P$ with the usual projection update, keep the answer, insert $X$, undo the known $V$, then ask $P$ again.

For full rank $R$, condition 2 says $Z$ is central in $\mathcal A$. With a kernel, a whole inaccessible sector can carry a noncentral operation. Testing just $ZR=RZ$ is generally too weak. At the maximally mixed density it holds for every unitary, yet the resident may keep information about the first question.

**Why many uses cannot help when 2 holds.** First $Z$ commutes with $R$. Taking $B=R$ gives $ZR^2=RZR$. The trace overlap of $Z^\dagger RZ$ and $R$ is then $\operatorname{tr}(R^2)$. Their squared Hilbert–Schmidt distance vanishes. Next use condition 2 to move each factor $Z$ in a word to the right on the occupied range. Induction gives $F_b(U)R=F_b(V)Z^n R$ for every sum of such paths. The equal powers cancel in every output block. The proof allows singular $R$ throughout.

**Why one use can suffice.** For the binary question, the probability of a mismatch is
$$
 m(P,Z,R)=\|(ZP-PZ)\sqrt R\|_{\rm HS}^2.
$$
The two terms with opposite recorded answers have orthogonal ranges, so their probabilities add to this squared norm. Its vanishing is equivalent to $(ZP-PZ)R=0$. Under $V$ the relative operation is identity and the mismatch is impossible. If all sharp questions give zero, the condition extends by linearity to every $B$. Indeed the charge algebra is spanned by its unitaries and each such unitary is a finite sum of its spectral projections times its eigenvalues. These projections are in the same algebra. The four possible pairs of answers form a normalized family in the stated experiment class.

## What survives without the proposed sequence?

Put $Q=Z^\dagger PZ$. The single effect
$$
 D=(P-Q)^2,\qquad I-D=(I-P-Q)^2
$$
commutes with the charges and **with both $P$ and $Q$**, even when the two projections fail to commute. For every density $R$ the mismatch probability equals $\operatorname{tr}(RD)$. This supplies a one-question explanation on the very same state. It uses knowledge of the proposed operation in the choice of effect. It does not simulate a freely substituted unknown operation with one fixed effect.

For the whole record use the matrix of blocks above as a stationary density in its own right. Completeness gives trace one. Commutation of the branch matrices and the source with each charge gives stationarity for $H_i\otimes I$. Two ordinary label readings in that state have exactly the proposed joint distribution. Arbitrary joint measurements can inspect the off-diagonal blocks as well. This second explanation adds the record registers and specifies a different state from the ready input. It does not explain why this particular state was realized.

Both constructions work even when the observer can reject the identity prediction with certainty in the proposed experiment. They distinguish two roles of calibration. A known apparatus fixes which observable was used. A final pair of memories on its own does not give that assurance.

## Evidence and scope

[Johansen](https://arxiv.org/abs/0705.0229) studies probabilities and disturbance in successive projective measurements. [Duan, Feng and Ying](https://arxiv.org/abs/quant-ph/0601150v5) study perfect unitary discrimination with repeated uses. Here the source and conservation restrictions are fixed and the criterion asks for any positive difference. For the role of reference systems see [Bartlett, Rudolph and Spekkens](https://arxiv.org/abs/quant-ph/0610030v3). No universal claim about resources available to a physical observer follows from the matrix tests.

* [Spectral span](formal/RepeatSpectrum.lean), [linear criterion](formal/RepeatSupport.lean), [trace identity](formal/RepeatTrace.lean), [mismatch probability](formal/RepeatBorn.lean) and [one-sided test](formal/RepeatWitness.lean).
* [Expressions](formal/RepeatExpression.lean), [moving the relative operation](formal/RepeatShift.lean), [all cross terms](formal/RepeatWhole.lean), [equivalence](formal/RepeatDecide.lean), [complete pair](formal/RepeatPair.lean), [stationary density](formal/RepeatArchive.lean) and [normalized experiments](formal/RepeatOperational.lean).
* [One effect](formal/RepeatStatic.lean), [its Born rule](formal/RepeatSquared.lean) and [independent numerical checks](checks/repeat_trial.py) using a nullspace calculation for two noncommuting charges and a sector label.
