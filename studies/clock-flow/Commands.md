# Can the notebook alone rule out every sharp reading of a fixed source?

[Study 26](README.md) · [Hidden systems](Unseen.md) · [Coherent clocks](Coherence.md) · [Local instruments](Remote.md) · [Inventory](lean.tsv)

**Yes, under explicit assumptions about the commands and the type of reading.** In the balanced two-clock example a single projector on the notebook, including its command register, clicks with probability **one eighth**. Every account below gives zero, however large its hidden system is. Each definite command separately agrees with a simple sharp reading of the original state.

## The question

A proposed experiment associates complete branch matrices $K_{si}$ with setting $s$ and answer $i$. The source $R$ is fixed. When coherent control is available, the data include the blocks
$$
 X_{si,tj}=K_{si}R K_{tj}^\dagger .
$$
For an equal superposition of two settings the actual normalized output blocks are $X_{si,tj}/2$. The notebook alone contains their traces, with the same normalization. Obtaining the cross terms requires a specified coherent implementation. They cannot be inferred from data taken separately at the two settings.

The rival account has one state $S$ and, for each command, one family of mutually orthogonal projectors $C_{si}$ summing to the identity. A reading records the projector label coherently, with the same phase convention on both sides of the comparison. It may disturb the source. There is no locality restriction. The projectors can act jointly on the entire proposed source, including the part hidden from the resident. They need not commute across commands.

## Complete criterion

Let $U_s=\sum_i K_{si}$. These sums need not be unitary. For a nonempty family and nonempty finite answer register, all three claims below are equivalent.

1. Such an account reproduces the entire notebook, including phases.
2. Such an account reproduces the notebook **and** the remaining visible system in every block, allowing a hidden copy of the system.
3. Both conditions hold.
   * $\operatorname{tr} X_{si,sj}=0$ whenever $i\ne j$.
   * $U_s R=U_t R$ for every pair of commands.

Necessity holds at every finite dimension. Orthogonal projections give the first condition by cyclicity of trace. Summing the entries between commands gives $\operatorname{tr}(U_s R U_t^\dagger)=\operatorname{tr} S=1$, because each set of projections sums to identity. In particular the squared length of $(U_s-U_t)\sqrt R$ is zero. Only the action on the occupied space matters.

For the converse take $v_{si}=|K_{si}\sqrt R\rangle$ using matrix entries as coefficients. The first condition makes these vectors mutually orthogonal within each command. The second gives $\sum_i v_{si}=\psi$ independent of the command. The pure state of $\psi$ and the projections onto these vectors, completed on the unused space, give every required block after discarding the hidden copy. This can replace an arbitrary explanation of just the notebook with one matching everything. It need not preserve the particular device or dimension used by that explanation.

For each Hermitian charge $H$ commuting with $R$ and all the $K_{si}$, the same source lies in the zero sector of $H\otimes I-I\otimes H^{\mathsf T}$. Every reading preserves this sector. These statements allow a compensating hidden copy.

## A sharp test of the second condition

Choose two commands $s,t$ in an equal, phase-calibrated superposition. With $n$ answer labels, project the command and answer registers onto
$$
 |f\rangle=\frac{1}{\sqrt{2n}}\sum_i (|s,i\rangle-|t,i\rangle).
$$
This projector is the identity on the remaining system and commutes with any charge acting there. Its yes probability is
$$
 \frac{\|(U_s-U_t)\sqrt R\|_{\rm HS}^2}{4n}.
$$
Every proposed sharp account in this comparison has $U_s=U_t=I$ in its own space. The probability is zero even if its input is mixed. A positive result excludes all of them. A zero rate tests only the second condition for the chosen pair. In particular, equal rates for a finite sample do not establish exact equality.

In the [two clocks](Shifts.md#the-half-period-example), summing both answers leaves $U_s$ equal to the relative half-period shift and $U_t=I$. The occupied vectors $|00\rangle,|11\rangle$ have shift eigenvalues $+1,-1$. The equal mixture therefore gives squared length $2$. There are four possible answer pairs, so the rate is $2/16=1/8$. On $|00\rangle$ alone that projection has zero rate. Each definite command has the same whole output under the [one-question decoder](Twins.md). The [earlier test](Coherence.md) uses the system as well and excludes a different class with a larger probability gap.

## What the test assumes

Relative phase is a resource. Multiplying each branch of just one command by $-1$ changes the result even if every definite-command statistic stays the same. This test presupposes the phase convention in the rival class. It also presupposes access to coherences between answers. Ordinary durable labels read as classical data do not give this access.

[Two copies without calibrated answer bases](Interference.md) give a different test. A hidden random sign, sampled independently for each copy, can defeat even that test.

A [general local instrument](Remote.md) can use a fresh pointer. A stationary state can also contain the entire tested matrix directly. The exclusion concerns the specified rule for reading a common state, and says nothing by itself about the occurrence of a transition.

## Verification

* [Record sums](formal/CommandRecord.lean), [necessity](formal/CommandOverlap.lean), [one pure source](formal/CommandSource.lean) and [equivalence and upgrade](formal/CommandDecision.lean).
* [Notebook-only projector](formal/CommandWave.lean), [overlap](formal/CommandScore.lean), [normalization](formal/CommandDark.lean), [exact rates](formal/CommandWitness.lean), [two contacts](formal/CommandInsert.lean) and [the clock example](formal/CommandClock.lean).
* [Numerical comparison](checks/common_commands.py) verifies all blocks across three commands, changes of action on unused dimensions, phase sensitivity, and both clock rates.
