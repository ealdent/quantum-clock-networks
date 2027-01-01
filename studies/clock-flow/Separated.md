# Can two coexisting systems answer independently?

[Study 26](README.md) · [A hidden system](Unseen.md) · [Calibrating the axes](ObserverSources.md#three-settings-that-can-exclude-a-shared-state) · [Inventory](lean.tsv)

**For two sharp questions with a fixed intervening unitary, independent local readings can reproduce every visible quantum record exactly when ignoring the first answer leaves the initial state unchanged.** Even keeping the settings in superposition cannot break this agreement. The first question in the local explanation uses a transposed basis. Its physical calibration matters.

## What the resident gets to keep

Start with a density matrix $R$. Write $P_a$ and $Q_b$ for two sets of orthogonal projectors, each summing to identity. A proposed history gives branch matrices $K_{ab}=Q_b U P_a$ for a fixed unitary $U$. The resident retains the entire system and both labels, including the blocks $K_{ab}R K_{cd}^\dagger$ for distinct answers.

Compare this with coexisting systems in one state $S$. One local sharp question reads the first label on the hidden system, and one reads the second on the visible system. Only the hidden system is discarded. The source and the other site's question are independent of the local setting. This is a claim about a specified tensor product and specified control of the questions. It does not imply those controls are available to the resident.

## Exact test

The following statements are equivalent.

* Some such pair of local readings matches the whole visible state.
* Every $P_a$ commutes with $R$.
* $\sum_a P_a R P_a=R$.

For necessity, let $T_b$ and $C_a$ be the local projectors. In a visible block with $a\ne c$, the hidden partial trace can move $C_a$ around to meet $C_c$. The block vanishes. Sum over **both** indices $b,d$ of the second record. The proposed history must have $U P_a R P_c U^\dagger=0$. This gives the commutation condition. It applies to every finite hidden dimension, any mixed source, and even a different choice of last sharp question. Access to the off-diagonal blocks is important. An observer given only the outcome frequencies cannot perform this sum.

For sufficiency, use a hidden copy of the system. Write $|M\rangle=\sum_{ij} M_{ij}|i,j\rangle$. The single source vector is $|U\sqrt R\rangle$. The two local projectors give
$$
 (Q_b\otimes P_a^{\mathsf T})|U\sqrt R\rangle
 = |Q_b U\sqrt R\,P_a\rangle = |K_{ab}\sqrt R\rangle .
$$
Taking the partial trace of $|M\rangle\langle N|$ gives $MN^\dagger$. This argument works **between different settings** as well. Choose any family of $P$'s commuting with $R$ and any family of $Q$'s. Use any pair of choices in the ket, and any other pair in the bra. Every block still agrees. The two local questions need no information about one another's choices. The families need not commute internally across settings.

For every common Hermitian charge $A$ commuting with $R,U,P_a,Q_b$, the source lies in the kernel of $A\otimes I-I\otimes A^{\mathsf T}$ and the local questions conserve that charge. This gives a stationary explanation when the compensating system and these observables are allowed. The visible reduced source is $URU^\dagger$. No invariance under $U$ is required.

If $U$ varies and commutes with $R$, one may instead hold the source at $|\sqrt R\rangle$ and replace the first local projector by $(UP_a U^\dagger)^{\mathsf T}$. This changes the control assumption. The first site now knows $U$. The equality here is per value of $U$, with no guarantee for interference between different $U$'s.

## A calibration that changes the answer

For $R=I/2$ and $U=I$, every first projective question qualifies. On the entangled pair $(|00\rangle+|11\rangle)/\sqrt 2$ the two results agree with certainty for $X$, $Y$, and $Z$ **if the first site uses the transpose**. The sign of $Y$ reverses. Requiring the *same* calibrated axes at both sites instead gives the [three-axis obstruction](ObserverSources.md#three-settings-that-can-exclude-a-shared-state). Which explanation is excluded depends on how the resident could establish that orientation.

[General local instruments](Remote.md) can leave a coherent answer in a neutral pointer. This changes the criterion, even when a single hidden reader must still handle every command.

## Verification

* [Products of questions](formal/SeparatedPair.lean), [the balanced state](formal/SeparatedSource.lean), [local partial trace](formal/SeparatedLocal.lean) and [necessity](formal/SeparatedNecessary.lean).
* [Changing the unitary](formal/SeparatedTransport.lean), [the equivalences](formal/SeparatedDecision.lean) and [all setting coherences](formal/SeparatedAcross.lean).
* [Numerical check](checks/separated_queries.py) compares entire block matrices for six pairs of settings at a time, including singular sources, and checks the sign reversal explicitly.
