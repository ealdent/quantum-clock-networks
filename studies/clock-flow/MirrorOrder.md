# When do the same two controls have to work together?

[Study 26](README.md) · [Classical phase criterion](PhaseLaw.md) · [Classical error bound](PhaseDisk.md) · [Imperfect controls](MirrorRegion.md) · [General local instruments](Remote.md) · [Inventory](lean.tsv)

**A quantum system the resident cannot inspect can imitate both clock operations perfectly. Requiring the same controls to compose in the specified order changes the answer.** If the two individual tests are exact, one question on the combined command distinguishes the two proposals with certainty. This conclusion survives an arbitrarily large finite inaccessible system, an arbitrary mixed joint state with the specified marginal and arbitrary complete calibrated readouts.

## What is being compared?

The resident has a system in state $R$, a command register and a notebook. A rival account has a joint state $S$ on the system and another, inaccessible register with $\mathrm{tr}_2 S=R$. Use the same $S$ for every command. There are two proposals for the active arm of a coherent control.

* The intended unitary $U$ acts on the resident's system, represented by $L_U=U\otimes I$.
* The rival uses a unitary $C$ acting only on the inaccessible part, represented by $D_C=I\otimes C$.

Each proposal uses the same idle arm and the same complete readouts $K,T$ in the active and idle arms. All labels, relative phases and the resident's system are retained. The [opposite-phase projection](PhaseLaw.md) for $U$ has probability zero on the intended output. On the rival it has probability
$$
 e(U,C)=\tfrac14\|(L_U-D_C)\sqrt S\|_{\rm HS}^2.
$$
The projection is accessible. The Lean proof computes its probability by tracing out the inaccessible part, retaining every off-diagonal block. In particular,
$$
 e=0\ \Longleftrightarrow\ L_US=D_CS\
 \Longleftrightarrow\ \text{the entire visible quantum outputs agree}.
$$
One can also infer that equality from just the reduced cross term with the idle arm. If the readouts and $U$ commute with the chosen charge, the projection conserves it.

## A single fixed stationary source

For a family of unitaries $U_i$, the rival can match every individual command exactly if and only if each $U_i$ commutes with $R$. Necessity follows because acting solely on the inaccessible system leaves $R$ unchanged. For sufficiency, take the pure state with coefficient matrix $\sqrt R$ and use $C_i=U_i^{\mathsf T}$. The identity
$$
 U_i\sqrt R=\sqrt R\,U_i
$$
makes the two actions equal on this state. Every cross term between commands also agrees. No inverse of $R$ occurs. If a Hermitian charge $A$ commutes with the state and the operations, the pure state lies in the kernel of $A\otimes I-I\otimes A^{\mathsf T}$ and the transposed actions preserve that charge.

The algebra behind this construction is established. [Werner, *EPR states for von Neumann algebras*, pp. 1–2](https://arxiv.org/pdf/quant-ph/9910077) proves reversal of products for EPR doubles and describes their relation to the centralizer. Here we derive the equality from a resident's projection probability, include singular marginals and apply the resulting restriction to the clock controls.

## What the product assumption buys

Write products as matrices, so $UV$ applies $V$ first if given a sequential interpretation. Suppose the assignments $U\mapsto C$ and $V\mapsto E$ work. Then
$$
 D_{CE}S=D_C L_V S=L_V D_C S=L_{VU}S.
$$
This uses only commutation between the two factors. The predicted visible result is **the reversed product**. Thus the additional request $UV\mapsto CE$ succeeds exactly when $(UV-VU)R=0$.

More generally, for fixed controls and a fixed joint source, the following are equivalent.

1. Every finite word agrees on the entire visible output.
2. Every individual command and every ordered pair agree already on the cross term with the reference.

For existence of such controls the exact criterion is
$$
 [U_i,R]=0,\qquad [U_i,U_j]R=0\quad\text{for every }i,j.
$$
The proof moves one factor at a time past a product on the occupied space. Preservation of $R$ by every factor is essential to this step. A second copy of the system dimension suffices. The setting set can be infinite. For finitely many settings this gives the [same criterion as classical phases](PhaseLaw.md), although the latter required no tests of products.

## Test on the two clocks

Use $R$ equally supported on $|00\rangle$ and $|11\rangle$, the shift $U$ by a half-period of the first clock and the exchange $V$ of those two levels. Each preserves the mixture. On its support $UV=-VU$. Both transposed controls pass separately. If **any** hidden controls pass both individual tests perfectly, the test calibrated for $UV$ gives probability one on $CE$ and zero on the intended action.

A minus sign here is a relative phase against the idle arm. Discarding that arm or allowing an uncalibrated phase for the product removes this particular distinction. Further, the hidden controller can always handle each compound command separately by assigning $(UV)^{\mathsf T}=V^{\mathsf T}U^{\mathsf T}$. This also works for every longer word.

The data therefore test a concrete claim about **how the same devices combine**. The formulas can all be given as relations among static matrices. They do not establish that a resident has independent control of the settings, that the joint command is wired as specified, or that either proposal describes a succession that occurred. The rival itself uses control and readout operations, so its exclusion leaves unrestricted static correlations available.

## Verification

* [Local identities](formal/MirrorLocal.lean), [reduced cross term](formal/MirrorExact.lean), [product reversal](formal/MirrorOrder.lean) and [stationary construction](formal/MirrorPurify.lean).
* [Finite words](formal/MirrorWords.lean), [pair criterion](formal/MirrorAlgebra.lean) and [visible classification](formal/MirrorDecision.lean).
* [Tracing out the inaccessible register](formal/MirrorSeen.lean), [projector probability](formal/MirrorControl.lean), [whole output](formal/MirrorEquality.lean) and [certainty](formal/MirrorCertainty.lean).
* [Numerical check](checks/mirror_order.py) constructs the full opposed readout and reduced states with random complex isometries, mixed extensions, singular sources and words up through length five.
