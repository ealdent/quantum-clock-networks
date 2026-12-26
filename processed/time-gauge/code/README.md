# Is the physical projector a propagator?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**On a dial whose readings reveal nothing about the physical vector, the blocks of the physical projector compose like propagators through any third reading.** The readings need no order for this. The condition on the dial is the one that makes the conditional vectors at different readings equally long.

Part of [Which part of a quantum clock fixes the history?](../README.md)

Most of this folder restates known structure in finite form: group averaging, the equivalence of the relational pictures, and the link to error correction (Höhn, Smith and Lock, [arXiv:1912.00033](https://arxiv.org/abs/1912.00033); Carrozza, Chatwin-Davies, Höhn and Mele, [arXiv:2412.15317](https://arxiv.org/abs/2412.15317)). It is here because the neutrality condition is the test used in the main note, and because the proofs need no Hamiltonian and no ordering of the readings.

## Results

$P$ projects on the physical vectors, $Q_k$ on reading $k$. The dial is **neutral** when $PQ_kP=c_kP$. Write $L_{lk}=Q_lPQ_k$.

| Statement | Lean |
|---|---|
| $L_{ml}L_{lk}=c_l\,L_{mk}$ on a neutral dial, for any three readings. | [Propagator](Propagator.lean) `compose` |
| $\sum_m L_{lm}L_{mk}=L_{lk}$ for any projector and any complete dial. The sum runs over all readings. | `path_sum` |
| The component of a physical vector at one reading determines its component at any other. | `carries` |
| $Q_l\,b\,Q_k\,a=0$ for different readings and system operators $a$, $b$. With $P$ inserted between them the result is $b\,L_{lk}\,a$. | `unprojected`, `reprojected` |
| Neutrality holds exactly when conditioning on the reading multiplies every inner product of physical vectors by $c$, and exactly when the reading has the same weight in every physical vector. | [Neutral](Neutral.lean) `inner_form`, `weight_form` |
| On a complete dial, the conditional vectors of every physical vector are equally long at all readings exactly when $PQ_kP=P/N$ for all $k$. | `equal_length_iff` |
| For a finite group as dial, with the system carrying a representation $\rho$, the average over the joint action has blocks $\rho(lk^{-1})/|G|$ and the dial is neutral. | [Average](Average.lean) `propagator`, `code` |
| The physical vectors are exactly those that become constant when the system action is undone reading by reading. | `frozen` |

The group need not be abelian. The last line is the frozen frame for a group dial.

## Reading

The zero for two readings in succession is a form of Kuchař's objection to conditional probabilities at two times. Returning to the physical space between the readings gives the propagator block, in line with the resolution of Giovannetti, Lloyd and Maccone, [arXiv:1504.04215](https://arxiv.org/abs/1504.04215). The composition law through a third reading holds for readings in any arrangement, so it does not by itself supply an order.

Neutrality depends on the dial. For a two-level clock with physical vectors 00 and 11, the dial of the states $|\pm\rangle$ is neutral with weight 1/2. The energy dial is not: its weights in three physical vectors are 1, 0 and 9/25.

## Checks

[check.py](check.py) verifies every identity above on explicit rational matrices: a four-reading dial with a tick of order four, and a six-reading dial on the permutations of three points acting on a three-level system.
