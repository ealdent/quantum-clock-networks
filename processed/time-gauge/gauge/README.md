# What can a change of description do to a history?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**If no clock energy is given, a change of description that keeps every reading of the dial can turn any history into any other with the same reading weights.** On a closed dial one thing survives, the class of the loop product. Keeping a pointer basis at every reading restores the transition probabilities.

Part of [Which part of a quantum clock fixes the history?](../README.md)

## Setting

A dial has readings $k$. A stationary vector gives one conditional vector $x_k$ of the system at each reading. A frame replaces $x_k$ by $g_kx_k$ with a separate unitary $g_k$ at each reading. A law gives one unitary $u_k$ for each tick, with $x_{k+1}=u_kx_k$. Under a frame the law becomes

$$u'_k=g_{k+1}\,u_k\,g_k^{-1}.$$

This is how a connection changes under a change of gauge, with the dial as the base and the ticks as its links.

## Results

| Statement | Lean |
|---|---|
| Two histories on one dial are related by a frame as soon as they give each reading the same weight. A history of constant weight is equivalent to one in which the conditional vector never changes. | [Freedom](Freedom.lean) `histories`, `still` |
| No frame changes a reading weight. | `weights` |
| The frame $g_k=u'_{k-1}\cdots u'_0\,h\,(u_{k-1}\cdots u_0)^{-1}$ carries the law $u$ to the law $u'$, and histories of one to histories of the other. | [Monodromy](Monodromy.lean) `transport`, `history` |
| On a closed dial with $N$ readings that frame is single valued exactly when $h$ intertwines the two loop products. Two laws are related by a single valued frame exactly when their loop products are conjugate. | `closes`, `classification` |
| If the loop product is the identity, the law is equivalent to the law in which nothing changes. In the frame that undoes the accumulated relation every history is constant. | `frozen`, `constant` |
| With frames restricted to changes of phase of the pointer values, the size of every amplitude between a pointer value at one reading and a pointer value at another is unchanged. | [Pointer](Pointer.lean) `transition` |
| So is the relation $a'_{ij}a'_{i'j'}\,a_{ij'}a_{i'j}=a_{ij}a_{i'j'}\,a'_{ij'}a'_{i'j}$ among four amplitudes, which carries the relative phase of two paths. | `rectangle`, `interference` |

The loop product statements hold in any group acting on any set. The pointer statements are for complex matrices.

## Reading

On an open dial every law is equivalent to the trivial one. The Heisenberg picture is the frame that shows it. On a closed dial the loop product is the only invariant, and it says how the system fails to return, with no assignment of that failure to particular ticks.

The pointer result is the first place where data pin the dynamics. A system with records in a fixed basis at every reading has determinate transition probabilities between those records. A frame that mixes pointer values changes them: in the [check](check.py), probabilities 9/25 and 16/25 become 49/625 and 576/625.

Not claimed: that transition probabilities and the four-amplitude relations are a complete set of invariants for pointer frames.

The classification by loop products is the usual description of a connection on a circle. For histories of a clock it is Theorem III.1 of Churilov, [arXiv:2608.05748](https://arxiv.org/abs/2608.05748): "two cyclic protocols are gauge equivalent if and only if their monodromies are unitarily conjugate". For a graph of any shape and any group it is Theorem 3.3 of Cavaleri and Donno, [arXiv:2111.12428](https://arxiv.org/abs/2111.12428), on gain graphs. See the [check of prior work](../prior/README.md).

## Checks

[check.py](check.py) tries all 46,656 pairs of laws on three readings in the group of permutations of three points. A single valued frame exists for 18,144 of them, exactly the pairs with conjugate loop products. It also checks the pointer statements on exact unitary matrices with complex rational entries.
