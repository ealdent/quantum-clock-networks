# Does a clock need more than one system to tell time?

24 December 2026 · Research notes · Unreviewed, with Lean checks

**In one exact sense it does.** Take the rest of the universe as a single undivided system, and a stationary vector with a dial fixes only the weight of each reading. Divide the rest into two parts, and the entanglement between the parts at each reading is the same in every description that respects the division. A history in which that entanglement changes cannot be redescribed as one in which nothing happens. The statement uses the solutions of the constraint and nothing else, and it holds for the ideal continuous clock, where the uniqueness theorem of the main note fails.

Part of [Which part of a quantum clock fixes the history?](../README.md) No priority is claimed. The ingredients are standard facts about entanglement under operations on separate parts. What this note does is use them to answer the main note's question: which statements about change survive every permitted change of description.

## Frames that respect a structure

A frame redescribes the system separately at each reading, $W=\bigoplus_k g_k$. In the main note every $g_k$ is allowed. Suppose instead the system carries some structure, and the frames that respect it are those whose $g_k$ all lie in a group $H$. Three statements hold for any group and any subgroup ([Restricted](Restricted.lean)).

| Statement | Lean |
|---|---|
| A law gives one element $u_k$ for each tick. Frames from $H$ can turn it into the law in which nothing changes exactly when every tick already lies in $H$. | `freezable_iff` |
| Frames change the accumulated relation $U_n=u_{n-1}\cdots u_0$ into $g_n U_n g_0^{-1}$. Any quantity unchanged by multiplication with $H$ on both sides has the same value in every such description. Two laws are related by frames from $H$ exactly when a single $h$ in $H$ puts every $U'_n\,h\,U_n^{-1}$ in $H$. | `accumulated`, `invariant`, `related_iff` |
| A history of conditional vectors can be made constant by frames from $H$ exactly when all its values lie in one orbit of $H$. Any quantity constant on the orbits is the same in every such description, reading by reading. | `still_iff`, `orbit_invariant` |

With $H$ the whole group these are the main note's negative results for an open dial: every law can be stopped and every history of vectors of equal length can be made constant. A smaller $H$ leaves more standing.

## Two parts

Let the rest of the universe be a pair, $\mathcal H_1\otimes\mathcal H_2$, and let $H$ be the frames that act on each part separately, $a\otimes b$. Write the conditional vector at one reading as a matrix $X$, with rows for the first part and columns for the second. A frame on the parts sends $X$ to $aXb$ (`frame_as_matrix`). The state of the first part alone is $XX^\dagger$.

| Statement | Lean ([Entangle](Entangle.lean)) |
|---|---|
| A frame on the parts changes the state of the first part by a change of its basis only: $XX^\dagger\mapsto a\,XX^\dagger a^\dagger$. | `reduced_local` |
| The characteristic polynomial of $XX^\dagger$ is unchanged. Its roots are the entanglement spectrum. | `spectrum_local` |
| The weight of the reading and the purity of the first part are unchanged. | `weight_local`, `purity_local` |
| If two readings have different purity, no frames on the parts carry the two conditional vectors to one vector. | `not_still` |

By the Schmidt decomposition, two vectors of a pair with the same entanglement spectrum are related by a unitary on each part. That step is standard. It is not formalized in this folder. For complex matrices the [divisions](../divisions/README.md) note proves it in Lean ([Schmidt](../divisions/Schmidt.lean) `same_iff`). With it the list is complete:

> Given a stationary vector, a dial and a division of the rest into two parts, the frames that respect all three leave the entanglement spectrum at every reading unchanged, and they can change everything else.

The weight of a reading is the sum of its spectrum, so the earlier invariant is included.

**Example.** Two two-level parts and two readings. At the first reading the conditional vector is $|00\rangle$. At the second it is $\tfrac35|00\rangle+\tfrac45|11\rangle$. Both have length one, so a frame with no regard for the parts makes the history constant (`mix_orthogonal`, `mix_stops`). The purities are $1$ and $337/625$ (`purities`), so no frames on the parts do (`changes`).

## The law

The frames on the parts form a subgroup (`productUnits`), so the first table applies.

- **A law can be stopped exactly when no tick joins the parts.** If every tick is the controlled flip, no frames on the parts stop the law (`cnot_not_product`, `cnot_clock`).
- **What a law keeps.** For the accumulated relation of two two-level parts, the squared coefficients of its decomposition into products of operators on the parts are unchanged by frames at both ends. The [script](check.py) confirms this exactly in 144 cases. For a single accumulated relation Makhlin's three invariants are the complete list. For several at once they are not, because the frame at the first reading is shared (`related_iff`).
- **A law fixes more than one history does.** Exchanging the two parts is not a product, so that law cannot be stopped. Its history from the vector $|01\rangle$ has no entanglement at any reading and can be stopped, by flipping both parts at odd readings. The script checks both.
- **Each part in its own picture.** When the clock part $d$ differentiates and each frame removes its own part's term, the product frame removes the sum: $g_1g_2\,(d+s_1+s_2)=d\,g_1g_2$ (`product_frame`). Conversely, whatever a product of two frames removes is the sum of what each removes alone (`parts_only`). An interaction between the parts is never removed.

**The ideal clock.** The frame $g(\tau)=e^{i\tau s}$, the trivialization map of the [rigidity](../rigidity/README.md) note, freezes an ideal clock with system energy operator $s$. It acts on each part separately at every reading exactly when $s=s_1\otimes 1+1\otimes s_2$ plus a constant. The reason is that a continuous one-parameter family of products has a generator of that form, and `parts_only` is the algebraic step. So the frame that defeats the uniqueness theorem is a frame on the parts only when the parts do not interact. With an interaction, the most a frame on the parts can do is remove each part's own energy operator. That is the interaction picture, and the entanglement spectrum is the same in it as in any other.

## What this adds to the main question

| What is given | What no permitted frame can change |
|---|---|
| A stationary vector and a dial | The weight of each reading |
| The same and a division of the rest into two parts | The entanglement spectrum between the parts at each reading |
| A law for each tick, and the division | Whether each tick acts on the parts separately, and every quantity of the accumulated relation that is blind to factors on the parts |

1. **A clock and one undivided system do not tell time on the solutions alone.** This is the main note's first conclusion.
2. **A clock and two parts that become more or less entangled do.** The change needs no rule for which observable at one reading is the same observable at the next. It is a comparison of spectra, and spectra need no such rule.
3. **The ideal clock is not an exception.** The statement is about one reading at a time and never uses the clock's energy operator. For the same reason it does not need the clock to be free of interaction with the rest. The readings may then have different weights, and the spectrum at each reading is still unchanged.
4. **Only interaction counts.** Whatever each part does by itself can be absorbed into the description. A universe of parts that never interact has no invariant history of this kind, however fast each part moves.

Under the hypothesis of the [uniqueness theorem](../rigidity/README.md) the frame is one fixed $g$. If it must also respect the parts, the system's energy operator is fixed up to a change of basis on each part and a constant.

**How fast.** For a vector of length one and a tick $u$, the purity changes by at most $4\,\lVert u-a\otimes b\rVert$ for any unitary product $a\otimes b$, because purity changes by at most four times the distance between two such vectors and the product leaves it alone. A tick close to a product moves the invariant little. This is a written estimate and is not optimal.

## Applied to the JT clock

At fixed fractions the [JT constraint](../jt/README.md) is a clock energy alone, so the conditional matter vector is the same at every reading up to a phase. A quantity constant on the orbits of a group of frames is then constant along the dial in every description reached by frames from that group (`orbit_invariant`). So no division of the matter that the JT frames respect can show change.

The two-qubit model of the [relative comparison](../../../processed/jt-observer/exchange/Relative.md) is a case. Its boost is a sum of one term for each material qubit, with levels 0, 1, 1, 2. The frame to fixed affine distance, $e^{isK/\hbar}$, therefore acts on each qubit separately, and the entanglement between the two qubits is the same at every reading under both rules. The script checks this at quarter turns, and checks that a boost with a joint level would break it.

An invariant history for the JT clock needs a division that these frames do not respect, given independently of the rule for what stays the same. Matter within a fixed affine distance of the tip against matter beyond it is one. In the still description at fixed fractions that cut moves through a fixed state. The theory does supply such divisions, and also divisions of the opposite kind: see [cuts](../cut/README.md). For the scalar field in its vacuum, the mutual information across a buffer and between the two rays is in the [field](../field/README.md) note.

## Any structure at all

The orbit statement answers the question for any structure, not only parts. Only the reading weights survive exactly when the frames that respect the structure carry every vector of length one to every other. The connected groups of unitaries that do this were classified by Montgomery and Samelson and by Borel. As I recall that list, they are the full unitary group, its subgroup of determinant one and, in even dimension, the groups that keep a quaternionic structure. Every other structure leaves an invariant history. I did not recheck the list against a source, and it plays no part in the results above.

## Limits

- **The division is assumed.** Nothing here says where it comes from. Zanardi, Lidar and Lloyd take it from the observables that can be measured. Cotler, Penington and Ranard show that a generic energy spectrum allows at most one division in which the Hamiltonian is local. That needs the system's energy operator, which the frozen description sets to zero, so the solutions and the dial do not single out a division. Under the hypothesis of the uniqueness theorem the spectrum of the system's energy operator is fixed, and their result would then supply the division where one exists. That chain is not checked here. Otherwise the division is a further thing given, like the constraint off its solutions in the main note.
- **Two parts only.** With three or more parts the same proof makes the spectrum of every group of parts invariant. The complete list of invariants is not known in general.
- **Pure vectors only.** Mixed states of the pair are not treated.
- **Finite matrices.** The Lean statements are for finite matrices over a commutative ring with a conjugation. For a continuous dial the statement is applied at each reading, and questions of domain are not treated.
- **Written only.** The claim about the freezing frame, the estimate of the rate and the remark on general structures. The completeness step is written here and proved in Lean in the [divisions](../divisions/README.md) note, for complex matrices.

## Prior work

- The Schmidt decomposition and the invariance of entanglement under unitaries on the parts are in any textbook of quantum information.
- Makhlin, [arXiv:quant-ph/0002045](https://arxiv.org/abs/quant-ph/0002045), gives the complete invariants of an operation on two two-level systems up to operations on each. Nielsen and coauthors, [arXiv:quant-ph/0208077](https://arxiv.org/abs/quant-ph/0208077), use the decomposition of an operator into products.
- Dür, Vidal, Cirac, Linden and Popescu, [arXiv:quant-ph/0006034](https://arxiv.org/abs/quant-ph/0006034), measure an interaction by the rate at which it creates entanglement.
- Page and Wootters place time in the entanglement between the clock and the rest. The quantity here is the entanglement between two parts of the rest, conditioned on the reading. It is not new. Page, [arXiv:gr-qc/9303020](https://arxiv.org/abs/gr-qc/9303020), computes the entropy of each of two coupled spins at each reading of a clock spin. Marletto and Vedral, [arXiv:1610.04773](https://arxiv.org/abs/1610.04773), specify the arrow of time "by the increase in entanglement between the observer and the observed", two parts of the rest, as a separate postulate. Neither states its invariance under frames.
- Höhn, Kotecha and Mele, [arXiv:2308.09131](https://arxiv.org/abs/2308.09131), give the condition for the entanglement spectrum to agree before and after a change of reference system. That is a different operation from a frame at a fixed clock. They count a division as the same after an exchange of equal parts. With that convention the law that exchanges the two parts, in the examples above, can be stopped.
- Zanardi, Lidar and Lloyd, [arXiv:quant-ph/0308043](https://arxiv.org/abs/quant-ph/0308043). Cotler, Penington and Ranard, [arXiv:1702.06142](https://arxiv.org/abs/1702.06142).

The identifiers were confirmed by search. Except for the last two items, the papers were not reread for this note, and the descriptions are from their abstracts and from memory. A later [check of prior work](../prior/README.md) read the passages that matter. It found every ingredient in print and no statement of the result.

## Files

| File | Contents |
|---|---|
| [Restricted.lean](Restricted.lean) | The three group statements, the subgroup of frames on the parts, the controlled flip, each part in its own picture. Ten audited declarations. |
| [Entangle.lean](Entangle.lean) | Invariance of the entanglement spectrum, weight and purity, the two-reading example. Eleven audited declarations. |
| [check.py](check.py) | Exact arithmetic: 224 cases of invariance, a ticking model of two two-level parts, the exchange example, the interaction content, the controlled flip over three finite fields, both group statements by exhaustion over the permutations of three things, and the two-qubit JT model. |
