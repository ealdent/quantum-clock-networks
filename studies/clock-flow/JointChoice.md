# When a second site changes the direction of reachability

[Study 26](README.md) · [Two energy terms](TwoCosts.md) · [One-site order](LocalChoice.md) · [Energy test](WriteEnergy.md)

**The order disappears completely if a resident has suitable two-site control on a connected graph.** This holds even if the operation must conserve total energy on every input. All legal pure states are mutually accessible and every unitary on their span has an exact implementation as a product of these controls. This changes the physical access assumption while keeping both energy terms and the stationary state fixed.

## Precisely what is available?

For $n\ge2$, use the recovered sign coordinates of the [two-cost model](TwoCosts.md). Let $|0\rangle$ denote the entire blank word. Excess energy is the one-dimensional projector $P=|0\rangle\langle0|$. The legal space has dimension $2^n-1$.

Specify an undirected contact graph on the sites. At each edge allow either end to control an arbitrary two-dimensional unitary $V$ on the other end, conditional on the control bit being 1. In the recovered local algebras the operator is
$$
 (I-Q_i)+ Q_i V_j,\qquad Q_i=|1\rangle\langle1|_i .
$$
Every generator fixes the blank pointwise and commutes with total energy. The algebraic permission is to form finite products, with no ancillas. The graph, choice of controls and permission to compose are assumptions. In particular, the theorem gives no autonomous physical cause for a selected product to act.

**Theorem.** The following are equivalent.

1. The graph is connected.
2. The finite products are precisely the unitaries $U$ with $UP=P$.
3. Every unitary on the ground space, extended by identity on the blank, can be obtained this way.

A general energy-preserving unitary could also put a phase on the forbidden line. The target group here fixes that phase. Equivalence of the last two formulations follows by orthogonal direct sum. Even if all energy-preserving two-site gates are allowed and phases on the line are ignored, the claim about ground-space actions is unchanged.

## Constructive argument

1. **Move the control.** Three controlled bit flips exchanging control and target roles implement a swap. Exchanges along paths allow all pairs. This argument needs only contacts, not any geometry of elapsed times.
2. **Condition on several 1s.** Suppose $f$ is a conjunction of positive controls independent of two further sites $i,j$. To add bit $i$ to the condition for acting on $j$, take a unitary square root $V^2=U$. The three commuting target operations apply $V$ for $f$, $V$ for $s_i$, and $V^\dagger$ for $f\oplus s_i$. The exponent is $f+s_i-(f\oplus s_i)=2fs_i$. The last condition is obtained by flipping $i$ conditioned on $f$, using it as control, and undoing the flip. Induction begins with one positive control. For the square root, choose an individual root at each point of the finite spectrum. No Hamiltonian interpolation is required.
3. **Add the 0s.** To act on $f$ and $s_i=0$, apply the operation on $f$ and cancel it on $f$ and $s_i=1$. Induction realizes every exact pattern of the other bits containing at least one 1.
4. **Isolate two words.** Any two distinct legal words differing in just one bit have at least one 1 among their common bits. Step 3 mixes exactly this pair by an arbitrary $U(2)$, fixing the rest. The graph of nonempty words connected by single-bit differences is connected. One may fill the missing 1s to reach the full word, then reverse such a path. Conjugating by exchanges along these paths isolates any pair of distinct legal words.
5. **Reduce a general unitary.** At a chosen column, a two-row unitary sends $(x,y)$ to $(\sqrt{|x|^2+|y|^2},0)$. For a nonzero pair the rows can be taken proportional to $(\bar x,\bar y)$ and $(-y,x)$. Eliminate each unwanted coordinate without touching fixed columns or the blank. Correct the remaining phase with a two-row diagonal unitary that leaves its second row unaltered. There is always a second legal row. Repeat on the finite set of columns. Taking the adjoint of the reducing product gives the required operator.
6. **Why connectivity is necessary.** Across a cut with no contacts, every nonzero matrix entry preserves whether the sites on one side are all blank. This remains true under multiplication, including interference between intermediate states. Swapping two singleton words on opposite sides would violate it.

The square-root construction and reduction by two-level matrices use standard ideas from [Barenco et al., Lemma 6.1](https://arxiv.org/pdf/quant-ph/9503016#page=14) and [their discussion of exact decomposition](https://arxiv.org/pdf/quant-ph/9503016#page=27). The restriction to an excluded configuration matters here. In particular, an unconditional local flip would change the blank. [Marvian's charge-sector results](https://arxiv.org/pdf/2302.12466v3#page=6) use a different symmetry setting. The excess energy here is a global product projector.

## What does this say about time?

With one-site channels required only to preserve the legal sector, the relation on words is inclusion. With strictly energy-conserving one-site control, each word is isolated. With the above connected two-site control, **all** legal words are mutually reachable. All three descriptions have the very same stationary Hamiltonian and density matrix, even the same individual static energy terms. No inference from those data can use one of these three operational rules without justifying it. A clock need not be chosen to state any of them.

## Verification

* [PairBlock](formal/PairBlock.lean), [PairRoute](formal/PairRoute.lean), [PairControl](formal/PairControl.lean) and [PairSwitch](formal/PairSwitch.lean) prove the control identities, routing, preservation and removal of swap primitives.
* [PairRoot](formal/PairRoot.lean), [PairCombine](formal/PairCombine.lean), [PairMatch](formal/PairMatch.lean), [PairPlane](formal/PairPlane.lean) and [PairAccess](formal/PairAccess.lean) build every permitted two-level unitary.
* [PairPivot](formal/PairPivot.lean), [PairEliminate](formal/PairEliminate.lean) and [PairAll](formal/PairAll.lean) prove elimination, exact generation and conservation. [PairCut](formal/PairCut.lean) and [PairConnected](formal/PairConnected.lean) prove the converse.
* [PairBasis](formal/PairBasis.lean) and [PairPhysical](formal/PairPhysical.lean) return to the original Hilbert space. The main physical-coordinate theorem is `ClockFlow.TwoSite.realizes_all`.
* [pair_control.py](checks/pair_control.py) reduces random complex unitaries of dimensions 3, 7 and 15 using only adjacent controls. It checks each isolated two-level action and the final matrix. The construction is deliberately elementary, with no efficiency claim.
