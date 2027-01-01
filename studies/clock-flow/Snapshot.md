# How much change can a complete snapshot leave open?

[Study 26](README.md) · [Related experiments](ObserverSources.md) · [Candidate devices](OrbitRecord.md)

A resident reads a bit that is zero with probability $0.8$. Include their entire notebook, reference system and apparent memories in the description. Suppose a proposed relation between configurations must preserve this distribution, with no other restrictions. It could keep the bit fixed everywhere. It could also exchange the two values with total probability $0.4$. The sharp limit follows because only $0.2$ of the weight can go from zero to one and the same amount can go back.

**Even a record that differs on every proposed link can be consistent with a frozen account of what the observer sees.** We give an exact bound and then a quantum example with the same state, same two registers and same measurement operators. The quantum example also compares two contacts, including disturbances caused by measuring.

## What is held fixed?

A snapshot is one complete configuration $i$ with probability $p_i$. A proposed link law is a nonnegative table $w_{ij}$ with both marginals $p$. A label $d_i$ such as a sharp energy must agree at both ends of each occupied link. A reader's mark $b_i$ can be any function of the configuration. No origin, duration, orientation or sequence of measurement settings is needed to specify a table.

If one adopts a trajectory interpretation, $w_{ij}/p_i$ for $p_i>0$ supplies a conditional rule for the adjacent configuration. In a frozen interpretation the same kind of table can describe two coexisting cells. Neither interpretation follows just from writing the table.

For any single-configuration response $f$, even one that reads every internal record,
$$
 \sum_{ij} w_{ij} f(i)=\sum_i p_i f(i)=\sum_{ij}w_{ij}f(j).
$$
The frozen law $w_{ij}=p_i\mathbf 1_{i=j}$ always satisfies this. The restriction to one configuration matters. Granting a test of the link itself is a new resource.

## Sharp range for any chosen mark

Let $P_e$ be the mass in sector $d=e$ and $P_{er}$ the mass there with $b=r$. Exactly the following probabilities of different marks are possible, **even if the link law must be symmetric**.
$$
 0\ \le\ \Pr[b_i\ne b_j]\ \le\
 1-\sum_{e,r}\max(0,2P_{er}-P_e).
$$
Here mass sums to one. Distinct complete configurations may carry the same mark. For different marks on every occupied link, the criterion is $2P_{er}\le P_e$ for each sector and mark. The result allows arbitrary couplings inside a sector. Additional support or dynamical restrictions could reduce the range.

**Proof.** For one sector split it into $A$, where the mark is $r$, and its complement $C$ in that sector. Row and column sums give
$$
 w(A,A) = 2P_{er}-P_e + w(C,C).
$$
This proves each lower bound on agreement. Minimize total agreement on the compact set of tables. If there are positive entries in both squares, swap a positive amount of their destinations. The two new entries both cross the cut. This preserves all marginals and conservation, and strictly decreases agreement. Thus a single optimum attains every bound simultaneously. Averaging with the reversed table preserves the score. Mixing with the frozen table gives every intermediate value.

## A comparison on the same quantum universe

Give both cells the same Hilbert space, let $F$ exchange them, and form
$$
 R=\sum_{ij} w_{ij}|ij\rangle\langle ij|
$$
from any symmetric table. This density commutes with $I-F$. The exchange also preserves every identical additive energy on the two cells. With $\hbar=1$, **if** ordinary time evolution is supplied, $I-F$ generates $F$ at parameter $\pi/2$ by its two eigenspaces. That observation uses an external evolution postulate. None of the comparisons below use the parameter.

* Reading both cells in the basis in the stationary state gives $w_{ij}$.
* Reading the first, exchanging the cells and reading the first again also gives $w_{ij}$.
* Ignoring any interventions, $FRF^\dagger=R$. Even a joint measurement on the full state gives the same probabilities. A basis assignment $(i,j)$ can be exchanged while the density operator remains exactly fixed. There is no claim that $R$ changes as a density matrix.

The comparison admits arbitrary instruments at the two contacts. Write $X,Y$ for one Kraus branch of each. The sequential branch operator factors as
$$
 K_{XY}=(Y\otimes I)F(X\otimes I)=F(X\otimes Y).
$$
Hence $K_{XY}^\dagger K_{CD}=X^\dagger C\otimes Y^\dagger D$. In particular **every branch probability agrees on every joint input**, even away from stationarity. Sums of branches preserve the probability equality. An adaptive choice of the second operator can be compared path by path if the same choice is allowed in the alternative. For independent settings the two simultaneous local readers suffice. For coherent sums, the displayed cross terms give a matching joint effect. Implementing that joint effect locally is a separate issue.

This comparison fixes the source and all the individual instruments. It compares two ways to address the cells. It does not say that removing $F$ while continuing to address only the first cell would give the same result. The conditional final states are exchanged. A resident with an independent marker for the output cell can have a different experiment.

## What the example settles

An observer with these records and two-contact probabilities cannot infer succession from them alone. We did not declare an arbitrary notebook to be a solution of an unspecified new law. The exchange example fixes a stationary state and a Hamiltonian and compares actual operator formulas. The model does **not** yet explain how an internal observer realizes the contacts or knows these were contacts with the very same system. The first interpretation posits them. The alternative uses two available sites. No conclusion here excludes all conceivable internal tests.

## Evidence

* [Marginals](formal/SnapshotLaw.lean), [compactness](formal/SnapshotChoice.lean), [symmetric optimizer](formal/SnapshotMin.lean), [exchange](formal/SnapshotSwitch.lean), [improvement](formal/SnapshotImprove.lean), [block sums](formal/SnapshotBox.lean), [sharp corners](formal/SnapshotBound.lean), [total agreement](formal/SnapshotActivity.lean) and [exact range](formal/SnapshotRange.lean).
* [Exchange matrix](formal/SnapshotSwap.lean), [stationary density](formal/SnapshotState.lean), [arbitrary branch effects](formal/SnapshotContact.lean) and [sharp readings](formal/SnapshotRead.lean). Lean proves the matrix comparisons. The optional exponential interpretation and their physical scope are written arguments.
* [Independent numerical check](checks/snapshot_pairs.py) uses linear programming on the directed transportation problem and complex instruments through dimension nine.
