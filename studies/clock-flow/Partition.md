# Can a whole history be read from one property?

[Study 26](README.md) · [Two labels](Twins.md) · [Readable records](Readable.md) · [Coherent command](Coherence.md) · [Tests without knowing the state](Paired.md)

**Hide the notebook. Can a reader of the remaining quantum system recover its entire label without error?** If yes, one sharp measurement on a suitable source can reproduce the full joint quantum state of the system and notebook. This includes every phase visible to the resident. If no, every such one-measurement account fails. An additional test determines whether this one measurement can leave the source unchanged on average.

The label here can be the full string of alleged clock readings, interventions, outcomes and memories. The theorem allows one question with many possible answers. It fixes the system, its dimension and what counts as the notebook. It excludes neither a larger source with hidden data nor a general stationary quantum correlation.

## Two precise alternatives

For each label $i$ in a nonempty finite set let $K_i$ be a matrix on the same system. Assume $\sum_i K_i^\dagger K_i=I$ and let $R$ be a density matrix. Define
$$
 X_{ij}=K_i R K_j^\dagger,\quad W_i=X_{ii},\quad
 U=\sum_i K_i,\qquad S=URU^\dagger .
$$
The matrix $X$ is the entire record, with the system kept. Each $W_i$ already includes the probability of $i$. In a sequence of complete sharp measurements interspersed with unitary operations, summing over all answers **in amplitude** leaves the product of the unitaries. The first results also cover general tables where $U$ need not be unitary.

An alternative picks a single family of mutually orthogonal projections $C_i$ summing to identity. It stores the answer of that one sharp measurement, so the output blocks on a proposed input $B$ are $C_i B C_j$. The labels and phases have fixed meanings in this comparison. Coherently adding every block forces $B=S$. This rules out a fit using a different input. Whenever a fit exists $S$ is a density matrix. Requiring the original source imposes $S=R$.

| Proposed explanation | Necessary and sufficient condition on the record |
| --- | --- |
| One sharp measurement, possibly disturbing | $W_iW_j=0$ for every $i\ne j$. Equivalently some measurement on the remaining system alone reads the label perfectly. |
| One sharp measurement leaving the source unchanged | The first condition and $\sum_i W_i=S$. Equivalently the first condition and $X_{ij}=0$ for every $i\ne j$. |
| Same undisturbed account when $U$ is unitary | The off-diagonal blocks alone must vanish. Equivalently every row sum $K_i R U^\dagger$ must be positive semidefinite. |

In the second row, leaving the source unchanged means $[C_i,S]=0$ for every $i$. This is equivalent to $\sum_i C_i S C_i=S$. The first condition allows a general measurement (POVM) to certify readability. The construction of the alternative uses projections on the original system. When all the branches and the source commute with specified Hermitian charges, so do the reconstructed projections. The static account is one **fixed** measurement. A classical lottery over different measurements is a broader class.

## How the proof works

* A perfect reader forces the supports of the $W_i$ to be pairwise orthogonal by the [resident reader theorem](Readable.md). Assign the unused space to any label. The resulting projections obey $C_i W_j=\delta_{ij} W_j$. Positivity lifts this to $C_i K_jR=\delta_{ij}K_jR$, so $C_i U R=K_i R$. Taking the adjoint relation too gives $C_i S C_j=X_{ij}$ even between different records. Conversely the projections of any fit read their own output perfectly.
* For a perfect reader, the label average $\sum_i W_i$ is block diagonal in these projections. If it equals $S$, they commute with $S$. Conversely commutation kills every cross block, and then summing all blocks gives $\sum_i W_i=S$.
* Suppose now that $U$ is unitary. Write $D_i=K_i R U^\dagger$ for the row sums. They sum to $S$. When they are positive, completeness gives $\sum_i D_i^2=S^2$. The sum of $\operatorname{tr}(D_iD_j)$ over distinct ordered pairs vanishes. Each summand is nonnegative, so all supports are orthogonal. Their projections give the required undisturbed account. If the cross blocks vanish then $D_i=W_i$ is positive, closing the argument.

These are **matrix** conditions. Checking only the traces of the cross blocks is weaker. The distinction between decoherence and perfectly available records for mixed states also appears in [Halliwell, section 2A](https://arxiv.org/pdf/quant-ph/9902008#page=12). Here the reader is restricted to the retained system and equality is required on the whole output, including the labels.

## A joint measurement that detects a failure

Suppose $U$ is unitary and the proposed $X$ is known. Let $Z$ keep its diagonal blocks and zero every other block. A resident with joint access can ask
$$
 T=(I+X-Z)/2 .
$$
Since $X,Z$ are densities this is an effect. If the record labels are neutral, the effect conserves all inherited charges shared by the source and branches. Every block-diagonal alternative gives probability $1/2$. The proposed record gives
$$
 \operatorname{tr}(XT)=\tfrac12+\tfrac12\lVert X-Z\rVert_{\mathrm{HS}}^2 .
$$
Thus a single binary statistic separates every failure of the undisturbed fit from **all** such alternatives. A nonzero probability difference need not be decisive in one trial. This is a test of the matrix the resident has, independent of a choice of external time.

## Why the assumptions matter

* On a maximally mixed qubit, ask the computational question then the complementary one. Both unread questions preserve the source. The second answer leaves the same conditional state for either value of the first. There is no perfect reader of the pair on that qubit. Even the traces of every cross block vanish.
* A single sharp computational reading of an equal superposition is perfectly readable. It leaves coherence between the two labels in the joint state. The undisturbed account fails.
* A reset with $K_i=|0\rangle\langle i|$ on a maximally mixed qubit leaves a diagonal label and the same remaining system for either label. It has no single sharp fit. Here $U$ is nonunitary, which explains the extra condition in the second row.
* Hermiticity alone cannot replace positivity. The three amplitudes $2I/3,2I/3,-I/3$ are complete and sum to identity. Their row sums include a negative one.

## Verification

* [Definitions and row sums](formal/PartitionClass.lean), [trace argument](formal/PartitionTrace.lean), [supports](formal/PartitionSupports.lean), [complement](formal/PartitionRest.lean), [sharp completion](formal/PartitionComplete.lean) and [reconstruction](formal/PartitionRead.lean).
* [Equivalences](formal/PartitionEquivalence.lean), [unitary transport](formal/PartitionTransport.lean), [row test](formal/PartitionUnitary.lean), [bounded effect](formal/PartitionEffect.lean), [blocks](formal/PartitionBlocks.lean) and [observable gap](formal/PartitionDecision.lean).
* [Retained system](formal/PartitionConditional.lean), [lifting perfect readout](formal/PartitionLift.lean), [one-question criterion](formal/PartitionOnce.lean), [forced source](formal/PartitionForcing.lean) and [general classification](formal/PartitionCriteria.lean).
* [Numerical examples](checks/sharp_archive.py) include all four combinations of readability and absence of cross blocks and 90 complex tables. They check reconstruction on singular inputs as well.
