# What changes when part of the universe is hidden?

[Study 26](README.md) · [A fixed visible system](Partition.md) · [Two copies](Paired.md) · [Inventory](lean.tsv)

**The same visible archive can rule out every single sharp reading on the visible system and admit a single sharp reading on a larger system.** There is an exact test for when this can happen. It also applies if the whole source is required to be pure and to lie in a zero-charge sector, provided a compensating hidden system is allowed.

## The criterion

Let $X$ be **any** density matrix of a visible system and a notebook. Its block $X_{ij}$ joins notebook labels $i,j$. The labels have a fixed meaning and basis. In the proposed explanation a source $S$ on the system and an inaccessible factor is read by mutually orthogonal projections $C_i$ summing to identity. The observable blocks must be exactly
$$
 X_{ij}=\operatorname{tr}_{\rm hidden}(C_i S C_j).
$$
The demand includes every possible joint inspection of the visible system and notebook. Even a fit using an arbitrary mixed source must satisfy $\operatorname{tr}_{\rm hidden} S=\sum_{ij}X_{ij}$. The observable part of that source cannot be chosen freely.

| Proposed account | Exact criterion with enough hidden space |
| --- | --- |
| One sharp reading, allowed to disturb the source | $\operatorname{tr}(X_{ij})=0$ for $i\ne j$. This is diagonality of the reduced notebook alone. A pure source suffices. |
| One sharp reading leaving the source unchanged on average | $X_{ij}=0$ for $i\ne j$. This is diagonality in the notebook labels even with the system retained. A mixed source is allowed here. |

Each necessity holds at **every** hidden dimension. For sufficiency a hidden copy of the visible system and notebook together always works. If the visible data already have the form $X_{ij}=K_i R K_j^\dagger$, a hidden copy of the system alone suffices for the first row. This construction gives upper bounds on space and makes no minimality claim.

## Why a trace can be enough

Taking the trace of $C_i S C_j$ brings $C_j C_i$ together. This gives the first necessary condition. If $C_i$ commutes with the source, the whole product vanishes for distinct labels.

For the converse, factor $X_{ij}=M_i M_j^\dagger$ by taking row blocks of $\sqrt X$. Regard the entries of each $M_i$ as the coefficients of a vector $v_i$ of the system and reference. Their scalar products are exactly the traces in the criterion. Thus the $v_i$ are orthogonal, including the possibility of zero vectors. Put $\psi=\sum_i v_i$. Its norm is one. Project onto the spans of the $v_i$, assigning any unused space to one label. On the source $|\psi\rangle\langle\psi|$ these projections give the blocks $|v_i\rangle\langle v_j|$. Summing over the hidden index recovers **every entry** of $M_i M_j^\dagger$.

If the visible cross blocks are already zero, discard the phase between the hidden branches by replacing the source with $\sum_i C_i S C_i$. The output seen by the resident is unchanged. This proves the second row.

The purification argument for perfect records of decoherent histories on a larger space appears in [Halliwell, section 2A, equations 2.4–2.5](https://arxiv.org/pdf/quant-ph/9902008#page=13). The comparison here asks for equality of the whole visible matrix, for a specification of the charges, and for the effect of requiring the source to be left unchanged.

## The same conservation laws

Let $A$ be any Hermitian charge of the system whose lift $\widehat A$ to the visible system and notebook commutes with $X$. The notebook is neutral. For the square-root construction, $A M_i=M_i\widehat A$. Consequently the pure source and each branch lie in the kernel of
$$
 A\otimes I-I\otimes\widehat A^{\mathsf T} .
$$
The single sharp device commutes with this charge. The **same** device and state work simultaneously for all these charges, even if the charges fail to commute with one another. Erasing the hidden phases preserves the zero sector.

The construction introduces a reference with the opposite transposed charges. It does not establish that the universe has such a reference or that a resident can operate on it. Specifying the whole Hilbert space and prohibiting additional factors gives the different [fixed-system criterion](Partition.md).

## Can the source be held fixed across settings?

For $X_{ij}=K_i R K_j^\dagger$ one can take $M_i=K_i\sqrt R$. If $U=\sum_iK_i$ is unitary and commutes with $R$, take $M_i=K_i\sqrt R\,U^\dagger$ instead. The visible blocks do not change, and $\sum_i M_i=\sqrt R$. Thus every table satisfying the trace test and these hypotheses uses the **same pure source** for a given $R$. Its projections may depend on the entire setting. The construction alone puts no locality or access restriction on that dependence.

In the [qubit example](Paired.md#same-marginals-different-conclusions) the two exchanges exclude a sharp reading on the qubit alone. Yet the cross blocks have zero trace. The [explicit reversal](formal/UnseenExample.lean) gives a sharp fit with a second qubit and the fixed purification of $I/2$. This matches the complete joint record visible to the resident. Independent copies of this fit therefore also match all visible two-copy experiments. The hidden system is outside the exchange performed in those experiments.

[Keeping interference across commands](Commands.md) gives a further exact test. A fixed source can fit every command separately and fail that test.

[Requiring separate local readings](Separated.md) imposes another condition. It matters whether the hidden device can couple to the visible system and know both settings.

## Verification

* [Partial trace and comparison](formal/UnseenBlocks.lean), [necessity](formal/UnseenNecessary.lean), [orthogonal vectors](formal/UnseenVectors.lean), [pure source](formal/UnseenSource.lean) and [charge conservation](formal/UnseenCharge.lean).
* [Square-root factors](formal/UnseenRoot.lean), [general equivalence](formal/UnseenUniversal.lean), [undisturbed sources](formal/UnseenQuiet.lean), [simultaneous charges](formal/UnseenConservation.lean), [fixed purification](formal/UnseenFixed.lean) and [qubit comparison](formal/UnseenExample.lean).
* [Numerical reconstruction](checks/hidden_readout.py) checks full matrices, vacant labels, noncommuting charges and a common source across different tables.
