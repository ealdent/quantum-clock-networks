# What two coexisting records can reveal

[Study 26](README.md) · [One sharp explanation](Partition.md) · [Coherent command](Coherence.md)

**Two fixed measurements suffice to check whether an unknown record has a single sharp explanation, with or without disturbance.** They depend on the sizes and identification of the two registers. Both conserve the sum of the two copies' charges. They commute, and can be specified as questions on one stationary joint state. No waiting period or order of inspection occurs in the formulas.

The equivalences use two independent instances of the same archive. There is a useful result without independence too. If the same sharp measurement wrote both records, the first test is fair even on an entangled input. What the resident can infer depends on which assumption is in force.

## Two exchanges

As in [the classification](Partition.md), write $X_{ij}=K_iR K_j^\dagger$ and $W_i=X_{ii}$. A complete archive $X$ consists of one system and its label. Suppose the joint state is $X\otimes X$.

Let $D$ project onto **different labels**, $S$ exchange the two remaining systems, and $F$ exchange the two entire archives. The signed observables are $DS$ and $DF$. Their values are $0,1,-1$. The corresponding yes/no effects are $(I+DS)/2$ and $(I+DF)/2$. These are algebraic definitions, so unwanted decoherence from first measuring the individual labels is never assumed. The exchanges commute with each other and with $D$.

The calculations use the exchange identity $\operatorname{tr}((A\otimes B)S)=\operatorname{tr}(AB)$, as in [Ekert and colleagues, equation 2](https://arxiv.org/pdf/quant-ph/0203016#page=2). Resolving the unequal labels gives

$$
 a=\langle DS\rangle=\sum_{i\ne j}\operatorname{tr}(W_iW_j),\qquad
 b=\langle DF\rangle=\sum_{i\ne j}\lVert X_{ij}\rVert_{\rm HS}^2 .
$$

All terms are nonnegative on this product. Thus the first yes probability is $(1+a)/2$ and the average of the two yes probabilities is $1/2+(a+b)/4$.

| Quantity | Equals zero precisely when |
| --- | --- |
| $a$ | One sharp measurement can reproduce the complete archive, possibly disturbing its input. |
| $b$ | All cross blocks between different labels vanish. |
| $a+b$ | One sharp measurement can reproduce the archive and preserve its input on average. |

The proofs allow singular sources, arbitrary finite label sets and even a nonunitary sum of the $K_i$. A positive expectation is a statistical separation. Neither probability by itself promises a conclusive single event.

## What survives correlations

Use the same apparatus on two systems in an arbitrary joint state. If the apparatus is a fixed sharp partition $C_i$, the first test gives exactly $1/2$. Indeed the compression of $DS$ contains factors $C_i^\dagger C_j$ for unequal labels, all zero. Even entanglement between the sources cannot change that result. A departure from $1/2$ excludes this account. It does not exclude choosing different partitions in different cases.

There is a stronger calibration statement. Suppose a table $K$ has a sharp explanation on $R$. Put $P$ equal to the support of $R$, and $U=\sum_i K_i$. A single family $C_i$ can be chosen with $K_iP=C_iUP$ for all $i$. It works on every density supported on $P$, with the input transformed by $U$. The first test is fair for the original table on **every joint input supported on $P\otimes P$**. Conversely fairness for all these joint inputs includes $R\otimes R$ and implies a sharp explanation on $R$.

## Same marginals, different conclusions

On a qubit let $Q$ be the projection onto $(|0\rangle+|1\rangle)/\sqrt2$ and $P$ the projection onto $|0\rangle$. Use the two-answer table $K_{ab}=P_bQ_a$. For either source $Q_a$ alone, one measurement suffices. Assign the fixed value $a$ and ask $P$. These two explanations use different assignments.

On the equal mixture $I/2$, both first answers with the same second answer leave the same nonzero conditional system state. No one sharp measurement explains the whole archive. Yet the archive is the equal mixture of the two individually explainable ones. **A single linear statistic bounded above on all sharp explanations must obey that same bound on this example.** A product of two copies changes what can be tested.

* Independent equal mixtures give a first yes probability of $5/8$.
* Share the random first sector between the two inputs. The two marginal archives are unchanged for every local effect, but the first yes probability falls to $1/2$.

Lean proves strict separation from $1/2$ for the product, exact equality for the correlated pair and equality of all marginal expectations. The [matrix check](checks/pair_records.py) evaluates the product probability directly. A fair answer on an arbitrary correlated pair cannot certify a fit on the marginal.

## What the test assumes

[Giving the alternative a hidden system](Unseen.md) makes the example above reproducible on a larger stationary source. The exchange of the visible systems leaves the hidden ones alone. The fixed-system test and that construction therefore ask different questions.

The observer needs two identified copies of the same kind of system, access to the indicated joint effects and a specified meaning for the labels. The equivalences concern the product law. Equality of the marginals cannot supply independence. All the distinguishing data may coexist in one joint stationary density. The exchange observable tests a proposed explanation for those data. Its expectation alone gives no history of how the data were acquired.

## Verification

* [Signed selection](formal/PairedSelector.lean), [invariance](formal/PairedInvariance.lean), [commuting effects](formal/PairedQuestions.lean), [product](formal/PairedCopies.lean), [exchange identities](formal/PairedReadout.lean), [zero tests](formal/PairedSigns.lean), [decision](formal/PairedDecision.lean) and [charges](formal/PairedCharge.lean).
* [Joint inputs](formal/PairedJoint.lean), [correlated null](formal/PairedCalibration.lean), [occupied support](formal/PairedOccupied.lean) and [equivalence](formal/PairedSector.lean).
* [Sector-dependent alternatives](formal/PairedAlternative.lean), [mixed source](formal/PairedQubit.lean), [marginals](formal/PairedMarginals.lean) and [counterexample](formal/PairedBoundary.lean).
