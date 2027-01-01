# Beyond pairwise balance

The circle translation constraint requires the **weighted sum** of the charges to vanish. Requiring both circular occupations to coincide at every frequency is stronger. In particular the pattern with two positive quanta of frequency 1, one negative quantum of frequency 2 and nothing else is physical.

## Translation labels and single harmonics

[The exact reindexing](GowdyChargeIndex.lean) sends each finite occupation pattern in the global kernel bijectively to a neutral profile $m$ and independent pair levels $j$, both of finite support.
$$
 m_n=N_{+,n}-N_{-,n},\quad j_n=\min(N_{+,n},N_{-,n}),\quad
 \sum_{n\ge 0}(n+1)m_n=0 .
$$
The inverse adds the positive and negative parts of the charge to the common level. [The number basis](GowdyChargeBasis.lean) proves orthonormality and completeness of the level vectors in the original infinite radiation product.

At one harmonic write $d=|m_n|$, $w=8\pi(n+1)/k$ and $\lambda_j=\sqrt j\sqrt{j+d}$. [The embedding](GowdyChargeEmbed.lean) takes the full two-occupation evolution to the row
$$
 \partial_b x_j=\tfrac12\lambda_j x_{j-1}
 -\tfrac12\lambda_{j+1}x_{j+1}-i(j+d/2)we^b x_j.
$$
[The unitary evolution](GowdyChargeOp.lean) uses a coherent-state kernel raised to the power $d+1$ and the signed offset phase from [the row definitions](GowdyChargeBase.lean). [Coefficient derivatives](GowdyChargeJac.lean) hold for every input. [Strong derivatives](GowdyChargeStrong.lean) hold on the indicated dense span. The same distinction applies to the field shear.

These statements give the labels and the single-harmonic dynamics needed for a direct sum over all neutral profiles. They do **not** extend the previous infinite evolution, clock laws or commutant classification to that direct sum. The neutral charge profiles are potential extra observables invisible in the balanced calculation.

## Related checks

- [The homogeneous phase](GowdyVolumeUVZeroPhase.lean) at a fixed additional momentum $p$ has rate $2\pi p^2/k$, commutes with both existing propagations and is jointly continuous. [Narrow packets](GowdyVolumeUVNarrow.lean) justify taking a sharply peaked limit in an extra momentum variable. The outer integral over this variable remains separate work.
- [The direct measurement](GowdyVolumeUVFieldDisturb.lean) has a cost. For the specified instrument, if $B_e$ are its prefix branches, then $\sum_e|\langle y,B_e x\rangle|^2\to0$ for all fixed $x,y$. For normalized states this is the probability of passing a subsequent projection onto $y$ after discarding the record. It is compatible with almost sure estimation of log area. [A coherent coarse measurement](GowdySingleCoarse.lean) comes with a repeated-shot error estimate, without an assertion here of asymptotic gentleness.
- [Scalar separation](GowdyMeanDiscr.lean) gives an abstract decision test under its moment hypotheses. [The partition estimate](GowdyVolumeUVPartition.lean) treats growth of a scalar correction under the stated monotonicity, divergence and endpoint conditions. Neither auxiliary lemma requires postulating the full translation reduction.
