# What if the notebook has no calibrated answer basis?

[Study 26](README.md) · [Calibrated question](Commands.md) · [Two copies](Paired.md) · [Two clocks](Shifts.md) · [Inventory](lean.tsv)

The [one-eighth test](Commands.md) uses a known relative phase. Here every rival may use an arbitrary unitary answer encoding for each command, including different signs for each label. The command register remains identifiable. There is a test independent of both answer bases, and a limit when those encodings fluctuate.

| State of two notebooks | Yes probability for the same exchange test |
| --- | --- |
| Two independent copies of the two-clock notebook | $1/2$ |
| Two independent copies from any fixed sharp account with four answers and fixed unitary encodings | At least $33/64$ |
| The specific sharp decoder below, with a shared fair sign across both copies | At least $33/64$, numerically $5/8$ |
| The same decoder with independent fair signs | $1/2$, with the entire joint matrix identical to the first row |

The bound $33/64$ is optimal for the unrestricted four-answer comparison. The example attaining it need not fit additional data such as the observed frequencies of individual answers.

## The invariant

Let $K_i,T_j$ be the two complete families of branches, $R$ the source, and $n$ the number of answer labels per command. Include both commands coherently with equal amplitudes. Discard the remaining system. In the density of the command and answer registers the off-diagonal command block is $D/2$ with
$$
 D_{ij}=\operatorname{tr}(K_i R T_j^\dagger).
$$
Independent unitary encodings $P,Q$ of the answers change $D$ to $PDQ^\dagger$. The sum of the squared absolute entries $\|D\|_{\rm HS}^2$ stays the same.

In an account with one state and a sharp question for each command, before encoding all entries of $D$ sum to one. This follows by summing both resolutions of identity. Cauchy–Schwarz gives
$$
 n^2\|D\|_{\rm HS}^2\ge 1 .
$$
Two independent uniform classical labels attain equality. Put the uniform density on a pair of $n$-valued systems. Ask for the first coordinate in one command and the second in the other. Every entry of $D$ is $1/n^2$.

In the balanced two-clock example, **every entry of $D$ is zero**. More generally take a sharp binary question commuting with the source. Compare repeating it directly with repeating it across a unitary giving opposite answers with certainty. A cross term in the trace can survive only if the initial answers agree, because the source commutes with the question. It can also survive only if the final answers agree, by orthogonality and cyclicity. The two requirements are incompatible. The conclusion survives any choice of answer bases.

## One question on two independent copies

Let $X$ denote the notebook density. On two notebooks define $G$ to exchange them on basis vectors with different commands and to act as zero for equal commands. This operator is Hermitian with $G^3=G$. Use the binary effect $(I+G)/2$. Its probability on $X\otimes X$ is
$$
 \frac12+\frac{\|D\|_{\rm HS}^2}{4}.
$$
It depends on neither the hidden dimension nor the original basis of the answer labels. The command basis is fixed. The notebooks are neutral, so this question needs no access to the remaining clocks. A probability gap gives a statistical distinction. There is no certain verdict from one trial.

## Why independence and a fixed device both matter

The [decoded questions](Twins.md) put opposite labels on one command and agreeing labels on the other. They are ordinary sharp questions of the same source. Call their joint notebook $X_+$ and let $X_-$ be the same construction with a sign reversal on just one command. Both are allowed fixed encodings.

The actual two-clock notebook is exactly $(X_++X_-)/2$. Consequently no single linear statistic has a strict one-sided gap against **all** such encodings. If the same fair sign is shared by two notebooks, the pair has exactly the right one-copy marginals. Its exchange probability is nevertheless bounded away from the independent clock prediction.

If the sign is sampled independently for each notebook, the entire state of **any finite number** of these notebooks agrees with the independent clock prediction. The proof distributes the tensor product over the uniform mixture of all sign assignments. Every joint measurement on those registers gives the same probabilities. This conclusion concerns notebooks alone. It allows an inaccessible classical label to vary the phase between preparations. It does not require changing either sharp question.

[Retaining the clocks](SourceSign.md) distinguishes an independent random sign from a sign correlated with the energy. The latter reproduces the whole joint state.

A stationary description can contain either joint matrix. Establishing the preparation and coherence assumptions requires information beyond the single observed notebook.

## Verification

* [Vanishing clock block](formal/InterferenceCross.lean), [encoding](formal/InterferenceEncoding.lean), [invariant and bound](formal/InterferenceBound.lean), [reduced state](formal/InterferenceBook.lean) and [normalization](formal/InterferenceRotate.lean).
* [Exchange observable](formal/InterferenceGate.lean), [rate](formal/InterferenceScore.lean), [clock threshold](formal/InterferenceClock.lean), [uniform example](formal/InterferenceAttain.lean) and [optimality](formal/InterferenceExact.lean).
* [Random phase](formal/InterferenceRandom.lean), [sharp decoder](formal/InterferenceSigns.lean), [shared sign](formal/InterferenceCoin.lean), [tensor products](formal/InterferenceCopies.lean) and [all finite copies](formal/InterferenceEvery.lean).
* [Numerical check](checks/answer_rotation.py) tests 30 independent pairs of basis changes, five optimal bounds and the shared and independent sign models.
