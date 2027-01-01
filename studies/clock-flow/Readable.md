# What if the observer and its reader stay fixed?

[Study 26](README.md) · [Stationary pairs](Snapshot.md) · [Two accounts](Compare.md) · [Calibrated comparisons](Answers.md) · [Proof inventory](lean.tsv)

An observer's notebook is part of the universe. If an explanation says it records which branch occurred, what could the observer verify with it?

**Perfect reading.** Fix the state of the entire system available for inspection, including the notebook. Fix how the resident reads it. If ignoring the branch label gives this same state and the reader always recovers the label, then the state and the reader already determine *every* branch. No pair of such accounts can differ even in tests conditioned on the label.

**Imperfect reading.** There is a static prediction made from just the state and the reader. With average error $e$, the largest possible difference in acceptance probability between the branch account and that prediction is
$$
 b(e)=\frac{e+\sqrt{e(4-3e)}}{2}.
$$
For checks commuting with the corresponding reader effects the sharp bound is $e$. At $1\%$ error the unrestricted bound is about $10.46$ percentage points. A check exploiting quantum coherence can be much more sensitive than a check made on a separate register.

## What is held fixed?

Let $R$ be a density matrix, stationary with respect to the specified charges. Include the memory, all clocks and every further degree of freedom the resident may inspect. The resident's reader is a fixed positive operator valued measurement with effects $G_i$, $\sum_iG_i=I$. A proposed account associates each label $i$ with a positive unnormalized state $W_i$. Its probability is $\operatorname{tr}W_i$. Require
$$
 \sum_i W_i=R,\qquad e=1-\sum_i\operatorname{tr}(G_i W_i).
$$
There is no time index. The $W_i$ may come from a proposed history, a measurement, conditioning on a remote label, or a static partition. This includes the output of any intervention that leaves $R$ unchanged on average. Stationarity alone does not imply invariance under an arbitrary intervention. The theorem requires equality of full states, which is stronger than agreement on a list of clock readings.

Give the validation test even the **true label** as side information. It may use an arbitrary effect $0\le A_i\le I$ on all registers for each label. Its acceptance probability would be
$$
 p=\sum_i\operatorname{tr}(A_i W_i).
$$
A resident without access to the true label can do less. In particular, a single test $A$ applied without the label gives exactly $\operatorname{tr}(AR)$ under every account.

## A static comparison with the same reader

Set $L_i=\sqrt{G_i}$ and use
$$
 \widehat W_i=L_i R L_i,\qquad
 p_0=\sum_i\operatorname{tr}(A_i\widehat W_i)=\operatorname{tr}(R D),
 \qquad D=\sum_i L_i A_i L_i.
$$
Here $0\le D\le I$. It commutes with every charge commuting with the reader and the checks. The formula gives a single test on the original state for any proposed validation. It contains no hidden branch matrices. The square-root prescription defines the comparison, with no claim that every physical reader makes that update. At nonzero error $\sum_i\widehat W_i$ need not equal $R$.

When $e=0$ each positive term $\operatorname{tr}((I-G_i)W_i)$ vanishes. This implies $G_i W_i=W_i$. Likewise $G_iW_j=0$ for $i\ne j$. Thus
$$
 W_i=G_iR=RG_i=L_i R L_i,\qquad W_iW_j=0\quad(i\ne j).
$$
The commutation with $R$ is a conclusion. No projective or repeatable reader is assumed. This also shows why a perfectly readable branch label inside a *pure* unchanged global state is trivial. Nonzero mutually orthogonal positive summands require distinct directions in the range. Perfect correlations between two subsystems of a pure entangled state are possible. Selecting their classical outcomes generally changes the full state if the label is then ignored.

## The sharp stability estimate

The proof bounds $p-p_0$ first. For one branch write $S=W_i$, $s=\operatorname{tr}S$, $F=G_i$, $A=A_i$, $\ell=s-\operatorname{tr}(FS)$. Since $S\le R$,
$$
 \operatorname{tr}(AS)-\operatorname{tr}(A\sqrt F R\sqrt F)
 \ \le\ d=\operatorname{tr}(AS)-\operatorname{tr}(A\sqrt F S\sqrt F).
$$
With $M=\sqrt S$, $N=\sqrt F M$ and the real Hilbert–Schmidt inner product,
$$
 2d-\ell=\langle M+N,(2A-I)(M-N)\rangle .
$$
The operator $2A-I$ is a contraction. Cauchy–Schwarz bounds the square of this expression by
$$
 (2s-\ell)^2-4\langle M,N\rangle^2\ \le\ \ell(4s-3\ell)
$$
since $\sqrt F\ge F$ gives $\langle M,N\rangle\ge s-\ell$. Sum the resulting bounds and use Cauchy–Schwarz again with $\sum s_i=1$, $\sum \ell_i=e$. Replacing each $A_i$ by $I-A_i$ gives the other side. If $A$ and $F$ commute, the one-branch cost is at most $\ell$ directly from $0\le(I-F)A\le I-F$.

If the unread sum differs from the proposed stationary state by at most $\delta$ in probability for every effect, add $\delta$ to the unrestricted bound. Small error in a restricted test family only suffices when it also bounds the particular effect $D$.

## Why the constants cannot improve

Use a qubit in the pure state with amplitudes $(\sqrt{1-e},\sqrt e)$ and assign all cases to the first proposed label. Read in the coordinate basis. A check accepting just the first label has gap $e$. To see the larger gap, compare the first branch with the first static block. Their difference is
$$
 \begin{pmatrix}0&\sqrt{e(1-e)}\\ \sqrt{e(1-e)}&e\end{pmatrix}.
$$
Accept the positive eigendirection on the first label and never accept on the second. The positive eigenvalue is $b(e)$. Lean constructs a projection at every $0\le e\le1$, including the degenerate endpoint. The example is deliberately simple. It limits any universal bound without extra assumptions about label frequencies, the reader or its disturbance.

## What this establishes

This is a statement about the information available in a specified stationary description. If a transition account is compatible with the hypotheses, there is no extra prediction in the perfectly readable branches beyond what the present state and reader supply. The result does not show that every transition is impossible, that every record has an actual history, or that a resident can estimate $e$ from this state alone. Calibration of an error against a hidden label is separate physical information.

For the relation between reading success and disturbance see [Winter, Lemmas I.4–I.5](https://arxiv.org/pdf/quant-ph/9907077#page=10). [O’Donnell and Venkateswaran](https://arxiv.org/pdf/2103.07827#page=1) bound disturbance conditioned on a sequence of successful projections. Here the error is averaged over the candidate labels and the comparison keeps the full labeled state, including failures.

* [Trace pairing](formal/RecallForm.lean), [Cauchy–Schwarz](formal/RecallCauchy.lean), [positive contractions](formal/RecallPositive.lean), [contrast](formal/RecallContrast.lean) and [one branch](formal/RecallBranch.lean).
* [Source](formal/RecallSplit.lean), [uniform bound](formal/RecallUniversal.lean), [one static effect and state drift](formal/RecallSingle.lean), [orthogonality](formal/RecallNull.lean), [exact reconstruction](formal/RecallExact.lean) and [commuting checks](formal/RecallCommute.lean).
* [Qubit projections](formal/RecallPlane.lean), [two-label reader](formal/RecallExample.lean), [optimality](formal/RecallSharp.lean) and [numerical tests](checks/resident_reader.py).
