# Can the observer just look up both answers?

[Study 26](README.md) · [Isolated and joint readouts](Tag.md) · [Calibration](ObserverSources.md)

**Sometimes.** A bit flip changes the comparison with a reference from certain agreement to certain disagreement. A stored answer and its opposite can reproduce that change. Rotating the bit into a complementary basis gives a less dramatic change in that comparison. Yet with an additional reference test it rules out *every* proposed record of both answers on the specified system. This is a distinction about access to quantum information. Both examples still have stationary descriptions.

## Which alternative is being tested?

Fix a finite system, its source, and a separate calibrated reference. A reader gets a classical label $l$ from a single quantum measurement on the system with positive operators $G_l$ summing to $I$. The choice of question only selects which function of $l$ to report. Neither the production of $l$ nor its decoding can use the reference result. The same measurement must work for either question.

The label may have any finite number of values. A randomized decoding can split labels into the possible pairs of answers with the corresponding conditional probabilities. The two signed readings are therefore
$$
 A=\sum_l a_l G_l,\qquad B=\sum_l b_l G_l,\qquad a_l,b_l\in\{-1,1\}.
$$
A reader with an auxiliary system in a fixed independent state still induces positive effects adding to identity on this system. A reader retaining quantum information to measure differently according to the setting is a **different** model. A source correlated with the choice, an uncalibrated reference, conditioning on successful trials, or access to the reference label would each need a separate analysis.

Take $P$ to be a sharp yes/no question and $0\le F\le I$ another effect. The target signed readings are $U=2P-I$ and $2F-I$. Joint measurability with one sharp observable is known to be equivalent to commutation. For two unbiased qubit measurements on orthogonal axes the exact noise region is also known. [Heinosaari, Reitzner and Stano, Proposition 8](https://arxiv.org/pdf/0811.0783v2#page=16) and [Busch and Heinosaari, Proposition 4 and Eq. 55](https://arxiv.org/pdf/0706.1415v2#page=13)

Here we ask how little data the resident needs for the test. We prove the following results directly in finite matrix algebra.

## One fixed source and four comparisons

Use a maximally entangled pair of dimension $n>0$ as in [the signal test](Tag.md). The reference has **one** measurement with six effects. Transpose each matrix below and divide by three.
$$
 P,\quad I-P,\quad F,\quad I-F,\quad UFU,\quad I-UFU.
$$
They sum to the identity after scaling. The weight for signed answer $X$ and reference label $R$ is $\operatorname{Re}\operatorname{tr}(RX)/(3n)$. This is the joint frequency of yes and that label minus the joint frequency of no and that label. All trials stay in the denominator.

| Setting | Compare the signed weights at labels | Target answer |
|---|---|---|
| First | $P$ and $I-P$ | $U$ |
| Second | $F$ and $UFU$ | $2F-I$ |

**A fixed record can reproduce these four numbers exactly if and only if $PF=FP$.** In that case the four pairwise products of the effects for yes and no give a working record for every input. If $P$ and $F$ commute with a charge $H$, the pair is stationary for $H\otimes I-I\otimes H^{\mathsf T}$. The six reference effects, target readings and compatible record all respect this conservation law. The rejected rival need not respect it. The test assumes that the chosen reference and readings are available within the universe.

## How far can a noisy record go?

Put $W=F-UFU$ and $w=\operatorname{tr}(W^2)$. Form the differences of the pairs of signed weights in the table, in the order shown, and multiply both by $3n$. This gives $r=\operatorname{Re}\operatorname{tr}(UA)$ and $d=\operatorname{Re}\operatorname{tr}(WB)$. Every record obeys
$$
 w r^2+n d^2\le n^2 w.
$$
The target gives $r=n$ and $d=w$. Substitution forces $w=0$, precisely commutation. This proof needs only two contrasts. It puts no unbiasedness or sharpness condition on the proposed record.

**Proof of the bound.** For real $x,y$, let $M_l=x a_l U+y b_l W$. Since $UW=-WU$, $M_l^2=x^2 I+y^2 W^2$ for every $l$. Sum the nonnegative traces of $(I-M_l)G_l(I-M_l)$ to obtain
$$
 0\le n-2(xr+yd)+n x^2+w y^2 .
$$
Use $x=r/n$, $y=d/w$ when $w>0$. If $w=0$, $W$ vanishes and $d=0$.

**When $W^2=I$ the bound is sharp.** The normalized contrasts $r/n,d/n$ must lie in the closed unit disk. Every point $(x,y)$ in it comes from the four record effects
$$
 G_{ab}=(I+axU+byW)/4,\qquad a,b=\pm1.
$$
Their signed readings are $xU$ and $yW$. Thus equal positive contrasts reach $1/\sqrt 2$ and no higher. This is a probability bound. Finite data would require confidence limits to establish a violation.

## Connection with the resident’s device

For an unread complete command with branches $K_l$, the effective question is $F=\sum_l K_l^\dagger P K_l$. If the resident compares with a fixed binary reference $Q^{\mathsf T}$ as in the previous test, write $D(P,Q)$ for disagreement. The off and on effects are $D(P,Q)$ and $D(F,Q)$. Their commutator is
$$
 [D(P,Q),D(F,Q)]=[P,F]\otimes I.
$$
So the same criterion works there. To apply the four comparisons to that larger system, the test requires a calibrated entangled reference **for the entire input pair**. The original matched pair alone does not provide the four comparisons.

For a bit, take $P$ to read the first basis value. The flip gives $F=I-P$ and permits a record. Write $Z=2P-I$ and let $X$ exchange the basis vectors. The reversible command $(Z+X)/\sqrt{2}$ gives $2F-I=X$ and $W=X$, attaining both ideal contrasts. The record bound is violated. An alternative that selects one of two quantum effects according to the setting still fits exactly by [the single joint measurement construction](Tag.md). Ruling out an answer list leaves that possibility intact.

## Proofs and checks

* [Signed scores](formal/AnswerForm.lean), [reflection](formal/AnswerReflection.lean), [target values](formal/AnswerScore.lean), [squares](formal/AnswerSquare.lean), [inequality](formal/AnswerInequality.lean), [necessity](formal/AnswerFour.lean) and [converse](formal/AnswerJoint.lean).
* [Reference trace](formal/AnswerWitness.lean), [six effects](formal/AnswerLabels.lean), [one-state test](formal/AnswerInside.lean), [disk construction](formal/AnswerDisk.lean) and [exact region](formal/AnswerRegion.lean).
* [Reversible command](formal/AnswerTurn.lean), [bit example](formal/AnswerExample.lean), [pulled effects](formal/AnswerDirect.lean), [comparison criterion](formal/AnswerCriterion.lean), [observed contrasts](formal/AnswerContrasts.lean) and [numerical checks](checks/answer_table.py). The formal alternative is a parent measurement with deterministic decoders. The reductions from randomized decoding and independent auxiliary systems above are mathematical explanations of its scope.
