# How far apart can two accounts of one memory be?

[Study 26](README.md) · [Any number of labels](Readable.md) · [Proof inventory](lean.tsv)

Give two proposed accounts of a binary fact exactly the **same** underlying state $R$ and the **same** reader. Suppose they disagree about which states belong to each label. An ordinary observer with access only to $R$ cannot tell them apart. Quantify the ambiguity by giving a hypothetical validator even the correct label under each account. The validator then uses the same label-dependent test under both accounts.

The gap in its acceptance probabilities is at most
$$
 D(e,f)=\sqrt{e(1-f)}+\sqrt{f(1-e)}
$$
where $e,f$ are the two average probabilities that the fixed reader gives the wrong answer. **The bound is attained for every pair** of errors by two decompositions of the same maximally mixed qubit, each with equally likely labels. If the checks must commute with the reader, the sharp bound is $\min(e+f,2-e-f)$.

| Error in first account | Error in second | Largest gap | Largest compatible gap |
| ---: | ---: | ---: | ---: |
| 0% | 0% | 0% | 0% |
| 0% | 1% | 10% | 1% |
| 1% | 1% | 19.90% | 2% |
| 10% | 10% | 60% | 20% |
| 20% | 80% | 100% | 100% |

The gaps are differences in probabilities. The bound uses exact errors. If only upper limits are known, substitute those limits while their sum is at most one. Beyond that the best universal bound is one. Exact errors allow perfect separation for some model precisely when $e+f=1$.

## Why sharing the entire state matters

Write $W_+,W_-$ and $K_+,K_-$ for positive branches. In each case their sum is $R$. The reader effects $G_+,G_-$ add to identity. One test has two effects $T_+,T_-$ selected according to the proposed true label. They need not sum to identity. Write
$$
 X=G_+-G_-,\quad Y=T_+-T_-,\quad
 w(B)=\operatorname{tr}((W_+-W_-) B).
$$
Define $k$ in the same way for the second account. Both $X,Y$ are Hermitian contractions. Then $w(X)=1-2e$, $k(X)=1-2f$ and the signed probability difference equals $(w(Y)-k(Y))/2$. The last identity uses equality of the two sums. The [one-reader comparison](Readable.md) has a different premise because the reconstructed blocks need not sum to the original state.

For every Hermitian $B$, positivity of both branches implies $w(B)^2\le\operatorname{tr}(RB^2)$. Expand the two nonnegative squares for $B-w(B)I$ and $B+w(B)I$ against the respective branches and add. Apply this to $B=tX+Y$. For every real $t$,
$$
 (tw(X)+w(Y))^2\le t^2+2ct+1,\qquad c=\operatorname{tr}(R(XY+YX))/2.
$$
The same $c$ works for the other account. Nonpositivity of the quadratic discriminant yields
$$
 (w(Y)-cw(X))^2\le (1-c^2)(1-w(X)^2).
$$
The analogous inequality for $k$ uses the same center coefficient $c$. Subtract and use Cauchy–Schwarz in the plane with unit vector $(c,\sqrt{1-c^2})$. Dividing by two gives $D(e,f)$. For compatible checks, compare each account to the same static prediction and add the two errors. Swapping the reader answers gives the second bound.

## Equality examples

Let the reader measure the coordinate basis. For the positive label use the two real qubit vectors
$$
 (\sqrt{1-e},\sqrt e),\qquad (\sqrt{1-f},-\sqrt f).
$$
In each account give that vector weight $1/2$ and its orthogonal complement the remaining $1/2$. Both averages are $I/2$. The optimal validation uses the positive direction of the difference of the two projectors for the positive label and the complementary direction for the negative label. The proof constructs the direction including when the difference is zero.

For compatible validation with $e+f\le 1$, take a reader that always says positive. The two accounts assign their negative labels to disjoint populations of masses $e,f$. The validator can identify whether the label agrees with the first account everywhere those assignments differ. For larger error sums reverse the reader. These are examples in a degenerate space where the projections preserve the charges. More restrictions on the reader or validator can reduce the attainable gap.

**The true label is additional information.** It does not follow that a resident in this qubit universe can run the validation. In particular a resident cannot verify the reading error with the same notebook as its only source of truth. This calculation limits even a comparison with an independently supplied correct answer.

## Verification

* [Binary effects](formal/CompareSigns.lean), [variance](formal/CompareVariance.lean), [common moment](formal/CompareMoment.lean), [angle bound](formal/CompareAngle.lean) and [two-account theorem](formal/CompareBinary.lean).
* [Qubit pairs](formal/CompareQubit.lean), [attainment](formal/CompareReach.lean), [error limits](formal/CompareCeiling.lean), [compatible bound](formal/CompareCompatible.lean), [diagonal states](formal/CompareClassical.lean) and [compatible attainment](formal/CompareClassicalReach.lean).
* [Numerical check](checks/compare_reader.py) optimizes the two validation effects independently by diagonalizing the branch difference. It tests 300 random cases and 961 exact pairs.

The formulas concern a binary branch. An unrestricted extension of the same formula to larger alphabets would require a separate argument.
