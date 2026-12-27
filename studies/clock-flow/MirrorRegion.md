# What if the clock controls are imperfect?

[Study 26](README.md) · [Exact comparison](MirrorOrder.md) · [Classical competitor](PhaseDisk.md) · [Inventory](lean.tsv)

**If the hidden controls fail each single test at most 1% of the time, they fail the product test at least 96.04% of the time.** This is attainable. If the controls are allowed to spread their errors evenly across all three tests, the smallest possible average is **25%**. The ideal operations have zero rejection on every test.

Here the resident retains the coherent reference, clocks and notebook. The rival acts only on an inaccessible register of a common joint state. Its two individual unitaries must also supply their matrix product, with the same phase convention as in the [exact comparison](MirrorOrder.md). These hypotheses matter. Assigning independent operations to whole commands evades the bound.

## A decision from the three rates

Call the two settings $U,V$ and the rival settings $C,E$. Let $a,b,c$ be the rejection probabilities for $U,V,UV$ against $C,E,CE$, respectively. Set
$$
 p=1-2a,\qquad q=1-2b,\qquad r=1-2c.
$$
For the two clocks a triple of rates is possible **if and only if**
$$
 p^2\le1,\quad q^2\le1,\quad (r+pq)^2\le(1-p^2)(1-q^2).
$$
If the resident tests $VU$ against $EC$ as well, use its bias in place of $r$ in a second copy of the same inequality. The two inequalities together are sufficient, even for the **same** two controls on the **same** pure source.

Three consequences give useful experimental comparisons.

| Known or chosen | Sharp consequence |
|---|---|
| $a,b\le\epsilon$ with $0\le\epsilon\le1/2$ | $c\ge(1-2\epsilon)^2$, attained at $a=b=\epsilon$ |
| Uniform choice of $U,V,UV$ | Minimum mean and minimum worst rate both $1/4$, attained together |
| Uniform choice of $U,V,UV,VU$ | Minimum mean $7/32$, attained by rates $(3/8,3/8,1/16,1/16)$. Minimum worst rate $1/4$, attained by four equal rates |

In the last row, adding a setting changes the weighting. The rival gains by accepting more errors on the singles in exchange for fewer errors on both products. Giving the two product orders a **combined** weight of one third restores the 25% guarantee. The equal-rate example proves no distribution on these four settings can guarantee more. The Lean proofs cover the four-rate region and the displayed extrema. The weighting observation follows by averaging the two three-setting inequalities.

These are probabilities under a specified model. An observed sample proportion is uncertain, and using it here would require assumptions about sampling, dependence between trials and calibration.

## Proof of necessity

The lower bound works for arbitrary finite dimension and any density $R$ with $(UV+VU)R=0$. No full-rank or purity assumption is needed. For a joint extension $S$, write $M=\sqrt S$. Suppress tensor identities in the products below. The same anticommutation holds on $M$, by lifting the zero on the marginal to the joint support. Use three real unit vectors in the Hilbert space of matrices with pairing $\operatorname{Re}\operatorname{tr}(X^\dagger Y)$,
$$
 P=VCM,\qquad X=VUM,\qquad Y=CEM.
$$
Their pairings are $\langle P,X\rangle=p$, $\langle P,Y\rangle=q$ and $\langle X,Y\rangle=-r$. In the middle identity we use $VC=CV$. The proof of the matrix inequality needs only this one commutation between proposals. The minus sign comes from anticommutation on the occupied space.

Apply Cauchy–Schwarz to $X-pP$ and $Y-qP$. This gives exactly the determinant inequality. Two useful consequences are
$$
 4(a+b+c)-3=\|P-X-Y\|^2,\qquad
 c\ge (1-a-b)^2.
$$
The second follows by bounding $(p+q)^2$ by $2(1-r)$. It holds even if the rates of the single tests differ.

## Why every allowed rate is possible

For attainment assume also $[U,R]=[V,R]=0$, as in the clock example. Start with the pure state whose coefficient matrix is $\sqrt R$ and give the hidden system a neutral qubit in $|0\rangle$. The new source remains pure and stationary for the compensating charge. Use
$$
 C=U^{\mathsf T}\otimes D,\quad E=V^{\mathsf T}\otimes F,\qquad
 D=\begin{pmatrix}p&s\\s&-p\end{pmatrix},\quad
 F=\begin{pmatrix}q&t w\\t z&-q z w\end{pmatrix}
$$
where $s=\sqrt{1-p^2}$, $t=\sqrt{1-q^2}$ and $|z|=|w|=1$. Both matrices are unitary. The single biases are $p,q$. The product biases are
$$
 -pq-st\,\operatorname{Re}z,\qquad -pq-st\,\operatorname{Re}w.
$$
Each phase can be chosen independently. If $st=0$ the allowed interval is already a point. The enlarged hidden register needs dimension at most twice that of the resident's system. All unitaries preserve the specified balanced charge whenever the intended operations preserve the original charge.

The probabilities therefore distinguish classes of controls with a quantitative margin. None of the algebra requires a moving present or an external time coordinate. The interpretation still relies on the same control being used in the individual and compound settings and on a specified reference phase.

## Verification

* [Real Gram inequality](formal/MirrorGram.lean), [matrix comparison](formal/MirrorTriangle.lean), [arbitrary extension](formal/MirrorSupport.lean) and [bias](formal/MirrorBias.lean).
* [Fixed state](formal/MirrorFlag.lean), [charge and rates](formal/MirrorRates.lean), [reflections](formal/MirrorCoordinates.lean), [two phases](formal/MirrorDials.lean), [both orders](formal/MirrorBoth.lean) and [conserving realization](formal/MirrorRealize.lean).
* [Calibration](formal/MirrorThreshold.lean), [classification for the resident](formal/MirrorComplete.lean), [four settings](formal/MirrorFour.lean) and [clock tests](formal/MirrorClocks.lean).
* [Numerical check](checks/mirror_region.py) covers 256 stationary constructions including endpoints and 100 random mixed extensions.
