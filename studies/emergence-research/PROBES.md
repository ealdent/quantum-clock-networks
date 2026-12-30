# What if only the yes probabilities on separate inputs are known?

Static measurement data determine a generator exactly in [the comparison model](COMPARISON.md). The stability of this conclusion depends sharply on **which inputs can be tested**. Distinguish the probes used to learn the comparison from the later state whose evolution is to be predicted.

Let $R$ act on two copies of $\mathcal H=\mathbb Cg\oplus L^2(0,\infty)$ as before. The rival is $R'=(V\otimes V)R(V\otimes V)^*$, with $H'=VHV^*$, and $H=0\oplus M_x$. Both are ideal models. We only know that their yes probabilities differ by at most $\epsilon$ **on every allowed calibration probe**. For $t\ne0$, $p,E>0$ fixed, compare the two predicted channels at $t$ in trace distance on inputs with $\operatorname{Tr}\rho H^p\le E$. An arbitrary external reference is allowed for prediction. In this note there is no bound on calibration energy.

| Allowed pure probes for calibration | Sharp worst-case prediction error as $\epsilon\downarrow0$ |
|---|---|
| All, i.e. full operator norm control | $\Theta(\epsilon^{\min(1,p/2)})$ by [the graph estimate](DYNAMICS.md) |
| Schmidt rank at most $r$, for **any finite** $r=r(\epsilon)\ge1$ | $\Theta(\epsilon^{\min(1,p/4)})$ |
| Entanglement entropy at most $s$, for any finite $s=s(\epsilon)\ge0$ | $\Theta(\epsilon^{\min(1,p/4)})$ |
| All independent products $f\otimes k$ | $\Theta(\epsilon^{\min(1,p/4)})$ |
| Only identical inputs $f\otimes f$, for all unit $f$ | $\Theta(\epsilon^{\min(1,p/4)})$ |

Thus at bounded **mean energy** the exponent drops from $1/2$ to $1/4$. At bounded **second moment** it drops from $1$ to $1/2$. This gap persists even for calibration budgets growing arbitrarily fast, provided they stay finite at each accuracy. The adversarial pairs of models may also vary with the budget. The conclusions are uniform over models, with no fixed lower bound on the widths of spectral features. No sample complexity or ability to query all these states in a laboratory is implied.

[Adding a preparation energy budget](BUDGETS.md) can prevent convergence altogether. [Comparing the two energy scales](COMPARABLE.md) gives a condition for restoring a quantitative guarantee.

## 1. Upper bound from identical inputs

Write $D=R'-R$ and $Q(f)=\langle f\otimes f,D(f\otimes f)\rangle$. By homogeneity the hypothesis on identical inputs says $|Q(f)|\le\epsilon\|f\|^4$. For unit $f,k$, averaging over the three cube roots of unity gives
$$
     \frac13\sum_{\omega^3=1} Q(f+\omega k)
       =Q(f)+Q(k)+4\langle f\otimes k,D(f\otimes k)\rangle .
 \tag{1}
$$
Both effects are supported on the symmetric subspace. The average of $\|f+\omega k\|^4$ is $4+2|\langle f,k\rangle|^2\le6$. Thus the product discrepancy is at most $2\epsilon$. A uniform bound on products is exactly a bound on $\|K_{R'}(f)-K_R(f)\|$ for each $f$.

Use [the essential norm identity](OPERATOR.md#2-identifying-the-ground-with-a-linear-error-bound) to get $\|P_g-P_{Vg}\|\le4\epsilon$. Changing the first input from $g$ to $Vg$ therefore costs at most another $4\epsilon$ in operator norm. Since the ground slice equals the resolvent plus half the ground projection,
$$
        \|B'-B\|\le8\epsilon,\qquad
        B=(2+H)^{-1},\quad B'=(2+H')^{-1}.
 \tag{2}
$$
Let $U=U_t$, $U'=U'_t$ and $Z=U'-U$. There is a two-sided Duhamel estimate
$$
        \|B' Z B\|\le |t|\|B'-B\|.
$$
Indeed differentiate $B'U'_{t-s}U_s B$ in $s$ on any vector. The possibly unbounded generator factors occur only in $H'B'=I-2B'$ and $HB=I-2B$, giving derivative $i U'_{t-s}(B-B')U_s$. Strong differentiability and continuity after these bounded factors justify integration. Also
$$
        Z B-B' Z=U'(B-B')-(B-B')U .
$$
Multiplying the last identity on the right by $B$ proves
$$
           \|Z(2+H)^{-2}\|\le8(1+|t|)\epsilon .
 \tag{3}
$$
Apply the [moment cutoff argument](DYNAMICS.md#6-state-predictions-including-external-references) with energy squared, equivalently splitting $2+H$ at $[8(1+|t|)\epsilon]^{-1/2}$. This proves all the upper bounds for restricted probes. The improvement by one power in [the full comparison theorem](DYNAMICS.md#4-controlling-all-energies-without-losing-a-logarithm) uses genuinely stronger measurements.

## 2. The part of the comparison that tests entanglement

In normalized sum coordinates write $S^*\xi=L\xi+J\xi$. The leg map $L$ has value $\xi(0,0)$ at zero and at positive $s$,
$$
       (L\xi)(s)=\frac{z_\xi(s)}{\sqrt{2+s}},\quad
       z_\xi(s)=\xi(0,s)+\xi(s,0),\qquad
       (J\xi)(s)=\frac{\int_0^s\xi(x,s-x)\,dx}{\sqrt{2+s}} .
$$
Here $J\xi$ vanishes at the atom. These maps are restrictions of a contraction on two orthogonal input sectors. The yes probability is $\|(L+J)\xi\|^2$ and $\|z_\xi\|\le\sqrt2\|\xi\|$.

Let $F\subset[B_0,\infty)$ have finite Lebesgue length $m$ and exclude the atom. Let $T$ act unitarily inside $L^2(F)$ and identically outside. Set $W=T\otimes T$ and take $V=T^*$. For $\|\xi\|\le1$ of Schmidt rank at most $r$, the following bound separates the leg change from a small remainder.
$$
 \begin{split}
 \big|\langle \xi,(R'-R)\xi\rangle
      -\langle z_\xi,(T^* k T-k)z_\xi\rangle\big|
      &\le 13\sqrt{r m/(2+B_0)},\\
        & k=M_{1/(2+x)}\quad\text{on the positive axis}.
 \end{split}
 \tag{4}
$$
In fact the squared leg norm changes by exactly the subtracted term. For the other terms use two estimates.

* The subspace of pairs with at least one coordinate in $F$ contains the range of $W-I$. In the positive interior of any sum fiber, the length of the affected set is at most $2m$, zero below $B_0$. Thus $\|J(W-I)\|\le2\sqrt{2m/(2+B_0)}$ by Cauchy–Schwarz and integration over sums.
* For almost every $s$, the integral in $J$ before normalization has modulus at most $\sqrt r$. Expand into normalized product vectors with Schmidt coefficients. Cauchy–Schwarz bounds each convolution by one and the sum of the coefficients by $\sqrt r$. Thus $\|1_F J\xi\|\le\sqrt{r m/(2+B_0)}$.

Replacing $JW\xi$ by $J\xi$ changes the squared norm by at most three times the first estimate. The cross term left over is bounded by $2\|L(W-I)\xi\|\|1_F J\xi\|$ since the leg change is supported in $F$. Use $\|L(W-I)\|\le2$ and $6\sqrt2+4<13$.

## 3. A worst-case pair with the same ground

Fix $a=\pi/|t|$. Exchange two intervals $I=[B,B+l]$ and $I+a$ by translation, where $l<\min(a/2,1)$, leaving everything else fixed. Take $B=4\sqrt{a/\epsilon}$ and $F=I\cup(I+a)$. On this support the multiplier $k$ changes by at most $a/(2+B)^2$. The leg contribution in (4) is therefore at most $\epsilon/8$. Choose $l>0$ so small that $13\sqrt{2rl/(2+B)}\le\epsilon/4$. This is possible for **every finite** $r$.

A later input can be $\sqrt{1-w}\,g+\sqrt w\,v$ with $v$ any unit vector supported in $I$ and $w=\min(1/2,E/(B+1)^p)$. The ground term is unchanged and the two evolutions on $v$ differ by exactly a minus sign. The output trace distance is
$$
             2\sqrt{w(1-w)}=\Theta_{p,E,t}(\epsilon^{p/4}).
 \tag{5}
$$
The bound is sharp through $p=4$. For larger $p$ the linear lower bound from [the dilation example](DYNAMICS.md#7-matching-lower-bounds) already works under full operator norm control. In this construction the two energy scales even remain within a ratio tending to one at every energy. The obstruction in (5) is not caused by a rival mapping low input to arbitrarily high energy.

## 4. Which other restrictions have the same rate?

The same construction works whenever the pure probe class contains all identical inputs and has **uniformly small Schmidt tails** for each $\epsilon$. Write $\lambda_j$ for the nonincreasing squared Schmidt coefficients. The condition is
$$
       \lim_{r\to\infty}\sup_{\xi\ {\rm allowed}}
                        \sum_{j>r}\lambda_j=0
$$
with the class fixed while taking this limit. Choose $r$ so the tail is at most $(\epsilon/8)^2$. The unnormalized truncation changes the vector norm by at most $\epsilon/8$ and the quadratic form by at most $\epsilon/4$, since $\|R'-R\|\le1$. Equation (4) applies to that truncation. In particular, entropy at most $s$ nats implies tail at most $s/\log(r+1)$ because $\lambda_j\le1/j$. Mixtures of the allowed pure probes give the same conclusion by linearity.

In any fixed finite dimension a sufficiently large rank budget eventually tests every vector. Here the supremum includes arbitrarily narrow spectral sets in a continuum. The order of limits is consequential.

## 5. A measurement can be hidden even when its time law is unchanged

As a separate test, take $T=I-2P_F$ for $F=[2,2+l]$ on the excited axis. It commutes with $H$, hence $H'=H$ exactly. The leg term of (4) vanishes. But the comparisons become almost maximally separated in operator norm as $l\to0$. On each sum $s\in F$, the two legs change sign. The interior signs disagree with the original on a set of length at most $2l$. The inner product of the two normalized accepted directions has modulus at most $(|s-2|+4l)/(2+s)$. Their rank-one projections differ by the sine of this angle, tending uniformly to one on $F$. Taking the essential supremum proves the claim.

Thus even perfect prediction of the dynamics need not give good operator norm estimation of the comparison. Conversely, section 3 gives a lower bound on the error for the dynamics itself.

## 6. Earlier work and scope

The restricted discrepancy is the Schmidt-rank numerical radius of the difference of effects in the rank-limited case. See [Johnston and Kribs](https://arxiv.org/abs/1304.2328) [C334-4]. [Lami, Palazuelos and Winter](https://arxiv.org/abs/1703.03392) [C334-9] and [Lami](https://arxiv.org/abs/2102.01100) [C336-1] analyze data hiding, including continuous variables. Here one restricts the inputs to a fixed type of measurement and asks which aspects of a generator are identifiable. The norm promise concerns all allowed probes. [Zambrano et al.](https://arxiv.org/abs/2507.04500) [C335-2] address finite-sample measurement tomography, which is a different statistical problem. The specific proposed result is the sharp prediction gap in this table, with the independent role of the leg and interior terms in (4). The uncertainty in the exponent comes from the admissible inputs, even with ideal exact probabilities up to the stated uniform tolerance.

