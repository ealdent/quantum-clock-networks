# A complete static law can hide a split frequency

For the clock family with a two-state Markov record in [HIDDEN-SIGNS](HIDDEN-SIGNS.md), the reflection $R_t=2P_t-I$ has mean zero and the law of each real combination $Q_f=\sum_t f_tR_t$ is symmetric on
$$
                     \pm\sqrt{\sum_{s,t}f_s f_t C(t-s)} .                        \tag{1}
$$
Can a stationary system have **exactly** these static distributions without obeying the same law of successive observations? Yes. At a simple occupied line it can even put **both signs** on one absolute frequency, forbidden for complete Markov records.

For finite support there is a complete matrix test and a simple criterion on the frequencies. At least three absolute frequencies are needed for a split in this class. A sharp example uses two eight-dimensional systems with simple spectra. All their static moments at all degrees agree. Their ordinary answer tables agree through length three. Four questions suffice to reveal the discrepancy.

## 1. The criterion

Take $C(t)=\sum_{a\in A}p_a\cos(at)$ where $A$ is a nonempty finite set of distinct positive frequencies, $p_a>0$, $\sum p_a=1$. As in [HIDDEN-SIGNS](HIDDEN-SIGNS.md), require a stationary unit preparation $g$ with simple occupied energy zero. Use all settings of the reflection orbit. Only the laws in (1) are supplied. Then

$$
 \boxed{\begin{array}{c}
 \text{Some compatible model puts positive mass at both }a,-a\text{ in }Rg\\
 \Longleftrightarrow\\
 \text{there exist distinct }b,c\in A\setminus\{a\}
        \text{ with }2a=b+c\text{ or }2a=|b-c|.
 \end{array}}                                                                     \tag{2}
$$

No assumption on the other levels of a competitor is needed. The answer is independent of the positive weights as an **existence of some split** statement. Its *size* depends on the weights. A one-sided explanation is always possible.

The condition in (1) itself can be imposed through degree four. With $K_f$ the quadratic form under the square root, the first, second and fourth conditions give
$$
                  \|(Q_f^2-K_f I)g\|^2=0 .
$$
This implies the entire law by applying further powers and using the vanishing first moment. Polarization gives
$$
         (R_s R_t+R_t R_s)g=2C(t-s)g .                              \tag{3}
$$
Compare this **one-vector** identity with the operator equation in [HIDDEN-SIGNS](HIDDEN-SIGNS.md#2-why-a-classical-transition-rule-forces-an-operator-algebra). Passing directly from (3) to the operator equation would erase the distinction.

## 2. Complete test for a proposed split

Write $E$ for the proposed finite signed support, omitting zero weights. A positive column $w$ on $E$ must satisfy $w_a+w_{-a}=p_a$ with absent entries counted as zero. For each **nonzero** sum $\nu$ of two distinct elements of $E$, look for a positive semidefinite real symmetric matrix $Y_\nu$ indexed by $E$ subject to
$$
 \begin{split}
 (Y_\nu)_{\bullet i}&=0
       &&\text{if }\nu-i\notin E\text{ or }\nu-i=i,\\
 (Y_\nu)_{\bullet i}&=-(Y_\nu)_{\bullet,\nu-i}
       &&\text{otherwise},\\
                \sum_\nu Y_\nu&=\operatorname{diag} w-ww^\top .
 \end{split}                                                                       \tag{4}
$$
These linear constraints on positive matrices are necessary and sufficient for the proposed $w$. They apply even when many edges have the same sum. Every feasible point has a finite model.

### Necessity

Let $X_i$ be the component of $X=Rg$ at energy $i$ and $\Pi_\nu$ the energy projection at $\nu$. The real Gram from (1) fixes the absolute masses by Fourier uniqueness, so $X=\sum_i X_i$ and $\|X_i\|^2=w_i$. Simplicity gives $\Pi_0 R X_i=w_i g$.

From (3) at $0,t$,
$$
            R U_t X+U_t R U_{-t}X=2 C(t)g .
$$
At each nonzero energy $\nu$, the two coefficient lists imply
$$
      Z_{\nu i}:=\Pi_\nu R X_i=-Z_{\nu,\nu-i},                       \tag{5}
$$
with missing terms zero. This also shows that there is no continuous remainder in these particular columns. Explicitly, project outside zero and the finitely many pair sums. Write $v_i$ for the remaining part of $R X_i$. The identity there is $\sum_j e^{-ijt}v_j+\sum_j e^{ijt}U_t v_j=0$, with $j$ the energy index. Multiply by the opposite phase for any one term of the first sum and take Cesàro means. All terms of the second sum average to zero by the spectral theorem on that complement. Hence every $v_i$ vanishes.

The real Gram of the $Z_{\nu i}$ gives $Y_\nu$. Orthogonality of the full images $R X_i$ and subtraction of the fixed components $w_i g$ give (4). Taking real parts loses no feasibility, since the next construction works over real coordinates.

### Sufficiency

Take orthogonal unit first vectors $e_i$ and $X_i=\sqrt{w_i}e_i$. In separate spaces at the energies $\nu$, realize the real Gram matrices $Y_\nu$ by vectors $Z_{\nu i}$. Equation (4) implies the vector antisymmetries by zero squared norm. Add just one unit $g$ at zero. Give the $e_i$ energies $i$. Repeated nonzero energies across the spaces are allowed. The map
$$
                    X_i\longmapsto w_i g+\sum_\nu Z_{\nu i}
$$
is an isometry into a perpendicular space by (4). Let $R$ interchange each vector and its image and use either reflection on any leftover orthogonal complement. It is a self-adjoint involution. The images sum to $g$ by antisymmetry, so $Rg=\sum_i X_i$. Identity (5) now proves (3) at all lags by direct substitution. Fairness and (1) follow. Any period of the first orbit is respected by all the added levels. The occupied line is simple.

## 3. The exact resonance condition

For a split $a,-a$, the off-diagonal entry on the right of (4) is $-w_a w_{-a}<0$. At least one matrix on the left must contribute. It must have both partners $\nu-a,\nu+a$ in $E$, distinct in absolute value since $\nu\ne0$. Neither partner can have absolute value $a$ by the zero-sum and self-pair exclusions. Their difference is $2a$. This proves necessity of (2).

For sufficiency choose signed $u,v$ from the other two absolute frequencies with $v-u=2a$. Put $w_a=A_+$, $w_{-a}=A_-$ with $A_++A_-=p_a$. Keep one sign per other frequency, including $w_u=B,w_v=D$. Choose a positive split sufficiently small on one side that
$$
                             h=A_+A_-\le BD .                     \tag{6}
$$
Let $L_{rs}$ denote the outer square of the coordinate difference $\mathbf e_r-\mathbf e_s$. The target $\operatorname{diag}w-ww^\top$ equals the sum of $w_rw_s L_{rs}$ over unordered pairs. Ordinarily the summand belongs to $Y_{r+s}$. To remove the forbidden pair $\{a,-a\}$, make the following changes.

1. Omit that summand. At $\nu=a+u=-a+v$, use the two columns of the matrix $F=(\mathbf e_a-\mathbf e_u,\mathbf e_{-a}-\mathbf e_v)$ together, replacing their two summands by
   $$
                     F\begin{pmatrix} A_+B & -h\\-h & A_-D\end{pmatrix}F^\top .
   $$
   The middle matrix is positive semidefinite by (6).
2. Increase the coefficients of $L_{a v}$ and $L_{-a,u}$ by $h$ each. Decrease that of $L_{uv}$ by $h$. All are nonnegative. Leave the remaining summands unchanged.

The change has zero total. This follows by expanding the two cross terms, or by checking every off-diagonal entry and the zero row sums. All the other pairs have nonzero sum. The construction remains valid if separate summands use the same nonzero energy. This proves (2).

**Sharp amount on four signed frequencies.** If $E=\{a,-a,u,v\}$ as above, (6) is necessary too. The only two disjoint pairs with equal sums are $\{a,u\}$ and $\{-a,v\}$. Their two-column cross entry is forced to be $-h$ by the missing $a,-a$ pair. This forces the remaining coefficient on $L_{uv}$ to be $BD-h\ge0$. Thus all splits are possible if $p_a^2\le4BD$. Otherwise the smaller split weight is at most $(p_a-\sqrt{p_a^2-4BD})/2$, and every amount up to that endpoint is attainable.

This test has an immediate consequence for [the fourth-moment result](HIDDEN-LINE.md). The single hidden direction in that theorem cannot simply be replaced by an arbitrary number of hidden directions. Even taking all powers of all sums in the present example would not repair such an extension.


## 4. What can the reader find out in three questions?

The construction in section 2 can always preserve parity. Use $+1$ on the sector containing $g$ and the output vectors, $-1$ on the first vectors, and, if needed, match leftover output vectors to new input vectors of nonzero energy. These added levels cause no problem with stationarity. The parity then commutes with $U_t$ and anticommutes with $R$. All odd words have zero expectation.

Under this symmetry, (3) already implies the Markov law through **three** questions at arbitrary settings. Write $A,B,D$ for the three reflections, $c=C(t_D-t_B)$ and $J=BD+DB-2cI$. For the outcome $b=\pm1$ in the middle, let $E=(I+bB)/2$. The deviation of the next signed mean from the Markov prediction is controlled by
$$
                E D E-bc E=(b/2)EJ ,\qquad EJ=JE.
$$
This annihilates $g$, proving the two-answer law as well. After the first reading the only possibly nonzero contribution to the quadratic form is therefore on $Ag$. The term with $BJ$ vanishes there by parity. The term with $J$ vanishes since
$$
   \operatorname{Re}\langle BAg,DAg\rangle
    =\operatorname{Re}\langle -ABg+2c_{AB}g,-ADg+2c_{AD}g\rangle=c,
$$
where $c_{AB}=C(t_A-t_B)$ and likewise for the other subscripts. This proves the result without assuming that any conditioning event is positive.

Conversely, the Markov law through **four** answers forbids a split. The calculation in [HIDDEN-SIGNS, section 2](HIDDEN-SIGNS.md#2-why-a-classical-transition-rule-forces-an-operator-algebra) gives the anticommutator equation on $g$ and on every $R_tg$. For the finite support here, use cosine and sine combinations to get the relations for a mode $D$ on that same span. To justify using combinations, if $\sum a_t R_tg=0$ with real $a_t$, then $(\sum a_t R_t)^2$ is zero on that span. Self-adjointness makes the combination itself zero there. Thus the modes act unambiguously on the span. One may equivalently use Fourier averages on it.

In particular $D^2 g=0$, $(D^*D+DD^*)g=g$ and the latter anticommutator is the identity on $Dg$. Covariance and simplicity give $D^*Dg=\lambda g$. Consequently
$$
           Dg=DD^*Dg+D^*D^2g=\lambda Dg.
$$
The norm squared of $Dg$ is either zero or one. Thus any split forces a failure by depth four. This is an **existence** statement for a distinguishing schedule, without a lower bound on the size of the discrepancy.

## 5. Exact example with identical rank and dimension

Use $p_1=1/2$, $p_3=p_5=1/4$ and split the first weight equally. Condition (6) holds at equality. In an orthonormal basis with $g$ first take
$$
 H=\operatorname{diag}(0,2,4,6,-1,1,3,5),\quad
 R=\begin{pmatrix}0&V\\V^\top&0\end{pmatrix},\quad
 V=\tfrac12\begin{pmatrix}
 1&1&1&1\\
 \sqrt2&0&-\sqrt2&0\\
 1&-1&1&-1\\
 0&\sqrt2&0&-\sqrt2
 \end{pmatrix}.
$$
The rows are orthonormal. In each nonzero output row, entries come in opposite pairs whose input energies sum to the output energy. This checks (5). Every level is reached since the first four signed components are separately resolved by translations, then $V$ spans the other four.

Compare with the all-positive exterior construction of [HIDDEN-SIGNS](HIDDEN-SIGNS.md), with levels $0,1,3,4,5,6,8,9$. Both models have a simple spectrum and a rank-four yes projection. Both use the same labels on a circle of period $2\pi$. Their first-vector distances separate the labels because the first harmonic has positive weight. Their laws (1) and all ordered tables through length three agree.

Ask for four yes answers at settings $0,\pi/4,3\pi/4,\pi$ in that order. All three successive transition cosines are zero. The ground model gives $1/16$. The split model gives $3/32$. For example, direct multiplication gives squared norms $1/2,1/4,1/8,3/32$ after the four projections. This test uses only increasing settings within the first turn of the clock.

The squared speeds with the comparison of [COMPARISON](COMPARISON.md#4-the-measured-change-including-the-comparison-convention) are $11/16$ and $5/4$, respectively. Indeed in these finite models $HRg$ is in the odd sector, so $\langle HRg,RHRg\rangle=0$. As in [HIDDEN-SIGNS, equation (3)](HIDDEN-SIGNS.md#5-exactly-how-much-internal-motion-can-the-same-record-support), the squared speed is one quarter of the variance for $Rg$. Both second moments are $9$. The first moments are $5/2$ and $2$. A distribution of every real sum on the prepared state therefore does not fix the conditional speed, even given the number of levels and their simplicity.

## 6. Relation to previous work

The distinction between state-dependent and operator identities is basic to sequential tests. Positive moment matrices with consistency conditions for ordered measurements appear in [Budroni et al.](https://arxiv.org/abs/1302.6223), with an earlier general framework in [Navascués, Pironio and Acín](https://arxiv.org/abs/0803.4290). Isoclinic projection pairs and the Clifford construction are discussed in [HIDDEN-SIGNS, section 6](HIDDEN-SIGNS.md#6-what-the-literature-already-supplies). Our narrower claim concerns exactly the collapsed static law (1), spectral covariance, and simplicity at the occupied energy. The reduction to (4) avoids a hierarchy of truncations for this case. The resonance test, its quantitative four-frequency refinement and the exact change from three to four questions are candidate results. The literature search cannot establish priority.


The [exact computation](verification/hidden_signs.py) checks the on-state relation as a polynomial identity, all three-answer tables with independent settings and the two numerical probabilities at four questions. [RECORD-RANK](RECORD-RANK.md#4-formal-scope-and-relation-to-previous-results) points to the Lean version of the implication from the joint law to relations on a truncated span.
