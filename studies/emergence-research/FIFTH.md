# A clock can hide its orientation until the fifth static moment

Four exact moments do not in general predict three ordered answers, **even if a single clock question sees every energy level**. The example has ten levels and an equally spaced, known Hamiltonian. A fifth static moment on just two settings distinguishes the two accounts. They are time reverses, so this is a failure of orientation identification with the labels held fixed.

A second pair removes this equivalence. It uses a six-level auxiliary system, a total of sixty levels, and a question that can reach every level in at most three steps. Its first four static moments already distinguish the two directions around the common clock circle. Even with this orientation information, the two accounts agree through degree four and predict different subsequent histories, including **different survival probabilities**. This second example has extra levels outside the span of the first projected vectors.

These results address different parts of the question left by [CYCLES](CYCLES.md#6-what-is-established-and-what-to-test-next). Whether a fully visible pair can also give distinct survival probabilities under these constraints remains open here. All matrices below are exact. A rational certificate is used for the existence of the first one. The decimal entries of the approximate solution alone would not suffice.

## 1. Two ten-level clocks

Use $H=\mathrm{diag}(0,1,\ldots,9)$, $g=e_0$, $U_t=e^{-itH}$. Let $C$ be a real skew-symmetric matrix with
$$
 C^2=-I,\qquad r_j=C_{j0}>0\quad (1\le j\le9),\qquad
 C_{uj}r_j+C_{u,u-j}r_{u-j}=0\quad (0<j<u\le9).             \tag{1}
$$
Set $A=iC$, $A_t=U_t A U_t^*$, $P_t^\pm=(I\pm A_t)/2$. The two signs give the two clocks. Their yes projections have rank five, first probability $1/2$ and diagonal identically $1/2$. Both have a simple ground. Every component of $P_0^\pm g$ is nonzero. The signed measurements in the two accounts are negatives of each other. The laboratory uses the same names for the two answers throughout.

For any finite real list of weights and dates let $X=\sum b_t A_t$ and $z_k=\sum b_t e^{-ikt}$. Write $\tau(M)=\langle g,Mg\rangle$. Then $\tau(X)=0$. In $\tau(X^3)$ group together the terms with excited indices $u>j>0$ and their conjugates. The former contribute
$$
               i\,r_u\,\overline{z_u}\ C_{uj}r_j\,z_{u-j}z_j.
$$
Each sum at a fixed $u$ vanishes by (1). All repeated indices involving a diagonal vanish as well. Thus $\tau(X^3)=0$. Replacing $X$ by $-X$ preserves every even moment. Adding a scalar and rescaling now proves equality through degree four for **every** real linear combination of the projections and identity. This gives equality also for all the erased order experiments of [ERASED](ERASED.md). For even lengths with no dummy step the signed parity agrees to arbitrary order.

The gap graph here really does contain an undetected circulation. For example $C_{31}>0$, the diagonal deletion test deletes no edges, and the two lower-triangle coefficients in the fixed ground-column gauge are negatives of each other. A nonzero gap contribution cannot be detected merely by resolving every energy level.

### A two-setting check

Put $B=A_{\pi/2}$ and $q=\tau(ABABA)$. The certificate below gives
$$
                         -0.303978 < q < -0.303977 .              \tag{2}
$$
Translation by $-\pi/2$ followed by entrywise conjugation gives $\tau(BABAB)=-q$, because $\overline{A_t}=-A_{-t}$ and each alternating product is self-adjoint. All length-three expectations in $A,B$ vanish. Products with repetitions reduce immediately using $A^2=B^2=I$. For $ABA$ and $BAB$ use the two mixed coefficients of $\tau((sA+tB)^3)=0$.

In expanding the fifth power only the alternating terms survive. With independent settings drawn with probabilities $1/3,2/3$, the parity bias in the plus account is
$$
                  \tau(((A+2B)/3)^5)=-4q/243 ,
$$
and is its negative in the minus account. For the ordered tests at $0,\pi/2,0$, the difference of the probabilities of $+++$ is
$$
 \frac{1}{32}\tau\left[
 (I+A)(I+B)(I+A)(I+B)(I+A)-
 (I-A)(I-B)(I-A)(I-B)(I-A)\right]=q/16 .                         \tag{3}
$$
The sign and normalization here refer to the full probability, including the probability of the first yes. This is a difference of about **1.90 percentage points**.

On the full circle complex conjugation combined with $t\mapsto-t$ interchanges the two accounts. All their four-moment data are invariant under that reflection. The fifth witness breaks the invariance. Hence these data can determine an intrinsic period without determining the orientation of a higher-order record. The single-setting survival curves of this pair coincide. The two compressed Hamiltonians and input vectors are complex conjugates, and a survival probability is even in time.

## 2. A verifiable real solution of (1)

[The certificate](verification/fifth.py) stores a centre $x_0$ of 45 rational numbers with denominator $10^{15}$, one per strictly lower entry of $C$ in row order. It also stores two lists of matrix positions, `GRAM` and `COMM`. The script uses integer and rational operations only. Here is how to check that its finite tests suffice.

Use the maximum absolute coordinate norm. Define the 45 equations $F(x)=0$ by

1. Setting the 25 entries `GRAM` of $D=I+C^2$ to zero.
2. Imposing (1) for $1\le j\le u/2$, except $(u,j)=(9,4)$. There are 19 equations.
3. Fixing $C_{40}=2/5$.

The exact tests give
$$
 \|F(x_0)\|_\infty<2\cdot10^{-15},\qquad
 \|F'(x_0)^{-1}\|_\infty<104 .
$$
The latter uses the maximum absolute row sum, with a separate exact multiplication verifying the inverse. Central differences on the integer grid give the derivative exactly since the entries have degree at most two. Even moving the last right-hand side by $10^{-12}$ in either direction is allowed in what follows.

Write the expansion as $F(x_0+h)=b+Jh+Q(h,h)$. Every row of the quadratic part has at most ten signed products, counted with multiplicity, so $\|Q(h,k)\|_\infty\le10\|h\|_\infty\|k\|_\infty$. On the closed ball of radius $R=10^{-9}$, the map $h\mapsto -J^{-1}(b+Q(h,h))$ stays in the ball and contracts. Indeed
$$
 104(2\cdot10^{-15}+10^{-12}+10R^2)<R,\qquad 104\cdot20R<1/2 .
$$
This gives an exact root with every $r_j>0.08$. It gives one for each pin in the stated interval.

There are still 30 possibly missing entries of the symmetric matrix $D$. Since $C$ commutes with $D$, these solve a homogeneous system. On symmetric matrices zero at `GRAM`, use the 30 outputs `COMM` of $CY-YC$. At $x_0$ the inverse has row norm less than 16. Moving each entry by $R$ changes the map in operator norm by at most $20R$. Since $16\cdot20R<1$, the kernel is still zero. Thus all of $D$ vanishes. The last missing split follows from $(C^2)_{90}=0$ by summing all splits in row 9.

Finally evaluate the word in (2) at the centre. The phases are powers of $i$, so Gaussian integers suffice after clearing denominators. The true involutions have norm one and their approximants differ by at most $10R$ in operator norm. Telescoping the five factors bounds the error by $5(10R)(1+10R)^4$. The interval in (2) includes this error. No inverse function extrapolation from numerical residuals is needed.


## 3. A pair that cannot be explained by reflection

Use the auxiliary Hamiltonian $L=\mathrm{diag}(0,10,20,30,40,50)$, its ground $h=e_0$, the two blocks of size three and
$$
 K=\frac1{125}
 \begin{pmatrix}
 45 &60&100i\\
 -60+48i&45+64i&60\\
 80+36i&-60+48i&45
 \end{pmatrix},\quad
 Z=\begin{pmatrix}I&0\\0&-I\end{pmatrix},\quad
 T=\begin{pmatrix}0&K\\K^*&0\end{pmatrix}.
$$
Direct multiplication gives $K^*K=I$. Thus $T$ is an involution, $ZT=-TZ$, $ZL=LZ$ and $Zh=h$. Define
$$
 \mathcal H=H\otimes I+I\otimes L,\quad G=g\otimes h,\quad
 R_\pm=\pm\alpha A\otimes Z+\beta I\otimes T,\quad
 \mathcal P_\pm=(I+R_\pm)/2,\qquad \alpha=3/5,\quad\beta=4/5 .
$$
These are two rank-30 projections, since $R_\pm^2=I$ and both traces vanish for the signed operators. The Hamiltonian has exactly the simple levels $0,\ldots,59$ in both models. All dates refer to the translates by this **same** Hamiltonian.

**Visibility.** The translates applied once to $G$, together with $G$, span 13 dimensions. They see the origin, nine excitations of the first factor, and three excitations in the lower block of the second. The first factor has no zero entry in its excited ground column and all entries of $K$ are nonzero. From any of the nine first excitations the next projection can also transfer to the lower auxiliary block, and from each of those states one more step can reach the remaining upper block. More precisely, the span after two steps contains all 40 vectors with auxiliary index $0,3,4,5$ and the other two upper-block vectors at first index zero. The remaining 18 are reached at step three. In this count we use that each span of words of bounded length on $G$ is invariant under translations, so it contains the individual energy components. The spaces at depths zero through three have dimensions $1,13,42,60$.

**Agreement.** Let $Y=\sum b_t T_t$ where $T_t=e^{-itL}T e^{itL}$. In the same linear combination of the signed questions one has
$$
 (\pm\alpha X\otimes Z+\beta I\otimes Y)^2
       =\alpha^2 X^2\otimes I+\beta^2 I\otimes Y^2.
$$
The even signed moments agree at every order. Between ground vectors all terms with an odd number of $Y$ vanish, since each $Y$ exchanges the two blocks. The first and third moments again vanish. At degree five the difference is $2\alpha^5\tau(X^5)$, nonzero for the earlier witness. In (3) the new probability difference is $\alpha^5 q/16$. Indeed a term with one or three factors from $A,B$ vanishes by the same one- or three-letter calculation. Only terms with all five signed factors from the first system can differ.

**The fourth data already give a direction relative to the labels.** Write $\sigma(W)=\langle h,Wh\rangle$ and take the three settings $0,s,2s$ with weights $1,2,3$, $s=\pi/20$. Direct Gaussian integer arithmetic gives
$$
 \sigma((T+2T_s+3T_{2s})^4)-\sigma((T+2T_{-s}+3T_{-2s})^4)
                         =-50.9607936 .
$$
The first factor has even moments unchanged under reversal. The second factor's quadratic moment also has this symmetry. Hence the full fourth moment has nonzero difference $\beta^4$ times this value. The least period of the first-vector orbit is $2\pi$ by the visible frequency 1. An affine relabelling preserving the first-vector metric of the complete orbit must preserve its kernel of periods and hence have slope $+1$ or $-1$. More generally any isometry on the reading circle is such a relabelling by [INTRINSIC](INTRINSIC.md). The fourth data rule out the negative sign, translations do nothing, and the fifth data differ. The same first four tensors therefore leave a prediction ambiguous **even after resolving reflection**.

## 4. An internal signal that differs

Let $M_\pm=\mathcal P_\pm\mathcal H\mathcal P_\pm$, $u_\pm=\sqrt2\,\mathcal P_\pm G$, and
$$
 D_\pm(t)=1-|\langle u_\pm,e^{-itM_\pm}u_\pm\rangle|^2 .
$$
These are the survival losses of the compressed dynamics. They describe the continuous limit of increasingly frequent successful projections in finite dimension. Keeping the two mechanisms distinct matters. The fifth static test above uses a single ensemble of weighted sums or randomized parity batches. No continuous-monitoring limit is needed to measure that statistic.

Put
$$
 a_0=\operatorname{Im}\tau(A H A H^3 A),\qquad
 b_0=\operatorname{Im}\sigma(T L T L T L^2 T).
$$
Then
$$
 \boxed{D_+(t)-D_-(t)=-\alpha^3\beta^4 a_0 b_0\,t^8/8!+O(t^{10}).}      \tag{4}
$$
The coefficient lies strictly between $0.02884$ and $0.02885$. Thus even the probabilities, which by construction are insensitive to reversing the time argument, differ for sufficiently short nonzero times. The shared leading variance is nonzero. Indeed the compression of $\mathcal H$ on $\mathrm{ran}\,\mathcal P_\pm$ does not make $u_\pm$ an eigenvector. In its image there is a component at each joint excitation $(j,k)$ with $j>0$, $k\in\{3,4,5\}$ proportional to $\pm \alpha\beta (j-10k) A_{j0}T_{k0}$, whereas $u_\pm$ has none. This also excludes making the two functions coincide by changing time units.

### Derivation of (4)

The ordinary moments $\mu_k^\pm$ of $M_\pm$ in $u_\pm$ are $2$ times the ground expectation of the product with $k$ copies of $\mathcal H$ between $k+1$ copies of $\mathcal P_\pm$. Expand each projection by its three terms. Commuting all $Z$ factors to the right yields a sign $(-1)$ per earlier $T$ and later $A$. Keep $\alpha^i\beta^j$ for the numbers $i,j$ of the two signed terms before any cancellations. The result factors into a product of a word in $A,H$ and one in $T,L$.

Terms contributing to the difference have odd $i$ and even $j$. The first factor is purely imaginary since $A$ is imaginary and $H$ is real. Taking the real part, only the second factor's imaginary part matters. Delete adjacent identical involutions in each factor. A Hamiltonian at either end kills the expectation.

* The first factor needs at least four $H$'s. One remaining $A$ has zero diagonal. For three $A$'s, equal intervening powers give a real scalar by reversal of the word. The powers $1,2$ also give zero. Pairing $u>j$ with its reverse gives coefficients proportional to $r_u C_{uj}r_j\, u j (u-j)$ up to overall sign. The last product is invariant under $j\leftrightarrow u-j$, so (1) cancels it. With four $H$'s, five $A$'s give a palindrome and vanish. The only possibly nonzero imaginary parts are $a_0,-a_0$ from the gaps $1,3$ and $3,1$.
* The second factor needs at least four $L$'s. Two remaining $T$'s give a real scalar, and four require three positive intervening powers. Three unit powers give a palindrome. At degree four the only possibilities giving an imaginary part are $b_0,-b_0$ from $1,1,2$ and $2,1,1$.

Thus $\mu_k^+=\mu_k^-$ through $k=7$. At $k=8$ count the signs of the two possible orders in each factor, with a minus for each reversed gap list. The signed counts for $(i,j)=(3,4),(5,4),(3,6)$ are $-60,-4,-4$, respectively. For reproducibility, [the exact count](verification/fifth_history.py) appends either nothing, $A$ or $T$ at each projection, with the sign $(-1)^j$ at each appended $A$. Between them it increments the current power in one of the two factors. A newly appended involution after an exponent zero removes the previous one. This recursion counts all terms, including the terms that cancel internally.

The two imaginary units supply one additional minus. Taking the difference of the two signs, including the input normalization, gives
$$
 \mu_8^+-\mu_8^-=\frac4{2^9}\alpha^3\beta^4(60+4\alpha^2+4\beta^2)a_0 b_0
                  =\tfrac12\alpha^3\beta^4 a_0 b_0.
$$
The real survival probability contains the differing eighth moment twice with the same sign. This proves (4). The checker verifies $b_0=1327.104$ and $-9.906<a_0<-9.905$ using the rational centre and the bound $3(10R)(1+10R)^2 9^4$ for the first factor. It verifies the reflection statistic in the same run.


## 5. Scope and verification

The classical question of how much can be learned from the distributions of linear combinations is central to [Schwonnek and Werner](https://arxiv.org/abs/1802.08342). [Schwonnek, Werner and related work discussed in ERASED](ERASED.md#5-earlier-work-and-scope-of-the-claim) motivates treating an entire family of combinations as one symmetric tensor at each degree. Other orderings of these tensors occur in [particle approximations to Wigner distributions](https://arxiv.org/abs/2409.19206). [Bednorz, Franke and Belzig](https://arxiv.org/abs/1108.1305) study time symmetry of weak measurements and [Diósi](https://arxiv.org/abs/1511.03923) analyzes their sequential correlations. The candidate contribution here is narrower. It concerns matching **every** static moment of a given degree on an entire one-parameter projective orbit, with one simple ground and a specified failure of ordered prediction. A failure of time symmetry for an individual measurement protocol does not by itself imply this ambiguity.

* [FifthRoot](ModularTime/FifthRoot.lean) proves the contraction and missing-entry bound from the stated finite norm hypotheses. [FifthCubic](ModularTime/FifthCubic.lean) proves the matrix cancellation and [FifthOrbit](ModularTime/FifthOrbit.lean) proves `hidden`, agreement of the signed moments through four on arbitrary finite real mixtures of translates, assuming the diagonal, Hermitian and split identities. For $D=iC$ its `Paired` condition follows by multiplying (1) by $-1$.
* [FifthReadout](ModularTime/FifthReadout.lean) proves the two-letter identities in any ring with an additive readout to the reals. The two vanishing mixed cubes, involution relations, reversal identity and the upper end of (2) suffice for `test`. The factor $1/32$ uses idempotence at the innermost test. The conversion of parity to signed moments is in [ParityReadout](ModularTime/ParityReadout.lean).
* Run `python3 -B verification/fifth_history.py` from this study directory. It includes [the finite certificate](verification/fifth.py), and checks the auxiliary matrix, the fourth-moment difference, the finite counts and interval arithmetic for (4). The finite numerical inputs, tensor product and Taylor argument are **outside** the Lean proofs. They have explicit independent tests and derivations above. No assertion of a machine-checked end-to-end existence theorem for the ten-level example is intended.
* The first example does not contradict [THREE](THREE.md). Saving the order of three answers is strictly more informative here. The second example also differs from [BOUNDARY](BOUNDARY.md). It lets the two devices differ already in ordered **amplitudes of degree three** while suppressing the difference in all static tensors up to degree four. For example, with three distinct dates the Fourier coefficient associated with the path $0\to1\to3\to0$ in the first factor changes sign and is nonzero. In the three-letter product the terms with just one letter from the first factor vanish. The second factor cannot cancel this coefficient.

