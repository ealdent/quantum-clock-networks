# A randomized delay makes bounded-window prediction stable

A finite set of exact dates can identify a clock and still be useless against a sufficiently fast impostor at any positive precision. There is a way to close this gap within the pure-state return experiment. It requires **one additional randomized binary statistic**. Its delay comes from a known distribution. The range of delays can be as short as desired, though the conditioning then deteriorates.

This is a statement about the statistics of a stationary device specified *before* drawing the settings. The random delay must be independent of that device. Precise control of the delay law, an ordered laboratory sequence, and a trusted test of the input ray are external resources. This experiment does not derive their existence.

## 1. Statement and limitations

Use the model of [RETURN-TEST](RETURN-TEST.md). The reference has finite reachable dimension $d$. The rival is an arbitrary strongly continuous stationary model with no bound on dimension, spectral width or energy moments. Let $m\ge2$ count questions preceding the final ray test. Only two answer strings are used, all yes ($A$) and first no followed by yes ($B$), with final yes in each case.

**Stability theorem.** Choose any nonempty open interval of available dates. Choose a probability law $\mu$ supported in a bounded interval of delays short enough to fit, satisfying
$$
    \liminf_{|\xi|\to\infty}\left(1-\operatorname{Re}\widehat\mu(\xi)\right)>0,
    \qquad \widehat\mu(\xi)=\int e^{i\xi s}\,d\mu(s).                                 \tag{1}
$$
For example a uniform delay in any sufficiently short interval of positive length works. From the reference alone one can specify at most
$$
                              10r^2+2r+1,\qquad r\le d^2                              \tag{2}
$$
binary probabilities, including the randomized statistic. Here $r$ is the real span dimension of the all-yes branch density matrices through depth $k=\lfloor m/2\rfloor$. All requested probabilities use at most $m$ questions and the final test.

If all those probabilities differ from the predicted ones by at most $\varepsilon$, one common choice of conjugation of the rival gives, simultaneously for every $R\ge0$,
$$
  \sup_{\substack{|x|\le m\\ \operatorname{diam}(x)\le R}}
       |z'(x)-z(x)|\;\le\;\min\{2,\,C(1+R)\sqrt{\varepsilon}\}.                     \tag{3}
$$
Here $|x|$ is the *number* of labels and the diameter is the spread of their dates. The constant depends on the reference, depth, chosen units, design and delay distribution. It is independent of the rival and of $R,\varepsilon$. The settings can be in any order. At depth one the scalar $p^2$ alone gives a square-root bound.

The square-root power is sharp in general, even on a constant window. The time scale $\varepsilon^{-1/2}$ cannot in general be exceeded with vanishing worst-case error from bounded-window data. With only finitely many fixed settings the conclusion fails altogether. The [delay-law criterion and sharp examples](RETURN-DELAY.md) explain why a continuously distributed delay can succeed, why drawing from a finite table of dates cannot, and why an atomless law by itself is insufficient.

The result is quantitative in the error power, time growth, measurement count and independence of the rival. It does not give a system-independent constant or efficient shot complexity. The [smaller quadratic count](RETURN-QUADRATIC.md) is for exact probabilities. We do not claim that its original tests, even augmented with just one delay average, satisfy (3).

## 2. A list of actual measurements

Write $W_x=P_{x_n}\cdots P_{x_1}$, $w_x=W_xg$, $z(x)=\langle g,w_x\rangle$, $p=\|Pg\|^2$. Put $G=|g\rangle\langle g|$, $D_x=|w_x\rangle\langle w_x|$. Work in the real Hilbert space of self-adjoint Hilbert–Schmidt operators, with inner product $(D,E)=\operatorname{Tr}(DE)$. On that space
$$
       T_s D=U_s D U_s^*,\qquad QD=P D P,\qquad Q_t=T_t Q T_{-t}
$$
are respectively orthogonal translations, an orthogonal projection and the translated projections. Thus $D_x$ is obtained by the $Q_t$ word from $G$ and $T_s D_x=D_{x+s}$. The two types of Gram entry below are exactly all-yes joint probabilities,
$$
 (D_a,D_b)=A(b,a^{\rm rev}),\qquad
 (D_a,QD_b)=A(b,0,a^{\rm rev}).                                                      \tag{4}
$$
The same formulas hold in the rival. Strong continuity of its translations on this Hilbert space follows by finite-rank approximation.

Write $V_j=\operatorname{span}_{\mathbb R}\{D_x:|x|\le j\}$ in the reference, $V=V_k$. Each $V_j$ is translation invariant, and $Q V_{j-1}\subset V_j$. Work first with $0<p<1$. Choose $\rho>0$ small enough that all reference amplitudes of positive length through $m$ have modulus at least $p/2$ whenever the date spread is less than $\rho$. This is possible by stationarity, continuity and the value $p$ on the diagonal. Choose $\rho$ also small enough that the designs below fit in the allowed window, moving a whole tuple by a common date when needed.

Choose two independently selected bases of $V$ of the form $\{D_{a_i}\}_{i=1}^r,\{D_{b_j}\}_{j=1}^r$, both adapted to the $V_j$ and starting with $G$. Adapted means that the sublist of lengths at most $j$ is a basis of $V_j$. All dates in the two lists lie very near zero, say in $(-\rho/8,\rho/8)$. This restriction is harmless. A linear functional vanishing there vanishes on the whole family by analyticity. At each length a nonzero basis minor therefore exists, and the conditions selecting both bases are open and dense. A further finite set of generic conditions is specified in section 5.

1. On the combined list of at most $2r$ words check both symmetric matrices (4) wherever the word length is at most $m$. This costs at most $4r^2+2r$ probabilities. It includes $p^2$.
2. Form each cross word $x=(b_j,c,a_i^{\rm rev})$ with $c$ empty or the single zero date and $2\le |x|\le m$. Its $A$ is already measured. Check $B(x)$, $B(x^{\rm rev})$ and $A(x_{\rm tail})$, where the tail deletes the first label. This costs at most $6r^2$.
3. Add the single randomized test described next. It uses only all-yes probabilities, randomization and classical processing.

### What the randomized test measures

Define a map $L:V\to\mathcal H'$ to the rival's real Hilbert–Schmidt space by $LD_{a_i}=D'_{a_i}$. It is a device for the proof. The experimenter never needs the rival vectors. Let $T_s$ in the following formula be restricted to $V$. Measure the score
$$
                 J=\int\|T'_s L-LT_s\|_{\rm HS}^2\,d\mu(s).                         \tag{5}
$$
The squared norm here sums over an orthonormal basis of the finite input space $V$. It is zero for the reference.

For an explicit procedure take such a basis $e_\ell$, and expand
$e_\ell=\sum_i c_{i\ell} D_{a_i}$, $T_s e_\ell=\sum_i d_{i\ell}(s)D_{a_i}$. These coefficients are known and uniformly bounded, since the reference translations are orthogonal on a finite space. Each summand in (5) expands as
$$
 \sum_{ij}(c_{i\ell}c_{j\ell}+d_{i\ell}d_{j\ell})(D'_{a_i},D'_{a_j})
 -2\sum_{ij}c_{i\ell}d_{j\ell}(T'_s D'_{a_i},D'_{a_j}).                              \tag{6}
$$
Every term is an $A$ in (4) at depth at most $2k$. In the last product shift all the dates of just the first half under the inner product. The largest required spread is at most $\rho/4+\sup|s|$. This is the sense in which the delay must fit. One may place zero at any convenient origin using stationarity.

For clarity, enumerate the finitely many terms as $c_l(s)p'_l(s)$ and let $N$ be their count. Choose $M>0$ with $N|c_l(s)|\le M$ everywhere. Draw $s\sim\mu$ and $l$ uniformly, independently. Perform that one all-yes experiment, with binary indicator $Y$. Return a fresh bit with conditional probability $(1+N c_l(s)Y/M)/2$ of being one. Its mean is $1/2+J/(2M)$. This is one observable probability and uses one preparation per trial. It can involve infinitely many possible dates across trials. Accuracy $\varepsilon$ implies $J\le 2M\varepsilon$. Counting the terms or possible settings gives a different resource measure.

## 3. From the score to control of every branch density

Write $\delta=\sqrt{\varepsilon}$. Constants in $O(\cdot)$ below depend only on the fixed design. Entries of the Gram matrix of the first basis agree within $\varepsilon$, so $L^*L=I+O(\varepsilon)$ and $\|L\|=O(1)$. The same checks on the combined list imply
$$
                  D'_{b_j}=LD_{b_j}+O(\delta)                                      \tag{7}
$$
in norm. Expand the squared error using the known coordinates of $D_{b_j}$ in the first basis. The reference value is zero and every entry is controlled to $O(\varepsilon)$.

The [translation estimate](RETURN-DELAY.md#1-the-translation-estimate) applied to (5) gives
$$
                   \|T'_t L-LT_t\|\le C_0(1+|t|)\delta                              \tag{8}
$$
for every $t$. For a uniform delay it follows already from the triangle inequality and averaging. No differentiability of the rival has been used.

On $V_{k-1}$ one has $\|Q'L-LQ\|=O(\delta)$. Check on the adapted basis. In
$\|Q'LD_{a_i}-LQD_{a_i}\|^2$, the squared norm of the first term is the diagonal of the compressed matrix in (4) by idempotence. The second term is in the known span. Cross terms are tested since $|a_i|\le k-1$ and the other word has length at most $k$. All squared errors are $O(\varepsilon)$. On the whole $V$ if $m$ is odd, or on $V_{k-1}$ if $m$ is even, one also has the **form** estimate
$$
                  (LX,Q'LY)=(X,QY)+O(\varepsilon)\|X\|\|Y\| .                       \tag{9}
$$
Here (4) directly tests a basis of the two arguments. No invariance of $V$ under $Q$ is needed.

Compose the estimate on $V_{k-1}$ with (8) on both sides. Each translated projection has norm at most one. Induction on a word of length at most $k$, using $LG=G'$ exactly, gives
$$
             \|D'_x-LD_x\|\le C_1(1+\max_i|x_i|)\delta .                            \tag{10}
$$
Take the empty maximum as zero. Thus all such $D'_x$ are within $O(\delta)$ of either basis expansion in its primed vectors on a fixed small window, by (7). The coefficients are bounded, since the reference vectors are bounded and each basis is fixed. For a word through length $m$ split it into equal halves at even lengths and around its middle date at odd lengths, translating the middle date to zero. Equations (4), (9), (10) and the Gram estimate imply
$$
                          A'(x)=A(x)+O(\delta)                                      \tag{11}
$$
uniformly on the small window. At the actual tested words the sharper $O(\varepsilon)$ bound is still available. We will need it.


## 4. Why the same error power survives the phase ambiguity

We now prove
$$
               z'(x)=z(x)+O(\delta)\quad\text{for }\operatorname{diam}(x)<\rho,\ |x|\le m,      \tag{12}
$$
with a single orientation. Here and below the constants may be very large when an identifying minor or imaginary part is small. It suffices to prove the estimate for sufficiently small $\varepsilon$, since amplitudes are bounded by one.

At length one $|p'-p|\le\varepsilon/p$. Suppose (12) holds through length $n-1$. First estimate the cross words from step 2 at length $n$. Let $z=z(x)$, $u=z(x_{\rm tail})$ and $v$ be the last-deletion amplitude. Use primes for the rival.

### When all shorter amplitudes are real

Then $|u|\ge p/2$. The tail measurement gives $\big||u'|^2-u^2\big|\le\varepsilon$. By (12), $\operatorname{Im} u'=O(\delta)$, and $\operatorname{Re} u'$ is close to $u$. Hence $\operatorname{Re} u'=u+O(\varepsilon)$. This explains the extra tail test. At the cross word, with $x_0=\operatorname{Re}z$, $y_0=\operatorname{Im}z$ and $x',y'$ the rival's coordinates, the two measured squares give
$$
 \left|(x')^2+(y')^2-x_0^2-y_0^2\right|\le\varepsilon,\qquad
 |x'-x_0|\le C_2\big(\varepsilon+\delta |y'|\big).                                  \tag{13}
$$
The second inequality is obtained by subtracting $B$ from $A$ and adding the tail probability to obtain $2\operatorname{Re}(\overline{u'}z')$.

If $y_0=0$, then $(y')^2\le C_3(\varepsilon+\delta|y'|)$ by (13), so $|y'|=O(\delta)$ and $x'-x_0=O(\varepsilon)$. In particular there is no repeated square-root loss at the next order. If $y_0\ne0$, (13) gives $x'-x_0=O(\delta)$ and $||y'|-|y_0||=O(\delta)$ by dividing the difference of squares by at least $|y_0|$. The list of tested words is finite. At the first nonreal order this leaves at most two choices to accuracy $O(\delta)$ for each full-length cross entry.

### When an earlier order was nonreal

Require that every length-$n$ cross word satisfy $\operatorname{Im}(\bar u v)\ne0$. The genericity proof is in section 5. Use (11) and (12) at the two deleted words and use both orientations of $B$ at the cross word. The two scalar products with $u,v$ then differ by $O(\delta)$ from their targets. The two-by-two matrix is fixed and invertible. Hence $z'=z+O(\delta)$ at all these entries.

### From the two finite bases to all tuples

Write $n=2j+\eta$, $\eta=0,1$. Use equally long halves $b,a$, and the empty center $c$ or $c=(0)$, after a common shift if needed. Let $M=I$ or $P$. The exact identity
$$
 F(a,b)=\langle D_a g,M D_b g\rangle
       =z(a)\overline{z(b)}\,z(b,c,a^{\rm rev})                                    \tag{14}
$$
holds in both models. Expand $D_a$ in the first adapted basis through depth $j$ and $D_b$ in the second through $j$. In the rival the same coefficients work within $O(\delta)$ in norm by (7) and (10). Because $\|M'\|\le1$, the error in the resulting bilinear expression for $F'$ is $O(\delta)$, uniformly on the small window. Every basis coefficient of this form uses a cross word of length at most $n$. Shorter entries are controlled by the induction hypothesis. Empty and singleton words are already known.

Whenever there is no sign choice left at the cross entries, (14) now gives $F'=F+O(\delta)$. Its shorter factors agree within $O(\delta)$ and are bounded away from zero, so division proves (12) at this length.

At the **first nonreal order**, all shorter factors in (14) are real in the reference. Insert the finitely many possible choices from (13) in the reference basis expression. This gives finitely many real analytic complex functions $F_\sigma$. Their real parts are identical to $\operatorname{Re}F$, because the expansion coefficients are real. The actual rival is within $O(\delta)$ of one such function uniformly on the small window. By (11) the squared modulus of (14) is within $O(\delta)$ of the reference squared modulus, since it is a product of three all-yes probabilities.

For each candidate with $|F_\sigma|^2$ different from $|F|^2$ on the small open box of half dates, fix one point with a positive difference in absolute value. There are finitely many such witnesses. For sufficiently small $\varepsilon$ no such candidate survives. These are points in the proof, not additional measurements. For the remaining functions the squares of the imaginary parts coincide on that box. Real analyticity gives $F_\sigma=F$ or $F_\sigma=\overline F$ identically, by taking the product of the sum and the difference of the imaginary parts. This identity extends to every pair of halves. Conjugate the rival once if needed. The lower estimates are unaffected because the earlier reference values are real. Equation (14) now gives (12) in this case too.

## 5. Selecting the cross words

The only extra conditions are on cross words longer than the first nonreal order. At each such length the reference determinant $\operatorname{Im}(\bar u v)$ is real analytic and nontrivial. To see this, select a first-nonreal tuple with nonzero last deletion and pad the front with repeated copies of the first date, as in [RETURN-TEST](RETURN-TEST.md#every-later-order). In a cross word the two basis lists are selected independently. Their coordinates are free variables, apart from a possible single fixed middle date. Fixing that date to zero does not change nontriviality because of common translation invariance. This reasoning also covers a half of length zero and words where the two basis lengths are unequal. The set where any one determinant vanishes has empty interior. There are finitely many requirements. Intersect their open dense complements with the two basis conditions. This can be done before the first trial.

## 6. From a short interval to any bounded forecast

We must justify why even the phases of a rival with an unbounded generator are controlled away from the measured window. The argument uses translations of earlier branch vectors, without an analytic-continuation estimate for arbitrary rival functions.

The reference maps $T_t|_V$ are real analytic and live in a finite-dimensional space. Choose a finite list of dates $s_i$ with $|s_i|<\rho/(2m)$ whose matrices form a real basis of the span of *all* these matrices. An annihilating linear functional on that interval vanishes identically. Thus
$$
                   T_t|_V=\sum_i l_i(t) T_{s_i}|_V,\qquad
                   \sup_t\sum_i |l_i(t)|<\infty .                                    \tag{15}
$$
Boundedness follows from orthogonality and the fixed basis. This is a list for interpolation, with no new data requested.

Take a half word $x$ of length at most $k$, made from successive gaps $s_i$ or $-s_i$ and having final date zero. All dates are close to zero. Equations (8), (10) and (15) imply
$$
               \left\|T'_t D'_x-\sum_i l_i(t) T'_{s_i}D'_x\right\|
                      \le C_4(1+|t|)\delta .
$$
Apply these operators to $g'$. Because $U'_t g'=g'$ the result has a common factor $\overline{z'(x)}$. Its modulus is bounded below by (12). Therefore
$$
               \left\|U'_t w'_x-\sum_i l_i(t)U'_{s_i}w'_x\right\|
                      \le C_5(1+|t|)\delta .                                        \tag{16}
$$
The reference identity is exact. The coefficients are real, so the formula also respects a global conjugation. The same reasoning allows gaps from any of the signed choices used below.

For a full word put $t_j=x_j-x_{j+1}$. Its matrix element has the form
$$
          \langle g,P U_{t_{n-1}} P \cdots P U_{t_1} P g\rangle .
$$
First interpolate the rightmost $\lfloor n/2\rfloor$ gaps from right to left, one at a time, using (16). Each input is a half word already on the small grid, with at most $k$ projections. For the remaining gaps start at the left end and move inward, using the adjoint and (16) at the negated gap. The untouched product is always a contraction. There are at most $m-1$ replacements and the coefficient sums are bounded by (15). Every resulting word has diameter less than $\rho$. Equation (12) controls each such value. Since all original gaps have magnitude at most $R$, this proves (3).

If $p=0$, the test $p'^2\le\varepsilon$ bounds every positive-length amplitude by $p'\le\delta$ using the two end projections. If $p=1$, then $1-p'\le\varepsilon$ and $\|(I-P'_t)g'\|\le\delta$ at all dates. Telescoping gives error at most $m\delta$ from the constant value one. This handles the extreme cases without division.

## 7. What is predicted

Signed-outcome amplitudes follow by expanding complements, at a depth-dependent cost. Ordinary probabilities of words with $\ell$ questions use amplitudes of length at most $2\ell-1$, so (3) directly controls those for $2\ell-1\le m$. It does not by itself bound unbounded-generator derivatives, Fisher information, or an extrapolation to arbitrary longer records at fixed error. A small population arbitrarily far out in energy can change derivatives drastically. No independent arrow or ultimate origin of time follows from the experiment.

