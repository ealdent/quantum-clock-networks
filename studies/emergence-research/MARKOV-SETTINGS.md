# An exact certificate from a grid and one extra setting

The depth theorem in [MARKOV-DEPTH](MARKOV-DEPTH.md) has to exclude an infinite-dimensional competitor that agrees on the measured settings but deviates elsewhere. This note proves the finite-setting claim. It also reduces the required collection of schedules from all words on a finite alphabet to a polynomial number of schedules of optimal maximum length. A precision limitation is proved at the end.

## 1. A scalar filter with prescribed real zeros

Let $k\ge1$, $0<\omega_1<\cdots<\omega_k$, $0<a\omega_k\le\pi/3$. Write
$$
                       b=k-\tfrac12+\tfrac\rho2,
$$
where $0<\rho<1$ is irrational, for example $1/\sqrt2$. Let $P$ be the polynomial of degree at most $2k-1$ interpolating
$$
                 P(e^{i\theta})=e^{ib\theta}
                       \quad(\theta=\pm a\omega_j,\ 1\le j\le k).
$$
Its coefficients are real by conjugation and uniqueness. We claim that
$$
 \boxed{\quad F(x)=e^{ibax}-P(e^{iax})=0
                   \quad\Longleftrightarrow\quad x\in\{\pm\omega_j\}.\quad}       \tag{1}
$$
In particular a positive spectral measure with $\int |F|^2=0$ has exactly these possible support points, anywhere on the real line. Some can have zero weight. The auxiliary date can be kept **inside** the grid.

### Magnitude of the interpolation polynomial

Put $y=\sin^2(\theta/2)$ and $y_i=\sin^2(a\omega_i/2)$. Pairing the positive and negative half-integer harmonics of $e^{-i(k-1/2)\theta}P(e^{i\theta})$ gives
$$
      \cos(\theta/2)p(y)+i\sin(\theta/2)q(y).
$$
The polynomials $p,q$ have degree at most $k-1$. This follows by the angle addition formulas or the recurrence with multiplier $2\cos\theta$. At the $y_i$ they interpolate, respectively,
$$
        f(y)=\frac{\cos(\rho\arcsin\sqrt y)}{\sqrt{1-y}},\qquad
        h(y)=\frac{\sin(\rho\arcsin\sqrt y)}{\sqrt y},\qquad h(0)=\rho.
$$
All the power series coefficients of both functions are strictly positive and bounded by their initial coefficient $d_0$. Indeed their successive ratios are
$$
        \frac{d_{n+1}}{d_n}
          =\frac{(n+(1-\rho)/2)(n+(1+\rho)/2)}{(n+c)(n+1)},
                 \qquad c=\tfrac12,\tfrac32
$$
in the given order. One derivation writes $u(z)=\sin(\rho\arcsin z)$, substitutes its odd series into $(1-z^2)u''-zu'+\rho^2 u=0$, and uses $h(z^2)=u(z)/z$ and $f(z^2)=u'(z)/\rho$. The ratio test gives convergence for $y<1$.

Both interpolants stay strictly positive on $[0,1]$. Their Newton divided differences are positive since every derivative is positive on $[0,1)$. For $y\ge m=\max y_i$ this suffices. For $y\le m$, each term of order $j\ge1$ is bounded in modulus by $d_0 m^j/(1-m)^{j+1}$, using the highest derivative on $[0,m]$ and the coefficient bound. Their sum is bounded by
$$
              d_0\,m/((1-m)(1-2m))\le 2d_0/3
$$
as $m\le1/4$. The constant Newton term is at least $d_0$.

Away from the nodes, both $f-p$ and $h-q$ therefore have the strict sign of $\prod_i(y-y_i)$ by the interpolation remainder. For $y<1$,
$$
        1-|P(e^{i\theta})|^2
            =(1-y)(f^2-p^2)+y(h^2-q^2).
$$
It vanishes only at the nodes. At $y=1$, $0<q(1)\le h(1)=\sin(\rho\pi/2)<1$ by continuity from below. Thus unit magnitude requires $ax=\pm a\omega_j+2\pi n$. The phase equation then requires $bn$ integral. Irrationality gives $n=0$, proving (1).

This argument gives simple magnitude crossings at the prescribed nodes. The divided difference form of each interpolation error has a strictly positive coefficient there. In any **fixed compact band** a constant $c_B>0$ thus exists with
$$
         |F(x)|\ \ge\ c_B\,\operatorname{dist}(x,\{\pm\omega_j\})
                       \qquad (|x|\le B).
$$
So a small squared filter response controls mean squared distance to the target set in that band. The constant is not uniform as the band grows.

## 2. Why the same filter tests unmeasured operator actions

Use the setting set $J=\{0,a,\ldots,(2k-1)a,ba\}$. Write $F(x)=\sum_{s\in J} c_s e^{isx}$ and let $S=\sum c_s R_s$. Use $W_j$ for the complex span of words of at most $j$ reflections **from $J$** on $g$, for now. Suppose the first law is fair, the measured real Gram is $C$, and for some $q\ge0$ we have
$$
    \{R_s,R_t\}v=2C(t-s)v
           \quad (s,t\in J,\ v\in W_q).                                            \tag{2}
$$
The predicted Gram annihilates $(c_s)$ by (1), so $Sg=0$ and $S^2v=0$ for $v\in W_q$. Since $S$ is self-adjoint, $S$ annihilates $W_q$. It also annihilates **one more layer** since
$$
               S R_s v=-R_s S v+2\sum_t c_t C(t-s)v=0\quad(v\in W_q).
$$

Starting on $g$, proceed by induction through $W_{q+1}$. For any energy eigenvector $v$ of energy $d$ in the current space, the identity $Sv=0$ is precisely
$$
                         F(d-H)R v=0 .
$$
By the spectral theorem and (1), $R v$ has energies only in $d+\{\pm\omega_i\}$. These components can be picked apart by $R_s v$ on the first $2k$ grid points. The corresponding Vandermonde matrix is invertible since all $2k$ phases are distinct. Thus the next space $W_{j+1}$ has an energy eigenbasis and is unchanged if we allow all settings through that depth. This starts with $W_0=\mathbb Cg$. Moreover $R_t$ on $W_j$ is the **same real interpolation** of the grid operators for every $v$, given by interpolating $e^{-itx}$ at the signed frequencies. This holds for $j\le q+1$.

Consequently the real Gram and (2) extend to any real $s,t$, as both applications in the product are covered. We have precisely the statements needed in [the depth proof](MARKOV-DEPTH.md#2-the-information-in-a-repeated-setting). For a single ground mode only the real Gram is needed. Then already $Sg=0$ and the first spectral step suffice.

## 3. A polynomial number of schedules

Here a schedule specifies only settings. All answers are observed. Let $L=\max(3,k+1)$, $q=L-3$. The following checks suffice.

1. Check the fair first response and the pair Gram on $J$.
2. For every ordered pair $s,t\in J$, use the final three settings $s,t,s$. Prepend each of the following lists. Use the empty list, and if $q\ge1$ also each single grid point from the first $2k$. If $q\ge2$, also use every increasing list of $q=k-2$ distinct settings from the **first $k$** grid points.
3. In each such schedule, for each choice of sign at $s$, check (3) of [MARKOV-DEPTH](MARKOV-DEPTH.md#2-the-information-in-a-repeated-setting) with the middle sign fixed to plus, **summed over the prefix answers**, against zero. This is a linear combination of three measured probabilities. One can discard the prefix answers but must still perform those measurements. A sum of squared norms vanishes only if every term vanishes.

Besides the first and pair tests, at most $(2k+1)^2(1+2k+\binom{k}{2})$ schedules are used. This count is an upper bound and includes redundancies.

**Why it works.** The empty prefix gives (2) on $W_0$ and the singles give it on $W_1$ when needed. The first $2k$ settings span $W_1$ together with $g$, by (1) and the measured Gram. The test for a fixed prefix makes the vector equation hold on the entire span of its answer states, by linearity. That span contains products of reflections on **any ordered sublist** of the prefix, by summing the answer states weighted with the selected signs. The omitted positions sum to the identity.

Proceed by induction from $j=2$ to $q$. If (2) holds through $W_{j-1}$, section 2 extends this truncated relation to the whole real line. Since $j-1\ge1$ the signs are pure. The exterior-space argument in [MARKOV-DEPTH](MARKOV-DEPTH.md#the-part-of-the-exterior-algebra-we-can-already-justify) identifies $W_j$ through layer $j$. The first $k$ grid vectors $f_s$ form a complex basis by another Vandermonde determinant, whatever the signs. The increasing $j$-sublists give all the exterior basis products in the top layer, modulo the already covered lower layers. Every such sublist occurs in a tested prefix. Hence (2) holds on $W_j$, completing the induction. This is an exact certification procedure. The number of repeated runs needed to estimate each probability to a given tolerance is a different question.

## 4. No uniform certificate with finite probability errors

Fix any finite calibration experiment with bounded record length and a finite set of possible labels. Even for a ground clock with one frequency, replace $\omega$ by $\omega+D$ for arbitrarily large $D$ such that $Ds$ is close to $0$ modulo $2\pi$ simultaneously for every tested $s$. Such choices follow from the pigeonhole principle on the torus, with exact returns repeated if the orbit is finite. All measured probabilities converge to the original ones by the finite product formula (1) of [MARKOV-DEPTH](MARKOV-DEPTH.md). But at the untested lag $\pi/D$ the old clock almost surely repeats and the new one almost surely switches. The total variation between the pair tables tends to one even on a bounded interval of allowed future lags.

There is also no exact guarantee on a **single uniform grid**, however long the records are, when the dates to predict can leave that grid. A shift by $2\pi/a$ on a single mode leaves its entire orbit on the grid unchanged. This is why the irrational offset in (2) of [MARKOV-DEPTH](MARKOV-DEPTH.md) has a real mathematical purpose and why rounding dates is consequential.

## 5. Comparison

Resolving aliases by adding shifts or additional samplings is established in exponential analysis, for example [Cuyt and Lee](https://arxiv.org/abs/1710.09694) and [VEXPA](https://arxiv.org/abs/1709.04281). Rank deficiencies of exponential steering vectors are studied in [linear-array ambiguity analysis](https://arxiv.org/abs/2110.10756) and [generalized Vandermonde conditions](https://arxiv.org/abs/2606.00360). The calculation here is a particular scalar real-zero certificate followed by its reuse on successive operator layers, where we do not assume a sparse competitor in advance. This combination and the shortened family of prefix tests are candidate contributions. No historical first is claimed.

