# How much energy does an observer need to see two different times?

**Candidate theorem.** A system is in a stationary ground state. The chosen reading $f$ has ground probability $\alpha$. Projecting the ground onto an observer space containing $f$ succeeds with probability $p>\alpha$. The normalized projected state and $f$ then have squared overlap $\beta=\alpha/p$. Require the observer space also to contain the first $k$ derivatives of the reading, where $k\ge1$. We ask how much energy is necessary and sufficient for the projected states at two dates to be orthogonal.

Here the interval is fixed. Energies are in units $\hbar/|\Delta t|$, zero is the global ground, and the upper bound $B$ is on the **entire Hamiltonian**, including levels outside the observer space. Put
$$
    \delta=1-\alpha/p,\qquad \epsilon=(1-p)/p,\qquad
    B_0=\frac{2\pi k^2}{\delta}+\frac{\pi}{2\epsilon}.
$$
For every $0<\alpha<p<1$ and integer $k\ge1$ the infimum $B_{\min}$ satisfies
$$
 \boxed{\displaystyle\quad B_0-80k^2\ \le\ B_{\min}\ \le\ B_0+18\pi k^2.\quad}
 \tag{1}
$$
Thus $B_{\min}\sim B_0$ whenever $\delta\to0$ or $k^2\epsilon\to0$, uniformly in the other parameters. An additional finite lower bound which improves (1) when $\delta>4k^2\epsilon$ is
$$
 \boxed{\displaystyle B+20k^2\left(1+\frac{4k^2\epsilon}{\delta}\right)^2
             \ \ge\ \frac{2\pi k^2}{\delta}+\frac{\pi}{2\epsilon}.}
 \tag{2}
$$
In particular, charging separately for the two constraints and taking the larger answer misses up to half the leading energy. If only the internal width $W$ of the compressed Hamiltonian is charged, the infimum is
$$
              \frac{2\pi k^2}{\delta}-80k^2\ \le\ W_{\min}\ \le\
                    \frac{2\pi k^2}{\delta}+16\pi k^2
 \tag{3}
$$
uniformly in $k$. There is no dimension penalty in the leading constants for limiting the observer to $k+2$ dimensions. That is one more than the number of prescribed vectors. With no extra dimension, large $\beta$ is impossible regardless of the budget, by [the inverse theorem](KRYLOV.md).

As one numerical example let $k=4$, $\beta=0.999$, $p=1/(1+1/32000)$. The two leading costs are about $100531$ and $50265$. Equation (1) requires $B\ge149516.44$. A six-dimensional observer in a seven-dimensional system below $150833$ already works in the numerical construction. The leading estimate is $150796.45$. The exact finite optimum is open.

[Comparison experiment](COMPARISON.md) · [Exact $k=1$ width](BANDWIDTH.md) · [Least energy of an extension and continuous clocks](REALIZATION.md) · [Proof scope](#7-what-the-checks-cover)

## 1. What is being optimized

Use a finite-dimensional observation space $\mathcal S$ containing $f,Hf,\ldots,H^k f$ and contained in the domain of $H$. Transport that space with the clock. The projection limit comparing states in the moving space has compressed Hamiltonian $h$ and initial vector $d=Pg/\sqrt p$ for stationary ground $g$. See [the comparison convention](COMPARISON.md#4-the-measured-change-including-the-comparison-convention). The interval and the projection rule are stipulated. A statement about this conditional evolution alone cannot establish a physical mechanism for implementing those projections.

Take an eigenbasis of $h$ with energies $e_i>0$, population $q_i=|d_i|^2$, and reading coefficients $c_i$. Fix phases so $d^*c=\sqrt\beta$. Then
$$
   \mathbb E e^{ie}=0,\qquad
   \sum_i\overline{d_i}c_i e_i^j=\sqrt\beta\,1_{j=0},
                           \quad 0\le j\le k .
 \tag{4}
$$
The first condition is perfect distinction. The second follows because $H^j f=h^j f$ through $k$ and $g$ has zero energy. For any polynomial $F$ of degree $\le k$, Cauchy–Schwarz gives
$$
   \beta |F(0)|^2\le\mathbb E |F(e)|^2,\qquad
   \mathbb E\frac{e}{B-e}\le\epsilon .
 \tag{5}
$$
The second inequality is [the ground extension criterion](REALIZATION.md#1-the-energy-bound). Only populated levels occur in the average. An unoccupied level at $B$ can also be handled by taking a limit from larger ceilings.

For a law on gaps $X\ge0$ with at least $k+1$ distinct occupied levels set
$$
       \lambda=\min_{\deg F\le k,\ F(0)=1}\mathbb E |F(X)|^2.
$$
This is the Christoffel function at zero. If $\mathbb E e^{iX}=0$, $\beta<\lambda$, $X<B$ and $\mathbb E[X/(B-X)]<\epsilon$, there is a realization. First add a sufficiently small positive offset to $X$ to give $e$. Strictness persists by continuity of the inverse of the polynomial Gram matrix. On the space of vectors $(d_i F(e_i))_i$, the squared norm of evaluation at zero is $1/\lambda_e$, where $\lambda_e$ is the corresponding shifted minimum. Thus the shortest $c$ meeting the mixed equations has squared norm $\beta/\lambda_e<1$. Complete its norm in the orthogonal complement, which is available with $k+2$ distinct occupied levels. An unused internal coordinate with $q_i=0$ also works. The positive extension in [section 1 of the realization theorem](REALIZATION.md#1-the-energy-bound) then keeps the powers in $\mathcal S$ through $k$, by the mixed equations. It works below $B$. With only a width constraint the reciprocal inequality can be dropped. Every strict construction also works on the nonrepeating continuous clock in that theorem.

## 2. A joint lower bound

Let $z>0$ be free and put $y=e/B=\sin^2(\theta/2)$, $0\le\theta<\pi$, $t=\tan(\theta/2)$. The trial polynomial
$$
    P(y)=\cos(k\theta)-zt\sin(k\theta)
         =T_k(1-2y)-2zy\,U_{k-1}(1-2y)
$$
has degree $\le k$ and value one at zero. It obeys
$$
  D(y)=1-P(y)^2+z^2\frac{y}{1-y}
     =(\sin(k\theta)+zt\cos(k\theta))^2.
 \tag{6}
$$
Put $u=4k^2 y$. For $u\le1$, $k\theta\le\pi/2$ by the chord bound on $\sin(\theta/2)$. Also $\sin(k\theta)\le k\sin\theta$ and $\sin(k\theta)\ge k\theta\cos(k\theta)$. Therefore $\cos^2(k\theta)\ge1-u$ and
$$
              D(y)\ge(2k+z)^2 y(1-u).
$$
Write $M(x)=\pi(1-\cos x)/2-\sin x$. The [Margolus–Levitin bound](https://arxiv.org/abs/quant-ph/9710043) gives $M(x)\le x$ for $x\ge0$, and $M(x)\le5$. Consequently with $C=20 k^2(1+2k/z)^2$,
$$
        B D(y)+C z^2\frac{y}{1-y}\ \ge\ (2k+z)^2 M(e).
$$
For $u\le1$ the two terms cover $e(1-u)+5u$ after division by $(2k+z)^2$. For $u>1$ the second alone suffices. Now take $F=(BP+C)/(B+C)$. By convexity of the square,
$$
 (B+C)\left(1-F^2+z^2\frac{y}{1-y}\right)
    \ \ge\ BD+C z^2\frac{y}{1-y}.
$$
Averaging and applying (4)–(5) yields
$$
             (B+C)(\delta+z^2\epsilon)\ge(\pi/2)(2k+z)^2.
 \tag{7}
$$
Taking $z=\delta/(2k\epsilon)$ proves (2). The square in (6) is the reason the two costs can be combined. Its zeros also indicate where to put the expensive occupied levels.


## 3. A uniform estimate, including the width by itself

The constant in (7) can diverge at small $z$. Replace the constant polynomial one in the blend by a second Chebyshev polynomial. Put
$$
    r=1/(2k^2),\quad R(y)=\frac{T_k(1+r-2y)}{T_k(1+r)}.
$$
Then $R(0)=1$ and
$$
       3(1-R(y)^2)\ge\min(4k^2y,1),\qquad 0\le y\le1 .
$$
Indeed $A_j(t)=T_j(1+t)$ has nonnegative coefficients, constant one and linear coefficient $j^2$, by $A_{j+2}-A_{j+1}=A_{j+1}-A_j+2t A_{j+1}$. Thus $A_k(r)\ge3/2$. For $2y\le r$ use convexity between $0$ and $r$ to get $0<R(y)\le1-4k^2y/3$. For $2y\ge r$ the numerator has absolute value at most one.

Let $u_0=\min(4k^2 y,1)$. The inequality
$$
 80 k^2 (1-R^2+z^2 y/(1-y))\ \ge\ 5(2k+z)^2 u_0
$$
follows since $80k^2/3+20 z^2-5(2k+z)^2=5(2k-3z)^2/3$. Thus using $F=(BP+80k^2 R)/(B+80k^2)$ proves (7) with $C=80k^2$ **for all $z\ge0$**. The same choice of $z$ proves the first inequality of (1).

For width alone replace $e$ by $X=e-\min e$, take $B>W$, and put $z=0$. The evaluation in the mixed moments is now at $X=-\min e$. At this point both trial polynomials are at least one by the same coefficient argument. No reciprocal constraint is needed. Taking $B\downarrow W$ proves the first inequality of (3).

## 4. The matching design before rounding

Here $B$ denotes the design scale. For the width-only construction it is the internal width budget. Include the node $y_0=0$. For $j=1,\ldots,k$ choose
$$
 \begin{aligned}
 k\theta_j+\arctan(z\tan(\theta_j/2))&=j\pi,\\
 y_j&=\sin^2(\theta_j/2),\\
 P_j=P(y_j)&=(-1)^j\sqrt{1+z^2 t_j^2},\qquad
           t_j=\tan(\theta_j/2).
 \end{aligned}
 \tag{8}
$$
For $z>0$ each angle is unique and lies between $(j-1/2)\pi/k$ and $j\pi/k$ by strict increase. These are the zeros of the square in (6) away from zero. For $z=0$ take $\theta_j=j\pi/k$, $P_j=(-1)^j$ including at the last point. Then no $t_j$ is needed.

Let $L_j$ be the cardinal polynomial at $y_j$ for the $k+1$ nodes including zero. Put $D_0=-L'_0(0)=\sum_{j>0}1/y_j$ and $D_j=|L'_j(0)|$ for $j>0$. The sign of $L'_j(0)$ is $(-1)^{j-1}$. This gives three exact identities.
$$
 \begin{aligned}
       D_0+\sum_{j>0}D_j |P_j| &=2k(k+z),\\
       \sum_{j>0}\frac{D_j t_j^2}{|P_j|} &=2k/z \quad (z>0),\\
       D_0+\sum_{j>0}D_j /|P_j| &=2k^2.
 \end{aligned}
 \tag{9}
$$
For the first equality interpolate $P$ and differentiate at zero, using $P'(0)=-2k(k+z)$. For the second interpolate the polynomial $\partial_z P$ with the nodes **held fixed**. At $y_j$ its value is $-t_j\sin(k\theta_j)=z t_j^2/P_j$. Its derivative at zero is $-2k$, proving the equality. The third follows by subtraction using $P_j^2-1=z^2 t_j^2$, and directly from the first when $z=0$.

## 5. Exact phase closure with finite constants

A design at (8) alone need not give orthogonality. Introduce
$$
         a=\pi k^2/B,\qquad s=\pi/B,\qquad K=(1-16a)^{-1}
$$
and suppose $16a<1$. Round $B y_j$ **down** to the largest odd multiple of $\pi$ at or below it, giving $B Y_j$, $j>0$. Keep $Y_0=0$. Include one further gap $\pi$. The extra gap is below all the rounded ones. For $0\le i<j\le k$,
$$
 y_j-y_i\ge\sin^2((\theta_j-\theta_i)/2)
       \ge\sin^2\!\big((j-i)\pi/(4k)\big)
       \ge (j-i)^2/(2k^2).
$$
The first inequality uses the sine product for a difference of squares. The last uses the chord of sine on $[0,\pi/4]$. Rounding changes each difference by less than $2s$. Thus it preserves order, and $Y_1>s$.

Let $l_j$ be the cardinal polynomials at $0,Y_1,\ldots,Y_k$. Write $b_j=|l_j(s)|$ for $j>0$. Then
$$
      0<1-l_0(s)\le s K D_0,\qquad
      b_j\le s K D_j\quad (j>0).
 \tag{10}
$$
Indeed $1-\prod(1-s/Y_j)\le\sum s/Y_j$ and $Y_j\ge(1-4a)y_j$. For the other terms use
$$
        b_j=\frac{s\prod_{i>0,\,i\ne j}(Y_i-s)}
        {\prod_{i\ne j}|Y_j-Y_i|}.
$$
Every numerator factor except $s$ is at most its unrounded value $y_i$. The denominator divided by the unrounded denominator is at least
$\prod_{i\ne j}(1-4a/(i-j)^2)\ge1-16a$ by $\sum_{n\ge1}1/n^2<2$. This proves (10) uniformly, even for a node arbitrarily close to one.

Interpolate the polynomial $Q$ with $Q(0)=1$ and $Q(Y_j)=P_j$, using the **unrounded values** from (8). Write $Q_s=Q(s)$. Since $l_j(s)$ has sign $(-1)^{j-1}$, the estimates give
$$
 \begin{aligned}
     A &=1-Q_s=1-l_0(s)+\sum b_j |P_j|\le 2k(k+z)sK,\\
     D &=1-l_0(s)+\sum b_j/|P_j|\le2k^2sK .
 \end{aligned}
 \tag{11}
$$
When $A<1$, assign weights
$$
       q_0=1/2,\qquad q_\pi=w=\frac{1}{2(1+Q_s\sum b_j/|P_j|)},
       \qquad q_{B Y_j}=w Q_s b_j/|P_j|.
 \tag{12}
$$
These are strictly positive. The positive gaps all have phase $-1$ and total mass one half. In scaled coordinates $Q$ is exactly the minimizing polynomial for $\lambda$. Indeed for any degree $\le k$ variation $V$ with $V(0)=0$, $V(s)=\sum l_j(s)V(Y_j)$, and the signs in (12) cancel the entire cross term $\mathbb E[Q V]$. A squared norm remains. Direct substitution now yields
$$
 \begin{aligned}
  1-\lambda
   &= w\left(1-Q_s^2-Q_s\sum b_j(|P_j|-1/|P_j|)\right)\\
   &= w(A+Q_s D)\le \frac{\pi(4k^2+2kz)}{2(B-16\pi k^2)},\\
  \mathbb E\frac{X}{B-X}
   &\le\frac{\pi(1+2k/z)}{2(B-16\pi k^2)}\qquad (z>0).
 \end{aligned}
 \tag{13}
$$
For the last line, $Y_j/(1-Y_j)\le t_j^2$ by rounding downward. Use (9)–(10) and $s/(1-s)\le sK$. The cancellation in the middle line avoids an error growing with $z/k$.

**Width only.** Use $z=0$ and $B>2\pi k^2/\delta+16\pi k^2$. Equation (11) gives $A<\delta<1$. The first bound in (13) is strictly below $\delta$. Section 1 gives the desired observer with exactly $k+2$ occupied levels.

**Full energy.** Put $d_0=\min(\delta,1/2)$, $z=d_0/(2k\epsilon)$. Choose any
$$
    B>2\pi k^2/d_0+\pi/(2\epsilon)+16\pi k^2 .
$$
Then $A<2d_0\le1$. The two bounds in (13) are strictly below $d_0$ and $\epsilon$, respectively. Section 1 applies. Replacing $d_0$ by $\delta$ in the leading term increases the needed remainder by at most $2\pi k^2$. This proves the second inequality of (1). The estimate is deliberately conservative at moderate overlap. For $k=1$ and $\beta\le1/2$, [an exact solution](REALIZATION.md#4-what-a-fixed-upper-energy-buys) is available.


## 6. Prior results and limits of the claim

* The use of an energy moment to bound orthogonalization dates back at least to [Margolus and Levitin](https://arxiv.org/abs/quant-ph/9710043). Equal total probabilities on a ground and selected odd phases occur in [Levitin and Toffoli](https://arxiv.org/pdf/0905.3417#page=3) [C265-1]. [Ness, Alberti and Sagi](https://arxiv.org/abs/2206.14803) [C270-1] study speed limits from a spectral ceiling. Here there is also a projection of the stationary ground onto the evolving space. This imposes the reciprocal moment in (5).
* Evaluation norms and the corresponding Christoffel functions are standard, as are endpoint slopes of order $k^2$ for polynomials. See [Simon](https://arxiv.org/abs/0806.1528), [Kalmykov, Nagy and Totik](https://arxiv.org/abs/1610.06706) [C285-2], and [Christiansen and Rubin](https://arxiv.org/abs/2409.02623) [C284-2] on related polynomial problems. [Dette, Melas and Shpilev](https://arxiv.org/abs/2009.08853) [C272-1] give optimal designs for regression slopes. The common use of alternation and of cardinal derivatives is significant. Neither Chebyshev polynomials nor the design method is claimed here.
* What I did not locate is the **additive** price for these two constraints together with a vanishing characteristic function, a uniform error independent of the two probabilities and a matching family at $k+2$ occupied levels. The sandwich is a mathematical result for a specified experiment. It leaves the optimal remainder and classification of finite optimizers open. There is no assumption that nature chooses an observer by this cost.

## 7. What the checks cover

Lean uses the spectral equations (4) as input with real positive overlap $b$ satisfying $b^2=\beta$, finite complex amplitudes, and the explicit ceiling test. It verifies both lower bounds including the uniform constants. The general compression reduction, matching designs, rounding estimates, and passage to continuous comparison clocks above are written proofs.

* [WeightedPoly](ModularTime/WeightedPoly.lean), [NearCos](ModularTime/NearCos.lean), [PolyDefect](ModularTime/PolyDefect.lean), [TailCharge](ModularTime/TailCharge.lean) and [PolynomialTrial](ModularTime/PolynomialTrial.lean) prove the polynomial identity and the first scalar certificate.
* [JointData](ModularTime/JointData.lean), [JointBound](ModularTime/JointBound.lean) and [`sum_bound`](ModularTime/JointOptimum.lean) pass from the mixed moments to (2).
* [Outside](ModularTime/Outside.lean), [EdgeDrop](ModularTime/EdgeDrop.lean), [UniformCharge](ModularTime/UniformCharge.lean), [UniformTrial](ModularTime/UniformTrial.lean) and [`uniform_price`](ModularTime/UniformPrice.lean) give the uniform lower bound of (1). [LeftValue](ModularTime/LeftValue.lean) and [`width_price`](ModularTime/WidthPrice.lean) include the unknown positive offset for (3). The namespace is `ModularTime.Krylov.Bandwidth.Joint`.
* [Double precision tests](verification/derivatives.py) cover 42 width-only cases and 210 joint cases through $k=512$, including independent least-squares checks through $k=48$. They build and diagonalize 35 full operators through $k=16$, check the ground and its probabilities, containment of the first $k$ powers and orthogonality. The six-dimensional example gives a largest full energy about $150832.65$. [High precision tests](verification/extremes.py) add 48 cases at 120 digits with $z/k$ from $3.47\times10^{-39}$ to $2.5\times10^{31}$ and masses as small as $8.86\times10^{-95}$. These check feasibility of the unshifted spectral designs and their strict margins. They give no lower bound on experimental precision.

