# What can a finite list of distant readings certify?

[Study 26](README.md) · [Fixed clocks](Sustained.md) · [Local implementation](HalfLine.md) · [Checks](checks/sustained.py)

A clock optimized for tomorrow can beat the best clock designed for indefinite use. Could the designer also beat that benchmark next month and next year? **Yes, on any prescribed finite list.** At fixed gap ratio, the best guaranteed fractional improvement at all $N$ distances is of order $1/N$, however far apart those distances are. Conversely, many near-optimal readings put quantitative constraints on the earlier state. We give both statements with constants.

## 1. Normalize what we observe

Use [the same setup](Sustained.md#1-what-counts-as-late) and initially $M=aI$. For a unit input $u$ let $b_n=\|B_n Wu\|^2$. At positive index $n$ the detector is separated from the source by at least $n+1$ couplings. Define
$$
s_n=\frac{1+q^{2n}}{2q^{2n}}\,\frac{a}{1-a}\,\frac{b_n}{1-b_n}.
$$
The sustained half-line gives $s_n=1$ at every $n$. A law tuned only for $n$ can reach $2/(1+q^{2n})$.

For **any** finite, nonempty set $I$ of $N$ distinct positive indices, varying the clock and detectors within the stated band and holding $q,a$ fixed, we have
$$
\boxed{\quad 1+\frac{(1-q^2)^3}{128N}
\ \le\ \sup_{\rm clocks}\min_{n\in I}s_n\
\le\ 1+\frac{3}{N(1-q)^2}.\quad} \tag{1}
$$
The upper bound should be combined with the single-target bound. The constants in (1) are conservative. The dependence on $N$ cannot be improved in order for fixed $q$. The left side is realized as a lower guarantee by one finite clock for the entire list. Asking for its score at additional distances after fixing that clock is a different problem.

This is a simultaneous version of polynomial prediction at an exterior point. For related criteria see [Dette and Wong on robust extrapolation](https://academic.oup.com/biomet/article-abstract/83/3/667/241497) and [Dette and Huang on the two degrees $m,2m$](https://www.ism.ac.jp/editsec/aism/52/557.html). We use one comparison to a single indefinite horizon, with arbitrary finite sets of distances.

## 2. A finite state certificate

Suppose $s_n\ge1-\delta$ at all the selected indices, where $\delta\ge0$. Set $\ell=2\min I$, $\mu=a(1-a)$, $C=(1-a)/a$ and $h_k=a c_k+(1-a)q^k$. For a cut $U_k$ as in [the recovery theorem](Sustained.md#5-recovering-early-states-from-late-success), $0\le k\le\min I$, we obtain
$$
\boxed{\ \left\|U_k Wu-\frac{C_k(T)AWu}{h_k}\right\|
\le \frac{\sqrt\mu}{h_k}\left[
(1+\sqrt C)\sqrt{\delta+\frac{3}{N(1-q)^2}}+
2\sqrt C\,q^{\ell-k}\right].\ } \tag{2}
$$
Take the inner product with $Wu$ to get the same error bound for the probability outside the cut relative to $b_k^*$. The reference vector in (2) can be calculated from the static law and the source. The reference probability requires only $q,a,k$. If the observed settings leave all other inputs untested, (2) holds on this input. It is an operator norm statement if the same score floor holds on every unit input.

Use lower confidence limits on the probabilities if working with data, with joint coverage for the selected indices. This theorem assumes exact source calibration, band enclosure and separation. It does not validate those assumptions or manufacture statistical confidence from a single reading. At large $n$ a small relative error in $b_n$ is an exacting demand because $b_n$ is exponentially small. For short lists or $q$ near one, the error bound can be vacuous.

**Example.** For $a=1/2$, $q=1/2$, $k=1$, the prefactor is $4/7$. Even at a perfect score floor with a distant first test, 100 indices give about $0.396$ of vector error allowance. The bound is a worst case over clocks with arbitrary hidden excited structure. It would be a mistake to infer a precise reconstruction from a few good scores.

The general, unnormalized form in [FiniteRecovery](formal/FiniteRecovery.lean) applies to any stationary $w$. Set $g=PAw$, $e=QAw$, $v=w-g$, $D_k=q^k v-C_k(T)e$. Suppose for every $y$ a stationary $w'$ exists with $PAw'=Py$ and $\|QAw'\|\le b\|y\|$. Use the lower bound $t_0$ for the observed quantities
$$
\frac{1+q^{2n}}{2q^{2n}}\,
\frac{\|B_n g\|^2\|g\|^2}{\|g\|^2-\|B_n g\|^2}.
$$
Take the quantity as zero for a null input to this test. For $g\ne0$ the denominator is positive by separation and $\langle g,Aw\rangle=\|g\|^2$. Then
$$
\|U_k D_k\|\le (1+b)
\sqrt{\|e\|^2-t_0+\frac{3\|e\|^2}{N(1-q)^2}}+2b\,q^{\ell-k}\|e\| . \tag{3}
$$
The square root is real whenever the data satisfy the assumptions. [Coverage](formal/Coverage.lean) proves the conditioning estimate, including $b=\sqrt C$ for $M=aI$. In this case $t_0=\mu(1-\delta)$ and $U_k D_k=h_k U_k Wu-C_k(T)AWu$.

## 3. Where the count comes from

We give the argument because a bound from a single polynomial does not control how often the same law can do well. Use the doubled space, $z_j(w)$ and reflection $R_n$ of [Sustained §3](Sustained.md#3-proof-by-two-projections). Write $V=\|z_0(w)\|^2$.

At depth $m$ remove the span of the rows
$$
(1+q^2)z_{j+1}(w')-q\big(z_j(w')+z_{j+2}(w')\big),\qquad 0\le j<m,
$$
for all stationary $w'$. Let $X_m$ be the projection of $z_0(w)$ perpendicular to these rows. We can also remove any further nested families of vectors whose spans are invariant under $R_n$ for $m+1=2n$ and whose reflections under $I+R_n$ are killed by $q^n B_n LU^{-n}$. We will use this freedom for (2).

Write $H_m=\|X_m\|^2$ and
$$
d_m(j)=\langle X_m,z_j(w)\rangle-q^j H_m,\qquad
E_m=\max(0,d_m(m+1)).
$$
Work in real inner products. For $m=2n-1$ define
$$
Y_n=\frac{\|(I+R_n)X_m\|^2}{2(1+q^{2n})}
=H_m+\frac{d_m(m+1)}{1+q^{2n}} \le H_m+E_m.
$$
The equality uses reflection of the removed span into itself. The detector score in the general form preceding (3) is at most $Y_n$. To see the odds correction, put $y=LU^{-n}(I+R_n)X_m$. Then $q^n B_n y=-(1+q^{2n})B_n g$, and $y\perp g$. Subtract the component of $B_n g$ along $g$ before applying Cauchy–Schwarz. This gives
$$
(1+q^{2n})^2\|B_n g\|^2\|g\|^2
 \le q^{2n}\|y\|^2\big(\|g\|^2-\|B_n g\|^2\big).
$$
The same identity follows by minimizing the norm of a trial vector with the desired projection. Thus $Y_n\ge\mu s_n$ in §1.

Now $d_m(0)=0$. The row equation implies
$$
(1-q^{2j+2})d_m(j)=q(1-q^{2j})d_m(j+1),\qquad j\le m .
$$
Use it at depth $m+1$ and subtract successive projections. Pythagoras gives
$$
E_m\le\sqrt{V(H_m-H_{m+1})}+q E_{m+1},\qquad 0\le E_m\le\sqrt{V H_m}.
$$
The important decreasing quantity is
$$
F_m=V H_m-q(1-q)E_m^2\ge0,\qquad
F_m-F_{m+1}\ge(1-q)^2 E_m^2 .
$$
These statements follow by squaring the preceding bound and completing the square.

Suppose $Y_n\ge t_0$ at all the selected distances. For any $s<2\min I$, we claim
$$
N(1-q)^2(t_0-H_s)\le3V . \tag{4}
$$
Only $t_0>H_s$ and $V>0$ need discussion. Put $D_m'=Vt_0-F_m$ for $m\ge s$. This is positive and increasing. At a selected depth $m=2n-1$ we have $D_m'\le(5/4)VE_m$, since $E_m\le V$. Therefore $3V^2/D_m'$ drops by at least $(1-q)^2$ from $m$ to $m+1$. Indeed $D_m'(D_m'+(1-q)^2E_m^2)\le 3V^2 E_m^2$. Summing only the selected decreases proves (4). With no additional rows and $s=0$, $H_0=V$, which proves the upper bound in (1).

The chain is formalized in [NestedFit](formal/NestedFit.lean), [Discount](formal/Discount.lean), [Overshoot](formal/Overshoot.lean), [SymmetricRows](formal/SymmetricRows.lean), [ReflectedFit](formal/ReflectedFit.lean), [Forecast](formal/Forecast.lean), [Reserve](formal/Reserve.lean), [SparseCount](formal/SparseCount.lean), [FinitePort](formal/FinitePort.lean) and [Odds](formal/Odds.lean).

## 4. Test an earlier state without assuming the answer

Take $y$ in the range of $U_k$. Pick $w'$ as in the coverage condition. Define $y_j=U^j(Qy,0)$ in the auxiliary rotation. At the selected distances the detector sees $y_j$ as if it had the same stationary component as the source $Aw'$, provided $k\le j\le2n-k$. Use $2k\le\ell\le2\min I$ and
$$
\alpha=\frac{q^k(1-q^{2(\ell-k)})}{1-q^{2\ell}},\qquad
\beta=\frac{q^{\ell-k}(1-q^{2k})}{1-q^{2\ell}}.
$$
They are nonnegative, $\alpha+\beta\le1$ and satisfy both $\alpha+q^\ell\beta=q^k$ and $q^\ell\alpha+\beta=q^{\ell-k}$. This cancels both terms of the reflected detector weight $q^j+q^{2n-j}$ at once.

At depth $m$ include
$$
y_{j+k}-\alpha z_j(w')-\beta z_{j+\ell}(w')
$$
and the row with the three offsets reversed, for $j+\ell\le m+1$. These rows obey the nesting, reflection and invisibility conditions in §3. Already at $s=\ell-1$ the unshifted row is present. Its norm is at most $\|Qy\|+\|e_{w'}\|$. Its inner product with $z_0(w)$ is $-\langle y,D_k\rangle$ up to an error of at most $2q^{\ell-k}\|e_w\|\|e_{w'}\|$ by the two identities for the coefficients. Its inner product with $X_s$ is zero. Apply (4) to bound $\|z_0-X_s\|^2=V-H_s$. Taking $y=U_kD_k$ gives (3), including the case $y=0$.

See [Counterweight](formal/Counterweight.lean), [Lag](formal/Lag.lean), [LagRows](formal/LagRows.lean), [LagError](formal/LagError.lean) and [FiniteLag](formal/FiniteLag.lean). Only the measured indices need physical detectors. Other $B_n$ can be set to zero.

## 5. Why no finite list is definitive

Here is a finite rival. Take a probability measure $\nu$ on $[-1,1]$ with $\int C_j\,d\nu=q^j$ through degree $m\ge4\max I$. There is an explicit finite choice. Use $m+1$ values $x_j=\cos((j+1/2)\pi/(m+1))$, $0\le j\le m$. Give them weights
$$
\frac{1+2\sum_{r=1}^m q^r C_r(x_j)}{m+1}.
$$
Choose $m$ large enough that $2q^{m+1}<1-q$. Multiplication by $1-2qx+q^2$ and telescoping prove positivity. Cosine orthogonality on the grid gives the moments.

Set $\Delta=1-q^2$, $F_i=C_{2i}-q^{2i}$, $F=\sum_{i\in I}F_i$, $\lambda=\Delta^2/(16N)$. Perturb $\nu$ to $(1+\lambda F)\nu$. This is a probability measure and its density is at least $1/2$. The cosine product formula gives
$$
\int F_i F_j\,d\nu=\frac{q^{2|i-j|}-q^{2(i+j)}}2 .
$$
These covariances are nonnegative. Summing a geometric series in each direction shows $\int F^2\,d\nu\le N/\Delta$. The diagonal term alone gives $\int F C_i^2\,d\nu\ge\Delta/4$.

Test any polynomial $p$ of degree at most $i$ normalized to $p(t)=c_i$. The difference $u=p-C_i$ satisfies $\int C_i u\,d\nu=0$ since $\int C_i C_j\,d\nu=q^i c_j$ for $j\le i$. Completing a square yields
$$
\begin{aligned}
\int p^2(1+\lambda F)\,d\nu
&\ge \int C_i^2\,d\nu+\lambda\int FC_i^2\,d\nu-2\lambda^2\int F^2\,d\nu\\
&\ge (1+q^{2i})/2+\Delta^3/(128N).
\end{aligned}
$$
The original norm is at most one. Thus its fractional improvement is at least the stated bonus, for every selected degree at once.

For the actual clock take a ground coordinate at $t$ and excited coordinates at the grid values. If $\rho_j$ are the perturbed weights, use the ray of $(1,\sqrt{C\rho_0},\ldots,\sqrt{C\rho_m})$ as the source. Its stationary weight is $a$. The far detector rejects all polynomials of degree at most $i$ applied to this vector. Its ground probability is the minimum over unrestricted polynomials of this degree of
$$
(1-p(t))^2+C\int p^2(1+\lambda F)\,d\nu .
$$
Minimize first at fixed $p(t)$ and then over that number. The odds are exactly $C$ times the minimum excited norm squared at $p(t)=1$. This proves (1). The excited spectrum lies within the given band. Unused eigenvectors at the band edges can make both bounds exact.

[CosineGrid](formal/CosineGrid.lean), [GeometricGrid](formal/GeometricGrid.lean), [AngularMoments](formal/AngularMoments.lean), [Features](formal/Features.lean), [Perturbation](formal/Perturbation.lean), [Multiple](formal/Multiple.lean) and [Simultaneous](formal/Simultaneous.lean) verify the construction and polynomial inequality. [SpectralOffer](formal/SpectralOffer.lean), [WinningClock](formal/WinningClock.lean) and [EveryFiniteList](formal/EveryFiniteList.lean) build the actual finite Hermitian matrix, source ray, orthogonal projections and simultaneous strict lower guarantee. The exact odds interpretation follows by the scalar minimization above.
