# What a finite, noisy response can certify

[Study 26](README.md) · [The state test](Arrow.md) · [Sharp finite cost](Spin.md)

Let $a,b$ be real fluctuation vectors of norm at most one, and let $s_j=c(b,U^j a)$ denote **true** mean responses. Fix
$$
\alpha=|s_{-1}|,\quad E_N^2=\sum_{j=0}^{N-1}s_j^2,\quad
\epsilon_N=\max_{0\le j<N}|s_j|.
$$
A measurement supplies bounds on these quantities. For example if the absolute error of each reported value $\hat s_j$ is at most $e_j$, use $|\hat s_j|+e_j$ on the return side and $\max(0,|\hat s_{-1}|-e_{-1})$ as the guaranteed signal. None of the inequalities assumes independent errors. They require a common state, common probes, and known calibration. Uncertainty in reconstructing the filter must itself be included.

## 1. Can a small return explain an apparent excess?

Put $m=N+2$ and $p=\cos^m(\pi/(2m))$. Then
$$
p\alpha\ \le\ \frac{\|a\|\|b\|}2+
\sqrt{\frac{m-1}{4}-p^2}\ E_N.
$$
In particular an observed excess gives a *required* root-sum-square return, when the radical is positive. The zero-error constant is sharp. The noise multiplier here is an upper estimate.

To check it, let $(P,Y)$ be the first column of the $m$th power of the two-row matrix from [Spin](Spin.md), replacing $V$ by a scalar $z$. At $z=1$ the column is $(0,1)$. Write $P=(1-z)F$, $Y=1+(1-z)G$. At an intermediate power $j$ subtract $(\cos jt,\sin jt)$ and divide by $1-z$. The two coefficient rows update by the same real orthogonal rotation applied to $(F_j,zG_j-\sin jt)$. The shifted coefficients cannot overlap the newly added constant. Thus the sum of squares of both rows at $m$ is $\sum_{j=1}^{m-1}\sin^2 jt=(m-1)/2$. The second row sums to $-(m-1)/2$, by the same recursion. Each row has at most $m-1$ terms, so this second row consumes at least $(m-1)/4$. Finally $F(0)=p$. The remaining squared coefficient norm is at most $(m-1)/4-p^2$. Dotting with the observed differences $2(-1)^k s_{k-1}$ gives the bound by Cauchy–Schwarz.

## 2. How small can the responding space be?

If the real range of $R$ has finite dimension $d$, then
$$
\boxed{\quad d\ \ge\ (N+1)(\sqrt{\alpha^2+E_N^2}-E_N)^2.\quad}
$$
At $E_N=0$ the exact triangular argument gives $d\ge N+1$ for nonzero signal. For one fixed pair with nonzero signal and bounded **total** return energy $\sum_{j\ge0}s_j^2<\infty$, no finite responding dimension suffices. Infinite dimension alone does not force an exact orthogonal shift.

For instance $N=1000$, $\alpha=.5$, $E_N\le.05$ require at least 205 responding real directions by this estimate, at least 206 with the even-rank refinement. No gap between distinct frequencies is assumed. In a $D$-level system with all Hermitian probes allowed, at most $D(D-1)$ real directions respond since the diagonal ones in a state eigenbasis are null.

**Proof.** More generally consider vectors $x_i,y_i$ of norm at most one, $0\le i<n$, with $x_i$ in a $d$-dimensional space $K$,
$$
|\langle x_i,y_i\rangle|\ge\alpha,\qquad
\sum_{j<i}|\langle x_j,y_i\rangle|^2\le\epsilon^2 .
$$
Take $\epsilon>0$, $q=\sqrt{\alpha^2+\epsilon^2}-\epsilon$, $\lambda=\epsilon(\epsilon+q)$. Start with $S=I$. For each $x=x_i$ update
$$
S\longmapsto S-\frac{(Sx)(Sx)^*}{\lambda+\langle x,Sx\rangle}.
$$
The update preserves $K$. The invariant before input $i$, for every $z,y$, is
$$
\lambda\big(\langle z,Sz\rangle-2\langle z,y\rangle+\|y\|^2\big)+
\sum_{j<i}|\langle x_j,y\rangle|^2\ge0 .
$$
For the induction, substitute $z-fx$ in the old inequality with $f=\langle z,Sx\rangle/(\lambda+\langle x,Sx\rangle)$ and add $(\lambda f-\langle x,y\rangle)^2$. The case $y=0$ proves positivity. Optimize the invariant at $z=x_i$ over scalar multiples of $y_i$. Writing $u=\langle x_i,Sx_i\rangle$ gives
$$
u\ge\lambda\alpha^2/(\lambda+\epsilon^2)=q(q+\epsilon).
$$
The decrease of trace on $K$ is at least $u^2/(\lambda+u)\ge q^2$. Sum over $i$. Finally use $x_i=U^{N-i}Ra$, $y_i=U^{N-i}Ub$ for $0\le i\le N$ and $\epsilon=E_N$. The earlier cross terms are the measured returns in reverse order. This assignment charges only the active directions. For exact silence the cross matrix is triangular with nonzero diagonal.


## 3. Can one recover actual readings?

**Near the half ceiling.** Put $D=2\alpha$, $w=\cos^m(\pi/m)$,
$g=2\sqrt{N+1}\,E_N$ and $d_0=2-(1+w)D+g$. For each original vector $x=a,b$ and **simultaneously** for $1\le k\le N+1$,
$$
|\langle x,U^kx\rangle|\le |1-D|+d_0+g+\sqrt{2d_0}.
$$
Take unit norms when interpreting these as cosines. If only a range for $\alpha$ is known, evaluate a conservative bound over that range. For $D=1$ with exact vanishing returns the expression is about 1.165 at $N=10$ (no information), .355 at 100, .1041 at 1,000 and .03191 at 10,000. For large $N$ it scales as $\pi/\sqrt{N}$. Accumulating noise can make a shorter prefix more informative.

Here is the calculation. Flip the detector sign if needed. With $M_k$ as in [Spin](Spin.md), the rotation at any angle $t$ gives
$$
|\cos^m(t)D+\cos(mt)(M_0-D)|\le1+g.
$$
Use the same two-row proof as in §1, bounding the intermediate sum of squares by $m-1$. With $t=\pi/m$ this gives $M_0\ge1-d_0$ and $\|a-b_*\|\le\sqrt{2d_0}$. All $M_k$ in the stated range differ from $M_0-D$ by at most $g$ by telescoping. Replace the detector or source by its nearly identical partner in each inner product. The rephasing is orthogonal and commutes with $U$.

**Away from the ceiling.** There is also a constructive sufficient condition. Select a desired maximum lag $L$, an overlap tolerance $0<\delta<1$ and a number of rounds $J$ with $LJ\le N$. Write $\epsilon=\epsilon_N$,
$$
B=\epsilon((1+\delta)^J-1).
$$
If $\alpha>(1-\delta^2)^{J/2}+B$, we can recover a unit vector $x$ in the real span of $a,\ldots,U^{LJ}a$ with
$$
|\langle U^ix,U^jx\rangle|\le\delta\quad(0\le i<j\le L),\qquad
|c(b,U^{-1}x)|\ge\alpha-B.
$$
With $L=5,\delta=.30,J=39,\epsilon=10^{-6}$ the required signal is greater than $.18675$ rounded up. For $L=20,\delta=.10,J=246,\epsilon=10^{-12}$ it is greater than $.30572$ rounded up. The latter is a very demanding noise condition. Pairwise overlaps alone do not guarantee reliable joint decoding of many labels.

Start at $x=a$. Look for $1\le k\le L$ with $|\langle x,U^kx\rangle|>\delta\|x\|^2$. If found, subtract $\delta U^kx$ with the sign of that overlap. This costs $L$ available lags at most and shrinks the squared norm by a factor at most $1-\delta^2$. The return bound grows by at most $1+\delta$ and the loss of forward signal is at most $\delta$ times the preceding return bound. All $J$ rounds would contradict the assumed signal. Stop early and normalize. The linear combination uses the original space. A physical implementation as a bounded binary observable is a separate question.

## Proof map

* Finite measurement errors and equality are checked in [ReturnError](formal/ReturnError.lean) and [Unfiltered](formal/Unfiltered.lean).
* [Learn](formal/Learn.lean), [Seen](formal/Seen.lean), [TracePrice](formal/TracePrice.lean) and [NoisySignal](formal/NoisySignal.lean) give the positive form invariant, trace argument and dimension bound. The noisy theorem is parameterized by any strictly positive error bound. [SignalRank](formal/SignalRank.lean) handles exact zeros.
* [AngularTest](formal/AngularTest.lean), [DirectRead](formal/DirectRead.lean) and [Unfiltered](formal/Unfiltered.lean) give the simultaneous original-probe bound with the detector sign oriented toward positive signal.
* [Whiten](formal/Whiten.lean), [ShortFilter](formal/ShortFilter.lean) and [ShortClock](formal/ShortClock.lean) prove finite accessibility and the constructive overlap bound. [arrow.py](checks/arrow.py) checks both exact and noisy examples.
