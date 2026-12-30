# From an exact dimension constraint to a leakage budget

The pure-clock results combine into a two-sided error estimate **for an individual set of dates and an individual noise level**. Its input is a list of simultaneous phase returns. The estimate also distinguishes a small unaccounted population from a truly absent energy level.

## 1. The finite calculation

Assume the hypotheses of [LEVELS](LEVELS.md) and the tests in [TAILS](TAILS.md). Use $p>1$ and a fixed moment budget $M$ strictly above the true $p$-moment. For $0\le\tau\le1$, allow arbitrary pure rivals for which all but at most $\tau$ of the energy population is on at most $2d-2$ distinct levels. Call $\omega_\tau(\delta)$ the largest possible error in calibrated dates, understood as a supremum, with these restrictions and entrywise overlap error at most $\delta$. One can allow arbitrary probability distributions of the remaining energy, including a continuum.

With the return errors $r_k$ of [TAILS](TAILS.md), define
$$
 H_\tau(\delta)=\delta+
    \sup_{k\ge1}\min\left\{
    \tau r_k,\ k^{-p} r_k,\ \frac{\delta}{r_k}\right\}.
$$
Then, for all sufficiently small $\delta>0$,
$$
 \boxed{ c H_\tau(\delta) \ \le\ \omega_\tau(\delta)\
          \le C H_\tau(\delta) } \tag{1}
$$
with positive constants **uniform in both** $\tau$ and $\delta$. All terms with $k>\delta^{-1/p}$ are less than $\delta$ and may be dropped at a factor of at most $3/2$. This gives a finite comparison up to constants. The constants depend on the true experiment, including the conditioning of its phase vectors. The formula is a local description at a given true clock, so an observer without any estimate of its dates does not yet have an implementable confidence interval.

A convenient consequence requiring only tightness, valid without $p>1$, is
$$
 \|S-T\|_\infty\le C'(\delta+\sqrt{\tau\delta}). \tag{2}
$$
The mixed term is attained in order when $\tau\asymp k^{-p}$ and $\delta\asymp k^{-p} r_k^2$ along close returns. With $\tau=0$ this gives [the exact dimension result](LEVELS.md). With $\tau=1$ the upper side of (1) holds even for arbitrary **comparison** probability measures obeying the moment bound. In that case there is no need to factor the measure as a pair of independent energies.

## 2. Lower bound

A small change of one free date while keeping the true clock changes the table by at most a fixed constant times the date change. This gives the first term. For each $k$, use the pure construction of [TAILS, section 2](TAILS.md) with
$$
 h=c_0\min\{\tau,k^{-p},\delta/r_k^2\}.
$$
The population on all new levels together is at most $2hB$. The cost increase is at most $4hB(B+k)^p$. The table error is at most $16\pi^2Bh r_k^2$. A single positive $c_0$ suffices for every $k$ and keeps the new dates inside the allowed neighborhood. The displacement is $h r_k$. Take the supremum to get the lower bound.

## 3. A bound for each remote line

Fix a nonzero true line $w$ and its tests $R,A$ as in [STABILITY](STABILITY.md). Write $s=\|S-T\|_\infty$, $H=H_\tau(\delta)$ and $b=\delta/H\le1$. First suppose $\tau>0$. For $z=z(S,u)$, write $\rho=\|Bz\|_2$ as before. There are fixed constants such that for all sufficiently large $|u|$,
$$
 \|R(zz^*)\|
 \le C_1\left(\frac{\rho^2}b+
          H(|u|^p+1/\tau)+|u|s\right). \tag{3}
$$

Here are the details of the estimate. Let $f$ be a closest true phase vector to $z$, let $D_0=\|z-z(T,f)\|_\infty$ and choose the nearest integer $k$ to $u-f$. Thus $1\le |k|\le C|u|$. By comparison to the true dates,
$$
 |u-f-k|,\ r_{|k|}\le C_2(D_0+|u|s).
$$
If $D_0\ge c_2 b$, use (4) of [TAILS](TAILS.md) to get $O(\rho^2/b)$. If $|u|s\ge c_2 b$, use $\|R\|\le C_3\rho$ on the individual matrices and the elementary inequality $2\rho\le \rho^2/b+b$. Take $c_2$ sufficiently small. In the remaining case $r_{|k|}<b$, so by the definition of $H$ and $\delta/r_{|k|}>H$,
$$
 r_{|k|}\le H\max\{|k|^p,1/\tau\}.
$$
Even when $u-f-k$ is much larger than this actual return error there is no first-order contribution from this frequency offset. Indeed
$$
 \|z-z(T,u-k)\|_\infty\le 2\pi(r_{|k|}+|u|s)=:v.
$$
The compact estimate of [STABILITY](STABILITY.md) with dates exactly $T$ on the bounded interval containing $u-k$ gives
$$
 \|R(V(T,u-k))\|\le C_4\|B z(T,u-k)\|^2\le C_5(\rho^2+v^2).
$$
Transferring the matrix back costs $O(v)$ since the coordinates have unit modulus. Here $v$ is bounded. These inequalities give (3).

For $\tau=1$ integrate (3) over $|u|>U$ with a probability measure of moment at most $M$. The first term costs $O(\delta/b)=O(H)$, the second $O(H)$, the last at most $C_1 M U^{1-p}s$. Increase the fixed $U$ so this coefficient of $s$ is small and so the tail removes little of the measured $A$ mass. On the remaining compact interval integrate the Taylor estimate. The result is
$$
 a s\le C_U(s^2+H)+a s/2,\qquad a=A(G)>0.
$$
The earlier compactness argument gives $s\to0$, so the upper bound follows. This is the reason for $p>1$ in (1). The proof of the rate criterion in [TAILS](TAILS.md) also covers $p=1$.

## 4. Including the leakage constraint

It suffices to consider sequences with $\tau\to0$. If $\tau$ stays bounded below, the unrestricted bound applies since $H_1\le H_\tau/\tau$. To prove (2) alone for $\tau$ bounded below under tightness, one can use the compact estimate on $[-U,U]$ as in section 3 and the bound $O(\sqrt\delta)$ for the integral of $\rho$ on the tail by Cauchy–Schwarz. Uniform tightness allows a fixed $U$ leaving little $A$ mass outside. The argument separating schedules away from $T$ works with tightness throughout.

For $\tau\to0$ split each pure comparison into the pairs from the at most $2d-2$ selected levels and all other pairs. The other pairs have total probability at most $2\tau$. This splitting is valid for a general energy distribution by taking its product with itself and pushing forward by the difference. Keep their test contributions separate. Positivity gives the same $O(\delta)$ estimate for the integral of $\rho^2$ in each part.

The selected levels have total weight tending to one. The subsequence proof of [LEVELS, section 3](LEVELS.md) up to and including (2) there uses only that the limiting table is $G$, tightness and the nonnegative $Q$ bound. Thus we can again choose the singleton pair of weight bounded below and its $w$. The contribution of all other selected pairs to $R$ is $O(\delta)$.

For (2) the unselected pairs contribute $O(\sqrt{\tau\delta})$ by Cauchy–Schwarz applied to $\rho$. For (1) integrate (3) over their high frequencies. The $1/\tau$ cost is canceled by the bound $2\tau$ on mass. Their integral of $|u|$ tends to zero by Hölder's inequality since $p>1$. Their low frequencies cost $O(\delta+s^2+\tau s)$ by the bounded-window Taylor estimate and boundedness of $A$. Thus the unselected contribution is $O(H+s^2)+o(s)$. The singleton Taylor estimate absorbs these errors exactly as before. If no uniform $C$ existed, a sequence with $s/H\to\infty$ would have the subsequence just ruled out. This proves (1), and the same contradiction with $\delta+\sqrt{\tau\delta}$ proves (2).

## 5. Schedules with uniformly poor simultaneous returns

If $m=n-2$ and $r_k\ge c k^{-1/m}$ for every $k$, the finite calculation simplifies to
$$
 \omega_\tau(\delta)\asymp
 \delta+\min\left\{\sqrt{\tau\delta},\ \delta^{(mp+1)/(mp+2)}\right\}.
$$
For the upper bound use (2) and [TAILS](TAILS.md). For the lower bound put $h_*=\min\{\tau,\delta^{mp/(mp+2)}\}$. If $h_*\lesssim\delta$ the linear term suffices. Otherwise take an integer $L$ comparable with $\sqrt{h_*/\delta}$. By the box argument some $1\le k\le L^m$ has $r_k\le 1/L$, and by hypothesis $r_k\ge c/L$. Then $k^{-p}\gtrsim h_*$ and all three terms inside the minimum in $H_\tau$ are at least a constant times $\sqrt{\delta h_*}$. The arithmetic assumption is special. Almost every choice of dates fails this uniform inequality.

These are proposed mathematical results. The sharp comparison, the dimensional upper bound and the asymptotic arguments are written proofs. The exact pure-state splitting calculation is machine checked in [SplitCost](ModularTime/SplitCost.lean). The literature boundaries are discussed in [LEVELS](LEVELS.md) and [TAILS](TAILS.md).

