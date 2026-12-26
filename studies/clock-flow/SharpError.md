# Why the exponent is two fifths

[Study 26](README.md) · [The two observations](ClockError.md) · [Choosing the rate](Calibration.md)

There are three scales. A net of spacing $r^2$ takes order $r^{-2}$ steps to cover the band. On each step a narrow error of height $r^4$ can cost as little as order $r^{12}$ in squared norm. Together those errors can shift a reading by order $r^2$ while spending order $r^{10}$. The root mean square cost is $r^5$.

Two difficulties remain. The errors are measured on the distorted axis and can overlap. Also there is a smoother error of order $r^3$, much bigger than $r^4$. We need to account for both.

## 1. Real-coordinate theorem

Write $a=(1+\sqrt5)/2,\ L=1+a$. Suppose $f$ is continuous nondecreasing with $f(0)=0,\ f(1)=1,\ f(L)\le4$. For $s=a,-1$ take continuous nondecreasing lifts
$$
T_s(f(x))=f(x+s),\qquad T_s(y)=y+s+p_s(y)+E_s(y).
$$
Assume $0<r\le10^{-3}$ and
$$
|p_s|\le r^3,\qquad\operatorname{Lip}(p_s)\le r^3,\qquad
\int_{-1}^5 H(y)\,dy\le r^{10},\qquad H=E_a^2+E_{-1}^2 .
$$
Then
$$
D=\max_{0\le x\le L}|f(x)-x|\ \le\ 12000 r^2.
$$
In this section $D$ is a real-axis discrepancy. The $D_s$ of [ClockError](ClockError.md) were errors of circular maps.

Rotate by $P(x)=x+a$ below one and $P(x)=x-1$ at or above one, on $[0,L]$. This auxiliary iteration uses arithmetic on the known transition ratios. It presupposes no visits of the universe to the listed points. Write $x_i=P^ix$.

**Spacing.** For $0\le i<j$,
$$
|x_j-x_i|\ge1/(j-i).
$$
Indeed $x_j-x_i=ka-m(a+1)$ for $k=j-i$ and some $0\le m\le k$. Multiplication by $k(a-1)+m(2-a)$ gives the integer $k^2-km-m^2$. It is nonzero by irrationality, also by descent from $(k,m)$ to $(m,k-m)$ in the putative equality case. The multiplier lies in $(0,k]$. In particular if $n r^2\le24$, any interval of radius $d$ contains at most $1+48d/r^2$ of the samples with $0\le i<n$.

**Coverage.** For $0<v\le1$ and $v<y<L$, some $jv\le24$ gives $y-v\le x_j\le y$. Here are details of a constructive proof. A block with $k$ steps and integer offset $m$ has displacement $s=ka-mL$ modulo $L$. Begin at $(1,0)$ and replace $(k,m)$ by $(2k+m,k+m)$. This divides $s$ by $L$ and keeps $s(ka+m)=a^2$, so $ks\le a$. At scale $s$ every target in $[0,L]$ can be approached from below within $s$ by a displacement of cost $ns\le8$. At the first scale use 0 or $a$. At the next add the new block zero, one or two times since $L<3$. The new cost is at most $8/L+2a\le8$. Stop when $s\le v<3s$. Use the displacement needed from $x$ to $y$ modulo $L$. Since $y-v>0$ and $y<L$, the reached point is on the intended copy of the interval. For $v\le 1/4$ an arbitrary target, endpoints included, is within $2v$ of a sample with $jv\le24$, by moving the target slightly into the interior.

## 2. Charge the narrow errors

For either lift $E_s(y)-E_s(z)\le2(z-y)$ when $y\le z$. At any $y\in[0,4]$ let $v=\min(|E_s(y)|,r^3)$. On a one-sided interval of length $v/4$ beginning or ending at $y$ we have $|E_s|\ge v/2$. Thus $v^3\le16r^{10}$, which rules out $v=r^3$. Moreover
$$
|E_s(y)|^3\le16\int_{y-r^3}^{y+r^3}H(u)\,du .
$$
Apply this at $z_i=f(x_i)$ using the branch $s_i$ at $x_i$. A point $u$ appears in at most $1+48(D+r^3)/r^2$ windows by spacing on the original axis. For $n r^2\le24$,
$$
r^2\sum_{i<n}|E_{s_i}(z_i)|^3
\le 16\big(r^2+48(D+r^3)\big) r^{10}.
$$
Use $40000r^8 t\le8000000 r^{12}+t^3$ for $t\ge0$ (split at $200r^4$). This gives
$$
\sum_{i<n}|E_{s_i}(z_i)| \le 5000r^2+D/40 .
$$
Keeping $D$ inside this estimate is essential. Very large compressions of the measured coordinate are allowed.

## 3. Cancel the smooth error

Set $g=f-\mathrm{id}$, $B_n(x)=\sum_{i<n}p_{s_i}(x_i)$. The telescoping identity and the Lipschitz bound give
$$
|g(x_n)-g(x)-B_n(x)|\le5000r^2+D/40+n r^3 D\le5000r^2+D/20 .
$$
To compare $B_n$ at two starts within $2r$, the only nonmatching branches or wraps are within $2r$ of $0,1,L$ on the first trajectory. The terms outside these sets cost at most $2r^4$ each and those inside at most $2r^3$ each. By the count in §1 this gives
$$
|B_n(x)-B_n(y)|\le 2n r^4+6r^3(1+96/r)\le 630r^2 .
$$
For an arbitrary second start take a prefix of length $j\le24/r$ from the first that ends within $2r$ of it. Shifting the sum by $j$ costs at most $2jr^3$, using only the two ends. Thus $B_n$ varies by at most $678r^2$ over all starts. This comparison at two different resolutions prevents the larger smooth errors from accumulating coherently.

It follows that the *increment* $g(x_n)-g(x)$ varies by at most $10678r^2+D/10$. Starting at a maximum of $g$ makes the increment nonpositive, and starting at a minimum makes it nonnegative. This bounds its absolute value everywhere.

To bound $g(x)$ above, walk from $x$ to $[1-r^2,1]$ using coverage and use $f(1)=1$. To bound it below, walk from 1 to $[x-2r^2,x-r^2]$, using monotonicity and treating $x\le2r^2$ directly. This gives $D\le10680r^2+D/10$ and proves the theorem.

## 4. Why the exponent cannot be improved

Fix $N\ge2$, $\delta=1/(40N^2)$ and $\lambda=1/N$. Use the centers $c_{jm}=ja+m$ for $-N\le j\le N$ and arbitrary integers $m$. The closed intervals of radius $N\delta$ about these centers are disjoint. To see it, for $1\le k\le2N$ and an integer $l$ such that $|ka-l|\le2N\delta$, we must have $0\le l\le5N$. The same integer-product argument as in §1 applied to $(k+l)a-lL$ gives $1\le7N\cdot 2N\delta$, impossible. Centers with the same $j$ are a unit apart or more.

For $d\ge0$ define an odd pulse by
$$
B_d(u)=\max(0,\min(u,d-u))\quad (u\ge0),\qquad B_d(-u)=-B_d(u).
$$
Put $d_j=(N-|j|)\delta$. On a center interval let
$$
f_N(c_{jm}+u)=c_{jm}+u+(1-\lambda)B_{d_j}(u)
$$
and let $f_N(x)=x$ elsewhere. This is an odd increasing homeomorphism. Its slopes are $\lambda,1,2-\lambda$. It fixes 0, 1 and $a$ and **commutes with unit translation exactly**. Its maximum calibration discrepancy on $[0,L]$ is
$$
(1-\lambda)N\delta/2\ \ge\ 1/(160N).
$$

The other shift compares successive pulse heights $d_j,d_{j+1}$. At the same offset $u$, the discrepancy of their values has magnitude at most $\delta$. Moreover the disagreement on the **output** axis lies within $2\delta$ of either $c_{jm}+d_j$ or $c_{jm}-d_j$. For positive $u$, in the limit $\lambda=0$ the mapped coordinate relative to the center is $\max(u,\min(2u,d_j))$. If the two maps differ then this value lies within $\delta$ of $d_j$. The term $\lambda B_{d_j}$ moves it by at most another $\delta$. Reflect for the negative half. Zero pulses at the two ends of the train account for entering or leaving it.

There are at most $30N$ relevant centers for the window $[-1,5]$. Each contributes at most $8\delta^3$ to the integral of squared displacement. This proves the two real tests with $p_s=0$ and $r=N^{-1/2}$, since $240N\delta^3\le N^{-5}$. For the circular experiment of [ClockError](ClockError.md), $T_a(y)-y-a$ is one-periodic. Its $L^2$ norm with respect to $dy/(\pi(1+y^2))$ is at most a constant times its norm on one period by summing a convergent series of interval suprema. $Z$ is 2-Lipschitz and $M_a$ is a forward function. Thus $\epsilon_a=O(N^{-5/2})$ while $\epsilon_1=0$. Taking $N$ the ceiling of a suitable constant times $e^{-2/5}$ gives the lower bound for **every sufficiently small** error budget $e$.

The construction uses the compression idea from [Michor and Mumford, §5](https://arxiv.org/pdf/math/0409303#page=20). It matters that the clock may have regions with arbitrarily small slope. The examples give no lower bound of this order if one imposes uniform lower derivative bounds.

## 5. Checks and limits

There is an independent exact expression for the real-axis squared error on one period. With $\mu=1-1/N$ it is
$$
J_N=4\mu^2\delta^3\left(\frac1{12}+(N-1)\left(\frac{\mu}3+\frac14\right)\right).
$$
For a height change $j\delta\to(j+1)\delta$ on a positive half interval, scale the input by $\delta$. For $j\ge1$ the pulse difference rises linearly from zero to one on $[j/2,(j+1)/2]$, stays one until $j$, and falls linearly to zero by $j+1$. On the first two pieces the measured-axis Jacobian is $\lambda$, then one. This gives $\mu/3+\lambda j/2$ in units of $\mu^2\delta^3$. The zero case is the integral of one squared triangle, $1/12$. Interchanging the two heights gives the same integral since the difference of the two Jacobian weights integrates to a boundary term proportional to the cube of the displacement. Include both signs and both directions and sum.

[clock_error.py](checks/clock_error.py) integrates the piecewise linear discrepancy using all its breakpoints through $N=1024$ and checks this formula. Independent angular Fourier projections at two grid sizes give the following numerical examples. The reported digits are illustrative. The bounds above use no numerical fit.

| $N$ | Maximum error | Forbidden norm, about | Maximum error divided by norm$^{2/5}$ |
| ---: | ---: | ---: | ---: |
| 4 | .002344 | .00006733 | .109 |
| 8 | .001367 | .00001537 | .115 |
| 16 | .0007324 | .00000306 | .118 |
| 32 | .0003784 | .000000576 | .118 |

**Lean.** [GoldBound](formal/GoldBound.lean) proves the upper theorem for the lifts of [TwoLifts](formal/TwoLifts.lean). The proof uses [GoldenSeparation](formal/GoldenSeparation.lean), [GoldenMesh](formal/GoldenMesh.lean), [GoldenReach](formal/GoldenReach.lean), [Packing](formal/Packing.lean), [ErrorWindows](formal/ErrorWindows.lean), [GoldenSpikes](formal/GoldenSpikes.lean), [Accumulation](formal/Accumulation.lean), [Crossings](formal/Crossings.lean), [DriftSum](formal/DriftSum.lean) and [GoldSum](formal/GoldSum.lean).

[SharpFifth](formal/SharpFifth.lean) constructs the matching real-axis examples at every indicated scale. [Tent](formal/Tent.lean), [WaveSize](formal/WaveSize.lean), [WaveSpacing](formal/WaveSpacing.lean), [PulseTrain](formal/PulseTrain.lean) and [PulseSmooth](formal/PulseSmooth.lean) establish the homeomorphism. [PulseImage](formal/PulseImage.lean), [PulseSupport](formal/PulseSupport.lean), [PulseEnergy](formal/PulseEnergy.lean) and [EdgeCase](formal/EdgeCase.lean) check the integrated error and attained discrepancy. The full-circle comparison by summing periods, the asymptotic formulation and the more precise formula for $J_N$ are written arguments.
