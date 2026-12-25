# A sharp test for apparent control at a clock reading

Suppose the observer can alter a setting without touching a retained report. In one configuration the target is almost always positive at a certain clock reading. In another it is almost always negative. The report agrees with the target and the clock shows that reading equally often in both configurations.

**Even a change from 0% to 100% can occur with no change at all to the target or the report.** An observer might have changed which cases the clock picks out. Equal sampling frequencies on two tested configurations do not close this loophole. The right test controls how strongly sampling varies over the **whole space of alternatives**, including the ones tagged by different report values.

## The bound

Fix any finite stationary sector with projector $P$. No nondegeneracy or assumption of independent witnesses is needed. Specify three commuting binary projections.

- $D$ selects a clock region.
- $C\le D$ is the positive event within it, for example the target sign is positive there.
- $M$ is a report, stored on a physical part untouched by the proposed setting change.

Compare two normalized states supported on $P$ with the same sample probability $p\in(0,1)$ and the same marginal probability $m$ for $M$. The latter follows for any deterministic local channel on the complement of the report. The proof only assumes equality of the two probabilities. It also covers comparisons needing no channel. Define the observed response and error by

$$
G=\left|\Pr_1(C\mid D)-\Pr_0(C\mid D)\right|,\qquad
e=\max_i \Pr_i(C\ne M\mid D).
$$

Let $\kappa=\|PDP-pP\|$ be the largest deviation of the sampling weight from $p$ on any sector state. Let $\lambda=\|(I-P)MP\|$ and $L=2\lambda^2$. As in [the record theorem](Retention.md), $L$ is the largest probability of leaving the sector under an unread projective check of the report. In particular $0\le\lambda\le1/2$. Set

$$
A=\min\left(1,\frac{\kappa}{\sqrt{p(1-p)}}\right),\qquad
B=2\lambda=\sqrt{2L},\qquad
F(A,B)=
\begin{cases}
A\sqrt{1-B^2}+B\sqrt{1-A^2},& A^2+B^2\le1,\\
1,& A^2+B^2>1.
\end{cases}
$$

**Theorem.**

$$
\boxed{G\ \le\ 2e+\sqrt{(1-p)/p}\ F(A,B).}
$$

For $p=1/2$, perfect agreement and prescribed upper bounds on $A,B$, the envelope is exact. The corresponding simple inequality for any $p$ is

$$
G\le 2e+\kappa/p+\sqrt{2(1-p)L/p}.
$$

Thus reliable records, stable readout and uniformly sampled alternatives are jointly incompatible with substantial changes in the sampled action **while the report stays untouched**. If the observer can interact with its own memory, apply this test to a separate, inaccessible witness. It would be inappropriate to impose this condition on a record the proposed action is allowed to update.

### Proof

Purify either state, tensoring all operators with identity on the purifying space. This is a norm computation. Write $\psi$ for the vector and $v=p(1-p)$. The centered vectors

$$
d=(D-pI)\psi/\sqrt v,\qquad u=2(M-mI)\psi
$$

have norms $1$ and $2\sqrt{m(1-m)}\le1$. Let $a=\|Pd\|\le A$, $b=\|(I-P)u\|\le B$. By orthogonal splitting,

$$
\frac{2|\langle DM\rangle-pm|}{\sqrt v}
=|\langle d,u\rangle|\le a\sqrt{1-b^2}+b\sqrt{1-a^2}\le F(A,B).
$$

For the last inequality, the middle expression is the sine of $\arcsin a+\arcsin b$. It increases up to angle $\pi/2$ and is never above one. Each sampled event probability differs from the corresponding sampled report probability by at most $e$. Subtract the two estimates, cancel $m$ and divide by $p$. This proves the bound. The variance inequality also proves $\lambda\le1/2$ by taking the supremum of $\|(I-P)(M-mI)\psi\|$.

### Uniform sample and stable report

If $PDP=pP$ and $[P,M]=0$, then $G\le2e$. For a perfect report, a local controller that cannot touch the report has zero response on this sampled event. This covers arbitrary sector dimensions. It requires no assumption of a blank or of perfectly distinguishable control states.

## Exact construction at half sampling

The following family saturates the bound for every $A^2+B^2\le1$. It also saturates the cap for larger upper budgets by reducing one of the two parameters to reach equality. Here the letters $A,B$ denote numbers, not operators.

Use a setting bit $X$, a dial sign $i$, a memory sign $j$ and a target with the **same** sign $j$ on the support. This equality is an explicitly supplied correlation. $D$ tests $i=+1$, $M$ tests $j=+1$ in the memory and $C$ tests $D$ and the positive target. Let $Z_D=2D-I$ and $Z_M=2M-I$. Put

$$
a=A,\quad b=B,\quad d=\sqrt{1-a^2},\quad c=\sqrt{1-b^2},\quad
t=ac+bd,\quad s=dc-ab .
$$

Then $t^2+s^2=1$. With $X=0$ choose the vector $\psi$ with nonnegative amplitudes $\sqrt{(1+tij)/4}$ on the four basis states $|0,i,j,j\rangle$. Both signs are fair and their correlation is $t$. Define the unit vectors $u=Z_D\psi$ and $v=Z_M\psi$. Their inner product is $t$. For $s>0$ set $w=(v-tu)/s$. For $s=0$, $v=u$ and take the normalized antisymmetric difference of the two basis states with $i=-j$ at this setting. In either case $w$ is unit and perpendicular to $u,\psi$.

Let $h=au+dw$. It is odd under simultaneous sign reversal while $\psi$ is even. On the span of $\psi,h$ the two compressed signs have zero diagonal by parity and off-diagonal elements

$$
\langle h,Z_D\psi\rangle=a,\qquad
\langle h,Z_M\psi\rangle=at+ds=c .
$$

Let $U$ flip both the setting and dial, leaving target and memory completely untouched. Take $P$ to project on the span of $\psi,h,U\psi,Uh$. The stationary law $I-P$ admits this symmetry and specifies no first configuration. The two blocks are orthogonal by the setting. In the second block only the dial sign is reversed. Consequently

$$
\kappa=a/2,\qquad
\lambda^2=\|PMP-(PMP)^2\|=(1-c^2)/4=b^2/4.
$$

Now compare $\psi$ with $U\psi$. Both give $p=m=1/2$ and $e=0$. Their sampled positive-target probabilities are $(1+t)/2$ and $(1-t)/2$. Thus $G=t=F(A,B)$. The **whole reduced state of target and memory** is unchanged by this transformation, even when the apparent response is maximal. The comparison law is engineered, with no claim that nature selects this sector or initiates its symmetry.

Two extremes show why both controls are essential.

| Allowed resources | Apparent change | What happened mathematically |
|---|---:|---|
| $A=1,B=0$ | 100 percentage points | A stable perfect memory coexists with complete selection by the dial |
| $A=0,B=1$ | 100 percentage points | The dial samples all sector states equally, but an unread memory test can leave the sector with probability $1/2$ |
| $A=B=0$ | Zero | With both checks and exact agreement, the conditional response cannot change at fixed memory marginal |

This example is intentionally an impostor. To establish physical execution one must go beyond conditional target readings, for example by identifying the coupling as in [the response model](README.md), or by testing a calibrated independent [four-action witness](../audit/README.md). Even those stronger tests identify physical relations and leave the occurrence of a directed event open.

[Sampling.lean](Sampling.lean) proves the normalized envelope algebraically, the contrast inequality and the plane identities. [check.py](check.py) verifies the weighted subspaces in 67 nondegenerate rational parameter examples and checks the endpoint identities. Purification, the projector norm reductions and global construction are written arguments.
