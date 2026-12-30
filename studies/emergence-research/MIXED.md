# A stationary source cannot gain date information by using mixed signals

**Proposed resolution of the [open mixed-state case](../frontiers/STATIONARY_ORBIT.md#what-is-established-and-where-might-this-add-something).** Replace each pure clock reading by any density matrix of any finite dimension. Charge only the Bures length the density matrix actually travels. If every date is retained and the average commutes with the clock Hamiltonian, the old pure-state capacity through one bit remains exact.

At length $1.5$ the ceiling is about **0.93547 bits**. The [existing sender construction](../frontiers/ORBIT.md) exceeds one bit. Mixing the conditional clock states cannot close that gap under these assumptions. Holevo information is an ensemble measure, not a guarantee of that many bits decoded on a single trial.

The [Lean theorem](ModularTime/StationaryCapacity.lean) proves the ceiling, attainment, the full-length requirement and the endpoint law directly for the density matrices and Borel priors of the earlier study. The [verification map](VERIFICATION.md) distinguishes the formal conclusions from the physical interpretation and alternative proofs. The problem is the *unconditional information score*. The [postselection example](../frontiers/KEPT_READINGS.md) optimizes a different quantity and remains valid.

## Model and theorem

Use natural logs until converting to bits. Scale the full duration to $1$. Write $\rho_t=e^{-itH}\rho e^{itH}$ for $0\le t\le1$ and let $\nu$ be any probability measure on that interval. Assume
$$
 \sigma=\int\rho_t\,d\nu(t),\quad [\sigma,H]=0,\qquad
 \chi=S(\sigma)-S(\rho),\qquad
 L_{\rm used}=\sup_{0\le t_0<\dots<t_m\le1}\sum_j \arccos\|\sqrt{\rho_{t_j}}\sqrt{\rho_{t_{j+1}}}\|_1\le L .
$$
In this display the sum runs from $j=0$ through $m-1$. In quantum Fisher notation this length is $\sqrt{F_Q(\rho,H)}/2$, where $F_Q$ denotes the symmetric-logarithmic-derivative quantum Fisher information, with $F_Q=4\operatorname{Var}H$ on pure inputs. This unitary path has constant speed. $H$ already contains the duration and inverse $\hbar$. Neither the energy variance of an arbitrary purification nor its motion is charged to the experiment.

For $0\le L\le\pi/2$,
$$
 \boxed{\ \max \chi =
 h\!\left(\frac{1-\sqrt{1-4(L/\pi)^2}}{2}\right),\qquad
 h(p)=-p\log p-(1-p)\log(1-p).\ }
$$
Every optimum at positive budget uses the full length and gives equal probability to the two endpoints, with no interior dates. A rank-one qubit suffices. Tensoring it with an arbitrary inert mixed spectator gives mixed optima, so a purity conclusion would be false. For all lengths the same proof gives $\chi\le\log 2-1/2+2(L/\pi)^2$. We do not assert sharpness of that last line above $\pi/2$.

**Physical interpretation.** In the partner model the available system is one part of a state stationary under a sum of two local Hamiltonians. The partner is measured, every result counts, and the system is never corrected. The average must commute with its Hamiltonian. Conversely purify $\sigma$ in a common eigenbasis of $H$ and $\sigma$ with opposite partner energies. Measure on the partner the transposed effects
$$
 \left(\sigma^{-1/2}\int_B\rho_t\,d\nu(t)\ \sigma^{-1/2}\right)^\top .
$$
Use only the support of $\sigma$. Positivity puts almost every conditional state in that support, and the effects sum to identity there. This is the [ensemble steering construction](https://arxiv.org/pdf/quant-ph/0310001#page=4). It allows a phase-sensitive partner reader. No term here explains how that reader, the duration, or the Hamiltonian arose.

## Why the pure proof needs a new argument

A pure signal gives one set of frequencies whose *every* pair of distinct members must cancel in the mean. A mixed signal may have a zero matrix entry simply because two unobserved states are orthogonal. Its occupied frequencies can be arbitrarily close. Also its energy variance can be large even at zero motion. Replacing Fisher information by four times this variance would prove a weaker statement. Decomposing into pure states minimizing the average variance also fails to justify applying the pure theorem to each component. Only the mixed average is assumed stationary.

We will keep track of the unobserved states and prove a weighted version of the Gaussian estimate in [the pure proof](../frontiers/STATIONARY_ORBIT.md#3-compare-all-the-levels-to-a-single-pair). The two new steps are a bound on how often those states can point in the same direction, and a complex-variable inequality that charges the *minimum* prediction error for the energy.

## 1. Translate the clock into an energy prediction problem

In an energy basis, diagonalize $\rho$ inside every degenerate energy block. Then $\sigma=\operatorname{diag}(p_i)$ with $p_i=\rho_{ii}$. Delete zero weights. Let $E_i=H_i/\pi$ and take a matrix $W$ of full column rank with $WW^\dagger=\rho$. Write its rows as $\sqrt{p_i}\langle u_i|$ for unit vectors $u_i$. The matrix $B=W^\dagger W=\sum_i p_i|u_i\rangle\langle u_i|$ is faithful and has the nonzero spectrum of $\rho$. Hence
$$
 \chi=H(p)-S(B).
$$
Every pair $i\ne j$ with $\langle u_i,u_j\rangle\ne0$ has distinct energies and satisfies
$$
 \int e^{i\pi(E_i-E_j)t}\,d\nu(t)=0.
 \tag{1}
$$
Only these pairs are subject to cancellation. Call them coupled pairs.

For any Hermitian predictor $K$ on the column space define
$$
 V_K=\sum_i p_i\|(E_i-K)u_i\|^2
     =\|\operatorname{diag}(E_i)W-WK\|_{\rm HS}^2 .
$$
Then $\min_K V_K=(L_{\rm used}/\pi)^2$. For completeness, in an eigenbasis of $\rho$ take $W$ with columns $\sqrt{b_j}|j\rangle$ for $b_j>0$ and put $E=H/\pi$ in that basis. The two entries of the square for $j\ne k$ minimize at $K_{jk}=2\sqrt{b_jb_k}\,E_{jk}/(b_j+b_k)$ on the support, and $K_{jj}=E_{jj}$. The resulting cost is
$$
 \frac12\sum_{j,k:b_j+b_k>0}\frac{(b_j-b_k)^2}{b_j+b_k}|E_{jk}|^2 ,
$$
including the terms facing a zero eigenvalue. This is the usual Fisher formula divided by four in scaled energy units. Compare [Yu, Eqs. (1)–(4)](https://arxiv.org/pdf/1302.5311#page=1) and [Tóth and Petz](https://arxiv.org/abs/1109.2831).

### A direct proof using the actual Bures budget

For the upper bound we only need predictors with error at most $(L/\pi)^2+o(1)$. The Lean proof obtains them directly from the partition definition, without using the Fisher formula. Keep a square amplitude $W$, including its zero columns, normalized so $\|W\|_{\rm HS}=1$. In this paragraph $H$ is unscaled. Write $D=e^{-iH/n}$. All $n$ steps of a uniform partition have the same angle, at most $L/n$. By the [finite Uhlmann theorem](../frontiers/path-capacity/Uhlmann.lean) there is a unitary $U_n$ such that
$$
 F=DWU_n-W,\qquad \|F\|_{\rm HS}\le L/n.
$$
Indeed the shortest chord of the two purifications is at most the angle. The two matrices $FU_n^\dagger$ and $D^\dagger F$ have the same norm as $F$. Add them and multiply by $in/2$ to get
$$
 \left\|n\sin(H/n)W-W K_n\right\|_{\rm HS}\le L,\qquad
 K_n=\frac{in}{2}(U_n^\dagger-U_n)=K_n^\dagger .
$$
Since $n\sin(H/n)$ tends to $H$, replacing this sine by $H$ changes the bound by $o(1)$. Divide both operators by $\pi$ and diagonalize the predictor. Its dimension can include zero columns of $W$ because only the rows in the support of $W^\dagger W$ are needed in the change of basis. The eigenvalues of the predictors need no uniform bound and the unitaries need no differentiability. Only a scalar limit remains. See [chord](ModularTime/Horizontal.lean), [symmetric difference](ModularTime/Predictor.lean), [zero weights](ModularTime/Support.lean) and [prediction risk](ModularTime/RiskCoordinates.lean).

For the date constraint the [finite moment reduction](../frontiers/path-capacity/PathNodes.lean) preserves the full average matrix. Lean applies it only to construct a folded law with the needed zeros. When equality forces a gap of one, it also gives an actual pair with nonzero matrix entry. Its complex cancellation equation holds for the **original** Borel law. This is what justifies the endpoint conclusion for that law. The [basis change](ModularTime/Basis.lean) and [rotation](ModularTime/Rotation.lean) remove any restriction on the input within equal-energy blocks.

## 2. An entropy bound with noncommuting side information

For $\beta>0$ define
$$
 Z_\beta=\sup_{x\in\mathbb R,\ \|v\|=1}
 \sum_i e^{-\beta(E_i-x)^2}|\langle v,u_i\rangle|^2 .
$$
For **every** Hermitian $K$,
$$
 \boxed{\quad H(p)-S(B)\ \le\ \beta V_K+\log Z_\beta.\quad}
 \tag{2}
$$
The supremum can instead be restricted to eigenvalues $x$ of that particular $K$. The argument does not assume $K$ commutes with $B$.

Consider the scalar function on $0\le\operatorname{Re} z\le1$
$$
 F(z)=\sum_i p_i^{1-z/2}
 \langle u_i|e^{-z\beta(E_i-K)^2/2}B^{z/2}|u_i\rangle .
$$
It is bounded on the strip and entire by finite spectral expansion. On the left boundary both matrix factors are unitary and $|F|\le1$. On the right, $z=1+iy$, use Cauchy–Schwarz over $i$ with weights $\sqrt{p_i}$ and then the unit norm of $u_i$ to obtain
$$
 |F(1+iy)|^2\le\sum_i\|e^{-\beta(E_i-K)^2/2} B^{(1+iy)/2} u_i\|^2 .
$$
Expand in an eigenbasis $|j\rangle$ of $K$. Each row uses the vector $B^{(1-iy)/2}|j\rangle$ whose squared norm is $\langle j|B|j\rangle$. The sum is at most $Z_\beta\operatorname{Tr}B=Z_\beta$. By the three-lines theorem $|F(t)|\le Z_\beta^{t/2}$ on the real segment. Since $F(0)=1$, take the right derivative of its real part. Directly $2\operatorname{Re}F'(0)=H(p)-S(B)-\beta V_K$. This proves (2).

Complex interpolation and noncommuting trace inequalities have substantial precedents, including [Sutter, Berta and Tomamichel](https://arxiv.org/abs/1604.03023). What matters here is retaining the weights $|\langle v,u_i\rangle|^2$ and the optimized predictor when imposing the common-date restriction.

## 3. A weighted Gaussian comparison

For $\beta\ge2$ let $J_\beta=\max_{0\le u\le1}(e^{-\beta u^2}+e^{-\beta(1-u)^2})$. Under (1) we claim $Z_\beta\le J_\beta$. More precisely if there is a coupled pair let $g$ be the smallest gap of such a pair and set $d=\min(g-1,1/3)$. Then
$$
 Z_\beta\le J_\beta-\frac d{1000} e^{-(\beta-2)}.
 \tag{3}
$$
With no such pair $\rho$ is stationary and $\chi=0$. We prove (3) independently of dimension, including repeated energies.

Fix $x,v$ in the supremum and write $x_i=E_i-x$, $w_i=|\langle v,u_i\rangle|^2$. Every interval of diameter strictly below $g$ carries total weight at most one, by orthogonality. A half-open interval of length $g$ also works since the set is finite. Let $y=\pi|t-1/2|$ and $a_0=\pi/2$. Equation (1) implies $f(h)=\mathbb E\cos(hy)=0$ at each coupled gap $h$. Positivity on an arc gives $g\ge1$.

**Central weights.** If $g<4/3$, there is no coupled gap $g<h<4-g$. For $y>0$, $\cos(gy)-\cos(hy)=2\sin((h+g)y/2)\sin((h-g)y/2)>0$, and some mass has $y>0$. In a window of diameter $<4-g$ all nonorthogonal pairs are therefore distance exactly $g$ apart. Alternately color the half-open bins of width $g$. Each color is orthogonal. If $g\ge4/3$, a window of width less than $8/3$ can simply be covered by two bins. Thus, with $a=(3-d)/2$,
$$
 \sum_{|x_i|<a} w_i\le 2.
$$

Keep the first two units of weight in order of increasing $|x_i|$, splitting the last weight if necessary. If less than two units exist keep all. All remaining weight lies at $|x_i|\ge a$. The kept part is an average of sets of at most two points spaced by at least $1+d$. To see this, reorder the kept weights by increasing signed $x_i$, draw their successive half-open intervals on the cumulative weight line, and select intervals hit by $\theta$ or $\theta+1$ for $\theta$ uniform on $[0,1)$. A group spanning less than $1+d$ has total weight at most one and cannot contain both hits.

For each selected pair the [existing pair inequality](../frontiers/path-capacity/GaussianScale.lean) gives, with $\ell(d)=d/(2(1+4d))$,
$$
 e^{-\beta x_i^2}+e^{-\beta x_j^2}
 \le J_\beta-\ell(d)e^{-(\beta-2)} .
$$
For a singleton use $J_\beta\ge1+e^{-\beta}$ and $\ell(d)\le1/14<e^{-2}$. It suffices to bound the **remaining** Gaussian weight at $\beta=2$ by $\ell(d)-d/1000$, since all remaining radii exceed one.

### If the smallest gap is appreciably above one

For $3/40\le d\le1/3$ split each outer ray into half-open unit bins starting at $a$. The total in any bin is at most one. The ratio of successive Gaussian bounds is at most $e^{-2(2a+1)}<1/201$, since $a\ge4/3$. Both tails together contribute at most
$$
 (201/100)e^{-2a^2}\le\ell(d)-d/1000 .
$$
The left side is convex in $d$ and the right side concave. The endpoints suffice. At $3/40$ use $a>73/50$ and $e^{2(73/50)^2}>70$. At $1/3$ use $e^{32/9}>34$. Both strict exponential estimates follow by summing positive Taylor terms through degree 12.

### If the smallest gap is close to one

The previous tail estimate stays positive even at $g=1$. We need an estimate that vanishes. Here $d=g-1\le3/40$ and $a>73/50=:b$. The sine chord bound and $f(g)=0$ give
$$
 D=\mathbb E(a_0-y)\le (\pi/2)\mathbb E\cos y\le(\pi^2/4)d .
$$

For $r\ge b$ restrict attention to $|x_i|\le r$. Write $G$ for the Gram matrix of the associated $u_i$, $X=\operatorname{diag}(x_i)$, and $\Lambda=\|G\|$. Unit bins partition the set into at most $2r+1$ orthonormal families, so $\Lambda\le2r+1$ by adding their frame operators. For $z\in\mathbb R$ let $C_z$ average conjugation by $e^{izX}$ and $e^{-izX}$. Write $\Phi=\mathbb E C_y$. These maps commute and $\Phi(G)=I$. Put $\mathcal L=C_{a_0}-\Phi$. The diagonal entries of $\mathcal L(A)$ vanish and
$$
 2\mathcal L^2(G)=G+C_\pi(G)-2I,\qquad
 \|\mathcal L(A)\|\le2r D\|A\|.
$$
The first identity follows from $2C_{a_0}^2=I_{\rm map}+C_\pi$. The second follows by subtracting the two conjugations and using $|e^{ia_0 x_i}-e^{iyx_i}|\le r(a_0-y)$. Apply it twice to $G-(\Lambda/2)I$, whose norm is at most $\Lambda/2$. Positivity of $C_\pi(G)$ now gives
$$
 \sum_{|x_i|\le r}w_i\le\Lambda\le 2+4r^2D^2\Lambda
 \le 2+68d^2r^3 .
 \tag{4}
$$
Here $\pi^4/4<25$ and $25(2+1/b)<68$. The empty set is harmless. This is the step that prevents an arbitrary number of weak coherences from evading the two-point estimate.

The remaining weight inside radius $r$ is at most $68d^2r^3$ and vanishes below $b$. Integrate the identity $e^{-2s^2}=\int_s^\infty4r e^{-2r^2}\,dr$ over those weights. Using $r^3\le b^3\exp(3(r^2-b^2)/(2b^2))$ for $r\ge b$, the result is at most
$$
 68d^2 b^3 e^{-2b^2}\frac{2}{2-3/(2b^2)}
 < 5d^2\le\ell(d)-d/1000
$$
for $0<d\le3/40$. At $d=0$ the remainder vanishes exactly by (4). This completes (3).

## 4. Return to the clock

Let $V=(L/\pi)^2$. For $0<V<1/4$ put $G_2(V)=h((1-\sqrt{1-4V})/2)$ and $\beta=G_2'(V)\ge2$. By the [binary supporting line](../frontiers/path-capacity/BinaryTangent.lean), $\log J_\beta\le G_2(V)-\beta V$. To check this directly normalize the two exponentials to probabilities $q,1-q$. Their mean squared displacement is $q(1-q)+(u-(1-q))^2$. Apply the tangent inequality for the concave function $G_2$ at $V$. Equations (2) and (3) prove the cap. At $\beta=2$, $\cosh(2z)\le e^{2z^2}$ gives $J_2=2e^{-1/2}$, yielding the all-length line. Zero Fisher information means $[H,\rho]=0$ and a constant signal.

If $L>0$ in the sharp range, a tie requires the full motion and $g=1$. Equation (1) at gap one then forces all mass onto the endpoints, with equal weights, since $\sin(\pi t)>0$ inside. Conversely take energies $0,\pi$, a pure input with populations $p,1-p$ solving $p(1-p)=V$, and equiprobable endpoints. Its mean is diagonal, its length is $L$ and its information is $h(p)$.

**A stability consequence.** At fixed positive budget through one bit, let $\epsilon=G_2(V)-\chi$ in nats and use the same $\beta$, including $\beta=2$ at the endpoint. Whenever there is a coupled pair,
$$
 \epsilon\ge\beta\big(V-(L_{\rm used}/\pi)^2\big)
       +\frac{d e^{-(\beta-2)}}{1000J_\beta}.
$$
This follows from $\log(1-u)\le-u$. If the resulting upper bound on $d$ is below $1/3$, then $\mathbb E\min(t,1-t)=D/\pi\le\pi d/4$. The constants are deliberately loose. This bounds genuine interior mass at fixed separation from the endpoints under **exact** stationarity of the mean. Small errors in stationarity require a different argument.

## What this adds

[Górecki, Lu, Macchiavello and Maccone, Theorem 3, Eq. (15)](https://arxiv.org/pdf/2403.10248#page=4) give $\chi\le\log(1+L)$ for the general differentiable family with their interval-prior assumptions. [Coles et al.](https://arxiv.org/abs/1805.07772) relate energy uncertainty to information about time. [Hall](https://arxiv.org/abs/1804.01343) develops entropic limits for estimation. The time-translation resource and its connection to entropy are established subjects. The specific question here is how a *stationary mean for the actual date law* strengthens the motion bound. The [prior in-repository theorem](../frontiers/STATIONARY_ORBIT.md) handles pure signals and supplies the pair inequality, tangent and attaining example. Equations (2)–(4) are the route proposed here to cover mixed signals. No claim of priority or experimental confirmation is made.
