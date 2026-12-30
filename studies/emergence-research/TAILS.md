# How a weak high-energy component can change the inferred dates

**A bound on how fast a pure clock moves is weaker for time reconstruction than a bound on its highest occupied frequency.** A small amplitude at a very distant level can absorb nearly all the first-order change from a shift of the dates. A bound on speed still gives a sharp rate. It depends on how nearly the observed intervals can *all* be whole multiples of the same short period.

For a generic three-level example with 14 readings and bounded energy variance, the critical power taking error in the overlap table to error in relative durations is **$25/26$**. Every smaller positive power works. That power itself fails for almost every list, by a logarithmic factor made precise below. This is a deterministic inverse estimate for true probabilities, without an independent-copy sampling model. It is neither a quantum Cramér–Rao bound nor a claim about a reading initiating change.

The finite-window linear estimate is in [STABILITY](STABILITY.md). The distinction from the order ambiguity of [PRECISION](PRECISION.md) matters. Here the dates stay in a fixed bounded region, the two reference dates are fixed and a distant *frequency* replaces a distant *date*.

## 1. Claim and conventions

Write $e(t)=\exp(2\pi i t)$ and use the notation $z,V,G$ of [STABILITY](STABILITY.md). Express elapsed times in units of the chosen reference interval so $T_0=S_0=0$ and $T_1=S_1=1$. Other dates need not be between these two. Assume $n\ge2D$, where $D$ counts all distinct signed lines including zero. The true frequencies $F$ include two rationally independent members. The true normalized positive spectral measure is symmetric and finite atomic. Its support together with zero is $F$.

For the upper bound use the three tests of [STABILITY](STABILITY.md), with its third test at every nonzero line, and the following real condition on $W$. Whenever a real vector $v\in W$ has its componentwise square in $W$, it is constant. These conditions hold for almost every date list if **no nonzero member of $F$ is the midpoint of two different members**. This hypothesis is about the true clock. It holds when the nonzero energy levels relative to a reference level are rationally independent. Indeed the differences then have the formal coefficients of $\mathbf e_i-\mathbf e_j$ in the zero-sum space. Their doubled value can be the sum of two such differences only if both are identical. Section 4 verifies the genericity claim.

Allow rival dates in any fixed compact set containing a relative neighborhood of $T$ in the calibrated plane. The rival can have any probability measure $\nu$ on the line subject to
$$
 \int |u|^p\,d\nu(u)\le M,\qquad p\ge1,
$$
with $M$ strictly greater than the true moment. Define the worst ambiguity at table error $\delta$ by
$$
 \omega(\delta)=\sup\{\|S-T\|_\infty:\ \|\textstyle\int V(S,u)\,d\nu(u)-G\|_\infty\le\delta\}.
$$
If the true clock is pure, we may also restrict the rivals to pure clocks. Both versions have the result below. In particular, for a pure seed with energy frequencies $f_j$ in turns per unit and populations $p_j$, the spectral probabilities of the comparisons are $p_i p_j$ at $f_i-f_j$. The second moment of that distribution is twice the energy variance in these units. Multiplication by $(2\pi)^2/2$ therefore gives the squared Bures speed.

### The exact comparison of rates

For positive integers $k$ put
$$
 r_k=\max_{2\le j<n}\operatorname{dist}(k T_j,\mathbb Z).
$$
The two reference readings already have zero error in this test. Let $b(N)\in(0,1]$ be any nonincreasing function on the positive integers satisfying $b(2N)\ge c b(N)$ for some fixed $c>0$. Then
$$
 \boxed{\quad
 \omega\!\left(N^{-p} b(N)^2\right)=O\!\left(N^{-p} b(N)\right)
 \quad\Longleftrightarrow\quad
 \inf_{k\ge1}\frac{r_k}{b(k)}>0 .
 \quad} \tag{1}
$$
Here and below all implicit constants may depend on the true experiment, the compact set and the moment bound. For the positive-measure version in this display the true spectrum is symmetric. For physical pure states the lower bound requires at most $2d-1$ occupied levels for an original $d$-level clock. The upper bound allows even a continuous competing spectrum. The exact tests exclude an exact common period of the normalized dates, hence every $r_k>0$.

### What this means for typical dates

Put $m=n-2$. The supremal power for a generic schedule is
$$
 \alpha_*=\frac{mp+1}{mp+2}.
$$
More precisely, for almost every schedule,
$$
 \omega(\delta)=O\!\left(\delta^{\alpha_*}
   \big(\log(1/\delta)\big)^\gamma\right)
 \quad\Longleftrightarrow\quad \gamma>\frac{p}{mp+2}.
 \tag{2}
$$
This holds simultaneously for all real $\gamma$, by a countable sequence of exponents approaching the threshold and the threshold itself. For the 14-reading example and $p=2$, the threshold is $1/13$. A schedule with $\inf_k k^{1/m} r_k>0$ passing the tests admits the critical power without any logarithm. These conclusions do not assert a two-sided equivalent at every noise level.

To derive (2), use $b(N)=N^{-1/m}(\log N)^{-a}$ for large $N$, with $a$ positive near $1/m$. The [Khintchine–Groshev theorem, Beresnevich and Velani, Theorem 1](https://arxiv.org/pdf/0811.0809#page=2) gives almost surely a positive infimum in (1) exactly when $\sum b(k)^m$ converges. Use the divergent case also for $b(k)/j$ for each positive integer $j$. The convergent direction follows already by summing the volumes of the exceptional sets. Thus the threshold is $a>1/m$. Substituting $\delta=N^{-p}b(N)^2$ gives $\gamma=ap/(p+2/m)$. Successive values of $\delta$ have bounded ratios, so monotonicity of $\omega$ fills the gaps. Throughout, ‘almost every’ means that the original frequencies are fixed and the full original date tuple is sampled with respect to Lebesgue measure, **before** changing units. For the number-theoretic condition fix two distinct original anchor values and change the other coordinates by the same invertible affine map. Fubini then gives the claim for the original tuple. For the geometric tests apply genericity first and change frequency units along with time, as explained in section 4. Fixing both anchors and the frequencies in the new units in advance could introduce a resonance.

## 2. A constructive lower bound, using only pure superpositions

Take any pure finite true clock and translate its energy origin so $0\le f_j\le B$. Its amplitude and overlap functions are
$$
 A(t)=\sum_j p_j e(f_jt),\qquad D(t)=|A(t)|^2.
$$
For each $k$ choose nearest integers $a_i$ so $d_i=kT_i-a_i$ has maximum absolute value $r_k$. In particular $d_0=d_1=0$. Take $h=c_0 k^{-p}$, where $c_0>0$ is a sufficiently small constant. Set
$$
 S_i=T_i-h d_i,\qquad
 \lambda_j=\frac{h f_j}{1-kh}.
$$
At each original level keep fraction $1-\lambda_j$ of its population and move fraction $\lambda_j$ to **one additional level $f_j+k$**. This means a coherent pure superposition with the indicated squared amplitudes. The fractions belong to $[0,1]$ for small enough $c_0$.

For a pair of ports put $y=(1-kh)(d_i-d_l)$. The extra level relative to the old one contributes phase $e(y)$ on the new interval, since $k(S_i-S_l)=a_i-a_l+y$. The true amplitude contribution, divided by $p_j e(f_j(S_i-S_l))$, would be $e(\lambda_j y)$. The rival instead contributes
$$
 1-\lambda_j+\lambda_j e(y).
$$
These two expressions agree through first order. For $0\le\lambda\le1$, Taylor expansion with integral remainder at $\lambda y$ gives
$$
 |1-\lambda+\lambda e(y)-e(\lambda y)|
 \le 2\pi^2\lambda(1-\lambda)y^2.
$$
Sum with the populations, then use that both amplitudes have modulus at most one. This yields
$$
 \|S-T\|_\infty=h r_k,\qquad
 \|D_{\rm rival}-D_{\rm true}\|_\infty\le 16\pi^2 B h r_k^2 .
 \tag{3}
$$
The bound on the moment is respected with any fixed positive slack for sufficiently small $c_0$. A fraction at most $2hB$ moves. The probability that at least one member of an independent energy pair moves is at most $4hB$, and the new gaps are at most $B+k$. The increase in the $p$-moment is therefore at most $4hB(B+k)^p$. The schedules lie in the prescribed compact set for large $k$.

For a general symmetric atomic comparison measure apply the same split directly to each signed frequency $f$, using $f+\operatorname{sgn}(f)k$ and $\lambda=h|f|/(1-kh)$. The negative lines are conjugates of the positive lines. This gives the same estimates with a harmless change of constants.

**Why the right-hand condition in (1) is necessary.** Suppose $r_k/b(k)\to0$ along a subsequence. For each such $k$ take the largest $N$ for which $N^{-p}b(N)^2\ge 16\pi^2 B h r_k^2$, increasing the numerical constant if needed. Then $N/k\to\infty$, since $b(Lk)/b(k)$ has a positive lower bound for each fixed integer $L$ by repeated doubling. Consecutive values of $N^{-p}b(N)^2$ have bounded ratios, so the two sides of the chosen comparison are within a fixed factor. At this error the displacement $h r_k$ exceeds $N^{-p} b(N)$ by a factor of order $(N/k)^{p/2}$. This contradicts the left side of (1).

**Why even many energy moments do not buy linear stability.** The construction works with any smaller positive $h$ in place of $c_0 k^{-p}$. For example, take $h=e^{-k^2}$. Every fixed polynomial moment, and even every fixed exponential moment of the gaps, converges to its original value. Yet the ratio of time change to error is at least $1/(16\pi^2 B r_k)$, unbounded along simultaneous returns. Such returns follow by putting $N^m+1$ successive multiples of the normalized date vector into $N^m$ boxes on the unit torus and subtracting a pair in the same box. The first-order cancellation exploits arbitrarily weak, fast components. A fixed hard frequency cutoff forbids it.


## 3. Matching upper bound

Use the linear tests $Q,A_f,H_f,R=L H_w$ constructed in [STABILITY, section 3](STABILITY.md). Choose $w\ne0$ with true mass $a>0$ and put $A=A_w$. Write $\rho(z)=\|Bz\|_2$, so $Q(zz^*)=\rho(z)^2$. Put $d=\|S-T\|_\infty$, $\Delta=S-T$, and $N_\nu=\int V(S,u)\,d\nu(u)$. Then
$$
 Q(N_\nu)=O(\delta),\quad R(N_\nu)=O(\delta),\quad A(N_\nu)=a+O(\delta).
$$

First, $d\to0$ uniformly as $\delta\to0$. Fix a calibrated schedule away from $T$. Choose the missing line $f$ and the associated test $A_f$ as in [STABILITY](STABILITY.md). The test is bounded on all unit-phase vectors. Choose a fixed cutoff $U$ so that this bound times $M/U^p$ is less than $\mu(\{f\})/4$. On $[-U,U]$ and for all schedules in a sufficiently small neighborhood, $A_f-b_0 Q$ is less than $\mu(\{f\})/2$ on every individual contribution, for some fixed $b_0>0$. Outside, subtracting $b_0 Q$ can only decrease the answer. Thus the integrated test misses the target by a fixed amount. Compactness handles all schedules a fixed distance away.

Now put $b=b(N)$, $z=z(S,u)$, and
$$
 r(z)=\min_{f\in F}\|z-z(T,f)\|_\infty.
$$
Section 4 establishes a single constant $C$ for all unit-phase vectors with $z_0=1$ such that
$$
 r(z)\,|\ell_w z|\le C\rho(z). \tag{4}
$$
Consequently $R(zz^*)$ is bounded in norm both by $C_1\rho(z)$ and, whenever $r(z)>0$, by $C_1\rho(z)^2/r(z)$.

Assume $r_k\ge c_1 b(k)$ for all $k$. For $U<|u|\le N$ with $U$ large enough,
$$
 r(z(T,u))\ge c_2 b(N).
$$
Indeed choose the closest line $f$ and let $k$ be the nearest integer to $u-f$. Then $1\le |k|\le 2N$. Port 1 bounds $|u-f-k|$ by a constant times the phase error because $|e(x)-1|\ge 4\operatorname{dist}(x,\mathbb Z)$. Each port $j$ similarly bounds the distance of $(u-f)T_j$ to the integers. Subtracting the error at port 1 multiplied by $T_j$ bounds $r_{|k|}$ by a constant times $r(z(T,u))$. Use monotonicity and doubling. Moving the dates changes the phase vector by at most $2\pi |u|d$. Thus either $r(z)\ge c_2 b/2$ or $|u|d\ge c_3 b$ on this band.

These facts give a convenient pointwise estimate. For each fixed $\varepsilon>0$, with constants independent of $N,S,\nu,u$,
$$
 \|R(zz^*)-A(zz^*)\Delta\|
 \le C_\varepsilon(d^2+\rho(z)^2/b)
      +\varepsilon (1+|u|^p)d + b\, |u|^p/N^p . \tag{5}
$$
To see this, choose $U$ still larger if necessary so the $A$ term costs at most $\varepsilon (1+|u|^p)d/2$ for $|u|>U$. On $[-U,U]$ use the compact Taylor estimate in [STABILITY](STABILITY.md). On the band with $r(z)\ge c_2 b/2$, use (4). In the remaining cases apply $C_1\rho\le C_1^2\rho^2/(4\eta b)+\eta b$ with $\eta>0$ fixed and small. For $|u|>N$ the last term is at most $b|u|^p/N^p$. Otherwise it is at most $\varepsilon(1+|u|^p)d/2$ by the band dichotomy and $|u|\le 1+|u|^p$. This is where the first moment enters.

Integrate (5), use $R(G)=0$, $A(G)=a$, and take $\varepsilon(1+M)<a/4$. The term $C_\varepsilon d^2$ can be absorbed since $d\to0$. We obtain, for all sufficiently small errors and every $N$,
$$
 d\le C_4(\delta/b(N)+b(N)N^{-p}).
$$
Setting $\delta=N^{-p}b(N)^2$ proves sufficiency in (1). This proof permits any moment bound $M<\infty$ on the upper side. Positive slack was used only to realize the lower examples.


## 4. Why the constant line is special

On the compact torus of unit-modulus vectors with $z_0=1$, the only zeros of $\rho$ are $z(T,f)$ by the exact test. Near any of these with $f\ne0$ we have $\rho(z)\ge c\|z-z(T,f)\|$. Otherwise along a sequence divide the difference by its norm and take a converging subsequence. The limit is a unit vector in $W$, tangent to the torus, thus of the form $i z(T,f)\odot v$ with $v$ real and $v_0=0$. Test 3 excludes this. The same test works at each nonzero line by the shifted-frequency proof in [STABILITY](STABILITY.md). The no-midpoint hypothesis ensures that $F-f$ and $f-F$ have only zero in common.

There are real tangent directions at $\mathbf1=z(T,0)$. Here we claim only $\rho(z)\ge c\|z-\mathbf1\|^2$. Otherwise put $t=\|z-\mathbf1\|$ and pass to a subsequence with $(z-\mathbf1)/t\to i v$ as before. Then $v\in W$ is real, nonzero and $v_0=0$. Componentwise,
$$
 \operatorname{Re}(z-\mathbf1)=-|z-\mathbf1|^2/2.
$$
The distance of $z-\mathbf1$ to $W$ is $O(\rho(z))$. Since $W$ is closed under conjugation, the same holds for its real part. Dividing by $t^2$ shows $v^2\in W$, a contradiction. Finally $\ell_w\mathbf1=0$ implies $|\ell_w z|\le C\|z-\mathbf1\|$ there. Combining the neighborhoods with the compact remainder proves (4).

**Why the real square condition is generic.** Write $F=\{0,\pm g_1,\dots,\pm g_l\}$ with $g_j>0$, so $D=2l+1$. A real sampled member of $W$ can be written as a constant plus $\operatorname{Re}\sum a_j e(g_jt)$ on all ports, by taking the real part of its representation. Removing the constant preserves membership of its square in $W$. If there is a nonconstant example, then for some $a\ne0,b\in\mathbb C^l,\beta\in\mathbb R$ all ports are zeros of
$$
 \left(\operatorname{Re}\sum a_j e(g_jt)\right)^2
       -\operatorname{Re}\sum b_j e(g_jt)-\beta.
$$
The coefficient at twice the largest occupied $g_j$ is $a_j^2/4\ne0$. No other pair can contribute and $2g_j\notin F$ since $0,g_j,2g_j$ would violate the midpoint assumption. Hence this real analytic function is never identically zero. The parameter dimension is $4l+1=2D-1<n$. The root-stratum argument in [RECOVERY](RECOVERY.md) excludes such a simultaneous zero generically.

Apply these tests with the original times before calibration. If $T'_j=(T_j-T_0)/(T_1-T_0)$, use $F'=(T_1-T_0)F$. Every column acquires just a constant unit factor, so $W$ and the square test are unchanged. In the frequency derivative an extra multiple of the original column is immaterial. The two-port independence test uses products of frequencies with differences and is unchanged as well.

## 5. Scope and prior work

The physical distinction between average energy and maximum energy has precedent. [Hayashi](https://arxiv.org/abs/1011.2546) compares energy constraints and notions of optimal phase-estimation error. [Zhang et al.](https://arxiv.org/abs/1105.2990) give a finite-mean example with unbounded quantum Fisher information. Here the speed can converge to its original finite value. The unknowns include the generator and **all** the nonreference dates. The measured data are pairwise expected comparisons. The construction uses a second possible physical clock that fits the same noisy array.

Classical metric approximation supplies the typical recurrence threshold. See the theorem cited above and [Beresnevich, Datta, Ghosh and Ward](https://arxiv.org/abs/2307.10109) for related metric theory. [Nagar et al.](https://arxiv.org/abs/2608.07938) study a related phase ambiguity problem with supplied timing information. [STABILITY](STABILITY.md) describes prior positive spectral estimation. The proposed contribution is the equivalence (1), including its pure-clock lower construction and its upper bound for arbitrary positive spectra. A priority claim would require further review, particularly by researchers in blind array calibration.

[LEVELS](LEVELS.md) proves a matching obstruction to this instability for pure rival clocks with fewer than $2d-1$ occupied levels. In particular, the lower construction is economical in the number of distinct energies it requires. [SplitCost.lean](ModularTime/SplitCost.lean) proves the finite construction, including the normalization, unoccupied extra ground copy, cost inequality for arbitrary nonnegative gap costs and the error bound (3) for every pair of dates.


## 6. Formal statement and numerical checks

The two one-sided estimates behind (1) now have Lean proofs.

* [SplitCost.experiment](ModularTime/SplitCost.lean) in namespace `ModularTime.Split` gives the physical lower construction for any finite list of energies and populations. Its cost bound takes any nonnegative function of a gap, bounded by $C$ on the enlarged gap window, and gives an increase of at most $4hBC$. [Chord](ModularTime/Chord.lean) derives the exact second-order estimate by integration.
* [Traces.generic and Traces.moment](ModularTime/EnergyRecovery.lean) give the upper inequality simultaneously for all competing probability measures satisfying the budget and for all valid separation tests. The proof retains **arbitrary** reference dates $o,p$. It uses the cost $W(u)=1+|u|^m$ with $m\ge1$ in `moment`. In `generic` the weight can be any function at least $|u|$ for which the indicated integral exists. The notation $p$ for a port and $m$ for the moment exponent in this code is local.
* The finite check in [Avoid](ModularTime/Avoid.lean) uses $\Delta_j=T_j-T_o$. For all $0<|k|\le (2|\Delta_p|+1)N$ and assigned integers $m_j$, it requires $|k\Delta_j-m_j\Delta_p|\ge b$ for some $j$. This means the normalized return error is at least $b/|\Delta_p|$ throughout the checked range. For fixed distinct anchors the extended range and factor are harmless by doubling. The formal conclusion is $\|S-T\|\le C(\delta/b+b/N^m)$. [MomentDates](ModularTime/MomentDates.lean) applies the deterministic conditions and [GlobalPhase](ModularTime/GlobalPhase.lean) proves (4) with columns aligned at a chosen port. [RealHull](ModularTime/RealHull.lean) proves the generic square exclusion.
* The hypotheses explicitly supply a positive list $r$ of distinct lines, the signed list $F$, their correspondence and their cardinality bounds. Passing from a physical spectrum to those lists, interpreting the energy variance and speed, the subsequence argument for necessity, the use of the metric approximation theorem and the final arithmetic of powers and logarithms are written steps. Lean does not certify (2) as a single end-to-end theorem here.

[The independent calculation](verification/tails.py) fixes one list of 14 dates with five constructed approximate returns, a pure three-level input at $0,\sqrt2,\sqrt7$ in turns and populations $0.5,0.3,0.2$. It evaluates the large phases directly, with no Taylor substitution. At $h=0.05/k^3$ the results include

| $k$ | date change | max table error | ratio | variance increase |
|---:|---:|---:|---:|---:|
| $101^2$ | $2.77\cdot10^{-17}$ | $1.32\cdot10^{-18}$ | $21.0$ | $4.67\cdot10^{-6}$ |
| $101^4$ | $2.56\cdot10^{-33}$ | $1.18\cdot10^{-38}$ | $2.16\cdot10^5$ | $4.58\cdot10^{-10}$ |
| $101^8$ | $2.18\cdot10^{-65}$ | $1.42\cdot10^{-78}$ | $1.54\cdot10^{13}$ | $4.40\cdot10^{-18}$ |
| $101^{16}$ | $1.93\cdot10^{-129}$ | $4.40\cdot10^{-159}$ | $4.37\cdot10^{29}$ | $4.07\cdot10^{-34}$ |

The values agree at the printed precision in independent evaluations with 230 and 310 decimal digits. The schedule is engineered for the lower example. It does not test typicality, the asymptotic logarithm law or experimental reach. The absolute changes in the last rows are minute. A one-satellite control gives ratios below one here. That control is a check on this particular mechanism only.

