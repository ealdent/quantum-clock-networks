# Can the same stationary clock support a change of sampling grid?

**Two dates and three dates give a decisive test.** If the same orbit, with the same endpoints, has the same stationary unconditional state under uniform sampling of the endpoints and under uniform sampling of the endpoints plus the midpoint, the whole orbit is constant. The conclusion is stable in trace distance, with sharp coefficient five for equal error tolerances. More generally the greatest common divisor of the **numbers of dates** controls exactly which variations can survive. The sampling convention matters.

This result concerns a specific experiment. On each trial one of several partner measurements is selected. With $n$ outcomes, the probability of each is $1/n$, and the requested conditional states are $R_t=e^{-itH}R e^{itH}$ at times $0,s/(n-1),\ldots,s$. The state $R$, interval $[0,s]$ and generator $H$ must be the same for every choice, with $s>0$. A receiver retaining every run must see the same mean $\sigma$ independent of that choice. We require $[\sigma,H]=0$. This is necessary for the intended stationary-partner model. It is sufficient for separate realizations of all these measurements on one purification, by the [steering argument](MODULAR.md#the-extra-physical-assumption).

The clock may have any finite dimension. No entropy, energy or length budget is used. A sender changing the messages, a change of endpoint, conditioning on success, or a coarse graining that replaces points by bin averages changes the problem.

## First test with finite tolerances

Put $M_n=\sum_{j=0}^{n-1}R_{js/(n-1)}/n$, $D(A,B)=\frac12\|A-B\|_1$ and $\epsilon_n=D(M_n,\sigma)$. The identity
$$
 R_{s/2}-\sigma=3(M_3-\sigma)-2(M_2-\sigma)
$$
and unitary invariance imply for **every** real $t$
$$
 \boxed{D(R_t,\sigma)\le 2\epsilon_2+3\epsilon_3.}
$$
In particular no fair binary question about two such signals can succeed above $1/2+2\epsilon_2+3\epsilon_3$. Any $n$-date score is at most $1/n+2\epsilon_2+3\epsilon_3$ by comparing each effect with the constant signal.

For sharpness take population diagonal $\sigma=\operatorname{diag}(p,1-p)$ and an off-diagonal of modulus $a\le\sqrt{p(1-p)}$ in the seed. Choose the phase for a half step to be $z=(-1+2\sqrt6\,i)/5$. Then $1+z^2=-2z/5$ and $1+z+z^2=3z/5$. Both errors equal $a/5$ while $D(R_t,\sigma)=a$. Even if $H=-\log\sigma$, choose $p/(1-p)=\exp(2\arg(z)/s)$ and the same example works at small enough $a$. Conjugating all phases has no effect on these norms. [Lean proof of the norm estimate and sharp phase](ModularTime/Midpoint.lean).

## Exact law for any finite family

Let $\mathcal N$ be a nonempty finite set of grid sizes $n\ge2$, and let
$$
 d=\gcd_{n\in\mathcal N} n,\qquad
 A=\operatorname{lcm}_{n\in\mathcal N}(n-1),\qquad
 k_n=A/(n-1),\qquad T=e^{-iHs/A}.
$$
Choose a joint eigenbasis of $H,\sigma$. The diagonal of $R$ must equal that of $\sigma$. For an off-diagonal entry $R_{ij}\ne0$ put $z=e^{-i(H_i-H_j)s/A}$. The necessary and sufficient cancellation condition on that entry is
$$
 \boxed{\qquad z^d=1,\qquad z\ne1 .\qquad}
 \tag{1}
$$
This criterion includes degenerate energies. It permits only the indicated coherences subject to ordinary positivity.

**Proof.** A size-$n$ average kills the entry exactly if $z^{nk_n}=1$ and $z^{k_n}\ne1$. The integers $nk_n=A+k_n$ have greatest common divisor $d$. In detail $d$ divides each of them. The $k_n$ have greatest common divisor one by the definition of $A$. Any prime dividing $A$ therefore fails to divide at least one $A+k_n$. The common divisor is coprime to $A$, hence to every $k_n$, so must divide each $n$. Also $d$ is coprime to every $k_n$. This proves both directions of (1). The [Lean theorem for any two lists](ModularTime/Grids.lean) deals explicitly with zero denominators in the geometric sum.

* If $d=1$ there are no such entries. Necessarily $R=\sigma$ and the orbit is constant **between readings as well**. Pairwise coprimality is unnecessary. For instance $6,10,15$ suffice together.
* Otherwise $T^dRT^{-d}=R$. Since $k_n\equiv-A\pmod d$ is a unit modulo $d$, each grid consists of $n/d$ repeats of a common sequence of $d$ states. These states may have further repetitions. On the fine time grid the basic list is $T^jRT^{-j}$, $0\le j<d$. Its average is $\sigma$. Conversely a seed with that fine-grid average has just the coherences in (1). The condition on continuous motion is periodicity with period $ds/A$, possibly a multiple of the least period.
* Every size-$n$ guessing probability is at most $d/n$. More precisely the optimum is $d/n$ times the optimum on the fine $d$-list. Group the effects for repeated labels to obtain a reader of that list, and reverse the argument by splitting each effect. With free $H,\sigma$, take $d$ equal-amplitude levels of spacing $2\pi A/(ds)$. The fine signals form an orthonormal Fourier basis, attaining all these bounds with one orbit. At $n=4,6$ the values are $1/2,1/3$, with $A=15$ and $d=2$.
* With $H=-\log\sigma$ and free spectrum, the [modular result](MODULAR.md) on this list gives the **exact simultaneous** size-$n$ optima
$$
 \frac{(\sum_{j=0}^{d-1}e^{-gj})^2}{n\sum_{j=0}^{d-1}e^{-2gj}},
 \qquad g=\frac{\pi A}{ds}.
$$
For $d=1$ read the expression as $1/n$. For a fixed spectrum use the rank sums for $T$ and $d$, divided by $n$. The increase in frequency required to support several lists can be very costly for a modular clock.

### Why endpoints are essential

For a cyclic clock it is common to sample $0,s/n,\ldots,(n-1)s/n$, omitting the endpoint. Take a qubit of gap $2\pi/s$ with any coherent input. **Every** such half-open grid with $n\ge2$ has the same diagonal mean. The full-period integral has that mean too. Even for $H=-\log\sigma$ choose the population ratio $e^{2\pi/s}$ to realize it. No inference from (1) applies to this protocol. The test retains the endpoints with the same weight as each interior date when the grid is changed.

## Adjacent large grids require more precision

The factor five does not extend uniformly to $n$ and $n+1$. For them
$$
 \boxed{\quad D(R_t,\sigma)\le n^2\epsilon_n+(n^2-1)\epsilon_{n+1}.\quad}
 \tag{2}
$$
More generally on a common fine grid for two sizes $n,m$ with strides $h,k$, any identity $qnh=rmk+1$ with nonnegative integer coefficients gives the bound $qnh\,\epsilon_n+rmk\,\epsilon_m$. For coprime list sizes on their least common grid, such coefficients exist, exchanging lists if necessary.

To prove this, write $X_j=T^j(R-\sigma)T^{-j}$. A block of $nh$ consecutive terms splits into $h$ translates of the size-$n$ list. Each translate sum has half trace norm $n\epsilon_n$ by stationarity. Repeat the block $q$ times. Remove the first $rmk$ entries in the other grouping and apply the triangle inequality. Every remaining individual term has norm $D(R,\sigma)$. For adjacent sizes $h=n$, $k=n-1$ the two block lengths already differ by one. [Lean proof in an arbitrary normed additive group](ModularTime/Robust.lean).

**The leading coefficient is sharp.** Write $N=2n^2-1$. Use a qubit with off-diagonal modulus $a>0$ and fine-step phase $z=e^{4\pi i/N}$. The gap can be chosen as $4\pi n(n-1)/(Ns)$, approaching $2\pi/s$. For the modular version choose the population ratio accordingly and keep $a$ small enough, even uniformly for fixed $s$. The two averaging errors divided by $a$ are
$$
 \frac{\sin(\pi/N)}{n\sin(2\pi n/N)},\qquad
 \frac{\sin(\pi/N)}{(n+1)\sin(2\pi(n-1)/N)} .
$$
Each is asymptotic to $1/(2n^2)$, by $\sin x/x\to1$. Yet the distance of the seed from the stationary target remains $a$. Thus for equal tolerances the best universal coefficient divided by $2n^2$ tends to one. At $n=2$ the direct midpoint argument improves (2).

**Even high guessing scores can survive vanishing errors when dimension is free.** Without the modular or energy restriction take $n-1$ equally populated Fourier levels at spacing $2\pi/s$. Each of the two half-open lists of lengths $n-1,n$ averages exactly to $I/(n-1)$. Adding a duplicate endpoint gives errors at most $1/n$ in the inclusive lists. On the shorter inclusive list read the orthonormal basis and assign the repeated outcome to just one endpoint. On the longer one use the tight frame of the $n$ half-open vectors with effects $(n-1)|\psi_j\rangle\langle\psi_j|/n$, assigning zero to the duplicate outcome. These success scores equal $(n-1)/n$ and $(n-1)/(n+1)$, tending to one. Their dimensions and bandwidths grow. This and the preceding qubit example concern different measures of deterioration.

## Comparison and use

Periodic clocks and averaging over a cycle have an extensive prior literature. [Chataignier, Höhn, Lock and Mele](https://arxiv.org/abs/2409.06479) analyze the gauge invariance and relational meaning of a periodic reading. [De la Hamette et al.](https://arxiv.org/abs/2112.00046) relate internal reference frames, asymmetry and entanglement. [Hausmann et al.](https://arxiv.org/abs/2308.10967) study measurement events relative to time references. Fourier cancellation, the root-of-unity sum and the arithmetic of periods are standard. The claim evaluated here is the combination of a common preparation, an unchanged stationary marginal, an inclusive refinement and a one-shot decoding task. I found no matching test with these error constants in the [search](CONSENSUS.md). This leaves priority uncertain.

A practical test should begin with the two smallest grids. Specify in advance what guarantees common preparation and population calibration. Estimate or upper-bound both marginal errors on the same state space. An observed binary success above $1/2+2\epsilon_2+3\epsilon_3$, with sampling uncertainty included, excludes that explanation. Measuring a few mean observables alone gives lower bounds on trace distance and cannot certify the needed upper bounds. If the grids have different preparation errors, those must be included too.

