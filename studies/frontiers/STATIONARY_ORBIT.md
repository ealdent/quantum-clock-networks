# How much time can a stationary source reveal?

**Could someone get all the same clock readings from a joint state that never changes?** Sometimes. At a cost of 1.5 radians, a sender can choose three dates that carry just over one bit. If the dates must come from reading a partner of the signal in a stationary pair, the sharp limit is about **0.93547 bits**, even with arbitrarily many energy levels. The difference is measurable in principle. It puts a limit on one explanation of clock data.

[Compare the two experiments](../../explainer/index.html#case/path-capacity/17) · [Try discarding readings](../../explainer/index.html#case/path-capacity/20) · [Sharp bound in Lean](../../explainer/index.html#proof/RemoteTime.maximum) · [All equality cases](../../explainer/index.html#proof/RemoteTime.equality).

**What if I only get one guess?** The [binary decision experiment](DATE_BIT.md) gives exact scores for a single signal, including noisy clocks. At half the angular cost of orthogonal signals a sender reaches 85.36% and the stationary partner limit is 75%.

**What if the preparation can fail?** [Keep four out of five attempts](KEPT_READINGS.md) and the same binary decision can reach 80% with a mixed qubit. The fraction needed for one particular ensemble and the best score after optimizing over clocks are different quantities.

## Who supplies the date?

Imagine receiving the same small system over and over. On each run someone asks how much you can tell about the date from its state. You never get the label itself. The two possible ways to generate the data are physically different.

1. **A sender chooses a date.** They start the system in the same pure state and let it evolve for their chosen duration. They can use any distribution over an interval. [One fixed three-level clock](ORBIT.md) suffices for the example.
2. **A partner reports a date.** Start from a pair whose joint state is unchanged under the sum of the two energy operators. Measure only the partner. Keep every reading. When it reports date $t$, the system must have exactly the state the sender would have prepared at $t$. There is no correction applied to the system. The partner, its energies and their correlations can be chosen freely in finite dimension.

The cost $L$ limits how far the pure state can move along its whole orbit, including all the intermediate dates. Orthogonal states are $\pi/2$ radians apart. The score is Holevo information, relevant to coding over many independent uses with collective decoding. A single measurement need not deliver this many bits.

| Model at $L=1.5$ | Bits | Status |
| --- | ---: | --- |
| Chosen dates, three levels | 1.00030 | Achieved, [certified interval](../../explainer/index.html#proof/PathClock.Dial.interval) |
| Chosen dates, two levels | 0.99639 | [Optimum](QUBIT.md) even with a freely chosen path |
| Stationary pair, any finite dimension | 0.93547 | [Optimum](../../explainer/index.html#proof/RemoteTime.maximum) for pure orbits |
| Partner reader conserves its own energy | 0 | [Only a constant signal is possible](../../explainer/index.html#proof/RemoteTime.silent) |

Decimals here are rounded evaluations. Lean proves a [strict margin above 0.06384 bits](../../explainer/index.html#proof/RemoteTime.separation) for the three-level example over every permitted stationary pair. It also [rules out reproducing that ensemble](../../explainer/index.html#proof/RemoteTime.cannot_supply) even if the partner has many more dimensions than the signal.

**What would this tell us about the passage of time?** We could rule out explaining this data by simply selecting parts of a fixed state with a measurement on the partner. The sender already has a schedule and an evolution law. The comparison assumes the Hamiltonian, the duration, the pure states and the permitted operations. An interaction, a correction controlled by the reading, or a different constraint could change the conclusion. None of these results makes the act of reading responsible for time passing.

## The exact limit up to one bit

Let $H$ be constant and $T>0$ the window duration. Measure energy in units of $\hbar/T$ and dates $t$ as fractions of the window. Write $E_i$ for the scaled eigenvalues. Choose the phases of the energy basis so the signal has components

$$
 \psi_i(t)=\sqrt{p_i}\exp(-i E_i t),\qquad 0\le t\le 1.
$$

Levels may repeat and some populations may vanish. The [length theorem](../../explainer/index.html#proof/PathClock.Clock.length_iff) gives a cost of $T\Delta H/\hbar$ in physical units. The law $\nu$ of the date can be any Borel probability measure, including a mixture of continuous and discrete choices. Let $h_2$ denote binary entropy in bits.

**Theorem.** For $0\le L\le\pi/2$, the greatest Holevo information in the partner experiment over all such orbits with cost at most $L$ is

$$
 C(L)=h_2\left(\frac{1-\sqrt{1-4(L/\pi)^2}}{2}\right).
$$

At $L=0$ the ray is constant. At positive $L$ **every optimum** has all three features below.

* Exactly two distinct occupied energies have physical gap $\pi\hbar/T$. Extra unoccupied levels and degeneracies are harmless.
* Their total populations are $p,1-p$ with $p(1-p)=(L/\pi)^2$.
* The partner reports the start and the end, each with probability one half. This fixes the entire distribution, even if all dates were allowed.

The two endpoint states have components $(\sqrt{1-p},\pm\sqrt p)$ in the occupied directions. Their mean loses its off-diagonal entries and has entropy $h_2(p)$. The phase difference makes a half turn. Reducing the population of one energy reduces the cost without changing that half turn. A sender with control of the dates can instead use equal populations and a smaller turn of $2L$. The resulting qubit score $h_2((1-\cos L)/2)$ is strictly larger for $0<L<\pi/2$, since $\sin L>2L/\pi$ there. The two scores agree at both ends.

[All dimensions](../../explainer/index.html#proof/PathClock.Clock.bound) · [Two-level construction](../../explainer/index.html#proof/PathClock.Clock.optimum) · [Necessity and sufficiency](../../explainer/index.html#proof/PathClock.Clock.equality) · [Why the endpoints are forced](../../explainer/index.html#proof/PathClock.Clock.endpoint_law).

## Which date distributions can a stationary pair supply?

Write $\rho_t=|\psi(t)\rangle\langle\psi(t)|$ and $\sigma=\int\rho_t\,d\nu(t)$. A reader is a positive operator valued measure $F$ on the partner, normalized by $F([0,1])=I$. The joint state $R$ can be mixed. For every measurable set of dates $B$ we require

$$
 \operatorname{Tr}_{\rm partner}[(I\otimes F(B))R]
       =\int_B\rho_t\,d\nu(t).
$$

Taking the trace gives the probability of $B$. This definition avoids conditioning on an individual date of probability zero. Taking the whole interval leaves the original reduced state of the system. Because $R$ commutes with the sum of the energies, this reduced state commutes with $H$.

**This one test is sufficient too.** For each distinct occupied energy $e$, let $X_e$ be the component of $\psi(0)$ in that energy space. Use the $X_e$ as columns of $X$. Give the partner a level of energy $-e$ for each column and prepare

$$
 |\Omega\rangle=\sum_e X_e\otimes |e\rangle,\qquad
 v_e(t)=\exp(i e t),\qquad K=\int |v(t)\rangle\langle v(t)|\,d\nu(t).
$$

The state lies entirely at total energy zero. An overall shift can make all partner energies nonnegative. The target average is $XK^{\mathsf T}X^\dagger$. The columns of $X$ are nonzero and mutually orthogonal, so commutation with $H$ forces every off-diagonal entry of $K$ to vanish. The diagonal is already one. Thus integrating $|v(t)\rangle\langle v(t)|$ against $\nu$ on each event gives a normalized reader. Its conditional matrices are exactly the required ones.

[Born probabilities](../../explainer/index.html#proof/RemoteTime.born) · [Stationarity](../../explainer/index.html#proof/RemoteTime.steady_iff) · [Event probabilities](../../explainer/index.html#proof/RemoteTime.event_trace) · [Necessity](../../explainer/index.html#proof/RemoteTime.necessary) · [Construction](../../explainer/index.html#proof/RemoteTime.resolve) · [Equivalence](../../explainer/index.html#proof/RemoteTime.criterion).

**The reader may itself need a phase reference.** If each $F(B)$ must commute with the partner energy, the same argument with the energy indices shows that the conditional matrix of *every event* commutes with $H$. Between any two occupied distinct energies the required matrix element has a fixed nonzero magnitude at each date. Its integrals cannot vanish for every event. Thus the orbit has zero spread, and all the states are identical. This restriction on reading one part leaves open what a [joint conserving comparison](VISIBILITY.md) can do.

[Event by event](../../explainer/index.html#proof/RemoteTime.no_coherence) · [Exact condition for an invariant reader](../../explainer/index.html#proof/RemoteTime.autonomous_iff).

## How much can discarding failures hide?

Now allow an explicit failure flag. Fix the original reduced state before the readout to $M=XX^\dagger$, obtained by removing coherences between distinct energies from $\rho_0$. The correlations and partner measurement remain free. Every accepted event must have its intended matrix multiplied by the same success probability $\eta$. The date frequencies among successes must therefore match too.

The failure matrix $M-\eta\sigma$ must be positive semidefinite. By independence of the columns of $X$ this is equivalent to $I-\eta K\ge 0$. Conversely use the same joint state as above, multiply the phase measurement density by $\eta$ and add $I-\eta K$ as the failure effect. This works even when the unscaled measurement does not sum to the identity.

$$
 0\le\eta\le\eta_{\max}=\frac{1}{\lambda_{\max}(K)}.
$$

For $r$ occupied energies the largest eigenvalue is between 1 and $r$, since $K$ is positive with trace $r$. The cost of selection depends on the energies and the desired dates. Once the occupied energies are fixed, changing their positive populations does not change the rate.

For the [three-date experiment](../../explainer/index.html#case/path-capacity/20) write $m$ for the middle date probability. The remaining mass is equally split between start and end. At energies $-2,0,2$ in the original time units, centering the dates at $T/2$ makes $K$ real, with adjacent entry $a=m+(1-m)\cos T$ and outer entry $b=m+(1-m)\cos(2T)$. Its largest eigenvalue is

$$
 \max\left(1-b,\ 1+\frac{b+\sqrt{b^2+8a^2}}{2}\right).
$$

At $m=1/8$ and $T=1$, Lean proves $0.57662948<\eta_{\max}<0.57662950$. **At least about 42.34% of all attempts must fail** to produce that particular ensemble at this marginal. At the threshold there is an explicit measurement that succeeds. If the experiment reports successes only, that same stationary source can imitate the example exactly. This percentage depends on fixing $M$. One cannot apply it to a source whose initial reduced state is allowed to vary.

[Residual state](../../explainer/index.html#proof/RemoteTime.residual) · [Probability of failure](../../explainer/index.html#proof/RemoteTime.success) · [Full test](../../explainer/index.html#proof/RemoteTime.filter_iff) · [Spectrum](../../explainer/index.html#proof/RemoteTime.best_rate) · [Certified percentage](../../explainer/index.html#proof/RemoteTime.Example.exact_rate).

## Proof of the sharp information bound

Here is the obstacle to adding a third energy. A short interval limits which relative phases can average to zero. **The same distribution has to cancel all of them.** Considering only the smallest gap would miss this. In this section entropy and logarithms use natural units. Divide by $\ln 2$ to get bits.

### 1. Translate stationarity into common zeros

Group equal energies. Each occupied block of the average has rank one with eigenvalue $p_e=\|X_e\|^2$. For a stationary mean the information is exactly $-\sum p_e\ln p_e$. Write $x_e=(e-\langle E\rangle)/\pi$ and $V=\sum p_e x_e^2\le (L/\pi)^2$. The distinct frequencies $x_e$ have orthogonal phase functions in the space of square integrable functions of the date. In particular, after centering the dates, $y=\pi|t-1/2|$ belongs to $[0,\pi/2]$ and

$$
  f(u)=\mathbb E_\nu\cos(uy)=0
  \quad\text{at every gap } u=|x_e-x_{e'}|,\quad e\ne e'.
$$

The proof in Lean can do this step with finite sums. A continuous path of pure states in dimension $d$ admits a distribution on at most $d^2$ dates preserving the whole average. All of the zero conditions and the entropy survive this reduction. For equality we return to the original measure.

[Average matrix](../../explainer/index.html#proof/PathClock.Clock.average_cell) · [Combine degeneracies](../../explainer/index.html#proof/PathClock.Clock.classical_value) · [Finite representation](../../explainer/index.html#proof/PathMoments.Source.connected) · [Common zeros](../../explainer/index.html#proof/PathClock.Clock.common).

### 2. A third level forces extra spacing

Every positive zero is at least 1, since the cosine is strictly positive below that gap. On $[0,2]$ the function decreases strictly if any zero exists. Indeed, some mass must be at $y>0$. Therefore two adjacent gaps in a triple of span less than 3 must be equal, say to $u$. The zeros at $u$ and $2u$ give $\mathbb E C=0$ and $\mathbb E C^2=1/2$ for $C=\cos(uy)$. If $u<4/3$, then $m=\cos(u\pi/2)>-1/2$ and $m\le C\le 1$. But $C^2\le(1+m)C-m$ forces $\mathbb E C^2<1/2$. Thus three frequencies span at least $8/3$, and at least 3 if any gap is smaller than $4/3$.

There is a second constraint. Suppose three frequencies $a,b,c$ lie in $[-r,r]$ and $g=|a-b|$. Let $D=\mathbb E(\pi/2-y)$. The sine chord bound and the unit slope bound for cosine give

$$
 D\le \frac\pi2\mathbb E\cos y\le \frac{\pi^2}{4}(g-1).
$$

At any other zero $h$, $|\cos(h\pi/2)|\le |h|D$. Apply the sine difference formula to $h=c-a$ and $k=c-b$. Since $r\ge4/3$,

$$
 1\le|\sin(g\pi/2)|+\frac\pi2(g-1)
 \le (|h|+|k|)D+\frac\pi2(g-1)
 \le 12r(g-1).
$$

Thus a gap approaching 1 pushes the third level far away, even if its population is tiny.

[Minimum gap](../../explainer/index.html#proof/ClockStationary.Dates.spacing) · [Equal gaps](../../explainer/index.html#proof/ClockStationary.Dates.harmonic) · [Three levels](../../explainer/index.html#proof/ClockStationary.Dates.triple) · [Date concentration](../../explainer/index.html#proof/ClockStationary.Dates.concentrate) · [Quantitative bound](../../explainer/index.html#proof/ClockStationary.Dates.repel).

### 3. Compare all the levels to a single pair

The key inequality says that for every $\beta\ge 2$ there exist $u,v$ with $u+v=1$ such that

$$
 Z_\beta=\sum_e e^{-\beta x_e^2}\le e^{-\beta u^2}+e^{-\beta v^2}.
$$

It is strict if the number of occupied energies differs from two. For one level use $u=0$, $v=1$. Otherwise take the two levels $x,y$ closest to zero, $|x|\le |y|$, and put $u=|x|/(|x|+|y|)$ and $v=1-u$. First work at $\beta=2$ and write $G(z)=\exp(-2z^2)$.

If $|x-y|\ge1+s$ for $s\ge0$, then $|x|\ge u$ and $|y|\ge(1+s)v$. Replacing just the second term gives a gain of at least

$$
 G(v)-G(y)\ \ge\ G(v)\frac{4sv^2}{1+4sv^2}\ \ge\ \frac{s}{2(1+4s)}.
$$

The first inequality follows by expanding the difference of squares and using $\exp(t)\ge1+t$. For the second, $1/2\le v\le1$ implies $\exp(2v^2)\le8v^2$ by convexity and the endpoint bounds on $[1/2,2]$.

If a third level exists let $r$ be the third smallest absolute frequency. By the triple bound $r\ge4/3$. The remaining terms together weigh at most $(201/100)G(r)$, by unit spacing on either side and geometric decay with ratio at most $1/201$. This is **strictly less** than the gain just found.

* When $|x-y|\ge 4/3$, use $s=1/3$. The gain is at least $1/14$.
* Otherwise $r\ge3/2$ and we can take $s=1/(12r)$. The gain is at least $1/(24r+8)$. Use $\exp(9/2)>89$ and the tangent bound for $\exp(2r^2-9/2)$ to dominate the tail.

For larger $\beta$, each pair gain retains at least a fraction $\exp(-(\beta-2))$ of its value because the new radii are at most 1. Every tail term retains at most that fraction. This proves the comparison.

[Gain](../../explainer/index.html#proof/ClockStationary.loss) · [Tail](../../explainer/index.html#proof/ClockStationary.tails) · [Strict inequality](../../explainer/index.html#proof/ClockStationary.tail_loss) · [All temperatures](../../explainer/index.html#proof/ClockStationary.compression).

### 4. Turn the comparison into entropy

For any $\beta\ge2$ the Gibbs inequality gives $H(p)\le \ln Z_\beta+\beta V$. Define $g(w)=h((1-\sqrt{1-4w})/2)$, with $h$ binary entropy in nats. On $0<V<1/4$ choose $\beta=g'(V)\ge2$. Normalize the right side of the pair comparison to probabilities $q,1-q$. Since $u+v=1$, $qu^2+(1-q)v^2=q(1-q)+(u-(1-q))^2$. Concavity gives

$$
 \ln Z_\beta \le h(q)-\beta(qu^2+(1-q)v^2)
 \le g(q(1-q))-\beta q(1-q)
 \le g(V)-\beta V .
$$

So $H(p)\le g(V)$. At $\beta=2$, writing $u=1/2+z$ and $v=1/2-z$ bounds the pair sum by $2\exp(-1/2)$ using $\cosh(2z)\le\exp(2z^2)$. Thus $H(p)\le\ln 2-1/2+2V$, which reaches $\ln2$ at $V=1/4$. This last inequality works at all budgets. We have no sharp formula here above $\pi/2$. At $V=0$ only one occupied energy is possible.

When $L>0$, equality in the optimum requires $V=(L/\pi)^2$ by strict increase. The strict pair comparison forces two occupied energies. For their normalized gap $g_0\ge1$, the variance is $V=p(1-p)g_0^2$. Equality in entropy forces $g_0=1$. The original measure must now have $\int\sin(\pi t)\,d\nu(t)=0$. The sine is positive throughout the interior, so only the endpoints remain. Cancellation of the cosine gives equal weights.

[Gibbs inequality](../../explainer/index.html#proof/ClockStationary.gibbs) · [Supporting line](../../explainer/index.html#proof/ClockStationary.binary_envelope) · [All budgets](../../explainer/index.html#proof/PathClock.Clock.quadratic) · [Sharp range](../../explainer/index.html#proof/ClockStationary.sharp) · [Two-level criterion](../../explainer/index.html#proof/PathClock.Clock.pair_criterion).

## What is established, and where might this add something?

* [Page and Wootters](https://doi.org/10.1103/PhysRevD.27.2885) proposed dynamics conditional on a clock inside a stationary state. [Favalli and Smerzi](https://arxiv.org/pdf/2003.09042) discuss generalized clock measurements. The stationary mean criterion is a direct use of no signalling and remote ensemble preparation. [Halvorson, Theorems 1 and 2](https://arxiv.org/pdf/quant-ph/0310001#page=8) treats continuous ensembles. Scaling the measurement with a failure flag is the same positivity principle at a specified marginal.
* [Janzing and Steudel, Definition 1](https://arxiv.org/pdf/quant-ph/0609162#page=6) relate timing information to energy dephasing. [Boixo, Knill and Somma, examples of randomized evolutions](https://arxiv.org/pdf/0903.1652#page=4) use zeros of the characteristic function to erase coherences. They already give the equal endpoint distribution at a single gap. The finite window here must cancel every occupied difference at once.
* [Margolus, Appendix C, Proposition 8](https://arxiv.org/pdf/2111.00297#page=13) discusses the bandwidth needed for $N$ orthogonal states. Applying the stated bandwidth bound with the roles exchanged gives the three-frequency span above. The functions $\exp(-i\pi x_e t)$ are orthogonal at sample positions $x_e$ with frequencies $t/2$ in a band of width at most $1/2$. For $N=3$ a product of bandwidth and average spacing at least $2/3$ gives span at least $8/3$. The general discussion includes numerical evidence. Our proof for three is independent and supplies the quantitative near-minimum gap bound too.
* [Górecki and colleagues, Theorem 3](https://arxiv.org/pdf/2403.10248#page=4) bound information by integrated quantum Fisher information. In these pure orbit units their general bound gives $\ln(1+L)$ nats. The extra stationary mean restriction is crucial to our sharp curve.

**Candidate contribution.** The strongest claim here is the exact finite-window entropy curve for all finite dimensions through one bit, including the only optimal populations, gaps and date laws. The comparison of Gaussian sums and the quantitative exclusion of nearby third levels are steps worth checking independently. The explicit percentage for hidden failures is an application to one ensemble. We have not established priority. The theorem leaves open mixed conditional signals at the same information score, longer windows, stability under imperfect preparations and physical costs of phase references.
