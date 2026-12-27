# Can one reading tell who supplied the time?

**Suppose you have to guess one bit from one quantum system.** The bit says whether a clock was read at the start or the end of a short interval. The two answers are equally likely. Keep the score over repeated trials. At a motion budget of $\pi/4$, a sender choosing the time can get you **85.36%** correct. A reader measuring a partner in a stationary pair can give you at most **75%**. Adding noise, more energy levels or more possible dates cannot improve either optimum.

[Change the motion budget](../../explainer/index.html#case/path-capacity/23) · [Exact numbers](../../explainer/index.html#proof/DateBit.quarter) · [Stationary optimum](../../explainer/index.html#proof/DateBit.angular_maximum) · [Sender optimum](../../explainer/index.html#proof/DateBit.sender_maximum).

This is a test of two ways a record could arise. It takes many trials to estimate a success probability, but each decision uses just **one** signal. A success rate reliably above 75% at the stated budget would exclude the stationary partner model. A single correct guess would not. The separate [information theorem](STATIONARY_ORBIT.md) concerns how many bits a code can carry over many uses and assumes pure signals.

**If some attempts go missing, the answer changes.** With the same motion limit and only four attempts in five kept, a mixed qubit can reach 80% even from a stationary source. [Change the fraction](../../explainer/index.html#case/path-capacity/31) or read the [sharp bounds with failures](KEPT_READINGS.md).

## What both teams get to do

In the sender experiment someone chooses a time and supplies the state corresponding to that time. In the partner experiment a reader touches only the partner of the signal in a stationary joint state. A reported time must be accompanied by the required signal state with the correct probability. The reader can use a phase reference. They must count every outcome and cannot apply a correction to the signal. In both experiments the person answering the question gets only the signal and may make any measurement.

The example asks about two dates. The upper bounds allow **any fair question about a date**. Write $\mu,\nu$ for the two conditional distributions of the date given the correct answer. For instance, the question could be whether the clock is in the first or second half of a window, with many possible times in each half. The two laws can even overlap if the question includes private randomness. Only the date determines the signal.

We measure the whole path of states by the Bures angle. For states $P,N$, the angle is

$$
 d(P,N)=\arccos\|\sqrt P\sqrt N\|_1.
$$

A budget $L$ means that **every** finite list of increasing dates has total angle between successive states at most $L$. Orthogonal signals have distance $\pi/2$. A pure clock run by a fixed Hamiltonian over duration $T$ travels $T\Delta H/\hbar$. For mixed signals the actual distance traveled can be smaller. For example, a mixture diagonal in energy can have large energy spread while remaining exactly still.

## The two exact answers

For a single use, with freedom to choose any finite dimension, the optimal probabilities are

$$
 P_{\rm sender}(L)=\frac{1+\sin(\min(L,\pi/2))}{2}
$$

$$
 P_{\rm partner}(L)=\min\left(1,\frac12+\frac L\pi\right).
$$

| What is allowed | Sender | Stationary partner |
| --- | --- | --- |
| Signal path | Any continuous path | One fixed unitary orbit |
| Signal states | Pure or mixed | Pure or mixed |
| Date laws | Any Borel probabilities | Same, with a stationary mean required |
| $L=0$ | 50% | 50% |
| $L=\pi/4$ | 85.36% | 75% |
| $L=\pi/2$ or more | 100% | 100% |

**Both optima use a single fixed Hamiltonian on two levels.** The sender would get the same optimum if also restricted to such orbits. Both formulas still hold if both experiments instead use the energy spread budget $T\Delta H/\hbar\le L$ on fixed orbits. The two teams can choose different gaps and populations. A comparison requiring identical calibrated hardware is a narrower optimization.

For $0<L\le\pi/2$, **every** stationary optimum uses the actual endpoints, each half the time. The correct bit identifies the endpoint, up to exchanging the two labels. This holds even for a mixed signal. It is a statement about the dates, without a uniqueness claim about the state or detector.

[Mixed path length](../../explainer/index.html#proof/DateBit.Orbit.motion) · [Energy budget theorem](../../explainer/index.html#proof/DateBit.maximum) · [Strict separation](../../explainer/index.html#proof/DateBit.angular_separation) · [Endpoint necessity](../../explainer/index.html#proof/DateBit.Orbit.exact).

## Build both clocks

Scale time to $[0,1]$ and absorb $T/\hbar$ into the energies. Consider two levels with gap $2x$. Take real amplitudes $\sqrt{1-p},\sqrt p$ at the start. At the end the second amplitude picks up phase $e^{-2ix}$. Measure in the two directions $(1,\pm i e^{-ix})/\sqrt 2$. The plus sign guesses the start. Direct evaluation gives

$$
 P_{\rm correct}=\frac12+\sqrt{p(1-p)}\,\sin x
$$

$$
 \text{length}=2x\sqrt{p(1-p)}.
$$

* **Sender.** Use equal populations and $x=L$ until $L=\pi/2$. The two states separate as much as the budget permits.
* **Partner.** Use $x=\pi/2$ and choose $p(1-p)=(L/\pi)^2$. Even at small $L$ the relative phase turns by $\pi$. The two dates then cancel the off-diagonal entry of their average. A [stationary pair and a phase reader](STATIONARY_ORBIT.md) realize both dates exactly. The receiver's two measurement directions reduce to $(1,\pm1)/\sqrt2$.

Stop increasing the cost after $\pi/2$. Both teams can then send orthogonal states. At an interior budget the sender wins strictly because $\sin L>2L/\pi$.

[Two effects](../../explainer/index.html#proof/DateBit.Axis.sum) · [Actual decision probability](../../explainer/index.html#proof/DateBit.Axis.endpoint) · [Stationary realization](../../explainer/index.html#proof/DateBit.Orbit.endpoints) · [Sender construction](../../explainer/index.html#proof/DateBit.separation).

## Why the sender cannot do better

Write the receiver's effects as $F,G\ge0$ with $F+G=I$ and let $A=F-G$. The conditional signal averages are $P=\int\rho_t\,d\mu(t)$ and $N=\int\rho_t\,d\nu(t)$. The probability of a correct answer is

$$
 \frac{\operatorname{Tr}(FP)+\operatorname{Tr}(GN)}{2}
 =\frac12+\frac14\operatorname{Tr}(A(P-N)).
$$

For any two signals choose unit purifications $X,Y$ with real inner product $\cos d$. Regard them as matrices with states $XX^\dagger$ and $YY^\dagger$. Use the real part of the Hilbert–Schmidt inner product. The difference of the probabilities for $F$ is $\langle X-Y,A(X+Y)\rangle/2$. As $A$ is a contraction, the absolute difference is bounded by

$$
 \frac{\|X-Y\|\,\|X+Y\|}{2}=\sin d.
$$

Every two dates have $d\le L$. For $L\le\pi/2$ averaging the inequality over the two date laws gives the desired result. Larger budgets cannot exceed probability one. For a mixed clock the purification $U_t\sqrt{\rho_0}$ has the same overlaps as a pure signal with the same energy populations. The projected state can only shorten the path. This gives the energy version as well.

[Binary contraction](../../explainer/index.html#proof/DateBit.contract) · [Purifications](../../explainer/index.html#proof/DateBit.binary) · [Fidelity bound](../../explainer/index.html#proof/DateBit.fidelity) · [Arbitrary date laws](../../explainer/index.html#proof/DateBit.path_limit) · [Mixed clock](../../explainer/index.html#proof/DateBit.Orbit.sender).

## Why a stationary partner faces the stricter limit

Let $\rho_t=U_t\rho_0 U_t^\dagger$, with $U_t=\exp(-iHt)$ and $H$ diagonal in the chosen energy basis. Put $\Sigma=P+N$ and $D=P-N$. The probability law of the date is $(\mu+\nu)/2$. For every set of dates the partner readout must reproduce the unnormalized conditional signal matrix for this law. As all outcomes count, $\Sigma/2$ is the original reduced state. The sum of the two Hamiltonians generates the joint symmetry, so $[H,\Sigma]=0$. **Only this last condition on the mean is needed for the upper bound.**

### Step 1. Every informative gap turns by at least π

Between energies $E_i,E_j$ the matrix element acquires phase $\exp(-i g_{ij}t)$ with $g_{ij}=E_i-E_j$. If $g_{ij}=0$ the two date laws give identical entries. If $0<|g_{ij}|<\pi$, recenter the phase at $t=1/2$. Its real part is strictly positive at every date. The original entry must be zero for the average to commute with $H$. Thus

$$
 D_{ij}\ne 0 \quad\Longrightarrow\quad |g_{ij}|\ge\pi .
$$

This argument allows zero populations and arbitrary degeneracies. For mixed states there can be many close energies, provided the corresponding entries carry no answer.

[Physical reduction](../../explainer/index.html#proof/DateBit.Orbit.necessary) · [Phase arc](../../explainer/index.html#proof/DateBit.arc) · [Gap condition](../../explainer/index.html#proof/DateBit.Orbit.gap).

### Step 2. Divide out the gap

Define $c(g)=\pi/g$ for $|g|\ge\pi$ and zero otherwise. Set $S_{ij}=-i c(g_{ij})A_{ij}$. This gives a Hermitian matrix. We do not need to implement $S$ as a detector. The estimate we need is

$$
 \operatorname{Tr}(S^2\Sigma)\le\operatorname{Tr}(A^2\Sigma)\le 2 .
$$

An entrywise multiplier bounded by one need not contract operator norm. Instead form $B_{ij}=\sqrt{1-c(g_{ij})^2}\,A_{ij}$. On each equal-energy block $S^2+B^2$ agrees entry by entry with $A^2$. Indeed, in a product through level $k$ the two signed gaps are opposite when $E_i=E_j$. The two multipliers contribute $c^2$ and $1-c^2$. Only these blocks matter under the trace against $\Sigma$. The missing term has nonnegative trace and $A^2\le I$.

[Block identity](../../explainer/index.html#proof/DateBit.probe_block) · [Second moment bound](../../explainer/index.html#proof/DateBit.probe_cost).

### Step 3. Use actual motion

Let $h=1/(2n)$ for a positive integer $n$. The states at $t+h$ and $t-h$ have the same Bures angle for every $t$ by unitary invariance. The $n$ equal pieces of the experimental interval show that this angle is at most $L/n$. Outside the interval these translated states are mathematical auxiliaries only. No extra readings are used.

Write $\rho_+,\rho_-$ for these two states. Take aligned purifications $X,Y$ as in the sender proof. The chord has length at most the angle. For every real $a$, expand the two nonnegative squares $\|n(X-Y)-aSX\|^2$ and $\|n(X-Y)-aSY\|^2$ and take their average. This gives

$$
 na\,\operatorname{Tr}(S(\rho_+-\rho_-))
 \le L^2+\frac{a^2}{2}\operatorname{Tr}(S^2(\rho_++\rho_-)).
$$

Average under $\mu$ using $a$ and under $\nu$ using $-a$. Add the results. Each translate of the sum $\Sigma$ is again $\Sigma$. The right side is therefore bounded by $2L^2+2a^2$. Move the unitary shifts to $S$ on the left. As $n$ tends to infinity,

$$
 n(U_h^\dagger S U_h-U_{-h}^\dagger S U_{-h})_{ij}
   = 2n\sin(g_{ij}/(2n))\,c(g_{ij})A_{ij}
   \longrightarrow \pi A_{ij}
$$

on every entry where $D$ can contribute. There are only finitely many entries. The date laws have already been integrated out. No continuity of their densities or interchange with an infinite spectral sum is needed.

Thus $a z\le 2L^2+2a^2$ for every real $a$, where $z=\pi\operatorname{Tr}(AD)$. Use $a=z/4$ to get $|z|\le4L$. Substitution into the score gives the partner limit, including $L=0$.

[Uniform steps](../../explainer/index.html#proof/DateBit.Orbit.cost) · [Two squares](../../explainer/index.html#proof/DateBit.moment_change) · [Averaging](../../explainer/index.html#proof/DateBit.Orbit.central) · [Finite limit](../../explainer/index.html#proof/DateBit.signal) · [Final inequality](../../explainer/index.html#proof/DateBit.Orbit.balance) · [Angular bound](../../explainer/index.html#proof/DateBit.Orbit.angular_limit).

### Step 4. Which dates could tie?

At a positive optimum some entry of $D$ must be nonzero. If all such gaps were strictly larger than $\pi$, let $g_*$ be the smallest of their magnitudes. In Step 2 use $g_*/g$ on gaps of magnitude at least $g_*$ and zero elsewhere. The second moment estimate is unchanged and Step 3 gives bias at most $L/g_*<L/\pi$. Hence an informative gap equals $\pi$ in magnitude.

Stationarity now requires cancellation at exactly half a turn. The function $\sin(\pi t)$ is positive in the interior. Its vanishing average forces both date laws onto the two endpoints. The cosine forces equal endpoint masses in their mixture. If $w$ is the chance of the start under $\mu$, it is $1-w$ under $\nu$. Confusing the two dates this way multiplies the bias by $2w-1$. The completely labelled endpoint pair has the same stationary mean and obeys the same upper bound. A positive optimum therefore requires $w=0$ or $1$.

[Strict improvement](../../explainer/index.html#proof/DateBit.Orbit.requires_half_turn) · [Endpoint support](../../explainer/index.html#proof/DateBit.either_end) · [Loss from random labels](../../explainer/index.html#proof/DateBit.Orbit.shrinks) · [Conclusion for the original measures](../../explainer/index.html#proof/DateBit.Orbit.exact).

## What this adds and what it leaves open

The sender formula follows from established results. [Fuchs and van de Graaf, Theorem 1, Eq. 46](https://arxiv.org/pdf/quant-ph/9712042#page=17) bound state distinguishability by fidelity. [Taddei and colleagues, Eq. 4](https://arxiv.org/pdf/1209.0362#page=2) bound the Bures angle by integrated quantum Fisher speed. [Volkoff and Whaley, Proposition 1, Eqs. 7–9](https://arxiv.org/pdf/1508.04181#page=4) already give qubit discrimination along a unitary orbit. Their calculation includes the two-level scores used here. We give independent Lean proofs in the path-length convention above.

[Coles and colleagues, Fig. 1](https://arxiv.org/pdf/1805.07772#page=2) study guessing time and energy. [Napoli and colleagues, Eq. 11](https://arxiv.org/pdf/1601.03781#page=4) optimize the usefulness of a fixed state in phase discrimination relative to incoherent inputs. Those are close operational comparisons. The constraint used here is that the same date distribution must erase the mean coherence on every gap that carries the answer.

**Candidate contribution.** The second curve, especially its upper bound for arbitrary finite mixed clocks at fixed *actual* length and the rigidity of the two date laws, is the part to compare with prior work. The half-turn qubit and the general idea of guessing a date are established ingredients. A targeted search cannot establish priority.

**What could fool the test?** Incorrect calibration of the length, a side channel giving the answer, a different dynamics for each label, or [leaving unsuccessful readings out of the log](../../explainer/index.html#case/path-capacity/31) all change the question. A real experiment needs an uncertainty bound on the scores and the motion budget. The exact theorem does not settle those calibration problems. The test already presupposes the possible dates, the evolution law and the order of the operations. Beating a particular stationary model would not demonstrate that a measurement created time.
