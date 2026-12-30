# A sharp forecast horizon, even for a ground clock

Two kinds of uncertainty have the same observable consequence. A clock may have an unresolved splitting of a known line, or it may store a small coherent amplitude outside the space that the observer thinks they are using. Separately, the observer may be allowed to act on the results. Here these effects can be quantified together.

## 1. Claim and experiment

Use the [reusable preparation test](RETURN-REUSE.md). A fresh run starts on a stationary pure state $g$. The observer asks the binary question $P_t$ at chosen labels $t$ and may also ask $G=|g\rangle\langle g|$. Both answers use the corresponding orthogonal projection. There is no intervening gate. The labels are controllable settings. They may go backwards or repeat. [ELAPSED](ELAPSED.md) derives the different sharp laws when the observer must pay for the entire path through these labels. $R$ measures the spread of available dates, **not** the time needed to perform the measurement sequence.

Fix the two-level model
$$
    Hg=0,\qquad He=e,\qquad P=|u\rangle\langle u|,\quad u=(g+e)/\sqrt2,\qquad
    P_t=e^{-itH}P e^{itH}.
$$
Its ordinary answers have a fair first sign. The chance the next sign repeats at lag $v$ is $(1+\cos v)/2$ independent of the past.

**Theorem.** Use the finite calibration of [RETURN-REUSE](RETURN-REUSE.md#1-prediction-theorem) for this model. The same conclusion holds if one strengthens the calibration to include *every* experiment up to any further fixed length, on any further fixed bounded window. Write $\varepsilon$ for the allowed absolute error in each tested probability. Over all rival stationary models that pass, policies in a date window of width $R$ and events in the record, the supremum probability difference is
$$
   \boxed{\displaystyle \Theta\big(\min(1,\varepsilon R^2 L^2)\big),\qquad
     L=\sum_j\sqrt{m_j},\quad N=\sum_j m_j.}                                         \tag{1}
$$
Here $N\ge2$, $R$ exceeds an absolute constant, $0<\varepsilon\le1$ and the block lengths $m_j$ are any positive integers. Each block of settings must be fixed before its first answer. Constants can depend on the calibration. The upper bound holds for **any fixed finite reference**, with $(1+R)^2$ in place of $R^2$. The lower bound concerns this one reference. It already holds for rivals in at most **four complex dimensions**, with unique prepared ground energy zero and all other energies at least $1/2$.

[The bounded-energy proof](BOUNDED-READOUT.md) strengthens the lower bound to **ordinary answers alone with all energies in $[0,3]$**, for every partition. The calibration may still use $G$ freely. Three useful intermediate constructions are given here.

* Section 4 uses a high fourth energy with a single ordinary readout.
* Section 5 keeps the energies bounded and uses one final $G$. The policy needs only one feedback bit per active block. This provides the exactly solvable case used in the bounded-energy proof.
* Section 6 treats full feedback separately, including almost perfect discrimination.

For example, with $b$ blocks of equal length, the parameter is $\varepsilon R^2 bN$. At fixed $R$, vanishing worst error requires $N\varepsilon\to0$ with a fixed schedule, and $N\sqrt\varepsilon\to0$ with full feedback. If a larger date window is also used, these two criteria become $NR^2\varepsilon\to0$ and $NR\sqrt\varepsilon\to0$. This is a deterministic probability tolerance, prior to estimating any probabilities from finite samples.

## 2. A small line splitting

The upper bound is [RETURN-REUSE, equation (11)](RETURN-REUSE.md#5-from-one-measured-translation-error-to-any-future-policy) followed by its block argument. We prove the lower bounds.

First take a three-level ground clock with excited energies $1\pm\rho$ and use the equal superposition $x$ of these two levels in place of $e$ in $u$. The compression of the propagator to $g,x$ has entries $1,e^{-it}\cos(\rho t)$. Its leakage has norm at most $\rho |t|$. At zero $P,G$ preserve this space, so by expanding the two sides of $P_t$ its compression error on a fixed window is $O(\rho^2)$. The [block bound](REPEAT.md#3-one-fixed-block) gives this order for **all** fixed-depth calibration statistics, even with feedback and $G$. One may translate the whole experiment to start at zero.

Alternate dates $0,T$ with $T=2\pi\lfloor R/(2\pi)\rfloor$. The all-yes string has probability $1/2$ in the reference and
$$
             \tfrac12 \cos^{4(N-1)}(\rho T/2)
$$
in the rival, by direct overlap of the rank-one projectors. Take $\rho=c\min(\sqrt\varepsilon,1/T)$ with a sufficiently small positive constant $c$. Using $\cos u\le \exp(-u^2/2)$ at these arguments gives a gap at least $c'\min(1,N\varepsilon R^2)$. This proves (1) whenever $L/\sqrt N$ is bounded by a fixed constant. It also explains why two labels far apart can be costly even without feedback.

## 3. A four-level clock and the phase calculation

Take an even integer $M\ge32$ of order $R$ with $2\pi(M+1)\le R$ for all sufficiently large $R$. Set
$$
 a=\cos(\theta/2),\qquad b=\sin(\theta/2),\quad
 \Delta=(M+b^2)^{-1},\qquad
 E=(0,M\Delta,(M+1)\Delta,\ell\Delta)
$$
in the orthonormal basis $g,e_+,e_-,z$, with $\ell$ a positive integer at least $M$. Put
$$
 x=a e_++b e_-,\qquad y=i(b e_+-a e_-),\qquad
 u_\sigma=(g+\sigma x)/\sqrt2,\quad v_\sigma=(\sigma y+z)/\sqrt2 .
$$
The outcome $\sigma=\pm1$ has subspace spanned by $u_\sigma,v_\sigma$ at zero. Translate both by $e^{-itH}$. Thus the reflection at zero interchanges $g,x$ and $y,z$. Each date may be reduced modulo $2\pi/\Delta$ for this device. The reference need not have that period.

**Calibration.** The energy distribution on $x$ has mean **exactly one** and variance $a^2b^2\Delta^2$. For a probability with mean one and variance $v$, the deviation of its characteristic function from $e^{-it}$ is at most $t^2v/2$, by subtracting the zero mean linear term. The leakage of the evolved $x$ perpendicular to $g,x$ has norm at most $|t|\sqrt v$, by comparison with $e^{-it}x$. The tests at zero preserve $g,x$. The same two-sided expansion and block argument as in section 2 therefore bound every calibration error by
$$
                      C_{\rm cal}\theta^2/M^2,                                      \tag{2}
$$
uniformly in $\ell$. This includes arbitrary randomization, scoring events, and intermediate $G$ tests within the fixed budget. Shifting the two close frequencies without the mean correction could leave a larger first-order error in $1/M$.

**Transitions.** Write $s=\Delta$ times the physical increment, $t=Ms$, $w=(M+1)s$ and $Z=e^{i\ell s}$. After the fair first answer the coordinates are $(1,0)$ in the current outcome basis. For the product $r$ of the next and previous signs the unnormalized transition in these bases is
$$
 B_r=\frac12
 \begin{pmatrix}
    1+r A&-r F\\
    r F& Z+r D
 \end{pmatrix},\qquad
 \begin{array}{l}
 A=a^2 e^{it}+b^2 e^{iw},\\
 D=b^2 e^{it}+a^2 e^{iw},\\
 F=\sin\theta\,(e^{it}-e^{iw})/(2i).
 \end{array}                                                                         \tag{3}
$$
These entries are just basis inner products. Stacking $B_+,B_-$ gives an isometry. For derivatives in $\theta$ keep the phase settings fixed. This is a family of experiments with physical dates chosen for the rival in question. It does not require changing that rival during an experiment.

At zero coupling let $\alpha_r=(1+r e^{it})/2$ and $\beta_r=(Z+r e^{iw})/2$. The following choices make their moduli equal. Write $d_r=\beta_r/\alpha_r$ on outcomes with $\alpha_r\ne0$ and use law $|\alpha_r|^2$.

| Choice | $Z$ | $d_r$ | $\mathbb E\overline{d_r}$ |
|---|---|---|---|
| A | $e^{i(w+t)}$ | $r e^{iw}$ | $\cos t\,e^{-iw}$ |
| B | $e^{i(w-t)}$ | $e^{is}$ | $e^{-is}$ |

For a path starting in coordinate one, the new derivative entering coordinate two is $c_r=r(e^{it}-e^{iw})/(4i)$ times the incoming scalar. Suppose the accumulated relative phase returns to one at the end of a sequence on every path of positive zero-coupling probability. Consider the component of the final second-coordinate derivative along the unit vector of zero-coupling **first** record amplitudes. The contribution from this step is the expectation of the conjugate relative phase *before* the step times
$$
     \sum_r \bar\beta_r c_r
      =\frac{e^{-is}-1}{4i}
      =\frac{\mathbb E\bar d_r-1}{4i}+
                    \begin{cases}
                     e^{-iw}\sin t/4&\mathrm A,\\
                     0&\mathrm B .
                    \end{cases}                                                     \tag{4}
$$
Indeed on a nonzero path the normalized derivative contribution is $c_r/\alpha_r$ times the product of the later relative phases. That product is the conjugate of the phase through this step. Average conditionally on previous answers. Zero-probability paths have zero weight in this inner product, with $\beta_r=0$ as well. The first term on the right telescopes in expectation, also for a correction chosen by feedback. The last term is the net source of a measurable effect.


## 4. Arbitrary blocks with ordinary observations

First allow independent choices of $s,Z$. A single large integer $\ell$ will suffice at the end.

**One block.** For $k\ge1$ use $k$ pairs. The first step of each pair is A with $t=1/(4\sqrt k)$, $s=t/M$. Use B on the second with $s'=-w$. Each pair leaves as relative phase just the first relative sign $r$. In the next available block use one B question with $s=0$ or $\pi$ according as the product $q$ of those $k$ relative signs was $+1$ or $-1$. Every nonzero path then has phase one. No choice inside an active block depends on that block's answers.

Formula (4) gives the derivative component of the corrected block,
$$
                  \frac{\sin t}{4}e^{-iw}\sum_{j=0}^{k-1}\cos^j t .                 \tag{5}
$$
Its real part is at least $c_0\sqrt k$ with $c_0>0$ independent of $M,k$. For instance $\sin t\ge t/2$, $\cos w\ge1/2$ and $\cos^j t\ge1-jt^2/2\ge1/2$. The contributions of successive corrected blocks add.

**Remainder.** The stacked first and second derivatives of (3) have norm at most $C|\sin(s/2)|$, directly from $e^{it}-e^{iw}$. This holds at all couplings. The second step of a pair therefore costs only $O(t)$ even if $Ms'$ is large. All active steps and the correction cost $O(\sqrt k)$ in sum. Repeated labels inserted as padding cost zero. Direct sums over earlier histories use the maximum bound at a given step. Differentiating the product of the stacked isometries gives a second derivative bounded by $C_1 K^2$, $K=\sum\sqrt k$ over used groups. This counts single second derivatives and all pairs of first derivatives. Project the final second coordinates onto the unit vector of zero-coupling first record amplitudes. Taylor's theorem and (5) give for the norm of the stack of second coordinates
$$
        S\ \ge\ c_0\theta K-C_1\theta^2 K^2\ \ge\ c_0\theta K/2                     \tag{6}
$$
when $\theta K$ is sufficiently small. The calculation uses all paths, without conditioning on successful steering.

**Fitting any partition.** We may now suppose $L/\sqrt N$ exceeds a sufficiently large absolute constant by section 2. Reserve the first and last questions. Merge remaining consecutive blocks greedily to lengths at least two, pairing a singleton with the next block if needed. Drop a possible last singleton. The sum of the square roots of group lengths is at least $(L-3)/\sqrt2$. Exclude the last group as an active choice, losing at most $\sqrt N$. Select either the odd or even remaining groups, whichever has the larger sum. A selected group of length $m$ holds $k=\lfloor m/2\rfloor\ge m/3$ pairs, and its successor has room for the correction. Thus $c_2 L\le K\le L$ for an absolute $c_2>0$. Padding can consist of repeating the current date and ignoring the extra copies of an answer. The first question is at zero, with both signs used. The last question needs only the preceding **date**, known when fixing its block.

**Readout.** For the last step use $s=\pi/M$ and $Z=e^{iw}$. At zero coupling the repeated-sign matrix $B_+$ kills the first coordinate and preserves the norm of the second. At nonzero coupling it changes by at most $C\theta$ in norm. By (6) the repeat probability is at least $c_3\theta^2 K^2$ for sufficiently large $K$. In the reference the last physical increment is $(M+b^2)(\pi/M+2\pi j)$ for $j=0$ or $-1$ after reducing the two dates to one period of the rival. Modulo $2\pi$ it is $\pi+O(\theta^2)$, so the repeat probability is $O(\theta^4)$ uniformly over previous paths. The estimates survive using actual dates. Choose a sufficiently large **single** integer $\ell$ and adjust each requested $s$ by at most $\pi/\ell$ to get its desired $Z$. For each finite policy the rival probabilities converge by continuity of (3). Reduce dates modulo $2\pi/\Delta$ as above. The possible wrap in the reference still costs only $O(\theta^2)$ in phase in the limit on this last step. No bound on errors of the earlier reference phases is needed. This retains at least half the gap with finite $\ell$.

Choose
$$
                 \theta=c_4\min(M\sqrt{\varepsilon},1/L)
$$
with $c_4>0$ small enough for (2), (6) and the readout. Since $M$ is of order $R$, this proves (1).

## 5. Exact phases and bounded energy with one final return question

Take $\ell=2M+1$, so **every** increment is type A. At this resonance $B_r^*B_r$ is scalar for each $r$ at *every* $\theta$. Indeed $D=Z\overline A$ and $F=Z\overline F$ in (3). Consequently the entire ordinary record law of this device is Markovian with repeat correlation $\operatorname{Re} A$, even while the state can rotate inside the observed sign space. One question about return to $g$ can reveal that rotation.

For $k$ pairs choose $t$ in $[1/(4\sqrt k),1/(2\sqrt k)]$ such that $k(M+1)t/(2\pi)$ is an integer. The spacing $2\pi/[k(M+1)]$ is small enough. Let $n_j$ be the nearest integer to $j(M+1)t/(2\pi)$, with fixed tie breaking. Take the first step of each pair at $s=t/M$, and the second step of pair $j$ at
$$
                          s_j'=-2\pi(n_j-n_{j-1})/M.
$$
On the second step $Ms_j'$ is a multiple of $2\pi$, so at zero coupling the relative sign is $+1$ with certainty. The phase after $j$ pairs is the product of first relative signs times $e^{i\phi_j}$, where $\phi_j=jw-2\pi n_j/M$ satisfies $|\phi_j|\le\pi/M$ and $\phi_k=0$. Correct the final sign $q$ in the successor group with $s=0$ or $\pi$ as before. Since $M$ is even, the latter sign is deterministically $+1$ at zero coupling and its relative phase is $-1$.

The extra term in (4) vanishes on the second and correction steps. The derivative component is now
$$
                   \frac{\sin t}{4}\sum_{j=0}^{k-1}
                                 e^{-i(w+\phi_j)}\cos^j t .
$$
Its real part is still at least $c_5\sqrt k$, since $|w+\phi_j|<1$ and $\cos^j t\ge 1-jt^2/2$. Also $\sum_j |s'_j|=2\pi n_k/M=kw=O(\sqrt k)$ by monotonicity. The same Taylor estimate (6) applies.

Use $G$ for the last question. In either sign space $|\langle g,u_\sigma\rangle|^2=1/2$, $\langle g,v_\sigma\rangle=0$, including at any translated date. Its yes probability is therefore $(1-S^2)/2$ against exactly $1/2$ in the reference. The choice of $\theta$ in section 4 proves (1) with $E_z=(2M+1)/(M+b^2)<3$. This construction separates the physical information in the entire set of ordinary histories from the information revealed by the extra measurement.


## 6. Bounded energy with ordinary questions at the two extremes

The fixed-schedule result follows already from section 2. For full feedback we give two versions.

**The small-error rate as well as the threshold.** In section 3 instead take $M\equiv3\pmod4$, $M\ge35$ of order $R$ and $\ell=10M+1$. Use the construction of section 4 with $k=1$ and $t=\pi/4$, using three settings per corrected pair. These phases are exact. The first setting is A because $8Ms=2\pi$. The second is B because $(\ell-1)s'=-(5\pi/2)(M+1)$ is an integer multiple of $2\pi$. The sign correction at $0$ or $\pi$ is B as well. Equation (5) has real part bounded below by a positive constant and (6) holds for $K=\lfloor(N-2)/3\rfloor$ after padding.

Read the ordinary repeat event with $s=\pi/(8M)$, hence $t=\pi/8$, $Z=-e^{i(w+t)}$. At $\theta=0$ the probabilities on the two coordinates are $p=(1+\cos t)/2$ and $1-p$. At nonzero coupling both diagonal entries of $B_+^*B_+$ change by $O(\theta^2)$ and the off-diagonal changes by $O(\theta)$. Thus the rival probability is
$$
              p-(2p-1)S^2+O(\theta S+\theta^2).
$$
In the reference it is $p+O(\theta^2)$ including the possible wrap. For $K$ sufficiently large the quadratic population term dominates by (6). The cases of bounded $N$ are covered by section 2 after adjusting the absolute constant. All excited energies are between $1/2$ and $11$.

**Almost perfect discrimination.** The [four-step feedback cycle](FOURTH-RECORDS.md#an-explicit-feedback-experiment) gives a stronger statement about saturation. Every setting there, including the probes, is on a grid of spacing $2\pi/24$. On that grid changing the negative energy $-1$ to $23$ leaves all transitions exactly unchanged. With energies $0,1,23,6$, the rival has a unique ground and at $\theta=0$ reduces on the reached space to the reference. Calibration probability errors are $O(\theta^2)$ even with $G$ at any fixed depth, uniformly in all dates. Indeed changing $\theta$ to $-\theta$ is conjugation by the diagonal signs $(1,1,-1,-1)$ and the second derivatives are uniformly bounded. The feedback and final majority experiment there thus separates a ground clock from the reference with total variation tending to **one** in $O(1/\theta)$ questions in one period.

There is a version with growing $R$ as well. Choose $M\equiv1\pmod {24}$, $M\ge25$ of order $R$ and $2\pi M\le R$. Take energies $(0,M,M-2,6M)/(M-2b^2)$ and multiply each grid date, first reduced to $[0,2\pi)$, by $M-2b^2$. The phases are exactly those of the signed example on the grid. The mean on $x$ is again one and the variance is $4a^2 b^2/(M-2b^2)^2$, giving (2). In the reference each final probe has increment $\pi/6+O(\theta^2)$ modulo $2\pi$, even across a wrap. Its relative signs over the probes are independent with probabilities bounded above $1/2$ for repetition. In the rival they approach the behavior of the second coordinate, with probability below $1/2$. The majority proof in the linked calculation applies. In particular, along sequences with $M\sqrt\varepsilon\to0$, the example with $\theta$ a suitably small multiple of $M\sqrt\varepsilon$ attains total variation tending to one at a constant multiple of $1/(R\sqrt\varepsilon)$ questions.

## 7. Scope

The construction uses post-measurement states and coherent evolution inside degenerate outcome spaces. These mechanisms already occur in [direct degenerate projections](https://arxiv.org/abs/1402.1104), [Zeno holonomies](https://arxiv.org/abs/1305.6433) and [discrimination with access to the state after measurement](https://arxiv.org/abs/2602.12258). The intervention restrictions here also differ from [hidden-channel sensing with a controllable subsystem](https://arxiv.org/abs/2304.02053). See [the earlier block calculation](FOURTH-RECORDS.md#8-priority-and-limits) for further comparisons.

The candidate contribution is a matching guarantee and obstruction for a **fixed two-level target**, with a calibrated date window, varying record length and arbitrary intervals between decisions, even after all bounded-length return data are supplied. An observed separation in a policy does not establish how its ordering arose, that the device implements the assumed update rule, or that time flows in a preferred direction. No claim of literature priority follows solely from deriving (1).


## 8. Reproduction

[The numerical check](verification/reuse_horizon.py) computes the physical overlaps independently, includes all 256 four-step schedules on three dates and $G$ in a calibration check, and compares the lower-coordinate derivative to the analytic expression for groups of up to 401 pairs. For the three tested families the largest difference after division by $\sqrt k$ was below $3.0\times10^{-12}$ at step size $10^{-5}/\sqrt k$. For groups $(2,7,25,101)$ repeated six times, the ordinary gap divided by $(\theta K)^2$ was bounded below numerically by $0.00378$ at $\theta K=0.04$ and $0.00377$ at $\theta K=1$. Here $\ell=500000003$ was used as an integer, with the adjusted increments in section 4. These finite examples check signs, normalization and feedback accounting independently of asymptotic notation.

