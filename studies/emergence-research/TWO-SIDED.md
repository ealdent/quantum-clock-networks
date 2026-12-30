# What can two binary readings tell us about the energy on either side of a stationary state?

**Candidate result.** There is a test using at most two successive binary measurements per preparation, with every delay bounded by $2T$. Its maximum is $1/4$. A state at the bottom or the top of the accessible energy spectrum scores at most $4/27$. At the maximum the score fixes the entire reachable device, including its continuous dynamics and the probabilities of **all longer experiments**. It fixes three levels spaced by $\pi/T$ with the preparation on the middle one. The result has a dimension-independent error estimate.

Two qualifications matter. First, the test assumes one orbit of a repeatable binary measurement and a stationary vector. Other instruments are outside the claim. Second, it needs **random timing drawn from a specified continuous distribution**. A fixed finite set of exact delays, even with arbitrarily many trials at each, cannot give a robust separation without further assumptions. [Sampling](SAMPLING.md) proves the obstruction, including an example with only three dates.

For the emergence question, this separates a timing law attributed to a state with one-sided excitations from one requiring both signs. The time scale can come from the [intrinsic reading geometry](INTRINSIC.md) when its assumptions hold, or from an external timer. The test does not derive the occurrence of events or a preferred direction of time.

## 1. Experiment and score

Use $\hbar=1$. Fix $T>0$. Choose a random delay $t=T|U-V|$ from two independent uniforms on $[0,1]$, and $s$ independently by the same rule. Thus the density of $t/T$ on $[0,1]$ is $2(1-u)$. Only three types of two-question trial are needed.

* At lag $t+s$ record whether the answers differ.
* At lag $|t-s|$ record whether the answers differ.
* At lag $t$ keep both answers. Put $a(t)=(1+\cos(\pi t/T))/2$ and score them by the following table.

| Answers in order | $++$ | $+-$ | $-+$ | $--$ |
|---|---:|---:|---:|---:|
| $Y$ | $(1-a)^2$ | $-a(1-a)$ | $a$ | $0$ |

Call the probability of different answers at lag $u$ by $d(u)$, and put $p=\Pr(\text{first yes})$, $c=2/\pi$. Use expectations over the delays as well as the experimental outcomes. Define
$$
 K=\frac{E d(t+s)-E d(|t-s|)}{4c^2},
 \qquad R=E Y,\qquad
 \boxed{\quad S=K-\frac{R}{c^2} .\quad}                               \tag{1}
$$
The trial types may use independent fresh draws and independent preparations. No three-time coherence or control on a superposition of dates is needed. All information in the score is in classical frequencies with known weights.

## 2. Model and conclusions

The Hilbert space is complex, of arbitrary dimension. The preparation is a unit vector $g$ stationary under strongly continuous unitary evolution, with its energy shifted to zero. Thus $U_t=e^{-itH}$ and $Hg=0$. Allow either sign of the relative energy, degeneracy and continuous spectrum. For a single orthogonal projection $P$, yes at date $t$ acts by $P_t=U_tPU_t^*$ and no by $I-P_t$, with the usual Lüders rule. The pair of probabilities at a given lag is independent of the first date. Write $v=Pg$, $p=\|v\|^2$, and
$$
             \mu(E)=\langle v,\Pi_H(E)v\rangle,\qquad
             q_+=\mu((0,\infty)),\quad q_-=\mu((-\infty,0)).
$$
The $q_\pm$ are unnormalized squared overlaps reached by the test from the prepared state. They do not count arbitrary spectator levels.

**A.** Every such model satisfies
$$
 0\le K\le p(1-p),\qquad R\ge0,\qquad
 \boxed{\quad \min(q_+,q_-)\ge
      \tfrac12\big(K-\sqrt{pR}/c\big)_+ .\quad}                       \tag{2}
$$
For a preparation with $q_+q_-=0$, including any ground preparation, $S\le 4/27$. This bound for the one-sided class need not be optimal. The upper bound also applies to mixtures of preparations supported at a common extremal energy, by purification with a stationary auxiliary space.

**B.** The unrestricted maximum $S=1/4$ occurs precisely for the following model on the reachable subspace, up to unitary identification. Put $\omega=\pi/T$. In an orthonormal basis $g,e_+,e_-$ the state is $g$ and
$$
 H_\star=\operatorname{diag}(0,\omega,-\omega),\qquad
 P_\star=|u\rangle\langle u|,\qquad
 u=\frac{g}{\sqrt2}+\frac{e_++e_-}{2}.                             \tag{3}
$$
A common energy shift makes the full spectrum nonnegative. The sign test concerns energy **relative to the prepared state**. Reversing the time direction exchanges the two side levels. Unreachable sectors are arbitrary.

**C.** For deficit $\delta=1/4-S$ sufficiently small, a single isometry $W$ embeds this three-dimensional model into the actual Hilbert space, with $Wg_\star=g$. For a universal constant $C$ and all real dates,
$$
 \|U_t W-W U^\star_t\| + \|P_tW-WP^\star_t\|
       \le C(1+|t|/T)\sqrt\delta .                                  \tag{4}
$$
Consequently the total variation distance for any $L$ questions at dates within $[-AT,AT]$, even under adaptive selection, is at most $\min(1,C' L(1+A)\sqrt\delta)$. No convergence in operator norm of the unbounded Hamiltonians is claimed. Section 6 shows that the square root and the time scale of possible drift cannot be improved in general.

## 3. Pair probabilities and a frequency filter

Put $F(t)=\langle v,U_t v\rangle$ with inner product linear in the second entry, $f(t)=\operatorname{Re}F(t)$ and $B(t)=\Pr(+_0,+_t)=\|P U_{-t}v\|^2$. Exactly
$$
 d(t)=2p-2f(t),\qquad
 R=E\big[B(t)-2a(t)f(t)+a(t)^2p\big]
   =E\|P U_{-t}v-a(t)v\|^2.                                         \tag{5}
$$
For the first equality add the probabilities $\|(I-P_t)v\|^2$ and $\|P_t(g-v)\|^2$. For the second, the trial reward is the indicator of $++$ plus $a$ times the mismatch indicator plus $(a^2-2a)$ times the first yes indicator. The second answer need not have the same marginal as the first. This detail is essential for invasive measurements.

Let
$$
 b(x)=2\int_0^1 (1-u)\sin(xu)\,du
     =\begin{cases}2(x-\sin x)/x^2,&x\ne0,\\0,&x=0.\end{cases}
$$
The function is odd, positive for $x>0$, and has its **unique positive maximum** $c=2/\pi$ at $x=\pi$. Indeed
$$
 b'(x)=\frac{4\cos(x/2)}{x^3}\left(2\sin(x/2)-x\cos(x/2)\right).
$$
The bracket increases strictly from zero up to $2\pi$, with derivative $(x/2)\sin(x/2)$. This gives the maximum up to $2\pi$. Beyond that point $b(x)\le 2(x+1)/x^2<c$.

Use $\rho(E)=b(TE)/c$. The elementary identity $\cos(x-y)-\cos(x+y)=2\sin x\sin y$, independence and bounded integration give
$$
                 K=\int \rho(E)^2\,d\mu(E),\qquad
                 E\operatorname{Im}F(-t)=c\int \rho(E)\,d\mu(E).       \tag{6}
$$
The sign of the sine is the key. Although only the **real** part of the two-point function is available in $d$, this protocol also controls a signed average of its imaginary part without measuring a complex amplitude.

## 4. Proofs of A and B

The measure $\mu$ has mass $p$ and at least $p^2$ at zero, since $\langle g,v\rangle=p$. Thus $K\le q_++q_-\le p(1-p)$. Taking the imaginary part against $v$ in the residual in (5) gives
$$
            c\left|\int \rho\,d\mu\right|\le\sqrt{pR}.
$$
Now $\int|\rho|\,d\mu\ge K$, and subtracting $|\int\rho\,d\mu|$ from this absolute first moment gives twice the smaller of the two unsigned first moments on the two half-lines. Each is bounded by its corresponding $q_\pm$. This proves (2).

In the one-sided case $pR\ge c^2 K^2$. The case $p=0$ is immediate. Otherwise $S\le K-K^2/p$. For $p\le 1/2$ this is at most $p/4\le1/8$. For $p\ge1/2$, $0\le K\le p(1-p)\le p/2$, so the quadratic is increasing up to the permitted endpoint. Thus $S\le p^2(1-p)\le4/27$.

The exact nonnegative deficit decomposition is
$$
 \delta=(p-1/2)^2+\|\Pi_H(\{0\})v-pg\|^2
       +\int_{E\ne0}(1-\rho(E)^2)\,d\mu(E)+R/c^2 .                  \tag{7}
$$
Equality forces $p=1/2$, $v$ to have ground component along $g$ only at relative energy zero, and its remaining weight to lie at the two points $\pm\omega$. By (2) each has mass exactly $1/8$. Normalize these two components to define $e_+,e_-$. Thus $v=u/\sqrt2$ with $u$ as in (3). The residual vanishes continuously throughout $0\le t\le T$, so $PU_{-t}v=a(t)v$ there. The three different exponentials are linearly independent on this interval, so the $U_{-t}v$ span all three directions. On them this is exactly the action of $P_\star$. It follows that their span reduces both $P$ and $U$. It is generated by $g$ and its translated yes vectors. Conversely (3) gives $F(t)=(1+\cos\omega t)/4$, $B(t)=2F(t)^2$ and zero in every term of (7). This also shows equality in (2) for a nonzero amount of weight on **both** sides.

## 5. Proof of C and what small errors mean

Let $m_\pm=q_\pm$ and $v_\pm=\Pi_{(0,\infty)}v,\Pi_{(-\infty,0)}v$, respectively. Equation (7) implies
$$
 1/4-\delta\le m_++m_-\le1/4,\qquad
 |m_+-m_-|\le\sqrt{\delta}+\delta .
$$
For the second inequality compare the signed average of $\rho$ to that of $\operatorname{sgn}(E)$, using $1-|\rho|\le1-\rho^2$ off zero. For example $\delta\le1/256$ gives each $m_\pm\ge1/16$. Define $W$ as in section 2, sending the two energy basis vectors to $v_\pm/\sqrt{m_\pm}$. Then $\|v-Wv_\star\|\le C_0\sqrt\delta$ by orthogonality, where $v_\star=P_\star g_\star$.

The positive scalar
$$
 \beta=\inf_{x\ge0,\ x\ne\pi}
 \frac{1-b(x)^2/c^2}{\min(1,(x-\pi)^2)}
$$
is universal. At $\pi$ the ratio tends to $-b''(\pi)/c=2/\pi^2$. It tends to one at infinity and is continuous and strictly positive elsewhere on the half-line. Hence
$$
 \int_{E\ne0}\min(1,(T|E|-\pi)^2)\,d\mu(E)\le\delta/\beta.
$$
Comparison of phases by $|e^{ix}-1|\le\min(2,|x|)$ on the two orthogonal half-lines now gives
$$
 \|U_t W-WU^\star_t\|\le4\max(2,|t|/T)\sqrt{\delta/\beta}.
$$
This estimate does not restrict the location of the remaining, possibly arbitrarily high-energy, spectral mass.

Set $D=PW-WP_\star$. For $0\le t\le T$ the norm $\|D U^\star_{-t}v_\star\|$ is at most
$$
 \|P U_{-t}v-a(t)v\|+2\|v-Wv_\star\|+
                  \|U_{-t}W-WU^\star_{-t}\|\,\|v_\star\| .
$$
Its mean square is thus at most $C_1\delta$. The fixed three-by-three matrix
$$
                 G=E\, |U^\star_{-t}v_\star\rangle
                            \langle U^\star_{-t}v_\star|
$$
is positive definite by the same independence of exponentials and is independent of $T$ after rescaling. Thus $\lambda_{\min}(G)\|D\|^2\le\operatorname{tr}(D^*D G)\le C_1\delta$. Conjugating the seed by the two dynamics gives (4).

A binary test sends a vector $x$ to $(P_t x,(I-P_t)x)$ in two distinct outcome summands. This is an isometry. Its error against the embedded test is at most $\sqrt2\|P_tW-WP^\star_t\|$. At a given step take the direct sum of the selected isometries at all histories. The norm of a direct sum is the largest branch norm. Telescope the product and then measure the outcome summands. Total variation is bounded by the norm distance of the two unit vectors, by Cauchy–Schwarz on their component norms. This proves the assertion for feedback, and classical mixtures preserve the bound.

## 6. A limit on the prediction time

Keep the seed and state in (3), replacing $\pi$ in the two frequencies by $\pi+\varepsilon$. The score deficit is $\Theta(\varepsilon^2)$. The spectral deficit has that order by the nondegenerate maximum of $b$, and the residual has that upper bound by the cosine difference estimate. At lag $T/2$ the mismatch changes by order $|\varepsilon|$. Taking $\varepsilon=\pi/k$ and lag $kT$ changes the mismatch probability by **one**. Thus even these three-dimensional examples prevent an error smaller than the square-root order in general, or a guarantee of uniformly small error at times of order $T/\sqrt\delta$.

## 7. A finite-trial test

Under independent preparations and the stated timing law, take $n$ trials **of each type** and use the three empirical means in (1). The first two summands have single-trial ranges of length $1/(4c^2)$ each. The last has length $5/(4c^2)$ because $-1/4\le Y\le1$. By [Hoeffding's bounded-sum inequality](https://doi.org/10.1080/01621459.1963.10500830), either one-sided tail by $u>0$ is at most
$$
             \exp\left(-2nu^2\,16c^4/27\right).
$$
The fixed threshold $(1/4+4/27)/2=43/216$ separates the ideal example from the entire one-sided class. For **5,934 trials per type**, each of the false-positive probability on that class and the false-negative probability on the ideal example is at most $5\%$. This is a sufficient bound under the model. An intermediate two-sided device can fall on either side.

The calibration of the timing distribution matters. For example, if each of the three actual lag laws is within total variation $\eta$ of its target, with the **actual** lag used in the reward, the possible bias in $S$ is bounded by $7\eta/(4c^2)$. Deduct that bias from the separation before using the tail bound. A finite discrete approximation to a continuous distribution has total variation one. Without a bandwidth or another regularity bound, arbitrarily accurate timestamps or a fine grid alone do not justify replacing this experiment by finitely many preset delays. Other possible confounds include state drift, nonprojective reset, interventions correlated with future delay choices, and using the recorded nominal time in place of the physical delay.

## 8. Relation to prior work

Separating positive and negative spectral weight is an old physical distinction. [Billangeon, Pierre, Bouchiat and Deblock](https://arxiv.org/abs/cond-mat/0508676) experimentally separate absorption and emission with a frequency-sensitive detector. [Dressel and collaborators](https://arxiv.org/pdf/1805.00667#page=4) explain how sequential binary measurements access ordered algebraic combinations. These results caution against claiming the spectral interpretation itself as new.

Certification from temporal data also has significant prior work.

* [Shrotriya, Kwek and Bharti](https://arxiv.org/abs/2206.06092) use temporal correlation inequalities and semidefinite optimization. [Sharma and collaborators](https://arxiv.org/abs/2404.02709) develop temporal tests for multiqubit device certification. [Hu and collaborators](https://arxiv.org/abs/2203.09003) give robust single-system certification in a contextuality experiment.
* [Sohbi and collaborators](https://arxiv.org/abs/2102.04608) address dimension certification with sequential projective measurements. [Chen and Eisert](https://arxiv.org/abs/2305.19548) work with more general temporal experiments involving an intervening channel. [Jones and collaborators](https://arxiv.org/abs/2506.14526) use bounds on evolution speed to certify randomness.

The candidate contribution here is the **specific bounded-delay score** (1), its use to lower-bound **both** relative weights, the distinction between continuous delay randomization and finite delay lists, and recovery of the full accessible one-parameter orbit with a uniform stability estimate on bounded intervals. There is a trade in assumptions. Timing and stationary projective dynamics are trusted, while dimension, spectral sign, gaps and bandwidth are unknown. I found no exact earlier version in the sources examined. A database search does not establish priority.

## 9. Proof coverage

The Lean model takes $T=1$ by using lag units of $T$ and relative angular energies multiplied by $T$. Between projections the rotating-frame unitaries have the positive exponent convention. See [LagDevice](ModularTime/LagDevice.lean) for the exact assumptions, including the scalar spectral representation for $v-pg$. For a general unbounded generator its existence from the unitary spectral theorem is an external mathematical input. The representation is proved for a positive contractive Hamiltonian in [BandSpectral](ModularTime/BandSpectral.lean), including the two quadratures and a possible degenerate zero eigenspace through `Eval.reads`.

* [SineSlope](ModularTime/SineSlope.lean), [SinePeak](ModularTime/SinePeak.lean) and [LagMean](ModularTime/LagMean.lean) prove the triangular lag integral and unique frequency maximum. [MismatchFilter](ModularTime/MismatchFilter.lean) derives $K$ from the two observed mismatch rates for a general finite spectral measure.
* [LagPayoff](ModularTime/LagPayoff.lean) proves the reward and imaginary-part bounds from the actual four ordered probabilities. [LagEquality](ModularTime/LagEquality.lean) proves `Device.Spectral.sides`, `bound`, `maximum` and `ideal`. [ScoreGap](ModularTime/ScoreGap.lean) proves the equality conditions including the masses at the peak frequencies.
* [MeasuredTurn](ModularTime/MeasuredTurn.lean) gives the exact rotation on $r=2v-g$ and $s=2U_{1/2}v-g$ in this frame. [ThreeCoordinates](ModularTime/ThreeCoordinates.lean) proves the isometric coordinate formula and both answers' actions. [FullPrediction](ModularTime/FullPrediction.lean) proves `Spectral.exactly` and `Spectral.predict` for arbitrary lists of time increments and answers. Diagonalizing the two-dimensional rotation gives (3). Equation (4), the detuning comparison and trial counts are analytic arguments above.
* [Independent numerical checks](verification/spectrum_test.py) include 312 finite matrix tests, direct construction of (3), every string at one schedule per length through ten, calibration drift and the finite-sample arithmetic. The simulation uses quadrature to check the calculations. A quadrature grid alone cannot substitute for random timing in the physical certification claim.

