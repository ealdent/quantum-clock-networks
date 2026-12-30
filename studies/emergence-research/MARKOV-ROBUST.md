# Certifying every future clock record at finite precision

Suppose we want to verify a clock for which the transition law depends only on the previous answer and the difference between the settings. The observer has ordinary binary measurements, a fresh stationary preparation per run, and a calibrated source of random delays. **There is no separate test of return to the initial state.**

A distinction invisible in the exact problem now matters. Knowing an energy is nondegenerate does not tell us how near the next level can be. An arbitrarily close neighbor can act like a second copy of that energy for the entire calibration experiment.

## 1. Sharp depth for robustness

Fix distinct positive frequencies $\omega_i$, $i=1,\ldots,k$, positive weights $p_i$ summing to one, and
$$
 C(t)=\sum_i p_i\cos(\omega_i t).
$$
The desired probability of a record at ordered settings $t_1,\ldots,t_N$ is
$$
             2^{-N}\prod_{j=1}^{N-1}(1+\sigma_j\sigma_{j+1} C(t_{j+1}-t_j)).
                                                                                      \tag{1}
$$
For a policy choose each setting along its branch. Devices are stationary unitary orbits of binary projective questions with the Lüders update. Write $R_s=2P_s-I=U_s R U_{-s}$, $U_s=e^{-isH}$, $U_sg=g$ with $\|g\|=1$. The prepared energy is zero by choice of origin.

**Definition.** A depth is sufficient for robust certification if a bounded-window calibration at that depth forces the total variation error of every future record of any *fixed* length and date spread to go to zero with the errors in the calibrated statistics. The modulus must be uniform over all devices with the stated promise. We allow continuous randomization within the window. A lower bound below holds even for uniformly accurate probability tables for every possible schedule in that window.

| Promise on the device | Exact minimum depth | Minimum robust depth |
|---|---:|---:|
| No spectral promise | $2k+1$ | $2k+1$ |
| Simple prepared energy, no common gap bound | $\max(3,k+1)$ | **$2k+1$** |
| Simple prepared energy, known two-sided gap $\gamma$ | $\max(3,k+1)$ | $\max(3,k+1)$ |
| Ground preparation, possibly degenerate | $k+1$ | $k+1$ |

For the two-sided gap row use $0<\gamma\le\min_i\omega_i$. The ground row needs no known gap. The exact results are in [RECORD-RANK](RECORD-RANK.md), [MARKOV-DEPTH](MARKOV-DEPTH.md) and the ground argument [below](MARKOV-GAP.md). At exact precision finitely many dates suffice. For robustness we use a bounded continuous random delay. Replacing it by any fixed finite or countable timing distribution destroys uniform robustness against unrestricted high frequencies, even for ground devices and with arbitrarily many fixed-depth tests. See [the delay-law criterion](RETURN-DELAY.md#3-a-converse-for-experiments-with-this-delay-resource). The corresponding ordinary pair discrepancy there tends to one for a single cosine.

**Quantitative guarantee.** One randomized **binary statistic**, implemented by a finite menu of schedule types and a random delay, suffices at each robust depth. Its target mean is $1/2$. Write $\varepsilon$ for the excess above $1/2$. For all four rows the full record error satisfies
$$
              \operatorname{TV}\le\min\{1,C_*(1+R)L\sqrt{\varepsilon}\},
       \qquad L=\sum_j\sqrt{m_j}.                                                    \tag{2}
$$
Here $R$ bounds the spread of the dates and $m_j$ are lengths of consecutive blocks whose settings are fixed before the block begins. The next block may depend on all earlier answers. One fixed schedule gives $L=\sqrt N$ and full feedback gives $L=N$. At the shorter depth for the known two-sided gap with $k=2$, this rate uses an extra [signed three-answer correlation](MARKOV-TRIPLE.md). Encoding it in one bit requires a sufficiently large design constant. Two separate statistics work without specifying that constant. All constants can depend on the reference, gap when used, and calibration design. They are independent of the rival, record length and time spread. We make no claim of uniform conditioning as a frequency goes to zero, two frequencies meet, or the gap goes to zero.

This is a mathematical precision statement. A single bit per trial may require many repetitions, and the menu can be large. The experiment presupposes a clock in the laboratory that schedules and randomizes the questions. It tests a claim about all the other records this device can generate. It does not explain how the scheduling apparatus acquired its own time coordinate.

## 2. How to perform the test

Use the real unit vectors
$$
       v_s=(\sqrt{p_i}\cos\omega_i s,\sqrt{p_i}\sin\omega_i s)_{i=1}^k
                          \in\mathbb R^{r},\qquad r=2k .
$$
Choose $r$ dates $a_i$ including zero so the $v_{a_i}$ form a basis. They can be in any sufficiently small open interval by independence of the exponentials. Let $\ell_j(s)$ be the known real coefficients in $v_s=\sum_j\ell_j(s)v_{a_j}$. All coefficients are uniformly bounded. Call the corresponding measurements anchors. Choose a delay $t$ from any compactly supported law satisfying [the strong nonlattice condition](RETURN-DELAY.md#1-the-translation-estimate), such as a uniform delay on a short interval. Choose all these dates and shifted dates inside the allowed window, using a common translation if necessary.

Write $d_0$ for the depth in the robust column. In each test below $w$ denotes a branch vector after a specified prefix of anchor questions and specified binary outcomes, **without normalization**, including the empty prefix $g$. Use every indicated prefix. Zero-probability branches cause no division.

### Test I measures the reflection relations

For each prefix through length $d_0-3$ and each pair of anchors $s,u$ measure the nonnegative quantity
$$
    \big\|(R_s R_u+R_u R_s-2C(u-s)I)w\big\|^2.                                      \tag{3}
$$
Skip this test if $d_0=2$. To implement it put $E_\sigma=(I+\sigma R_s)/2$, $F=(I+R_u)/2$ and $b_\sigma=(1+\sigma C(u-s))/2$. The expression is
$$
  16\sum_{\sigma=\pm1}
   [\Pr(w,E_\sigma,F,E_\sigma)-2b_\sigma\Pr(w,E_\sigma,F)+b_\sigma^2\Pr(w,E_\sigma)].
$$
Indeed the anticommutator commutes with $R_s$ and its discrepancy on each block is $4\sigma(E_\sigma F E_\sigma-b_\sigma E_\sigma)$. These are ordinary joint probabilities, including the prefix itself.

### Test II measures how translations act

For each prefix through length $d_0-2$ and each anchor $a_i$, measure
$$
        \int\left\| \left(R_{a_i+t}
               -\sum_j\ell_j(a_i+t)R_{a_j}\right)w\right\|^2\,d\mu(t).               \tag{4}
$$
The real inner product of any two terms $R_s w,R_u w$ is the joint expectation of the product of the next two signs, multiplied by the prefix indicator. This follows by summing the two projected branches of the first answer. Diagonal terms are just the probability of the prefix. Thus (4) also uses only ordinary probabilities, with at most two additional questions. Each term uses at most one shifted date.

### One output bit

Let $Q$ be the sum of (3) and (4) over the finite lists. For the shorter two-frequency test with a two-sided gap, include the extra pairs and replace the final score by $KQ-F$ as in [MARKOV-TRIPLE](MARKOV-TRIPLE.md). The following encoding applies to either score. Every term is nonnegative and vanishes under (1). For (3) this follows from the reversed transition in (1). For (4) the conditional pair correlation after any prefix is $C(u-s)$, so expansion gives the zero squared norm of the specified linear relation. Expand $Q=\int\sum_{\nu=1}^M c_\nu(t)\Pr(E_\nu(t))\,d\mu(t)$ and take $B\ge M\max_{\nu,t}|c_\nu(t)|>0$, using a supremum if needed. Draw $t$ and a uniform index $\nu$, perform the one selected experiment, and set $Y$ equal to its event indicator. Output one with probability
$$
                       \tfrac12+\frac{M c_\nu(t)Y}{2B}.
$$
The output mean is $1/2+Q/(2B)$. Hence a bound on the excess gives $Q\le 2B\varepsilon$. With sampling uncertainty use an upper confidence bound on that excess. No coherent linear combination of experiments is assumed. The one-bit description trades statistical efficiency for a single criterion.

## 3. Turning the measurements into an approximate action

Set $\eta=\sqrt{\varepsilon}$. In particular $Q=O(\eta^2)$ under either encoding. For each indicated prefix (3) gives vector error $O(\eta)$, and (4) gives root mean square error $O(\eta)$ in $t$. We can replace outcome prefixes by products of reflections at anchors, and by bounded linear combinations of those products, using $R_s=E_+-E_-$ and the triangle inequality. All constants in these reductions involve only the fixed calibration.

One consequence needed for every row is worth spelling out. For a real vector $v$ in $\mathbb R^r$ let $D(v)$ be the **actual** linear combination of anchor reflections with coefficients of $v$ in the anchor basis. Put $O_t v_s=v_{s+t}$, the prescribed orthogonal rotation. For each fixed list of vectors of length $l\le d_0-1$,
$$
 \left\| U_t D(v_1)\cdots D(v_l)g
             -D(O_t v_1)\cdots D(O_t v_l)g\right\|_{L^2(d\mu;H)}
                         =O(\eta).                                                   \tag{5}
$$
Indeed move the translation to the right, conjugating each factor. Replace the translated factors one at a time from right to left. At each step the suffix is a bounded-coefficient combination of anchor products of length at most $l-1$. The coefficients may depend on $t$, but there are only finitely many and they are uniformly bounded. The untouched left factors have bounded operator norms. This proves (5). The formula extends by complex linearity to complex combinations of the axes.

For the unrestricted row take the reference space $\mathcal F=\bigwedge\mathbb C^r$ with vacuum $\Omega$ and Clifford reflections $\Gamma(v)$ given by exterior multiplication by a real vector plus its adjoint. They obey $\{\Gamma(v),\Gamma(w)\}=2(v,w)I$. Let $T_t$ be the exterior lift of $O_t$, fixing the vacuum. The vectors with distinct ordered coordinate axes $e_{i_1},\ldots,e_{i_l}$ give the orthonormal basis $\Gamma(e_{i_1})\cdots\Gamma(e_{i_l})\Omega$.

Define a bounded linear map $L_0:\mathcal F\to H$ by sending each such basis vector to $D(e_{i_1})\cdots D(e_{i_l})g$, including $L_0\Omega=g$. Its norm is bounded by a design constant. There is **no assumption that this map is injective**. Actual clocks with exactly the same binary records may have different dimensions or energy signs.

For any product of length at most $r$, sorting the axes and cancelling duplicates uses the anticommutator at suffix lengths at most $r-2$. Those are available by (3) with $d_0=r+1$, including by bilinearity for real coordinate combinations. All errors are $O(\eta)$ because only boundedly many factors are involved. Thus the map takes each reference product of length at most $r$ to its actual product with error $O(\eta)$. Two facts follow.

* On vectors of degree below $r$, $R_{a_i}L_0=L_0\Gamma(v_{a_i})+O(\eta)$ by the product result. On top degree, $\Gamma(v_{a_i})$ sends the vector to degree $r-1$. Apply the result there, and multiply by the actual reflection using its exact square $I$. This proves the same estimate on all degrees.
* By (5) through length $r$ and the product result, $\int\|U_t L_0-L_0 T_t\|_{\rm HS}^2\,d\mu=O(\eta^2)$. Apply [the translation estimate](RETURN-DELAY.md#1-the-translation-estimate) to the group of maps $L\mapsto U_t L T_{-t}$. This gives $\|U_t L_0-L_0 T_t\|=O((1+|t|)\eta)$ everywhere.

By conjugating any one anchor test, these estimates give
$$
               \|R_s L_0-L_0\Gamma(v_s)\|_{\rm HS}
                                \le C_1(1+|s|)\eta .                                \tag{6}
$$
All operator and Hilbert–Schmidt norm conversions cost only fixed input dimension. The [shorter depth proofs](MARKOV-GAP.md) give (6) on a smaller exterior space for a ground preparation and for the simple gapped cases.

## 4. How (6) controls a whole adaptive record

Use a common translation to put settings within $[-R,R]$. For a policy whose paths have spread at most $R$, center on the first setting, conditioning on initial private randomness. The first answer is fair to $O(\eta)$. To see this, $\langle g,R_s g\rangle$ is constant by stationarity and approximated on any fixed bounded interval to $O(\eta)$ by $\langle g,L_0\Gamma(v_s)\Omega\rangle$. The latter is a linear combination of the specified sines and cosines. On any fixed interval the constant function has positive uniform distance from this finite-dimensional span. Equivalently choose finitely many dates with real coefficients summing to one whose weighted $v_s$ is zero. In the shorter exterior representation the same argument uses the real axes of its signed modes.

Put $H_0=L_0^*L_0$. Taking adjoints in (6) at the anchors shows that $H_0$ commutes to $O(\eta)$ with all the coordinate Clifford reflections. Average its conjugates over the finite group of signed ordered products of those reflections. This gives a positive $H_1$ commuting exactly with all reference reflections and $\|H_0-H_1\|=O(\eta)$. The proof uses the exact square and anticommutation laws in the reference and at most the number of axes in each word, up to an irrelevant sign.

Let $u_w$ be the reference branch vectors from $\Omega$. The total of $\|L_0 u_w\|^2$ over any event at the leaves differs by $O(\eta)$ from the corresponding sum of $\langle u_w,H_1u_w\rangle$, since $\sum_w\|u_w\|^2=1$. The latter is the record law from $H_1^{1/2}\Omega$, possibly unnormalized. The first two outcome weights are $1/2+O(\eta)$ by the first-answer estimate and (6). For *every* state the reference conditional transitions after the first projection are exactly (1), by the Clifford relations. Therefore even over an arbitrarily long policy tree the leaf weights $\|L_0 u_w\|^2$ differ from (1) by $O(\eta)$ in summed absolute error. This avoids making any invertibility claim about $L_0$.

For a predetermined block of $m'$ questions, compare the actual block map after $L_0$ to the reference block map followed by $L_0$ on every branch. Their stacked Hilbert–Schmidt difference is at most $\sqrt{m'}$ times the bound in (6). This is the first random-reflection estimate of [REPEAT](REPEAT.md#3-one-fixed-block). That estimate needs only a Hilbert–Schmidt map with bounded increments, with no isometry assumption. For clarity, the outcome Hadamard transform gives the random product of involutions $X\mapsto R_s X\Gamma(v_s)$. For the increment $Z_i$ at $L_0$, both forward and reversed martingale sums in (7) there have second moment $\sum_i\|Z_i\|^2$. Their average is the actual increment sum. This proves the stated bound.

For the next block the different choices at different leaves are a direct sum. The actual block map is a contraction with all branches retained, and the reference input tree has norm one. The triangle inequality therefore adds the block bounds. Squared output norms differ in summed absolute error by at most the stacked error times $1+\|L_0\|$ by Cauchy–Schwarz. This proves (2).


## 5. Why shorter tests fail

For $h\ge 2$ distinct nonzero signed energies $e_j$ and positive weights $w_j$ summing to one, take the exterior space of $h$ modes with these one-particle energies. Its reflection at zero is exterior multiplication by $\sum\sqrt{w_j}u_j$ plus its adjoint. On a subset of occupied modes the energy is the sum of the corresponding $e_j$. The unmodified apparatus gives (1) with $C(t)=\sum w_j\cos(e_jt)$. Increase the energy of just the completely occupied vector by $\zeta>0$.

All record probabilities through length $h$ are unchanged, for all settings. For a record of $h+1$ questions at settings $t_1,\ldots,t_{h-2},s,t,s$, with the same answer at the two final occurrences of $s$, the positive difference is
$$
                 4^{-h}|\det M|^2(1-\cos(\zeta(t-s))),\qquad
        M_{ij}=\sqrt{w_i}\,e^{-ie_i t_j},\quad t_{h-1}=s,\ t_h=t .                  \tag{7}
$$
This is [the last-layer calculation](MARKOV-DEPTH.md#4-a-clock-that-fails-exactly-one-question-later). It uses only distinctness of signed energies. Take the first $h$ dates equally spaced with sufficiently small nonzero spacing. The determinant is a nonzero Vandermonde determinant times the positive weight factors, and the final factor can be kept positive even in an arbitrarily short window.

* For unrestricted energies use $h=2k$, taking both signs of each frequency with weights $p_i/2$.
* For the simple preparation without a common gap, start with this **changed** device. Move every remaining zero-energy direction except $g$ to energy $\rho>0$. This enforces simplicity and changes the generator in operator norm by at most $\rho$. The unitaries change by at most $|t|\rho$, the projections by at most $2|t|\rho$. Telescoping gives uniform convergence of every bounded-length table on every bounded window as $\rho\downarrow0$. The estimate includes adaptive choices since all the settings of every branch are covered. The discrepancy (7) stays bounded away from zero. When there are no remaining directions to move, the unperturbed example already suffices.
* For the ground and known-gap lower bounds when $k\ge2$, take $h=k$ and all energies positive. Both devices meet the gap promise for $\gamma\le\min_i\omega_i$.
* For one frequency with a ground preparation the first answer alone cannot distinguish any two such frequencies. For one frequency with a simple level and two-sided gap use the four energies $0,\omega,-\omega,2\omega$ and the [split example](MARKOV-DEPTH.md#4-a-clock-that-fails-exactly-one-question-later). The pairs are exact and some triple differs.

The no-common-gap conclusion also holds for a fixed tight random distribution of calibration dates of unbounded support. Truncate it at arbitrarily small probability cost before taking $\rho$ small. A growing calibration window chosen as accuracy improves is a different question.

For a fixed **countable** menu of dates, high-frequency aliases defeat any of the rows without an upper bandwidth restriction. In the positive-energy reference replace every frequency by $(1+n)\omega_i$ for integers $n\to\infty$ chosen so that $n\omega_i t$ approaches a multiple of $2\pi$ simultaneously at each enumerated date. Simultaneous recurrence on a finite torus followed by a diagonal sequence suffices. Every tested fixed finite record converges to its advertised law. Any fixed bounded mixture of them converges by dominated convergence, including randomized protocols specified by countably many dates. At a future lag $t=x/(1+n)$ the new pair correlation is $C(x)$ while the target tends to one. Choose $C(x)<1$. This shows a failure of uniform prediction even on a small bounded interval. Uniform bounds supplied separately at **every** point of a dense countable set would be a different resource.

## 6. How long the guarantee can last

The exponents have observable consequences. We give lower bounds for one frequency with fixed reference $C(t)=\cos t$. Constants below may depend on the calibration. The error here is the excess of the nonnegative test in section 2.

**Frequency error.** Replace frequency one in the two-level ground clock by $1+\theta$. All residual vectors in (3) and (4) vanish at zero perturbation and vary by $O(|\theta|)$ on the compact calibration window. The mean excess is $O(\theta^2)$. A pair at lag $\pi/2$ has total variation $\frac12|\sin(\pi\theta/2)|$. Thus even at fixed length the square-root dependence cannot generally be improved for this test. For $\theta=1/(2m)$ and lag $2\pi m$ the two pair laws are disjoint. The required spread is of order $1/|\theta|$.

Alternate dates $0,\pi/2$ for $N$ questions. The $N-1$ successive relative signs are independent with means $0$ and $-\sin(\pi\theta/2)$ in the two models. Threshold their sum halfway between its two means. Chebyshev's inequality gives an error at most $4/((N-1)\sin^2(\pi\theta/2))$ under either law. At $N$ a sufficiently large constant times $\theta^{-2}$ this already gives a fixed separation. It tends to perfect discrimination if $N\theta^2\to\infty$.

**Feedback.** In [the four-level construction](FOURTH-RECORDS.md#6-a-fixed-four-level-separation) with energies $0,1,-1,6$, the reflection orbit on the reached two-dimensional subspace at $\theta=0$ is the single cosine clock. At all dates the operators differ from their zero-parameter counterparts by $O(\theta)$ uniformly, since only the vectors defining $R$ at zero change. Thus (3) and (4) give mean excess $O(\theta^2)$. The explicit four-step feedback cycle and the final repeat-sign probes there separate this positive-six clock from the Markov reference by total variation tending to one in $O(1/\theta)$ questions. Indeed the reference stays on the first axis of the probe, while the conditional-coordinate average tends to the second axis for this clock. All dates can be reduced modulo $2\pi$. Every fixed schedule of the same length in this window has vanishing error by (2). Even knowledge of a two-sided gap and a fixed finite bandwidth permits this difference between scheduling rules.

More generally [the arbitrary-block construction](FOURTH-RECORDS.md#7-matching-arbitrary-feedback-intervals) gives two simple clocks each with excess at most $C\theta^2$, uniformly in their extra integer frequency. Their separation is at least $c\min(1,L^2\theta^2)$ for $N\ge3$. Use the triangle inequality against the same Markov reference. Thus, on fixed bounded windows containing one period, $L\sqrt{\varepsilon}\to0$ is necessary and sufficient for vanishing worst error for these tests in the unrestricted and simple one-frequency rows. This last lower bound can use unbounded frequencies. It establishes a threshold and does not equate the small-error lower and upper functions. The ground row has the same threshold. [REUSE-HORIZON](REUSE-HORIZON.md#4-arbitrary-blocks-with-ordinary-observations) proves an ordinary-answer lower bound $c\min(1,\varepsilon R^2 L^2)$ for a unique ground and all partitions on sufficiently large windows. For a fixed window containing one period, the signed construction here can also be lifted to positive energies. Approximate the finitely many policy dates modulo $2\pi$ by a sufficiently fine grid $2\pi j/q$, and replace every nonpositive excited frequency by a positive representative modulo $q$. The transition matrices are unchanged on this grid. At zero coupling the reference is reached exactly, and the projection change is $O(\theta)$ uniformly at all dates because the frequencies are held fixed as the angle changes. Thus the same nonnegative calibration test costs $O(\theta^2)$ in the ground row. For full feedback even a grid of 24 dates and fixed energies suffices, as shown in [section 6](REUSE-HORIZON.md#6-bounded-energy-with-ordinary-questions-at-the-two-extremes).


## 7. Prior work and the scope of the claim

* Repeated projection laws and state-independent transitions have an established algebraic formulation. [Niestegge](https://arxiv.org/abs/2110.12754) treats transition probabilities and compression. The correlations obtainable from sequential measurements have been studied by [Budroni et al.](https://arxiv.org/abs/1302.6223). Testing Markov properties under a different set of interventions can give a different answer. See [Taranto et al.](https://arxiv.org/abs/1805.11341).
* Robust certification without a known system dimension already exists. The protocol in [Robust certification of arbitrary outcome quantum measurements](https://arxiv.org/pdf/2110.01041) uses a maximally mixed input in its first assumption. [Certifying Temporal Correlations](https://arxiv.org/abs/2206.06092) proves robustness for its semidefinite optimization and treats channels. There are also [sequential dimension tests](https://arxiv.org/abs/2102.04608) and [temporal tests for multiqubit systems](https://arxiv.org/abs/2404.02709). Length here counts questions in a **single run**, with a fixed stationary ray and one orbit. The quantifier over all later records is essential.
* The use of approximate algebraic relations in certification is established, including [Slofstra's work on XOR games](https://arxiv.org/abs/1007.2248), the [Gowers–Hatami theorem](https://arxiv.org/abs/1510.04085) on approximate representations and [scalable certification of anticommuting observables](https://arxiv.org/abs/2603.15018) in a bipartite setting. In our experiment only finitely many layers of one generated subspace have small residuals. There is no small normalized matrix error assumed on the full unknown space. In the unrestricted row, even exact statistics need not determine the whole representation.
* The scalar estimate in the proof has an antecedent in the strong nonlattice condition, discussed in [RETURN-DELAY](RETURN-DELAY.md). The clock assumption is a physical one. The ability to implement a continuum of delays as a probability law without arbitrarily high frequency aliases needs a justification for any proposed experiment. Sampling a known digital grid and concealing the chosen sample is insufficient.

The candidate advance is the sharp **combination** of measurement depth, energy promise and uniform prediction for this clock law. The separation between simple and uniformly isolated preparations concerns whole *classes* of models. At a single fixed finite apparatus the distinction may disappear. The depth lower bounds are information-theoretic within the stated interventions. The one-bit implementation and the length rates are sufficient designs. No sample complexity optimum or independent confirmation of priority is implied.

