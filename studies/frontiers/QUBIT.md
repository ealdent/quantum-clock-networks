# How much can one qubit say about a clock reading?

A source picks a label, such as an arrival position, with probability $p_i>0$. It prepares a two-level quantum system in state $\rho_i$. The labels can be numerous, the probabilities uneven, the signals noisy. How much information could they carry?

**A single average gives a sharp ceiling.** Draw two labels independently from the source. Include the chance of drawing the same one twice. Average the ordinary fidelity

$$
 F_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1^2,\qquad
 f=\sum_{ij} p_i p_j F_{ij}.
$$

The [general signal problem](MIXED.md) uses the **square root** of this fidelity. For pure states $F_{ij}$ is the squared magnitude of the overlap. A high $f$ means typical signals are hard to tell apart.

For any finite qubit ensemble $1/2\le f\le 1$. Its Holevo information, in nats, satisfies

$$
 \chi=S(\bar\rho)-\sum_i p_i S(\rho_i)
 \ \le\ h_2\left(\frac{1-\sqrt{2f-1}}2\right),
 \qquad \bar\rho=\sum_i p_i\rho_i.
$$

Here $S$ is von Neumann entropy and $h_2(x)=-x\log x-(1-x)\log(1-x)$. This bounds information available from measurement. A single measurement need not extract all of it.

* **Optimal for each average.** Take two equally likely pure states with squared overlap $2f-1$. They have precisely the prescribed average and attain the ceiling.
* **All equality cases.** Every all-pure ensemble attains the formula for its own $f$. The only other possibility is that every signal is identical, giving zero information. Zero-probability labels can be left out.
* **Example.** At $f=5/8$ the ceiling is $h_2(1/4)$, about 0.8113 bits. Orthogonal signals with equal priors achieve one bit at $f=1/2$. A fully mixed state sent under every label has $f=1$ and carries zero bits.

[Range](../../explainer/index.html#proof/PathQubit.mean_range) · [Sharp upper bound](../../explainer/index.html#proof/PathQubit.entropy_bound) · [Attainment](../../explainer/index.html#proof/PathQubit.attain) · [If and only if](../../explainer/index.html#proof/PathQubit.sharp_iff).

## How the noise enters

A qubit density matrix has two nonnegative eigenvalues summing to one. Their product is its determinant. Set

$$
 w_i=2\sqrt{\det\rho_i},\quad w=\sum_i p_i w_i,\quad
 g(s)=h_2\left(\frac{1-\sqrt{1-s}}2\right).
$$

Then $0\le w_i\le1$ and $S(\rho_i)=g(w_i^2)$. A pure state has $w_i=0$. For qubits $F_{ij}=\mathrm{Tr}(\rho_i\rho_j)+w_i w_j/2$. This follows by squaring the trace of the positive square root in the fidelity and using the sum and product of its two eigenvalues. Summing gives an exact identity

$$
 4\det\bar\rho=2(1-f)+w^2.
$$

The right side lies in $[0,1]$. In particular $f\ge1/2$. Let $a=2(1-f)$. Two different curvature properties now give

$$
 S(\bar\rho)=g(a+w^2)\ \le\ g(a)+g(w^2)
 \ \le\ g(a)+\sum_i p_i g(w_i^2).
$$

The first step uses strict concavity of $g$ and $g(0)=0$. Split the chord from zero to $a+w^2$ in the proportions $a$ and $w^2$. Equality requires $a=0$ or $w=0$. The second step uses convexity of $x\mapsto g(x^2)$. Subtracting the average entropy gives the result. If $w=0$, every determinant vanishes. If $a=0$, every pair has fidelity one. The states then coincide.

[Two eigenvalues](../../explainer/index.html#proof/PathQubit.state_entropy) · [Fidelity identity](../../explainer/index.html#proof/PathQubit.square_fidelity) · [Averaging](../../explainer/index.html#proof/PathQubit.spread) · [Strict concavity](../../explainer/index.html#proof/PathQubit.ent_concave) · [Convexity](../../explainer/index.html#proof/PathQubit.curve_convex) · [Strictness](../../explainer/index.html#proof/PathQubit.strict) · [Identical states](../../explainer/index.html#proof/PathQubit.identical).

## What came before

[Miszczak, Puchała, Horodecki, Uhlmann and Życzkowski](https://arxiv.org/pdf/0805.2037#page=5) give the qubit fidelity identity and credit Hübner. Their introduction describes Uhlmann’s hemisphere geometry. [Wootters](https://arxiv.org/pdf/quant-ph/9709029#page=4) uses the convex function $g(x^2)$ for concurrence, in bits. The formal argument checks both curvatures including the boundary values.

[Fannes, de Melo, Roga and Życzkowski, Proposition 7](https://arxiv.org/pdf/1104.2271#page=18) bound qubit information by the entropy of the positive matrix with entries $\sqrt{p_i p_j} F_{ij}$. That theorem uses the whole matrix. For two equiprobable pure states with overlap $1/2$, its smaller eigenvalue is $3/8$ and the present expression uses $1/4$. Their separate root-fidelity conjecture concerns a different matrix. See the [signal comparison](SIGNAL_PRIORITY.md).

The result to compare for priority is the sharp function of **one weighted average** for arbitrary finite qubit ensembles, with equality cases. The older ingredients and the pure-state entropy formula are established. This comparison establishes no claim of first discovery. Larger systems can behave differently. For example three equally probable orthogonal signals have $f=1/3$.

## A qubit path has an exact optimum

How much can a single two-level carrier say if there are many candidate readings? For a finite sequence let $L$ bound the sum of adjacent Bures angles $\alpha_{ij}=\arccos\sqrt{F_{ij}}$. Define $\ell=\min(L,\pi/2)$. [PathQubit.optimum](../../explainer/index.html#proof/PathQubit.optimum) proves that the maximum is

$$
 h_2\left(\frac{1-\cos\ell}{2}\right).
$$

Choose two pure signals at angle $\ell$ with equal probabilities. **For $0<L\le\pi/2$, every optimum is this pair up to repeats and a choice of basis.** In particular each endpoint must receive total mass $1/2$. A third different signal lowers the score. At zero all signals coincide. Above $\pi/2$ there can be other optima. At these higher budgets [the general equality condition](../../explainer/index.html#proof/PathQubit.ceiling_iff) is purity and average fidelity $1/2$, equivalent to a completely mixed average state.

### Why a whole path reduces to two endpoints

Append the height $w_i$ to each three-component Bloch vector. On the resulting real unit sphere the inner product is $2F_{ij}-1=\cos(2\alpha_{ij})$. This gives the [hemisphere representation](../../explainer/index.html#proof/PathQubit.arc) including singular states. The [angle triangle inequality](../../explainer/index.html#proof/PathSphere.angle_triangle) follows from Cauchy–Schwarz applied to the components orthogonal to the middle vector.

Take $L\le\pi/2$ and write $t_i$ for the accumulated length up to label $i$. Then $\alpha_{ij}\le |t_i-t_j|$. Set $\phi_i=2t_i-L$. Taking the average of the doubled-angle cosines gives

$$
 2f-1 \ \ge\ \sum_{ij}p_i p_j\cos(\phi_i-\phi_j)
 =\left(\sum_i p_i\cos\phi_i\right)^2
  +\left(\sum_i p_i\sin\phi_i\right)^2
 \ \ge\ \cos^2 L.
$$

Every $\phi_i$ lies between $-L$ and $L$. An interior position contributes strictly more than $\cos L$ to the first average. With just the endpoints, the sine average vanishes only for equal weights. Combine these facts with the scalar bound above. At a right angle the first lower bound reaches zero. Beyond it the single bit available in a qubit suffices as the upper bound.

[Accumulated length](../../explainer/index.html#proof/PathQubit.distance) · [Chord](../../explainer/index.html#proof/PathQubit.chord) · [Projection](../../explainer/index.html#proof/PathQubit.projection_bound) · [Necessity and sufficiency](../../explainer/index.html#proof/PathQubit.classify) · [Full separation](../../explainer/index.html#proof/PathQubit.whole).

### Can the optimal prior have infinitely many dates?

Yes, if many dates give exactly the same state. For example, a path may wait at each endpoint for a whole interval. Put half the probability uniformly over each wait. There are infinitely many dates and only two physically different readings.

For $0<L\le\pi/2$, [the full equality test](../../explainer/index.html#proof/PathMoments.Source.optimal_iff) is an equivalence, for **any** Borel prior. Both endpoint states must be pure, their angle must equal $L$, and the prior must give half its probability to the set of positions preparing each endpoint state. All other states have total probability zero.

The distinction between **some finite representation** and **the original probability law** matters. Selecting a finite list that matches the mean state and entropy does not by itself prove concentration. Instead, match one additional continuous test of the state, choosing a different finite list for each test if needed. The finite equality case uses up the whole angular budget. [The true endpoints](../../explainer/index.html#proof/PathMoments.Source.pin) must therefore agree with the first and last selected states. Every test averages to the same two-state mean. In particular, the product of the distances to the two endpoints is nonnegative and has average zero, which forces concentration. Distance to one endpoint, divided by the distance between them, then gives the probability of the other.

[Additional statistic](../../explainer/index.html#proof/PathMoments.Source.exact_stat) · [Concentration](../../explainer/index.html#proof/PathMoments.Source.concentrated) · [Equal probabilities](../../explainer/index.html#proof/PathMoments.Source.fair_events) · [Converse](../../explainer/index.html#proof/PathMoments.Source.same_info).

### What happens between the two readings?

Below a right angle **even unused positions must have pure states**. The endpoint distance saturates the entire budget. In the lifted sphere, distances $a,b$ from a point $y$ to the endpoints $x,z$ satisfy $a+b=2L$. Equality in the angle triangle inequality implies

$$
 \sin(2L)y=\sin(b)x+\sin(a)z.
$$

At both endpoints the height coordinate vanishes. For $L<\pi/2$ the coefficient on the left is positive, forcing the height to vanish everywhere. At $L=\pi/2$ the coefficient is zero. A shortest path can now pass through the completely mixed state. The endpoints still transmit one bit when selected equally often. This is a difference in what can be inferred about the whole preparation, even before asking whether it measures time.

[Forced arc](../../explainer/index.html#proof/PathMoments.Source.forced_arc) · [Whole path pure](../../explainer/index.html#proof/PathMoments.Source.all_pure) · [Completely mixed midpoint](../../explainer/index.html#proof/PathMoments.mixed_middle).

### What the extra level buys

At every budget from 1.44036603428 radians upward, [one real three-level source](../../explainer/index.html#proof/PathQubit.needs_three) beats **both** any number of qubit signals and any pair of finite-dimensional signals. At $\pi/2$ the certified advantage over one bit exceeds 0.016 nats. This is a dimension test for [Holevo information under the stated path budget](PATHS.md). It does not say three levels are optimal among all dimensions, or give a single-shot receiver. [A fixed Hamiltonian and three dates](ORBIT.md) give a separate win at $1.5$ radians counting every intermediate position. If [reading a stationary partner](STATIONARY_ORBIT.md) has to provide the dates and all outcomes count, the limit for pure orbits is lower even with more energy levels.

[Górecki, Lu, Macchiavello and Maccone, Theorem 3, Eq. (15)](https://arxiv.org/pdf/2403.10248#page=4) give a dimension-independent upper bound for differentiable families in terms of the integral of the square root of quantum Fisher information. The [earlier short-path argument](../../explainer/index.html#note/curve-information/local/README.md) in this project covers unrestricted dimension on an initial interval. The qubit result fixes the dimension and treats all budgets. Its finite proof uses neither the optimization over a continuum nor the proposed equations for an unrestricted maximizer.

## What if pure states are unavailable?

[Try the source noise control](../../explainer/index.html#case/path-capacity/6). The best pair is teal. The orange third label keeps the same angular cost by choosing the midpoint.

Suppose the noise prevents even an ideal source from preparing sharp signals. Choose $0\le b\le1$. The following **separate** restrictions give the same exact answer, for the same $b$.

* Every signal has height $w_i\ge b$, or only the average height satisfies $w\ge b$.
* Every signal has entropy at least $g(b^2)$, or only the mean of their entropies has that lower bound.

These assumptions need not describe the same set of sources. For each one, the best Holevo information over **all finite qubit lists** with angular budget $L$ is

$$
 \chi_{\max}(L,b)
 =g\!\left(\min\{1,\sin^2\ell+b^2\}\right)-g(b^2),
 \qquad\ell=\min(L,\pi/2).
$$

For instance, if every reading already contains at least 0.4 bits of entropy, then no path can tell us more than 0.6 bits. Two signals attain that limit as soon as the budget reaches $\arccos b$ where $g(b^2)=0.4\log 2$. Increasing the budget further leaves the ceiling unchanged. Signal entropy is defined by the prepared density matrices. It need not be the error rate of a detector.

### Proof and a way to build the pair

For a fixed height average $w$ our identity gives $\chi\le g(2(1-f)+w^2)-g(w^2)$. Use $2(1-f)\le\sin^2\ell$ and the determinant bound $4\det\bar\rho\le1$. Concavity makes a fixed increment of $g$ smaller as its starting point moves right. So the best upper bound for $w\ge b$ occurs at $b$. If we impose only the average entropy condition and $w<b$, the first term is at most $g(\min\{1,\sin^2\ell+b^2\})$ and we still subtract at least $g(b^2)$.

Set $r=\max(b,\cos\ell)$, $z=\sqrt{r^2-b^2}$ and $x=\sqrt{1-r^2}$. Use with equal probabilities

$$
 \rho_\pm=\frac12
 \begin{pmatrix}1+z&\pm x\\ \pm x&1-z\end{pmatrix}.
$$

Each has height $b$. The angle is $\arccos r$. Their mean is diagonal with entries $(1\pm z)/2$, so the construction attains the formula. It also works with $b=1$, where both signals are completely mixed.

[Concavity step](../../explainer/index.html#proof/PathQubit.shift) · [Matrices](../../explainer/index.html#proof/PathQubit.point_pos) · [Exact construction](../../explainer/index.html#proof/PathQubit.make_pair) · [Optimal at a mixing floor](../../explainer/index.html#proof/PathQubit.noise_optimum) · [Optimal at an entropy floor](../../explainer/index.html#proof/PathQubit.entropy_optimum).

**A stronger replacement statement.** Starting with any finite qubit list, choose $b=w$ and $r=\sqrt{2f-1}$ instead. These numbers are feasible because the average state has nonnegative squared Bloch radius $2f-1-w^2$. [The new pair](../../explainer/index.html#proof/PathQubit.compress) preserves both $f$ and $w$, costs at most the original sum of angles and has at least as much information. This changes the messages and prior. It need not preserve individual overlaps or represent physical processing of the input list.

### A continuous source can attain the same limit

Allow any Borel distribution of positions on $[0,1]$. Count the entire path, even positions the sender never uses. Its length is bounded by $L$ when every finite ordered sample has cost at most $L$. [Exact finite selection](PATHS.md) gives the same upper bound under either the individual or the average entropy constraint. Keeping the [mean height as an extra statistic](../../explainer/index.html#proof/PathMoments.Source.mean_noise) gives the bound under the height constraints too.

There is a path that stays above the entropy floor even **between** the two transmitted states. For $r>0$ put $k=z/r$ and $h=b/r$. For $r=0$ take $k=1,h=0$. With $\theta=\arccos r$ and $a=(2t-1)\theta$, use the lifted coordinates

$$
 (\sin a,0,k\cos a,h\cos a).
$$

The height is at least $b$ throughout. The inner product at positions $u$ and $t$ is $\cos(2\theta(t-u))$. Consequently their Bures angle is exactly $\theta|t-u|$. The sum over any ordered sample telescopes and the two endpoints alone already cost $\theta$. Selecting them with equal probabilities gives the stated optimum, even compared with priors that spread probability continuously. At $b=0$ the entire path is pure. With noise the intermediate states can have different eigenvalues from the endpoints. Requiring evolution by a single fixed Hamiltonian would impose an additional restriction.

[Endpoint distribution](../../explainer/index.html#proof/PathMoments.Source.finite_prior) · [Exact angles](../../explainer/index.html#proof/PathMoments.Tilt.distance) · [Minimum entropy](../../explainer/index.html#proof/PathMoments.Tilt.inputs) · [Continuous optimum](../../explainer/index.html#proof/PathMoments.attain) · [Pure limit](../../explainer/index.html#proof/PathMoments.pure_optimum).

### What the diagram computes

The disk shows only the two Bloch coordinates. In the lifted unit sphere the endpoints are $(\pm x,0,z,b)$. When $r>0$, the midpoint is $(0,0,z/r,b/r)$. Its inner product with either endpoint is $r$. Since the sphere angle is twice the Bures angle, each half costs $\arccos(r)/2$. The midpoint has at least the required entropy. At $r=0$ choose the pure north pole for the midpoint. Give the midpoint probability $t$ and split $1-t$ equally between the endpoints. The mean Bloch vector points north with length $(1-t)z+t z/r$ for $r>0$. The lab computes the resulting entropy difference in bits. The plotted comparison uses floating point. The optimal ceiling and the test for equality have separate formal proofs.

## If the optimum is almost reached

For $0<L\le\pi/2$ let $\delta$ be the deficit in nats from the unrestricted qubit ceiling. Choose $0<d\le L/2$. Write $m$ for the total probability at positions in $[d,L-d]$ and $S=\sum_i p_i\sin(2t_i-L)$. Then

$$
 m^2\big(\cos(L-2d)-\cos L\big)^2+S^2\le2\delta.
$$

Thus small deficit forces little weight in any fixed interior interval and small imbalance of the sine projections. This gives a finite tolerance statement. It does not justify inferring exact purity or two exact dates from noisy measurements. [Slope bound](../../explainer/index.html#proof/PathQubit.rise) · [Projection loss](../../explainer/index.html#proof/PathQubit.stability) · [Interior weight](../../explainer/index.html#proof/PathQubit.near_endpoints).
