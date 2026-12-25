# How many sections can a single observer tell apart?

Consider a closed solution restricted to a connected interval of geometric sections. A section label is hidden from the observer. The question is how well one reading of the available degrees of freedom locates it. Even an infinite-dimensional memory cannot make a short curve carry many readable labels. The results below are bounds on correlations across the solution. They do not demonstrate writing, persistence or temporal order.

Let the common Hilbert space be separable, with arbitrary prior memory, environment and correlations included. Assume the section states have a common pure lift $\psi_s$ of total projective length at most $L$ radians. This means the observer receives $\rho_s=\Phi(|\psi_s\rangle\langle\psi_s|)$ through one fixed channel $\Phi$, and

$$
\sup_{s_0<\dots<s_m}\sum_{i<m}
\arccos|\langle\psi_{s_i},\psi_{s_{i+1}}\rangle|\le L.
$$

The lifted rays vary continuously. Purification is mathematical bookkeeping. Its extra degrees of freedom are never given to the observer. Any section-independent observation and decoding can be absorbed into a single positive operator valued measure on the lift. The interval order can be reversed or reparametrized. No clock, switching rule or privileged endpoint enters. A prior over labels specifies how the inference problem is scored. Any record correlated with the label must be counted in the length estimate if the observer can consult it.

For a differentiable lift with $\partial_s\psi_s=-i K(s)\psi_s$, the projective speed is the standard deviation of $K(s)$, at most half its spectral width on the supported sector. A scalar phase is free. The main model calculation must supply the length bound for the **whole** signal accessible in the test. These theorems alone do not enforce that bound in Jackiw–Teitelboim gravity.

## 1. An exact finite-label optimum

Choose $N\ge2$ equiprobable sections in geometric order. Allow one arbitrary fixed readout followed by a guess of the label. Over all curves of length at most $L$ and all such readouts,

$$
\boxed{\quad\sup P_{\rm correct}=
\frac{1+(N-1)\sin\theta}{N},
\qquad
\theta=\min\left\{\frac{\pi}{2},\frac L{N-1}\right\}.\quad}
$$

This is a mean success bound. For target mean $p\ge1/N$ the necessary length is $(N-1)\arcsin((Np-1)/(N-1))$. Thus the largest possible number of perfect readings is $1+\lfloor 2L/\pi\rfloor$ in the unrestricted class. For a nonuniform discrete prior with largest atom $p_{\max}$, weighting each diagonal success by at most $p_{\max}$ gives $P_{\rm correct}\le p_{\max}(1+L)$, also for countably many labels by taking finite subsets and merging other decisions into these.

**Proof.** Write $p_i(j)$ for the conditional probability of guessing $j$ at section $i$, starting at zero. Define $F_i(k)=\sum_{j<k}p_i(j)$. Telescoping gives

$$
NP_{\rm correct}=1+\sum_{i=0}^{N-2}\big[F_i(i+1)-F_{i+1}(i+1)\big].
$$

At any adjacent pair let $a,b$ be the two cumulative probabilities in its summand and $\theta_i$ the projective angle. For any measurement with effects $E_j$, apply Cauchy–Schwarz to the vectors $\sqrt{E_j}\psi_i,\sqrt{E_j}\psi_{i+1}$ and sum. This gives $\sum_j\sqrt{p_i(j)p_{i+1}(j)}\ge\cos\theta_i$. In particular for the two bins of this cut,

$$
c=\sqrt{ab}+\sqrt{(1-a)(1-b)}\ge\cos\theta_i,
\qquad
1-(a-b)^2-c^2=
(\sqrt{a(1-a)}-\sqrt{b(1-b)})^2.
$$

So $a-b\le\sin\theta_i$. Concavity of sine on $[0,\pi/2]$ and $\sum_i\theta_i\le L$ give the upper bound. No independent optimization of different pairwise measurements is assumed.

**One readout attains every cut at once.** Set $\alpha=(1-\sin\theta)/(1+\sin\theta)$ and use

$$
p_i(j)=w_j\alpha^{|i-j|},\qquad
w_0=w_{N-1}=\frac1{1+\alpha},\qquad
w_j=\frac{1-\alpha}{1+\alpha}\quad(0<j<N-1),
$$

with $0^0=1$. Across the cut after $i$, row $i$ has left mass $1/(1+\alpha)$ by a geometric sum. Row $i+1$ has the same right mass by reflection. On the left, row $i+1$ is $\alpha$ times row $i$, and the opposite holds on the right. Each row sums to one. The adjacent overlap of the unit vectors $\psi_i(j)=\sqrt{p_i(j)}$ is $2\sqrt\alpha/(1+\alpha)=\cos\theta$. Join them by shortest projective arcs and read in the coordinate basis. Every cut contributes $\sin\theta$.

If $0<L<(N-1)\pi/2$, equality forces these decoded probabilities. Strict concavity forces equal angles. Each cut has $a-b=\sin\theta>0$ and $a(1-a)=b(1-b)$, hence $a+b=1$. Cauchy–Schwarz for grouping the root probabilities into two bins has to be tight. This forces the two proportionality rules above, which in turn fix the diagonal weights by subtracting consecutive cumulative probabilities within each row.

All amplitudes on these arcs are strictly positive in this open regime, since the shorter great-circle interpolation uses positive coefficients in the interior. Dephasing into the readout basis gives a **commuting, full-rank memory family attaining the exact bound**, with the same length in the mixed-state angle $\arccos\|\sqrt\rho\sqrt\sigma\|_1$. This is possible even with zero coherence in the observed register. The construction prescribes a family of correlations. It does not derive a physical mechanism generating them from an arbitrary old memory, or assert that the gravitational solution realizes the optimum.

## 2. How many nats can one reading reveal?

Let $S$ have any prior on the interval and $Y$ be the outcome of any one fixed measurement. All logarithms are natural. A stronger small-length result than a linear bound is

$$
\boxed{\qquad I(S;Y)\le L^2/2.\qquad}
$$

**Proof.** Start with finitely many outcomes and put $f_j(s)=\sqrt{p_s(j)}$ with range in $[a_j,b_j]$ given by its infimum and supremum. The root overlap argument above bounds each chord of the vector $f$ by $2\sin(\theta_i/2)\le\theta_i$. Take a common partition containing points approaching each component's extrema. Each component range is bounded, up to arbitrarily small errors, by the sum of the absolute increments in that coordinate. The Euclidean triangle inequality therefore yields

$$
\sum_j(b_j-a_j)^2\le L^2.
$$

For a random variable $a\le X\le b$ with $a\ge0$ we have

$$
\mathbb E[X^2\log X^2]-(\mathbb E X^2)\log(\mathbb E X^2)
\le (b-a)^2/2.
$$

To see this use the nonnegative loss $\ell(p,c)=p\log(p/c)-p+c$ and $C(x,y)=(x^2+xy+y^2)/3$. For $x>0$ the derivative in $y$ of $(y-x)^2/2-\ell(x^2,C(x,y))$ is $(y-x)^3/(9C(x,y))$. Its minimum is zero at $y=x$. The $x=0$ case follows directly. For each $x\in[a,b]$, continuity and $C(x,a)\le C(a,b)\le C(x,b)$ supply a $y\in[a,b]$ with $C(x,y)=C(a,b)$. Thus $\ell(x^2,C(a,b))\le(b-a)^2/2$. Take expectations and subtract $\ell(\mathbb EX^2,C(a,b))$. All-zero coordinates contribute zero by convention.

Apply this lemma to each $f_j(S)$ and sum. General measurable outputs follow by taking the supremum over finite output partitions, using the finite-partition characterization of relative entropy. No smoothness of the prior is needed. The leading constant cannot be improved. For the binary equal-prior extremizer above,

$$
I=\log2-h((1-\sin L)/2)=L^2/2+O(L^4),
$$

where $h$ is binary entropy in nats. Both the guessing and mutual information upper bounds also work directly with mixed-state angle length, since the overlap estimate for each adjacent pair follows by optimizing its purification overlap.

## 3. The quantum information remaining in the whole state

Write $\bar\rho=\mathbb E\rho_S$ and use the Holevo quantity $\chi=\mathbb E D(\rho_S\Vert\bar\rho)$, with $D$ quantum relative entropy. This definition avoids subtracting two infinite entropies of old memory. For all $L$,

$$
I(S;Y)\le\chi\le\log(1+L).
$$

For clarity, a finite list of ordered sections has a common positive majorant
$X=\rho_0+\sum_i(\rho_{i+1}-\rho_i)_+$. Its trace is at most $1+L$ since the positive increments have trace equal to the corresponding trace distances, each at most $\sin\theta_i$. For infinitely many sections use weak-star compactness of the positive trace-class ball of radius $1+L$, as a subset of the dual of compact operators. Each constraint $X\ge\rho_s$ is closed by rank-one tests, so finite intersection gives a common $X$. For $\omega=X/\operatorname{Tr} X$, domination gives $D(\rho_s\Vert\omega)\le\log\operatorname{Tr}X$ by log monotonicity on support. Averaging and using the relative entropy chain rule gives the bound. This logarithmic estimate has a direct literature precedent below.

**Sharper small-length estimate.** For $0<L\le 2\arcsin(1/3)$ put $d=\sin^2(L/2)$. Then

$$
\boxed{\quad \chi\le h(d)+\log\left(1+\frac{8d^2}{1-d}\right).\quad}
$$

Two equiprobable pure endpoint rays separated by $L$ give $\chi=h(d)$. Hence the bound matches the best possible through an additive $O(L^4)$, including the $L^4\log L$ term. One can take the minimum with the preceding logarithmic estimate. At $L=0$ all information vanishes.

**Proof.** Use data processing to work with the pure lift. Its Holevo quantity equals the entropy of its average projector. Write the latter's eigenvalues as $\lambda_j$ in decreasing order, padding with zeros as needed. Put $T_k=\sum_{j>k}\lambda_j$. Since the top $k$ eigenvectors maximize the retained trace, $T_k$ is bounded by the mean probability lost in projection onto the span of any $k$ chosen rays.

Use arc length $t\in[0,L]$ as a geometric coordinate, filling any unused length by a constant continuation and completing the endpoints. Define $U=\mathbb E[\sin t\sin(L-t)]$. Projection onto the midpoint ray gives $T_1\le\mathbb E\sin^2(t-L/2)=d-U$. Projection onto the span of the endpoint rays gives $T_2\le\mathbb E\sin^2(\min(t,L-t))\le U$.

For every $k\ge1$ we also have $T_{2k}\le3U/(2k^2)$. To see this, on the left half set $x=2t/L$ and use the $k$ sample rays at $x_j=j(j+1)/k^2$ for $0\le j<k$. Reflect them for the right half. On the cell $j^2/k^2\le x\le(j+1)^2/k^2$, one has $|x-x_j|\le\sqrt x/k$ by factoring with $k\sqrt x\in[j,j+1]$. Thus the squared distance in the arc coordinate to a sample is at most $t(L/2)/k^2\le t(L-t)/k^2$ on the left, with the reflected estimate on the right. This bounds the probability lost in projection. Finally $\sin v\ge 5v/6$ for $0\le v\le1$ gives $t(L-t)\le(36/25)\sin t\sin(L-t)$, as required.

To sum the entropy contributions, assign reference probabilities $r_j=4^{-(i+1)}$ on blocks $2^{i+1}<j\le 2^{i+2}$ for $i\ge0$. They sum to one over $j\ge3$. The step heights of $-\log r_j$ and the tail bounds give

$$
\sum_{j\ge3}\lambda_j\log(1/r_j)=
(\log4)\left(T_2+\sum_{i\ge1}T_{2^{i+1}}\right)
\le(\log4)(U+U/2)=U\log8.
$$

Use unnormalized comparison weights $q_1=1-d,\ q_2=d,\ q_j=8d^2 r_j/(1-d)$ for $j\ge3$. With $B=\log((1-d)/d)\ge\log8$ we get

$$
-\sum_j\lambda_j\log q_j
\le h(d)+(T_1-d)B+T_2(B-\log8)+U\log8\le h(d).
$$

Normalizing $q$ contributes exactly $\log(1+8d^2/(1-d))$ to the cross entropy, which upper bounds the entropy of $\lambda$ also at infinite rank.

### Exact Holevo optimum on a short interval

In fact for $0\le L\le1/16$ one has

$$
\boxed{\qquad \sup\chi=h(\sin^2(L/2)).\qquad}
$$

No ensemble spread over extra dimensions beats the two equiprobable endpoints in this regime. The cutoff is a sufficient condition from conservative constants. We have not optimized it. This is an optimum over the abstract length class and includes arbitrary continuous priors.

**Rigidity estimate.** Suppose $0<L\le1/16$. Use the previous notation and put $D=d-T_1\ge U$, $r=\min(t,L-t)$, $\beta$ the projective distance of the endpoint rays and $g=L-\beta$. Throughout $0\le v\le L$, $\sin v\ge c v$ for $c=99/100$. Thus $\mathbb Er\le 2D/(c^2L)$. Projection onto the midpoint of a shortest arc between the endpoints gives

$$
T_1\le \mathbb E\sin^2(\beta/2+r)
\le\sin^2(\beta/2)+(3L/2)\mathbb E r,
$$

using the triangle inequality and the difference of squared sines. Since
$d-\sin^2(\beta/2)=\sin((L+\beta)/2)\sin(g/2)\ge c^2 Lg/4$, it follows that $Lg\le 4(1+3/c^2)D/c^2\le17D$.

For each ray let $\alpha\le r$ be its angle to the nearer endpoint in arc coordinate. If $\beta\ge L/2$, choose an orthonormal frame in the endpoint plane with that endpoint first and the other endpoint represented by $(\cos\beta,\sin\beta)$. Write the absolute values of the first two coordinates of the given ray as $\cos\alpha,\sin\alpha\, v$ with $0\le v\le1$. The angle to the other endpoint is at most $L-r$. Therefore

$$
\sin\beta\,\sin\alpha(1-v)
\le \cos(\beta-\alpha)-\cos(L-r)\le Lg.
$$

The second inequality holds because $0\le\beta-\alpha\le L-r$ by the triangle inequality and the difference of arguments is $g+\alpha-r\le g$. The probability lost outside the endpoint plane is $\sin^2\alpha(1-v^2)\le 4rg/c$. If $\beta<L/2$, the simpler bound $r^2\le rg$ suffices, including coincident endpoints. Consequently

$$
T_2\le 4g\,\mathbb Er/c
\le 136D^2/(c^3L^2)\le 36D^2/d.
$$

**Entropy consequence.** Compare to the unnormalized weights $(1-d,d,T_2r_j)$ with the previous reference distribution on $j\ge3$. Normalization costs $\log(1+T_2)\le T_2$. The cross entropy gives, with zero-mass terms interpreted by continuity,

$$
H(\lambda)\le h(d)-D\log((1-d)/d)+T_2\log(d/T_2)+U\log8+\log(1+T_2).
$$

For $D>0$ put $z=T_2/D\le1$. When $z>0$, the rigidity estimate gives $d/T_2\le36/z^2$. Hence

$$
T_2(1+\log(d/T_2))
\le D\,z(1+\log36-2\log z)
\le D(1+\log36).
$$

The last function of $z$ is increasing on $(0,1]$. Equivalently use $-z\log z\le1-z$ and $\log36>1$. If $T_2=0$ this term vanishes. Since $d\le L^2/4\le1/1024$, the coefficient $\log((1-d)/d)\ge\log1023>1+\log288$. This strictly exceeds the possible entropy gain per unit $D$ from all extra eigenvalues combined whenever $D>0$.

For $D=0$ one has $U=0$ and $g=0$. The prior is concentrated on the two endpoints of an arc with endpoint separation $L$. The smaller nonzero eigenvalue of their mixture is at most $d$, with equality only at balanced weights since the product of the two eigenvalues is $p(1-p)\sin^2L$ for endpoint weights $p,1-p$. This proves both the optimum and the necessity of endpoint balance on the lift for nonzero $L$. Equality for a restricted observer additionally requires that the channel preserve the information.

**Intrinsic mixed-state version.** The upper bounds on $\chi$ also hold when only the mixed-state angle length is known. On any finite ordered list, choose purifications attaining the adjacent fidelity overlaps, starting with one pair and matching one new neighbor at a time. This uses the purification characterization of fidelity and unitary freedom on the reference. In infinite dimension one can enlarge the reference by an unused countably infinite summand so that reference supports of purifications of the same state have equal infinite codimension. Such purifications are unitarily equivalent on the reference. Joining consecutive rays by shortest arcs gives a valid pure-lift comparison of length at most $L$. For an arbitrary prior replace each state by a representative in the same cell of a finite partition of the arc coordinate of mesh tending to zero. The states and their averages converge in trace norm, since trace distance is bounded by angle. Joint lower semicontinuity of relative entropy and Fatou's lemma pass the upper bounds to the limit. The equality characterization above was proved for an actual common lift.

**Implications.** If a gravitational tail has $L=O(R^{-1})$ beyond a geometric cut $R$, the best direct information there is $O(R^{-2})$, and even the Holevo quantity is $O(R^{-2}\log R)$. A fixed nonzero amount of direct information would require at least order $R^2$ independent replicas of the same unknown section, even with one joint readout. Indeed $n$ tensor copies have lifted length at most $\sqrt n L$ by the tensor-power tangent norm in the horizontal phase convention, or by refining partitions and $\arccos(\cos^n x)/x\to\sqrt n$. Replicas are a hypothetical resource. The observer was given no reset and no repeated experiments.

## Context and verification

- [Górecki, Lu, Macchiavello and Maccone, *Mutual Information Bounded by Fisher Information*](https://arxiv.org/abs/2403.10248), Theorem 3, equation (15) and Appendix E, give the $\log(1+\frac12\int\sqrt{F_Q})$ Holevo bound and a related positive majorant argument. For pure smooth lifts the half integral of the square root of quantum Fisher information is precisely $L$.
- [Czajkowski, Jarzyna and Demkowicz-Dobrzański, *Super-additivity in communication of classical information through quantum channels from a quantum parameter estimation perspective*](https://arxiv.org/abs/1603.00472) analyze accessible information and Holevo information in weak estimation. The bounds here use the total length of a possibly nonsmooth curve and arbitrary priors. No priority claim is made for the refinements.
- [Guess.lean](Guess.lean) proves the telescoping and two-bin inequalities, the concavity bound and the scalar identities used for simultaneous attainment. [Entropy.lean](Entropy.lean) proves the loss lemma, the finite-prior entropy inequality, the finite range estimate from increment bounds and their finite information consequence. [Rigidity.lean](Rigidity.lean) checks the arithmetic from the three geometric inequalities through the quadratic tail bound, then verifies the strict entropy comparison given the cross entropy estimate. The measurement reduction, geometric construction, equality characterization, continuous limits and quantum operator arguments are analytic proofs here. They have not been formalized.
- All three files were checked with Lean 4.24.0, the repository's mathlib dependency paths, trust level zero and warnings as errors. The 23 theorem axiom reports use only standard Lean foundations. [check.py](check.py) runs with Python 3 and no dependencies. It uses rational arithmetic on 136 extremizers and checks a rigorous small-arc binary example. These finite checks supplement the proofs.

