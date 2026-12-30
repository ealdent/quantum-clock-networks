# Can undated disagreements come from one clock?

**Take several settings with the same yes rate. For selected pairs record only how often their answers disagree.** Can any choice of dates and any fixed Hamiltonian make these observations readings of the same evolving binary question?

| What rules out one clock? | Smallest design | Which finite graphs permit it? |
|---|---|---|
| Exact numbers, no tolerance | Four settings, five pairs | At least two independent cycles, counted over all components |
| Strictly positive tolerance, unlimited energies and dates | Six settings, eight pairs | An $F_3$ or $H_3$ minor as defined below |
| Positive tolerance with energy times duration bounded | Four settings, five pairs for the obstruction that survives **every finite** budget | The first row applies for obstructions surviving all finite budgets. A very small fixed budget can already fail on one pair. |

There is a real distinction between **fitting the very same dates at all frequencies** and allowing a mixture of unrelated planar drawings. It determines the first row. On taking closure the distinction vanishes, and the second row follows from a known theorem in matrix completion. Sections 4 and 5 give sharp linear tests with explicit coefficients. [The cost of approximation](WINDINGS.md) derives a fourth-power law for the first row.

This question precedes those about spectral sign, direction and histories. If the single orbit fails, increasing the rank, adding a thermal environment to a stationary preparation, allowing negative energies or shifting the dates cannot rescue it. Changing the readout between trials, using nonstationary preparations or permitting a controller that knows both settings can. Single-clock compatibility alone gives no unique ordering of a finite list. See [RULER](RULER.md) for a complete orbit, [INTRINSIC](INTRINSIC.md) for the existence of its time coordinate and [SAMPLING](SAMPLING.md) for fixed dates.

## 1. Convert measured probabilities into real correlations

Let $G=(V,E)$ be a finite simple graph of settings and measured pairs. Use one preparation $g$ of norm one and binary orthogonal projections $P_i$, with the usual projective update and independent restarts. Let $0<p<1$ be the common probability of yes. If $d_{ij}$ is the total probability of different outcomes, the two opposite testing orders give the same sum
$$
 d_{ij}=\|(I-P_j)P_i g\|^2+\|P_j(I-P_i)g\|^2
       =\|P_i g-P_j g\|^2 .
$$
Therefore the edge numbers
$$
 C_{ij}=1-\frac{d_{ij}}{2p(1-p)}
$$
are the real inner products of the unit vectors $x_i=(P_i g-pg)/\sqrt{p(1-p)}$. A stationary mixed preparation uses the same reasoning on Hilbert–Schmidt vectors with $g=\sqrt{\rho}$ and left multiplication by the projections. One orbit acts by conjugation there.

Write $\mathcal E(G)$ for the edge restrictions of all real positive semidefinite matrices with diagonal one. **Every** table in $\mathcal E(G)$ is attainable statically. Place any real Gram vectors $x_i$ orthogonal to $g$, complexify, and project on the lines of $\sqrt p\,g+\sqrt{1-p}\,x_i$. This also makes $d_{ij}$ valid probabilities. All comparisons below are within these statically possible tables.

The exact orbit set $\mathcal T(G)$ consists of
$$
 C_{ij}=\int\cos(2\pi f(t_i-t_j))\,d\mu(f),                    \tag{1}
$$
with real dates and a single probability measure. The spectral theorem on the centered vector gives necessity. Conversely take $x_t(f)=e^{2\pi i f t}$ in $L^2(\mu)$ and use the same line construction. One can reflect negative frequencies to positive. Allow an atom at zero when the stationary energy may be degenerate. For all *universal* existence assertions below positive frequencies suffice, with a simple ground. All exclusions allow zero. The words “one clock” concern (1) only. Labels can have distinct dates even if their readings coincide.

Let $\mathcal P(G)$ be the convex hull of planar unit-vector Gram data restricted to the edges. It is compact. Then
$$
 \operatorname{int}\mathcal P(G)\subseteq\mathcal T(G)
       \subseteq\overline{\mathcal T(G)}=\mathcal P(G).          \tag{2}
$$
For the missing inclusion, fix any dates such that $1$ and all the dates are rationally independent. Odd positive integer frequencies give a dense family of phase lists on the torus. To see this, the average of any nonconstant integer character is a geometric sum divided by the number of odd terms, tending to zero. Trigonometric approximation gives convergence to uniform measure, hence density. This is the [Weyl equidistribution argument](https://doi.org/10.1007/BF01475864). Thus even with these fixed dates the convex hull of the attainable phase lists after taking cosines of differences is dense in $\mathcal P(G)$. Surround an interior point by a simplex in that body and perturb its vertices slightly from the dense convex set. The point stays inside. There is full dimension since the independent edge cosines and the constant have disjoint Fourier supports. Finite mixtures of at most $|E|+1$ frequencies suffice by Carathéodory. For any exact (1), even on the boundary, [Bayer and Teichmann, Corollary 2](https://arxiv.org/pdf/math/0502473#page=3) applied to the constant and edge functions gives the same finite bound at the original dates, retaining the allowed support.

## 2. Exact compatibility for every table

**Claim.** $\mathcal T(G)=\mathcal E(G)$ if and only if $|E|-|V|+\#\mathrm{components}\le1$. The same test works if all realizations sought must have strictly positive centered frequencies.

### Forests and a single cycle

A tree can realize arbitrary edge correlations by a single frequency, choosing an angle on each new edge. If there is one cycle, consider its edge data alone. An edge at $\pm1$ forces identical or opposite vectors. Contract it and remember the sign, changing adjacent signs as necessary. Discard consistent loops and duplicate conditions. This leaves a shorter cycle, a forest or a point. All such contractions can be undone by a half-turn or a whole turn at every odd integer frequency.

For a cycle with every edge strictly between $-1$ and $1$, every boundary point of $\mathcal E$ has a rank-at-most-two completion. Indeed, take a nonconstant supporting linear objective. If an edge coefficient is zero, the nonzero edges are a forest. Simultaneous optimality there forces an endpoint correlation on every edge of nonzero weight, impossible. Otherwise take the diagonal dual of the Gram optimization. The identity is strictly feasible, so the dual optimum exists. Its slack matrix is cyclic tridiagonal with all cycle off-diagonal entries nonzero. A vector in its kernel is fixed by two consecutive entries, by the row recurrence. Every completing Gram matrix at the optimum has range in that kernel by trace complementarity. This works also for a triangle. The whole convex body is therefore the convex hull of planar data. Use one frequency for a boundary point, and (2) for an interior point. In either case positive odd integer frequencies suffice.

For all trees attached to the cycle or in other components, the common cosine mixture moves continuously from $1$ to $-1$ on the interval from zero to a half-turn. Choose an increment for each tree edge by continuity. Adding whole periods can make dates distinct. The proof permits equal readings at distinct labels.

### Four settings and five pairs

Use labels $o,a,b,d$. With an orthonormal triple $e_1,e_2,e_3$, take
$$
 x_o=e_1,\quad x_a=e_2,\quad
 x_b=c e_1+s e_2,\quad x_d=e_3,\qquad
 c=\cos(\pi\alpha/2),\quad s=\sin(\pi\alpha/2)
$$
where $0<\alpha<1$ is irrational. Use the three edges on $o,a,b$ and both $od,ad$. Their correlations are $0,c,s,0,0$ in order $oa,ob,ab,od,ad$. In (1) set $t_o=0$ and write $z_j=e^{2\pi i f t_j}$. The zero Gram residual forces
$$
 z_b=c+s z_a\quad\text{almost surely}.
$$
Taking absolute squares gives $\operatorname{Re}z_a=0$. After choosing the sign of each frequency for this argument, $f t_a\in\mathbb Z+1/4$ and $f t_b\in\mathbb Z+\alpha/4$. Their ratio is irrational. Any two distinct signed frequencies would give integer differences in *both* products, forcing a rational ratio. Thus just one signed frequency survives. Then $z_d$ would be real-orthogonal to both $1$ and $i$, impossible for a unit vector. This obstruction is sharp even with unlimited dimension. At rational $\alpha$ an explicit finite solution exists, as shown in [WINDINGS](WINDINGS.md).

### All graphs with at least two cycles

If two cycles are disjoint or intersect in one vertex, put the forcing triangle on the first and a triangle of three orthogonal vectors on the second, sharing a single vector if necessary. Subdivide by inserting copies of endpoint vectors. Edge correlation one forces identical phases at almost every frequency. The first triangle again forces a single absolute frequency, the second requires rank three. If two distinct cycles intersect in at least two vertices, a segment off the first cycle between two of its vertices, together with the two paths on the cycle, gives three internally disjoint paths with common endpoints. At most one has length one. Contract within these paths to lengths one, two and two. The result is the five-pair example. In every case choose arbitrary unit vectors for remaining vertices and supply their implied correlations on additional edges. This proves the claim for simple graphs, including disconnected ones. A four-edge simple graph has at most one independent cycle.

## 3. Robust exclusion and what was already known

A strictly positive margin is possible exactly when $\mathcal P(G)\ne\mathcal E(G)$. Compactness gives positive distance and strict linear separation. In the terminology of [E.-Nagy, Laurent and Varvitsiotis, Theorem 5.1](https://arxiv.org/pdf/1205.2040#page=27) this means **extreme Gram dimension greater than two**. They prove that this holds exactly when $G$ has either of two minors.

* $F_3$ is a triangle with a new vertex attached to both ends of each edge, for nine pairs.
* $H_3$ is a complete graph on four vertices with two adjacent edges each subdivided once, for eight pairs.

Both have six vertices. This settles both robust minimum counts. [Dykema and Juschenko, Corollary 3.3 and Proposition 3.6](https://arxiv.org/pdf/0901.0288#page=7) already gave the corresponding five versus six phenomenon for complete real correlation matrices and commuting unitary moments. Real parts of scalar phase moments give planar mixtures. For the converse average a phase assignment with its conjugate. **Neither the six-vertex threshold nor the two obstruction graphs is a discovery here.** The reduction (2) gives their operational use. In particular, access to all nine entries of a triangle with three new vertices is unnecessary.

The following two objectives give analytic gaps for specified weights. The graph paper already constructs examples by restricting rank-three extreme matrices. Its $H_3$ example uses three orthogonal main vectors and normalized sums. Here the optimal static vectors for the eight-pair objective have different angles. I did not locate the same objectives and sharp constants in the sources checked. This is a candidate contribution, not a priority determination or an optimization over all possible weights.

## 4. A sharp test with the minimum eight pairs

Label the settings $x,y,z,d,e,f$, and set $k=3\sqrt3/8$. Calculate
$$
 T=C_{xd}+C_{zd}-C_{yd}+C_{xe}+C_{ye}+C_{zf}+C_{yf}-k C_{xz}.
$$
Then
$$
 \boxed{\quad \max_{\mathrm{clock}} T = 7k =126\sqrt3/48,\qquad
              \max_{\mathrm{static}} T=127\sqrt3/48 .\quad}     \tag{3}
$$
The clock bound permits any prescribed dates, dimensions and positive or signed **frequencies**, with positive mixture weights. The maxima in (3) optimize over the dates. For any fixed clock the two signed terms in $T$ have the indicated signs.

**Static proof.** Use the same letters for real unit vectors. Put $w_1=x+z-y,w_2=x+y,w_3=z+y$. Then
$$
 2k(127\sqrt3/48-T)=
 \|kw_1-d\|^2+\|kw_2-e\|^2+\|kw_3-f\|^2 .
$$
Take $x,z=(\sqrt{19}/6,\pm\sqrt{17}/6,0)$ respectively and
$y=(10\sqrt{19}/171,0,\sqrt{1439/1539})$. Their correlations are $x\cdot z=1/18$, $x\cdot y=z\cdot y=5/27$. All three $kw_i$ are unit vectors. Use them as $d,e,f$. A four-dimensional quantum system (these three coordinates plus the preparation) therefore attains the bound with six rank-one questions for every $0<p<1$.

**Clock proof.** By linearity it suffices to use six planar vectors. Maximize over $d,e,f$ by taking the norms of the $w_i$. Write the angles of $x,z$ relative to $y$ as $a,b$. Put $m=\cos((a-b)/2), n=\cos((a+b)/2)$. Then
$$
 P=\|w_1\|,\quad Q=\|w_2\|+\|w_3\|,\qquad
 P^2=4m^2+1-4mn,\quad Q^2=4(1+mn+|m+n|).
$$
Change both $m,n$ to their negatives if needed. Then $Q^2=4(1+m)(1+n)$ and $x\cdot z=2m^2-1$. The required bound is $P+Q\le2k(3+m^2)$.

* For $m\ge1/7$, Cauchy–Schwarz gives $m(P+Q)^2\le(2m+1)^3$. On subtracting the right side from $m[2k(3+m^2)]^2$ the result is $(m-1)^2(27m^3+54m^2+115m-16)/16\ge0$.
* For $-1\le m\le1/7$, use $2m\le(1-2m)(1+m)7/9$ in the tangent bound for $P$ at $n=1$. It gives $P\le1-2m+(7/9)(1+m)(1-n)$. Also $Q\le9/7+(7/9)(1+m)(1+n)$. Their sum is at most $(83/64)(3+m^2)$ by completing a square, and $83/64<2k$.

Equality occurs at the phases $(0,\pi/3,0,-\pi/6,\pi/6,\pi/6)$ of one frequency. Use different whole periods if distinct dates are desired. Lean checks the [two-variable inequality](ModularTime/EightSupport.lean), [planar reduction](ModularTime/EightPlanar.lean), [objective and equality](ModularTime/EightAngles.lean), [arbitrary probability measure](ModularTime/EightLags.lean), [static identity](ModularTime/EightSpatial.lean) and [attaining example](ModularTime/EightSharp.lean).

## 5. An alternative with nine pairs

For each of $xy,xz,yz$ let $h_{ij}$ be its auxiliary setting. Form
$$
 L=\sum_{ij}\left[4-2C_{ij}-2\sqrt2(C_{i,h_{ij}}-C_{j,h_{ij}})\right].
$$
The three squared residuals $\|i-j-\sqrt2 h_{ij}\|^2$ vanish for orthonormal main vectors and their normalized differences. In a clock,
$$
                 L\ge 3(\sqrt3-\sqrt2)^2=15-6\sqrt6.           \tag{4}
$$
For a single frequency minimize over each auxiliary phase by aligning with the chord. Half the three successive angular gaps of the main vectors are $a,b,c\ge0$ with sum $\pi$. It remains to minimize $\sum(2\sin a-\sqrt2)^2$. Choose $a$ largest. Replacing $b,c$ by their mean $\beta$ cannot increase the sum. Indeed, with $u=\cos((b-c)/2)$ and $x=\sin\beta$, the difference is $8(1-u)(\sqrt2 x-(2x^2-1)(1+u))\ge0$ since $0\le u\le1$ and $0\le x\le\sqrt3/2$. At $y=\cos\beta\ge1/2$ the remaining expression is
$$
                    (4xy-\sqrt2)^2+2(2x-\sqrt2)^2.
$$
To check the lower bound, compare $8x^2(1+2y^2)+6\sqrt6-9$ with $8\sqrt2(1+y)x$. Both are nonnegative. The difference of their squares factors as $(2y-1)^2$ times a positive polynomial in $t=y-1/2$. Replacing $\sqrt6$ by $49/20$ in its negative terms gives the lower bound
$$
 \left(64t^4+\tfrac{1472}5 t^3+\tfrac{13872}{25}t^2+\tfrac{70304}{125}t+
 \tfrac{6648}{25}\right)(t-3/10)^2+\tfrac{5416}{3125}t+\tfrac{1542}{625}.
$$
Equilateral main phases and normalized chord directions attain (4). Integration gives the general result. Lean checks the [polynomial](ModularTime/PlanarGap.lean), [bisection](ModularTime/PlanarBisect.lean), [all orderings and wraps](ModularTime/PlanarCircle.lean), [phase score](ModularTime/PlanarScore.lean) and [integrated bound](ModularTime/PlanarMixture.lean).

## 6. Interpreting the margins

For a common known $p$, a uniform error $\eta$ in all mismatch probabilities changes the scores by at most $(7+k)\eta/[2p(1-p)]$ and $(6+12\sqrt2)\eta/[2p(1-p)]$ respectively. For $p=1/2$ the extremal static tables are thus separated from all clock tables in maximum entry error by at least $0.00235$ and $0.00659$ respectively. These are certified lower bounds on distance. They do not optimize the choice of scores. If $p$ is estimated, propagate its interval or use the unnormalized linear inequalities at each allowed $p$. Check the common-rate condition independently and use simultaneous error intervals. A high score caused by differing preparations would not test this clock model.

One efficient implementation samples one edge per restart with probability proportional to its absolute coefficient. Multiply its single mismatch bit by the sign of that coefficient. Its mean times the sum of absolute coefficients estimates the mismatch part of the linear score. This avoids requiring the same precision on all separate entries. A fixed preset table at finite dates could never distinguish the **sign** of energy robustly under the hypotheses of [SAMPLING](SAMPLING.md). Here the rival must fit **one orbit at all**. It can fail before the question of a ground state arises.

[Reproducible computations](verification/undated.py) include phase and Gram examples, random mixtures, exact objective checks and a scan over the budget in [WINDINGS](WINDINGS.md). The graph classification in section 2 and the density argument are analytic proofs. The Lean checks cover the numerical inequalities in sections 4 and 5, including integration. They do not formalize the graph-minor theorem.

