# Time from a finite table of comparisons

**Fourteen undated snapshots suffice generically for a three-level quantum orbit with two incommensurate gaps.** One may supply only the pairwise transition probabilities of pure states. A rival unitary model cannot reproduce them at different relative durations by adding arbitrarily many frequencies. With the full matrices, six readings suffice to recover even the Hamiltonian up to calibration under the visibility assumption below. With its eigenlines given, three suffice.

All three numbers are sufficient counts for exact inference. No claim of minimality for recovery is made. Each port needs a label so the observer knows which comparisons involve the same reading. The labels have no order. Estimating one comparison can require many preparations. **There is no uniform noise tolerance when elapsed times are unbounded**, even at a fixed, known generator and mean. See [the countertheorems](PRECISION.md).

## 1. The comparison theorem

Write $e(x)=\exp(2\pi i x)$, with frequencies in turns per time unit. Suppose we see
$$
 D_{ij}=\int_{\mathbb R} e\big(f(T_i-T_j)\big)\,d\mu(f)-b.
 \tag{1}
$$
Here $\mu$ is a finite positive measure. A constant $b$ is allowed, including an unknown one. The observer is given the array, with no $\mu,T,b$. For example, for $X_t=e^{itH} R e^{-itH}$ in finite dimension and $H$ diagonal in the proof,
$$
 \operatorname{tr}(X_{T_j}^\dagger X_{T_i})
 =\sum_{k,l}|R_{kl}|^2\, e\big((E_k-E_l)(T_i-T_j)/(2\pi)\big).
 \tag{2}
$$
This is the Hilbert–Schmidt overlap. For pure states it is the squared modulus of the ray overlap. For Hermitian states, subtract the common diagonal to get $-\|X_{T_i}-X_{T_j}\|_2^2/2$. Thus distances alone suffice in that norm. A mixed-state Uhlmann fidelity table need not have the asserted positive spectral representation. The theorem makes no substitution of such fidelities for (2).

Let $F=\{0\}\cup\operatorname{supp}\mu$ have finite size $D$. Suppose two members of $F$ are independent over the rationals. In (2) with $m$ distinct **positive** visible gaps, $D=2m+1$. The two signs are counted, and a common line at zero is included once.

**Theorem.** Fix such a true spectrum. For Lebesgue-almost every tuple of $n\ge 2D$ real dates, every account (1) fitting the same array, with dates $S$, its own constant and *any* finite positive measure $\nu$, satisfies for some $c\ne0$ and $v$
$$
 S_i=T_i/c+v,\qquad
 \{0\}\cup\operatorname{supp}\nu=cF,\qquad
 \nu(\{cf\})=\mu(\{f\})\quad(f\ne0).
 \tag{3}
$$
The competitor is quantified after the dates. It need not be generic or finite-dimensional. A continuous component is ruled out by the conclusion. A fixed common offset also identifies the missing mass at zero by the diagonal. For overlaps of a continuous unitary orbit, the positive measure representation is the usual spectral theorem, or the positive-definite-function theorem of [Bochner, with a proof in Theorem 2.9.8 here](https://www.math.ku.dk/bibliotek/arkivet/noter/fouan.pdf#page=109).

Formal endpoints are [`Comparison.spectroscopy`](ModularTime/Spectroscopy.lean) and [`Comparison.quantum`](ModularTime/Interference.lean). They include the arbitrary competing measure. The second proves (2) for arbitrary finite matrices written in energy coordinates, identifies the support exactly and applies the first. Diagonalization of the supplied Hamiltonian, the physical measurement of the overlaps and the general spectral theorem for an infinite-dimensional unitary group are interpretation steps outside this Lean statement.

### What the table tells us

For a frequency $f$ let $z_f=(e(fT_i))_i$. Form the space of complex tests
$$
 N=\left\{a:\ \sum_i a_i=0,\quad\sum_{i,j}a_i\bar a_j D_{ij}=0\right\}.
$$
The second expression on the zero-sum space equals
$$
 \int\left|\sum_i a_i e(fT_i)\right|^2\,d\mu(f).
$$
The integrand is nonnegative and continuous, so it vanishes on the entire support exactly when the integral is zero. Thus $N$ is a linear space. Its annihilator for the **bilinear** pairing $\sum a_i z_i$ is
$$
 W=\operatorname{span}_{\mathbb C}\{z_f:f\in F\}.
 \tag{4}
$$
The same proof applies to the rival, with its whole support, since all vectors live in $\mathbb C^n$. This is the reason extra frequencies cannot be hidden by cancellation. Signed or unconstrained kernels could lose this property. [Lean null tests](ModularTime/Panel.lean), [integration and support](ModularTime/FourierPanel.lean), [identifying the same span](ModularTime/Positive.lean)

### Why only the original phases have constant modulus

For $D$ distinct real frequencies $F_j$, for almost every $n\ge 2D$ dates, a combination
$$
 z(t)=\sum_{j=1}^{D}a_j e(F_jt)
$$
of constant modulus on those dates has at most one nonzero coefficient. All combinations are tested **simultaneously**. The zero combination case implies independence of the $D$ sampled vectors. Hence the unit-modulus vectors in (4) are exactly the original ones up to a common phase per vector. Repeated frequency differences and rational relations among some frequencies are allowed in this step. [Constant.lean](ModularTime/Constant.lean), [Lines.lean](ModularTime/Lines.lean)

Here is the proof in the slightly more general form also needed for full matrices. Let $M$ be Hermitian of size $D$ with all off-diagonal entries nonzero and let $A$ have distinct levels, in the same coordinates. Consider
$$
 f_{u,\lambda}(t)=u^\dagger e^{itA}M e^{-itA}u-\lambda .
$$
For the modulus result take $M$ all ones, $A_{jj}=2\pi F_j$, $u=\bar a$. If at least two coordinates of $u$ are nonzero, take the highest and lowest occupied levels. Their positive difference occurs just once among those coordinates. Its coefficient is nonzero. No cancellation among interior frequencies can remove it. More precisely, the derivatives of positive order cannot all vanish at one point. Apply the polynomial in $d/dt$ that vanishes at zero and every other imaginary frequency and is nonzero on this unique term. [Lean frequency isolation](ModularTime/Isolate.lean), [population derivatives](ModularTime/Population.lean)

Normalize one nonzero complex coordinate of $u$ to one, rescaling $\lambda$ too. The remaining parameters $p$ have $2D-1$ real coordinates, including $\lambda$. Cover all common roots $f_p(T_i)=0$ by their orders of vanishing $k_i+1$. There are countably many patterns. On any such stratum the map
$$
 (p,T)\longmapsto \left(p,\big(\partial_t^{k_i} f_p(T_i)\big)_i\right)
$$
has an invertible derivative, with nonzero diagonal lower-right block. Its image on the stratum lies in parameter space times $\{0\}$. Countably many local inverse charts, restricted to where the inverse is Lipschitz, bound the Hausdorff dimension by $2D-1$. Projection to the dates is Lipschitz too, so when $n\ge 2D$ the exceptional dates have zero Lebesgue measure. This handles multiple roots and the uncountable family of possible $u$. A null-set argument for each fixed vector alone would be insufficient. [Charts](ModularTime/Charts.lean), [Locations](ModularTime/Locations.lean), [Exceptional](ModularTime/Exceptional.lean), [projective coordinates](ModularTime/Survey.lean), [conclusion](ModularTime/EnergyLines.lean)

### From phases modulo one to real durations

Each rival phase vector must now equal a true one up to phase. Conversely all true vectors must occur because they are independent and the spans agree. Relative to any reference port $o$, the phase factors cancel. The observer has the rank-one table
$$
 P_{ri}=F_r(T_i-T_o)\pmod{\mathbb Z}
$$
up to a row relabeling. The date columns may be unordered. Take two rationally independent frequencies and two other dates. Denote the corresponding four actual products by $x,y,z,w$ in row-major order. For almost every choice of the three dates, $1,x,y,z,w$ are independent over $\mathbb Q$. In fact every nontrivial integer relation cuts out a proper affine hyperplane of dates. Countably many suffice. Adding any integers to the representatives preserves the test. [GenericLift.lean](ModularTime/GenericLift.lean)

Both the true and the rival real tables have rank at most one. Shifting these four entries by integers $i,j,k,l$ therefore gives
$$
 0=(x+i)(w+l)-(y+j)(z+k)-(xw-yz)
   =lx-ky-jz+iw+il-jk.
$$
All four shifts must vanish. Every other row is now fixed by its products in the first two columns, since an integer shift pair $(a,b)$ there must satisfy $ay=bx$. Every remaining column is fixed in the same way. This also rules out additional distinct rival frequencies mapping to the same sampled phase pattern. Factorization of the resulting nonzero real rank-one table gives the first two conclusions of (3). [Unwrap.lean](ModularTime/Unwrap.lean) and [Blind.lean](ModularTime/Blind.lean)

Finally choose a complex linear functional on $W$ that annihilates all but one frequency and takes value one there. For a nonzero line this is a zero-sum test, since the constant vector is present. Its quadratic score is exactly the mass of that line. Time translation contributes only a phase of modulus one, so the corresponding rival mass agrees. [Weights.lean](ModularTime/Weights.lean)

**Practical interpretation.** Equations (4) and the modulus condition are a reconstruction principle. One may find the unit-modulus lines in a subspace by polynomial equations and solve for whole cycles by enumerating integer shifts. Rational independence of exact real inputs is a mathematical guarantee. Testing it on rounded data or declaring a bounded search exhaustive without a prior limit is unjustified. See the [bounded test and the limits on recovery](PRECISION.md).

## 2. What changes if full matrices are available?

Suppose the matrices are expressed in a common laboratory basis, $H$ has $d$ distinct eigenvalues and every off-diagonal entry of the true seed in that energy basis is nonzero. Suppose two energy gaps relative to one level are rationally independent. Then for almost every $n\ge2d$ real dates **any same-dimensional competing Hamiltonian**, with an arbitrary seed, its own eigenbasis and its own dates, must satisfy
$$
 H'=cH+uI,\qquad S_i=T_i/c+v
$$
for real $c\ne0,u,v$. One matched matrix then fixes the rival seed by translation. The theorem also applies to a generic orbit of rank-one projectors. It compares operators in a specified common space. It ceases to be this problem if one can independently change the meaning of each operator at every port.

Indeed, the one-dimensional projections with constant observed population are exactly the energy eigenlines by the general population proof. Every vector of a rival eigenbasis gives such a constant, so it is the same basis up to permutation and phases. The ratios of corresponding nonzero entries now supply the products used above. [Competing.lean](ModularTime/Competing.lean) and [Snapshots.lean](ModularTime/Snapshots.lean)

With a known basis only **three generic readings** are needed, via the four-entry test alone. This applies, for example, if a specified nondegenerate mean has to commute with both generators. Two readings cannot suffice in general. Set their dates to zero and one and change one level by $2\pi k$, choosing the shift so the change is nonaffine. Neither matrix changes. When the generator itself is known and two visible frequencies are incommensurate, a single elapsed time is fixed exactly by its two phases, since they have no common nonzero period.

The measure quantifier bears emphasis. A fixed list of positive weights required to give a stationary mean constrains the times. One may not condition this almost-everywhere assertion on a null event. One can nevertheless embed any generic sublist in an exact stationary ensemble. For each distinct nonzero positive angular gap $\omega$, independently add either zero or $\pi/\omega$ with probability $1/2$. Each such bit kills the corresponding averaged phase and its conjugate. Apply this distribution of shifts to each original date. The zero shift retains all the desired readings. This construction changes the number of outcomes. Section 3 gives exact tests without a sampling distribution.

## 3. Cases where a genericity assumption can be dropped

For *known phase lines*, let $F$ be the list of frequencies and $T$ the list of elapsed times from a common origin. Write $\operatorname{rank}_{\mathbb Q}$ for the dimension of the rational span of a list of real numbers. If the two ranks are at least two and one is at least three, the real rank-one lift is unique. This includes highly structured exact stationary experiments. It is a sufficient test. The four-entry test can still work at ranks two and two.

To prove it suppose $G_i S_j - F_i T_j$ is integral for all $i,j$. For any two dates $a,b$, each $F_i (T_aS_b-T_bS_a)$ is an integer combination of $S_a,S_b$. If three $F_i$ are rationally independent, the common multiplier must be zero. Thus $S=kT$. The integer residuals for each row then force $kG_i=F_i$ by the independence of two elapsed times. Transpose for the other case. [Rank.lean](ModularTime/Rank.lean)

There is an additional deterministic result for full matrices with a simple spectrum, full visibility and three independent gaps relative to one level. **A set of true sampling times with one finite accumulation point suffices**, with no bounds on the rival times. Rival eigenlines have constant populations at these dates and hence everywhere by analyticity. The same determinant argument fixes proportional dates. Any remaining frequency discrepancy would have an exponential constant on a set with an accumulation point and so must vanish. [Cluster.lean](ModularTime/Cluster.lean), [Recurrence.lean](ModularTime/Recurrence.lean)

At rational ranks two and two there is a useful exact reduction for finite lists. Choose integer bases $f_1,f_2$ and $t_1,t_2$ for the additive groups generated by the two lists. Integer combinations of rows and columns preserve the congruences. A rational relation in one list must also hold for its rival, since otherwise all entries in the opposite rival list would be commensurate. If the rival elapsed times, for example, were commensurate, there would be an integer combination annihilating them but not the true elapsed times. This would put the whole true frequency list times one nonzero scalar in the integers, contrary to its rank. The transpose argument excludes commensurate rival frequencies. Thus the problem reduces to the $2\times2$ outer product $P=ft^\top$. A different lift exists precisely when some nonzero integer matrix $Z$ satisfies $\det(P+Z)=0$. In that case $Z$ has rank two, since a rank-one difference of two rank-one matrices forces a shared row or column direction and that direction cannot be integral here. Factor $P+Z$ and extend by the integer coordinate maps. This last reduction is a written argument. It is a criterion, not a bounded decision procedure.

## 4. How sharp is the count?

The $2D$ threshold is sharp **for excluding a single extra constant-population direction in general for $D\ge3$**. At $2D-1$ dates there is an open set of examples where the exclusion fails. The argument here is on paper. Whether an entire competing orthonormal basis or an entire positive measure can fit at that count is a stronger question.

Take the all-ones seed and angular frequencies $0,1,3$. For a vector of coefficients $(1,b,c)$ consider
$$
 |1+b e^{it}+c e^{3it}|^2-\lambda,\qquad
 b=1/4,\quad c=1,\quad \lambda=1+b^2+c^2 .
$$
At these real coefficients the expression is $2(b\cos t+bc\cos 2t+c\cos 3t)$. Its signs at $0,\pi/3,2\pi/3,\pi$ alternate. It is cubic in $\cos t$ so has three distinct interior roots on the positive half-circle. Include the negatives, giving six dates.

The derivative in the five real parameters $(\operatorname{Re} b,\operatorname{Re} c,\lambda,\operatorname{Im} b,\operatorname{Im} c)$ at these six dates has rank five.

* The three even columns have rank three. An even variation vanishing at the roots would be proportional to the original cubic. The vectors $(b,bc,c),(1,c,0),(0,b,1)$ are independent since $bc\ne0$. This forces both coefficient variations to vanish, hence the constant one as well.
* The odd columns are proportional to $\sin t-c\sin 2t$ and $b\sin 2t+\sin 3t$. Dividing by $\sin t$ gives independent polynomials of degree at most two, independent also on three distinct values of $\cos t$. The even and odd parts separate on opposite pairs.

Select five independent rows. To extend to $D>3$, append $D-3$ levels with fractional parts distinct from zero and with **all** their signed fractional parts distinct modulo one. Set their coefficients to zero. Append $2(D-3)$ dates $t_0+2\pi j$, $1\le j\le2(D-3)$, for any retained date $t_0$. Subtract the $t_0$ row in each of these new rows. The original five columns disappear in the new rows. The new square block is nonsingular by the Vandermonde determinant on the new signed phases and one. Indeed, the real and imaginary columns are invertible combinations of conjugate phase powers since the original amplitude at $t_0$ has squared modulus $\lambda>0$. Subtracting the initial row removes exactly the column for the node one.

The implicit function theorem now continues this extra direction under small perturbations of **all** the dates and frequencies. In particular one may first perturb the frequencies to give an irrational ratio, then keep those frequencies fixed on an open set of dates. Dividing the seed by $D$ gives a pure density matrix, with the constant rescaled accordingly.

## 5. Why a list of gaps is not a list of energy levels

The following is an application of a known counterexample to recovering points from distances. Take
$$
 A=(0,1,r-2,2r-2,2r,3r-1),\qquad
 B=(0,1,2+r,2r-1,2r+1,3r-1)
$$
with $r=6+\sqrt2/100$. The fifteen positive gaps in either list coincide as a multiset. They are distinct already at $r=6$ and remain distinct here. The two lists have the same diameter and the same minimum, yet are neither equal nor mutual reflections. Give each level amplitude $1/\sqrt6$. Every overlap (2) agrees at **all** times with the same dates. Two independent gaps and complete visibility therefore permit recovery of relative durations while still leaving the energy list ambiguous. This uses the Bloom and Bekir–Golomb family as given in [Ranieri et al., section III, p. 6](https://arxiv.org/pdf/1308.3058#page=6). It is a restriction on the inverse problem, not a new family of distance coincidences.

## 6. Which parts of this problem have been studied?

* **Dynamics from measurements.** [Zhang and Sarovar](https://arxiv.org/abs/1401.5780) recover Hamiltonian parameters from observable time traces. [Stanhope, Rubin and Swigon](https://epubs.siam.org/doi/10.1137/130937913) study which systems a single trajectory identifies. [Li, Zou and Hsieh](https://arxiv.org/pdf/1912.09492#page=3) exploit conservation under a quench and locality. [Zhan et al.](https://arxiv.org/abs/2309.00774) study conserved quantities of unknown dynamics. Our invariant in section 2 is constant population on every vector of a competitor's eigenbasis, with no locality constraint. The [BlinDNO preprint](https://arxiv.org/abs/2511.12316) already asks for recovery from snapshots without time labels. Its inference uses a distribution of observations and learned models. Here equality of the finite data must exclude **every** rival outside the calibration freedom.
* **Orbit dimension.** [Merkel et al.](https://arxiv.org/pdf/0912.2101#page=3) derive the $d^2-d+1$ bound on the span generated by repeated unitary conjugation and conditions for equality. That frequency count and the loss of diagonal information are established facts. The new question uses the constant-modulus vectors *inside* a data-determined span with unknown dates.
* **Unknown sampling locations.** [Elhami et al.](https://infoscience.epfl.ch/entities/publication/b57846fd-0ed1-42c3-bf88-c604700f5bbc) study constraints which make unknown locations identifiable. [Kumar](https://arxiv.org/abs/1303.1285) analyzes what the sample distribution can and cannot determine. Here the observations include the comparisons of *each pair*, which supply positive quadratic tests that a collection of scalar values would lack.
* **Unknown sensors and sources.** There is a mathematical relation to [array shape calibration](https://www.sciencedirect.com/science/article/pii/0165168491900139), [self-calibration of acoustic arrays](https://ieeexplore.ieee.org/document/9918024/) and [off-grid spectral estimation with unknown calibration](https://arxiv.org/abs/1707.03378). The specific inverse problem here has unconstrained real sensor coordinates and signed scalar frequencies appearing as their products modulo one. All that fixes the scale is a calibration outside the data.
* **Constant-modulus separation.** [Van der Veen and Paulraj](https://ieeexplore.ieee.org/abstract/document/502327) already extract constant-modulus sources from mixtures. [Leshem, Petrochilos and van der Veen](https://sps.ewi.tudelft.nl/pubs/leshem02sam.pdf#page=4) prove a finite-sample result by linearization. [Yao and Giannakis](https://ieeexplore.ieee.org/abstract/document/1408180) address local and global identifiability. The genericity here is **only in the dates**. A fixed list of frequencies puts each column of sources on a one-real-parameter curve, including conjugate pairs and the constant. Products of sources can coincide identically. A proof assuming separate continuous phases or full linearized product rank would not justify the claim. The root-stratum argument handles this restricted family directly. I have not excluded every possible equivalent theorem in this literature.

The candidate contribution is the combination of that restricted-family theorem, identification by positive tests against an unrestricted rival measure, and the integer-lift argument. For the physical interpretation it matters equally that the data cannot select an orientation, a unit, a microscopic energy spectrum, or stable relative durations without further assumptions.

