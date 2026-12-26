# Can the measurement select the dimension of a clock?

Research note for review · Finite systems unless a continuous readout is specified

**A conditional family of transformations can acquire a single cyclic coordinate when we choose how to read a clock.** On the same state, another reader gives two independent binary coordinates. No single pre-existing list of local probe states can reproduce both perfect experiments. We then show why this is insufficient evidence for elapsed time. The entire experiment has an exact stationary realization with two pairwise constraints, and the two readers cannot both be accurate in the original stationary sector.

## 1. What would count as time here?

We test three increasingly demanding properties.

1. **An evolution law on arbitrary inputs.** A reader returns a label. Conditioning on it gives a specified reversible map on every probe input, even with an untouched reference. The probability of the label must not depend on that input. A single snapshot of the right shape would be a weaker test.
2. **A shared parameter.** Infer the set of transformations without dates, then test whether composition of these maps closes into a single cycle. For a continuous compact family, infer how many independent phase coordinates its image has. These tests concern composition as an algebraic fact. They presume no sequence of actual operations.
3. **Physical succession.** Identify an internally executable transition, an orientation and an interval standard that survive changes of calibrated reader. Show an independently observable difference from a static model. Neither of the preceding properties provides this.

Only item 2 in its conditional sense changes in the positive examples. Nothing singles out seconds, the beginning of a sequence, the occurrence of a choice or a passage between two readings. The tests are deliberately stronger than sorting snapshots, and weaker than deriving spacetime.

## 2. One physical law

Take two labelled probe qubits $S_1,S_2$ and two matching clock qubits $C_1,C_2$. Put an energy penalty on disagreement within each pair,

$$H=\sum_{\ell=1}^2 (I-Z_{C_\ell}Z_{S_\ell})/2.$$

The entire zero eigenspace is the image of the isometry

$$W|a,b\rangle=|a,b\rangle_C |a,b\rangle_S,\qquad a,b\in\{0,1\}.$$

This is a coordinate system on a subspace. There is no waiting for a copying operation and no initially blank register. The perfect pairing is a genuine resource. The vectors $W\phi$ include all superpositions. The analysis treats arbitrary inputs as a calibration promise. The law alone does not let a resident choose $\phi$.

Let $q(z)=(|0\rangle+z|1\rangle)/\sqrt2$ for $|z|=1$ and $w(z_1,z_2)=q(z_1)\otimes q(z_2)$. Projecting the clock onto $\overline w$ yields the unnormalized material amplitude

$$
(\langle\overline w|\otimes I) W\phi
=\tfrac12 U(z_1,z_2)\phi,\quad
U(z_1,z_2)=\mathrm{diag}(1,z_1)\otimes\mathrm{diag}(1,z_2).
$$

The same identity holds tensored with an arbitrary reference. In any orthonormal basis of four such kets the outcomes each weigh $1/4$. Averaging over all answers produces complete dephasing of the material in the original bit basis, identically for every reader. This is the same material marginal already present in $W\phi$.

### Three ways of reading the clock

The entries below are the unordered exponents $(p,q)$ of $(i^p,i^q)$. Composition adds the exponents modulo four. Each row specifies an orthonormal basis of product vectors. Two vectors with an opposite phase in either factor are orthogonal. In A, for instance, equal parity of the first exponent distinguishes the vectors by the first factor, and opposite parity by the second.

| Reader | Exponent pairs | Orders of its four transformations |
|---|---|---|
| A | $(0,0),(1,2),(2,0),(3,2)$ | 1, 4, 2, 4 |
| B | $(0,0),(2,1),(0,2),(2,3)$ | 1, 4, 2, 4 |
| G | $(0,0),(2,0),(0,2),(2,2)$ | 1, 2, 2, 2 |

A and B each give a cyclic group of order four. In A the second probe repeats after two algebraic steps while the first needs four. B reverses their roles. The probes are physically identified throughout. G gives the four-element group of two independent bits. Every nonidentity element squares to identity. Relabelling the clock symbols cannot turn G into A. A change of time origin preserves these conclusions because each row is a group and the set of relative transformations is unchanged. A cyclic set identifies a generator only up to reversal in this example. No orientation is selected.

**Even irregular exact sampling cannot put all of G on one ordinary time-independent unitary orbit of channels.** The image of a one-parameter group in projective unitaries is algebraically a quotient of the real line by a closed subgroup. The possibilities are a line, a circle or a point. Each has at most one element of order two. G has three. This conclusion is exact. Two irrationally related rotation rates can approximate every point of the phase torus given unbounded sampling freedom. A finite-error claim about such fits needs bounds on generator and sampling. A driven system is also outside this test.

**Where the clock structure entered.** The projectors contain the relative phases. A uses a different first-qubit basis according to the second qubit's sign. This is an engineered joint measurement, which can be specified as a set of effects without assuming a sequence for implementing it. The correspondence between logical input and physical output basis is another calibration. The calculation identifies what the reader selects. It does not derive why nature supplies that reader.

## 3. The choice cannot always be a passive lookup

Use a maximally entangled logical input with an untouched reference $R$ of dimension four. This is the standard state representation of a channel. On the paired subspace spanned by $|a,b\rangle_R|a,b\rangle_S$, the normalized conditional vector is precisely $w$ in the four-dimensional coordinates. The unconditioned state is $I/4$ there. All target states can therefore be checked without presuming which label is earlier. The entangled probe is an explicit testing resource.

For reader $x$ with target projectors $T_{xj}$ define

$$F_x=\sum_j\operatorname{tr}(T_{xj}\sigma_{xj}),$$

where $\sigma_{xj}$ is the actual conditional state **times** the outcome probability. Every trial counts. These are overlaps with trusted joint probe tests, not ordinary percentages of correctly ordered events. The target score is one.

**Null hypothesis.** A single setting-independent source supplies positive subnormalized probe states $\tau_\lambda$ summing to $I/4$. A reader setting only changes which label is reported for each $\lambda$. Allow arbitrary randomness, arbitrarily many alternatives, and contextual relabelling. Sampling both response functions with private randomness lets us replace $\lambda$ by the pair of hypothetical answers. Equivalently, all reported states arise by summing rows or columns of a common positive array. Two separately accessible archives of the two answers on disjoint systems would give such an array by measuring them together. The null assumes no action on the probes, no hidden dependence on the setting and one fixed set of trusted probe observables. It is narrower than all stationary quantum models.

### Exact tradeoff for A and G

Using $r_+=\max(r,0)$, the upper frontier is

$$
\boxed{(4F_A-3)_+^2+(4F_G-3)_+^2\le1.}
$$

In particular $(F_A+F_G)/2\le(6+\sqrt2)/8=0.9267766953\ldots$, and $F_A=1$ forces $F_G\le 3/4$. A perfect archived answer for one reading can exclude a perfect archival answer for the other.

**Proof.** Split the paired probe coordinates by the second factor's $X$ sign, of weight $1/2$ each. All tests are block diagonal. In the positive block A and G ask the same first-factor $X$ question, so each score receives at most $1/2$. In the negative block A asks about $Y$ and G about $X$. For each normalized hidden qubit in that block, even knowing its state, the best two rewards are at most $(1+|y|)/2,(1+|x|)/2$ for its Bloch coordinates. Choosing an answer from the wrong block scores zero. The absolute coordinate pairs lie in the Euclidean unit disk, as does their weighted mean. This proves the bound. For a nonideal common marginal with negative-block weight $p>0$ on the paired support, replace $4F-3$ by $1-2(1-F)/p$. A claimed excess using the ideal number requires checking that marginal.

**Attainment.** In the common block use the two eigenstates with the right answers at weights $1/4$. In the negative block use four states with first-factor Bloch coordinates $(\pm y,\pm x,0)$ at weights $1/8$ for any $x,y\ge0$, $x^2+y^2\le1$. Report each sign in the corresponding basis. This gives $F_A=(3+x)/4,F_G=(3+y)/4$. The problem in the second block is the familiar perpendicular-qubit compatibility problem. See [Busch and Heinosaari](https://arxiv.org/abs/0706.1415), [Piani on channel steering](https://arxiv.org/abs/1411.0397) and [Uola et al. on the state and channel formulations](https://arxiv.org/abs/1707.09237).

A score above the frontier rules out a common archive in this sense. A fixed quantum source with incompatible measurements reaches $(1,1)$ exactly. With a single reader alone its four conditional states and probabilities always furnish an archive for its one table.

## 4. No common step, even allowing any deterministic update

Use A and B and keep the probe coordinates fixed. A nonzero displacement $a$ acts by $(a,2a)$ and B's displacement $b$ acts by $(2b,b)$ modulo four. These coincide only for zero displacements. Both tables contain the same identity reference ray. A single map of that ray cannot implement both shifts. This reasoning does not assume a linear map.

There is a robust version for primitive steps. Take either primitive direction in each table. The two requested destinations from the identity have squared overlap $1/4$, so their trace distance is $\sqrt3/2$. Every common update has worst trace distance error at least $\sqrt3/4=0.4330127\ldots$. This bound is exact. Use a fair mixture of the two step conjugations. The distance between the two ideal outputs is the same on every tested ray because the transformations commute. The midpoint is at half distance from each. The score is a worst-case trace distance on this specific set of test states. It is not a time in seconds.

If actual initial reference rays differ in trace distance by $\delta$ and the two measured destinations are separated by $d$, a common quantum channel with errors $e_A,e_B$ requires $e_A+e_B\ge d-\delta$ by contraction. This version allows calibration errors. It excludes a common step on the specified probes only. A larger state can carry a context register, and different step durations under more general hypotheses need separate tests.

## 5. A continuum and a classification

For $n$ pairs use the same equality law and let $d=2^n$. Choose $n$ integer vectors $k_\ell\in\mathbb Z^r$. Let $m_a=\sum_\ell a_\ell k_\ell$ for bit strings $a$. On a torus of angles with normalized uniform measure use the clock effect density $|v_\theta\rangle\langle v_\theta|$ with entries $(v_\theta)_a=e^{-i m_a\cdot\theta}$.

**Criterion.** This is a complete measurement exactly when the $2^n$ subset sums $m_a$ are distinct. Indeed the matrix integral has entry one for equal sums and zero otherwise. When complete, every outcome density is one on every logical input. The conditional maps are products of qubit phase rotations with phases $k_\ell\cdot\theta$. Their image has real dimension equal to the rank of the matrix with rows $k_\ell$ by its derivative at the identity. Zero and single-bit basis vectors anchor the phases up to scalar. The full image is compact. This dimension is intrinsic to the closed group of maps once the interpretation of the probe inputs is fixed.

Every dimension from one through $n$ occurs. Assign bits to $r$ nonempty groups, using successive powers of two along the axis of each group. Binary expansion gives the distinct sums. Already at $n=2$ the choices $(1,2)$ and $(1,3)$ produce the different closed curves $(z,z^2)$ and $(z,z^3)$ with the **same first probe coordinate**. They meet only at the identity. Two separate axes give the full product circle. Equal rates $(1,1)$ fail completeness because two sums collide. The apparatus genuinely changes the dimension of the conditional family while its unconditioned channel is fixed.

**A restriction that changes the conclusion.** If the reader is required to be covariant under the same independently calibrated shift representation on the clock, these examples cannot all count as readings of that one shift. With the above full-support flat seed, the effect at the identity has every entry one. Covariance under fixed diagonal clock translations fixes the relative characters from each matrix entry. Different full-support seeds may change constant phases, but the phase increments remain fixed. More generally if $W$ intertwines a physical clock translation with a fixed opposite probe translation and every reader is covariant for it, shifting the effect shifts its conditional state by that probe translation. The rule follows by conjugating the joint state and tracing over the clock. This is a symmetry assumption with operational content, not a derivation of a preferred shift. Compare [Höhn, Smith and Lock](https://arxiv.org/abs/2007.00580) and [the clock ambiguity debate](https://arxiv.org/abs/2604.21805).

**Why the original law cannot orient this selection.** Simultaneously flipping bit $\ell$ of the clock and its partner preserves $H$ and the encoding up to the corresponding logical flip. On the phase coordinates it reverses just that coordinate, modulo global phase. A line with two or more nonzero components cannot be invariant under every such reflection. No prescription equivariant under the supplied symmetries can select a unique shared line through those components. A chosen apparatus breaks this symmetry. This rules out a unique law-selected collective line in the example only.

[The physical cost and the general stationary alternative](Sector.md) · [Finite checks](check_clock.py) · [Lean reductions](Clock.lean)
