# Can the observer detect collapse without sacrificing the record?

**The answer depends on which alternatives collapse separates.** A change in the black hole's mass can hide all interference between emission and no emission. There can still be interference between an exterior packet and energy stored in the detector. The exterior can test that second kind of interference. If it must also reproduce a perfectly readable record distinguishing the tested alternatives without error, the interference test has zero power.

We give an exact tradeoff between these two tasks. We also ask which conclusions survive uncertainty about the inaccessible interior. A verified small bound on hidden degrees of freedom can make collapse and a coherent description distinguishable from exterior data alone. Without such a restriction an exterior loss of interference is ambiguous.

Everything below compares states or joint measurement statistics. No clock values are supplied. No memory symbol means empty. We do not assume a fresh copy of a memory, an initial observer state, a direction of information transfer, or an order in which any alternatives occur.

## 1. The physical question

Consider a fixed total energy with three orthogonal configurations. The energy differences here describe a single excitation. The labels identify subspaces, which may be highly degenerate.

| Label | Black hole energy | Extra exterior packet energy | Extra detector energy |
|---|---:|---:|---:|
| A | $E$ | 0 | 0 |
| B | $E-\epsilon$ | $\epsilon$ | 0 |
| C | $E-\epsilon$ | 0 | $\epsilon$ |

The zero entries are differences relative to the same reference energy. An observer memory inside any row can have arbitrary contents, entropy and correlations. One may include additional conserved charges by matching them across the rows. This is a finite model of energies and information access. It does not derive the Hawking spectrum or the factorization of quantum gravity into an interior and exterior.

Use a direct sum of tensor products of hidden and accessible degrees of freedom at fixed energy. In A the hidden hole belongs to a different energy subspace from the hole in B or C. In B and C the accessible packet and detector can be compared coherently at the same **total** exterior energy. We grant every joint measurement within that equal-energy subspace. Access to separate devices limited to their own energy-diagonal tests could do less.

Write $\rho$ for a candidate global state with no physical collapse imposed. Its exterior state necessarily takes the form

$$
\sigma=\operatorname{tr}_{\rm hidden}\rho
=\sigma_A\ \oplus\
\begin{pmatrix}P&X\\X^\dagger&Q\end{pmatrix},
\qquad
p=\operatorname{tr}P,\quad q=\operatorname{tr}Q,\quad s=p+q.
\tag{1}
$$

The diagonal blocks are positive and need not be normalized. Orthogonal hidden energy sectors kill the A–B and A–C blocks in the partial trace. For a superposition of sharp energy alternatives this is true even if none of the three labels has been measured. In particular, replacing $\rho$ by its nonselective projective collapse across the split A versus {B,C} gives **exactly the same exterior state**. The hole already carries a perfect distinguishing label.

For the split B versus C, a nonselective projective collapse removes $X$. Denote the resulting exterior state by $\bar\sigma$. This models a physically definite result drawn with the Born probabilities, with the chosen alternative unspecified in the statistical comparison. Conditioning on a particular result and comparing like conditional tests gives the same conditional block as in the coherent description. An individual selected C outcome cannot be used as though it were an unconditional test of collapse. If collapse is postulated only for a different observer-memory projector, the corresponding blocks must be computed for that projector. A click that does not distinguish B from C cannot be assumed to dephase B versus C.

Two hypotheses are compared: an explicitly specified coherent model and its dephased counterpart in the same bare energy shell. A stronger constraint with a unique coherent ground state need not admit both states. These calculations do not supply a dynamical collapse law, a trigger or an instant of collapse.

## 2. How much interference can reach the exterior?

For equal prior probabilities the best one-sample success probability for distinguishing $\sigma$ from $\bar\sigma$ is $(1+c)/2$, where

$$
c=\tfrac12\|\sigma-\bar\sigma\|_1=\|X\|_1\le\sqrt{pq}.
\tag{2}
$$

The norm $\|\cdot\|_1$ is the sum of singular values. The difference has eigenvalues equal to the positive and negative singular values of $X$, with any remaining eigenvalues zero. Taking the positive spectral subspace gives the greatest probability difference. The bound follows by factoring $X=\sqrt P\,K\sqrt Q$ with $\|K\|_{\rm op}\le1$ by positivity, then using the matrix Cauchy–Schwarz inequality. The optimal test can act entirely in the common exterior energy sector. No comparison of different total energies or external phase reference is needed, although the relative phase convention in $X$ and coherent access to the apparatus must be available.

A useful equivalent form makes the observer's restricted access explicit. Purify the source using an additional inaccessible system if necessary. Regard the two normalized B and C branch vectors as coefficient matrices $U,V$ with rows indexed by exterior states and columns by hidden states. Then $X=\sqrt{pq}\,UV^\dagger$. The polar decompositions of $U,V$ imply

$$
c=\sqrt{pq}\,\|\sqrt{U^\dagger U}\sqrt{V^\dagger V}\|_1.
\tag{3}
$$

The last factor is the root fidelity, a measure of the overlap of the two hidden conditional states. Transposing both hidden matrices to the usual partial-trace convention leaves the value unchanged. A perfect hidden copy of the B/C distinction kills the signal. Identical hidden states in a pure global model maximize it. An unread copy of a record counts as hidden if the allowed laboratory cannot touch it. This extends the hidden-copy question from the [earlier clock selection study](../../clock-emergence/selection/README.md) to an explicit split of the black hole and detector.

There is no requirement that the available memory be pure. For example, on the two sectors tensored with any density matrix $R$, take $P=pU_0 R U_0^\dagger$, $Q=qU_1 R U_1^\dagger$, $X=\sqrt{pq}U_0 R U_1^\dagger$ with arbitrary unitaries $U_0,U_1$. Then $c=\sqrt{pq}$ even when $R$ is maximally mixed. This is a static family of joint states. It makes no assertion that a lab can create them.

## 3. How much of the record must the test risk?

The exterior must give two answers jointly. One sign distinguishes the coherent and collapsed predictions. A separate label says B or C. On calibration states supported on just one branch, the second answer should reproduce that branch. For a physical memory that perfectly displays the branch, a device leaving it intact would permit this joint test simply by including a read of the undisturbed memory. Thus a necessary restriction on retaining a record is obtained without positing a temporal measurement protocol.

Let $E_{\pm,t}$ be the four positive effects with $t$ equal to B or C and sum identity on the B/C sector. They can be any joint measurement. Calibration error is

$$
\delta=\operatorname{tr}(P E_{*,C}^{BB})+
        \operatorname{tr}(Q E_{*,B}^{CC}),
\qquad E_{*,t}=E_{+,t}+E_{-,t}.
$$

Superscripts indicate the compressed blocks. The A sector can always be distinguished separately. It contributes no signal or error. All probabilities here are per total trial, including A. We call $\delta$ the record error. The test requires preservation of the **symbol**, not of the full microscopic memory state. It does not posit a definite hidden value on an interfering branch. Measurement error is scored on separate sharp-sector calibrations. If there is no reliable B/C memory in the first place, this remains a test of joint distinguishability.

Let $D_d$ be the greatest probability difference for the sign result between $\sigma$ and $\bar\sigma$ with $\delta\le d$. The mathematical task is simultaneous. No observer must operate a clock or implement a timed sequence. We grant all positive effects for the upper bound. An attainment example specifies allowed effects rather than deriving an observer's power to deploy them.

### Exact formula for arbitrary exterior states

For $0\le L\le I_B$ and $0\le M\le I_C$ with $\operatorname{tr}(PL)+\operatorname{tr}(QM)\le d$,

$$
\boxed{
D_d=\max_{L,M}
\left(\|\sqrt{I-L}\,X\sqrt M\|_1+
\|\sqrt L\,X\sqrt{I-M}\|_1\right).
}
\tag{4}
$$

To prove this, change the sign convention if necessary to make the difference positive. Average the four effects with their conjugates by $Z=I_B\oplus(-I_C)$, swapping the signs on the conjugated copy. This preserves error and signal. Then

$$
2E_{+,B}=\begin{pmatrix}I-L&Y\\Y^\dagger&M\end{pmatrix},
\quad
2E_{+,C}=\begin{pmatrix}L&W\\W^\dagger&I-M\end{pmatrix},
\qquad E_{-,t}=ZE_{+,t}Z.
$$

Positivity is equivalent to $Y=\sqrt{I-L}\,K\sqrt M$, $W=\sqrt L\,K'\sqrt{I-M}$ with independent contractions $K,K'$. This factorization follows by restricting to the supports of the diagonal blocks, rescaling to identity there, and using the Schur complement. Positivity forces zero matrix elements on their kernels. The sign difference is $\operatorname{Re}\operatorname{tr}X^\dagger(Y+W)$. Maximizing separately over the contractions gives (4) by the polar decomposition. Completeness follows by adding both signs.

### Sharp bounds from three numbers

For $d\ge0$ write

$$
H(p,q,d)=
\begin{cases}
d(s-d)& d\le\min(p,q),\\
pq& d>\min(p,q).
\end{cases}
$$

For $pq>0$ the complete range between the two extreme curves satisfies

$$
\boxed{\quad
\frac{c}{\sqrt{pq}}\sqrt{H(p,q,d)}\ \le\ D_d\ \le\
\min\{c,\sqrt{H(p,q,d)}\}.
\quad}
\tag{5}
$$

Both curves are attainable for every permitted triple $p,q,c$, each by a fixed state for **all** $d$, when the hidden and exposed dimensions can be chosen. If $pq=0$ all signals vanish. Exact record recovery forces $D_0=0$. A chance to detect collapse while perfectly retaining a calibrated, discriminating record is excluded, even if no interior information about the B/C split is hidden.

**Upper bound.** Put $u=\operatorname{tr}(PL)$, $v=\operatorname{tr}(QM)$. Factor $X$ as in (2) and apply Cauchy–Schwarz to each term of (4). This bounds the sum by

$$
g=\sqrt{(p-u)v}+\sqrt{u(q-v)},\qquad
0\le u\le p,\quad 0\le v\le q,\quad u+v\le d.
$$

There are two exact identities,

$$
\begin{aligned}
(u+v)(s-u-v)-g^2&=(\sqrt{(p-u)u}-\sqrt{(q-v)v})^2,\\
pq-g^2&=(\sqrt{(p-u)(q-v)}-\sqrt{uv})^2.
\end{aligned}
$$

The first bound increases with $u+v$ up to $s/2$. For $0\le d<\min(p,q)$ set $u=d(q-d)/(s-2d)$ and $v=d(p-d)/(s-2d)$. These are feasible and the first squared residual vanishes. For $d\ge\min(p,q)$ sacrifice the smaller branch completely, setting its full mass as error and the other error to zero. This also handles the balancing endpoint. Thus $\max g^2=H$. The unrestricted limit (2) supplies $D_d\le c$.

**Lower bound and its attainment.** In (4) choose $L=(u/p)I_B$, $M=(v/q)I_C$ to obtain $c\,g/\sqrt{pq}$. The best scalar choice proves the bound. A two-dimensional state with diagonal entries $p,q$ and off-diagonal entry $c$ permits only those scalar choices, attaining the lower curve. Arbitrary unused memory may be tensored on. Independent auxiliary states cannot improve the optimum because the effects can be compressed against that common state.

**Attaining the upper curve.** Set $e=(s-\sqrt{s^2-4c^2})/2$. Then $0\le e\le\min(p,q)$ and $e(s-e)=c^2$. Take a visible two-valued flag, with one value carrying the pure two-sector block of masses $e,s-e$ and the other the pure block of masses $s-e,e$. In either block the off-diagonal is $c$. Weight them by $t,1-t$ so $te+(1-t)(s-e)=p$. This is possible since $e\le p\le s-e$. Such a flag is a pre-existing correlation in the static description. It is not a prepared blank. Measure separately on each flag using the pure scalar optimum at budget $d$, with the two errors weighted by $t,1-t$. This gives squared signal $H(e,s-e,d)=\min(c^2,H(p,q,d))$ at total error at most $d$.

**Intermediate signals and noisy certificates.** At fixed $p,q,c,d$ every value between the two envelopes occurs if visible flags are allowed. Direct-sum the two extremal states with weights $1-w,w$. This preserves the three parameters. For $d>0$ the optimum varies continuously in $w$. The upper limit follows by compactness of the four effects. For the lower limit, mix an optimizer with an arbitrarily small fraction of the zero-signal error-free sector measurement to make the error budget strict, then use continuity of the fixed measurement's statistics. At $d=0$ both envelopes already vanish. This argument fills the interval at a single specified budget and does not prescribe an arbitrary entire curve.

Inverting (5), an observed probability difference $z$ requires at least
$$
d\ge\frac{s-\sqrt{s^2-4z^2}}{2}.
$$
If each measured sign probability has error at most $a$, use $z=\max(0,|z_{\rm measured}|-2a)$. If $2z>s$, the assumed pair of calibrated models is inconsistent. The comparison supposes access to model predictions or calibration ensembles, as opposed to a unique unrepeatable observation.

### How much error buys all the signal?

For equal-size sectors and invertible $X$, let $X=U|X|$. The smallest budget attaining $D_d=c$ is

$$
\boxed{d_*=\tfrac12\left(s-\|P-UQU^\dagger\|_1\right).}
\tag{6}
$$

Indeed the unrestricted sign test is unique on this support. It is the positive spectral projector of $\sigma-\bar\sigma$, with off-diagonal block $U/2$ and diagonal blocks $I/2$. Any jointly measurable record effect must commute with this sharp projector because its four refinements act within the two orthogonal sign spaces. Symmetrization above therefore gives a B-report effect of the form $T\oplus U^\dagger T U$ with $0\le T\le I$. Conversely every such effect commutes and is compatible by multiplication. Its error is $p-\operatorname{tr}T(P-UQU^\dagger)$. Taking $T$ to be the positive spectral projection gives (6). Formula (4) remains valid without invertibility.

**Example.** Let $p=q=1/2$ and $c=3/10$. The best unrestricted decision succeeds with probability $65\%$ for equal priors. In a two-dimensional realization, the smallest error that allows this success is $1/2$. In the flagged state take $P=\mathrm{diag}(1,9)/20$, $Q=\mathrm{diag}(9,1)/20$, $X=3I/20$. Formula (6) gives $1/10$. At that same $1/10$ budget the two-dimensional realization has signal $9/50$ and success probability $59\%$. Thus the apparent detection probabilities and unrestricted interference alone cannot determine how much of the record an observer must risk.


## 4. Can exterior data force a collapse interpretation?

A positive interference signal excludes the particular completely dephased description of the same specified blocks. A null signal is usually ambiguous. It could also come from a perfect hidden distinction, a mixture of unknown phases, or a test restricted to the record basis. One can quantify exactly how much hidden space is necessary for the first two explanations together in this model.

Fix the B/C shell. Count every inaccessible degree of freedom sharing that energy balance, and let its Hilbert-space dimension be $h$. Assume the candidate global state without collapse has rank at most $r$ in that shell. This rank describes allowed source mixedness. It is **not** a postulate that the observer is pure. Mixed memory and arbitrary correlations are allowed. The combined hidden capacity for a purification is $m=hr$. No other constraint is imposed on states in the shell.

**Completion test.** For $S=\left(\begin{smallmatrix}P&X\\ X^\dagger&Q\end{smallmatrix}\right)$ positive:

- A no-collapse description exists exactly when $\operatorname{rank}S\le m$.
- A completely dephased description **from a source satisfying the same bound** exists exactly when $X=0$ and $\max(\operatorname{rank}P,\operatorname{rank}Q)\le m$.
- A block-diagonal observation thus requires $\operatorname{rank}P+\operatorname{rank}Q$ hidden dimensions in a purification without collapse. With dephasing, just the larger of the two ranks suffices before dephasing.

**Proof.** Purify a rank-$r$ source using $r$ dimensions in addition to the hidden factor. This gives a coefficient matrix with $m$ columns. Its exterior product with its adjoint has rank at most $m$. Conversely every such exterior matrix has a factorization with $m$ columns, with zeros added if needed. Identify those columns with the physical hidden and purifying factors, and trace out the purifying part to recover an admissible global state. For the dephased hypothesis, factor $P$ and $Q$ separately using the same $m$ columns, stack the two matrices and remove just the off-diagonal blocks. This proves both directions.

If $\operatorname{rank}P+\operatorname{rank}Q>m$ but each individual rank fits, the necessarily coherent source has an exterior trace of the superposition which dephasing can remove. One should not infer fundamental collapse without the independently justified dimension and rank bounds. Enlarging an unobserved environment or admitting a more mixed source can remove the distinction. In particular this calculation provides no argument that the microscopic state space of a real supermassive hole is small.

**Robustness.** Holding the total shell mass $s$ fixed, the trace distance to the nearest exterior state of rank at most $m\ge1$ is the sum of eigenvalues of $S$ below its largest $m$ entries, counting multiplicities. Any proposed support of dimension $m$ excludes at least this much mass by diagonalization, and projecting onto the complement witnesses that distance. Keeping the leading eigenvectors and redistributing the discarded mass within them attains equality. This permits a direct comparison with a trace-distance error bar on tomography.

**Even if only $P,Q$ are known**, the hidden capacity restricts the possible undisturbed exterior interference. Let $a_1\ge\cdots\ge a_m$ and $b_1\ge\cdots\ge b_m$ be their eigenvalues padded with zeros. Assume both ranks fit. Then the exact endpoints are

$$
\sum_{j=1}^m \sqrt{a_j b_{m+1-j}}\ \le\ c\ \le\
\sum_{j=1}^m \sqrt{a_j b_j}.
\tag{7}
$$

To see this, write the two row blocks of the common purification matrix as $R,T$. Then $P=RR^\dagger$, $Q=TT^\dagger$, $X=RT^\dagger$. By polar decomposition, $c$ is the trace norm of $\sqrt{R^\dagger R}\sqrt{T^\dagger T}$. On the hidden space these two positive square roots have eigenvalues $\sqrt{a_j},\sqrt{b_j}$ and completely free relative eigenbases. For the lower bound take the trace of their product. It is a sum over products of eigenvalues weighted by squared basis overlaps. That matrix of weights is doubly stochastic, so the least possible trace pairs oppositely sorted lists. For the upper bound take the maximum absolute trace after multiplication by a unitary. In the two eigenbases the absolute coefficients become products of absolute entries of two unitary matrices. Each product is at most the average of their squared magnitudes. The resulting doubly stochastic bound pairs equally sorted lists. Both arrangements can be realized by commuting diagonal hidden matrices. This is the usual fidelity rearrangement argument applied to the two branch supports.

For $p=q=1/2$ and one-dimensional occupied B and C subspaces, $m=1$ forces $c=1/2$. Seeing a diagonal mixture would exclude that no-collapse model by distance $1/2$. With $m=2$ the same mixture has a pure coherent realization with orthogonal inaccessible labels, and $c=0$ is allowed. An extra hidden bit completely changes the inference.

## 5. Does any of this identify time?

The optimal joint tests concern probabilities in one undated state. The interference strength, hidden capacity and record error can all be calculated without identifying a first event. Exchanging B and C sends $P,Q,X$ to $Q,P,X^\dagger$ without changing their optimized distinguishability or the tradeoff. Calling one label *the particle reached the observer* and declaring that the other label *preceded it* would add an interpretation to the static constraints. Neither a nonzero signal nor a proof of its absence under protected readout derives a chronological direction.

A physical collapse rule could carry its own time asymmetry. Describing a rule as repeatedly acting at some rate already presupposes a way to count steps or intervals. This model instead tests two statistical hypotheses. It does not assume such a rule and cannot infer its activation from a single observed branch. If a detector fails to establish reliable B/C records, the joint measurement criterion must also be distinguished from the separate problem of deriving those records.

## 6. Related work and verification

These notes are AI-assisted mathematical proposals, without a claim of priority. Relevant precedents include the following.

- [Wigner's friend's memory and the no-signaling principle](https://quantum-journal.org/papers/q-2024-09-25-1481/) and [Quantum erasing the memory of Wigner's friend](https://quantum-journal.org/papers/q-2021-07-08-498/) study interference versus retention of an observer's memory. Here error is a simultaneous calibration criterion, not a count of changes in a time-ordered sequence.
- [Li, Liu and Yu](https://arxiv.org/abs/1202.3326) study path and interference observables via joint measurability. The present calculation compares a specified exterior block state with its dephased counterpart using arbitrary sector dimensions and subnormalized branch weights.
- [Quantum fidelity and relative entropy between unitary orbits](https://arxiv.org/abs/1305.1472) gives the spectral fidelity endpoints behind (7).

[Witness.lean](Witness.lean) verifies the two residual identities or inequalities, the optimal scalar budget including endpoint cases, the upper reduction from paired scalar bounds, and the root, weights and combined envelope for the sharp flagged construction. The physical reductions to accessible blocks, positive-operator program, polar decompositions, unitary rearrangement and rank tests are written arguments. [check.py](check.py) checks 8,436 feasible grid points, 2,451 constructed optima, 6,930 envelope cases, an explicit four-outcome measurement, two different minimum record costs with the same visibility and 900 rank-at-most-two spectral cases. All numerical checks use fractions and integers. The synthetic grids do not substitute for the general proofs.
