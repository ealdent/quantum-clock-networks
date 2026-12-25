# Which clock does a stationary state select?

**Independent records can fix the question a clock answers. They leave the order of its answers open.** Two sharp bounds quantify the first statement. An unordered stationary counterexample establishes the second, even with arbitrarily many copies of the reading and perfect predictions under a family of local changes. A third sharp bound says how well an observer can detect clock coherence when just one copy is hidden.

These are finite-dimensional mathematical results. The numerical constants are optimal under the stated assumptions. There is no claim of publication priority or that nature satisfies these assumptions.

## What an observer could test

Imagine a dial whose symbols have no order. One person uses a nearby memory to predict which symbol a particular measurement will report. A second person uses a separate memory to predict a different measurement of that same dial. The two people can compare their memories directly. If each is wrong in only 1% of trials, then after one fixed renaming their memory reports must agree in at least **96.58%** of trials. This guarantee assumes both dial measurements resolve individual quantum states. It does not require a uniform distribution of symbols or a known number of seconds per symbol.

For *different* dials the corresponding test asks whether sorting a separate probe by either dial gives the same predictions across physical changes to the device. Predictions have to distinguish the symbols. Otherwise two dials could agree perfectly on all tested physics while displaying unrelated extra information.

No symbol, operation or subsystem is designated earlier or later. We do supply a division into physical subsystems, the local tests, the admissible changes of the device and the identification of the same test across configurations. A record means an independently readable correlation. No assumption of long lifetime, irreversible production, spacetime or observers with a pre-existing timeline is made. Statistical stability here means robustness under errors or a specified family of changes. It does not imply temporal persistence.

## 1. Exact selection on a fixed clock

Let a finite system have factors $C,A,B,R$. The clock is $C$, the two disjoint fragments are $A,B$, and $R$ contains everything else, including a purification if necessary. All arguments concern one vector $\psi$ and unordered operator algebras. No dynamical equation is needed. Restrict each local space to the support of its reduced state for the following algebraic argument.

**Claim.** Among all projective measurements on $C$ whose outcomes can each be predicted perfectly from either of the *same two* fragments separately, there is a unique finest one up to renaming. Every other such measurement groups some of its outcomes. Its sectors need not be one-dimensional. It can have a single sector.

**Proof.** Consider the clock operators $X$ with mirrors $Y$ on $A$ and $Z$ on $B$ satisfying

$$
 X\psi=Y\psi=Z\psi,\qquad X^*\psi=Y^*\psi=Z^*\psi .
$$

Tensor identities are implicit. The mirrors are unique on their supports because a local operator that kills the vector kills the entire local support by Schmidt decomposition. The mirror identities also give $X\rho_C=\rho_C X$ by moving $Y$ across the partial trace. The same holds on each fragment. This justifies restriction to the supports even for operators originally specified on larger spaces.

Sums and adjoints preserve the mirror identities. Products do too, with mirror multiplication reversed. For two candidates $X,X'$, use different fragments to get

$$
 XX'\psi=XZ'\psi=Z'Y\psi=YZ'\psi=YX'\psi=X'X\psi .
$$

Faithfulness on the support gives commutativity there. Thus the clock operators form a finite-dimensional commutative unital star algebra. Its minimal nonzero projections sum to the identity, and every projection in it is a sum of those projections. Their images on each fragment form projective measurements, by the mirror relations and faithfulness. Equality of the vectors for each projector and its mirror means zero mismatch.

Conversely, if a fragment's positive measurement effects $F_i$ predict projectors $P_i$ perfectly, then

$$
 \|(P_i-F_i)\psi\|^2
 \le \langle P_i+F_i-2P_iF_i\rangle_\psi=0 .
$$

This uses $0\le F_i^2\le F_i$, locality and zero probability of each mismatch. Each $P_i$ therefore belongs to the algebra. This proves the claim. The construction assumes that each fragment permits arbitrary local measurements. Extra laboratory restrictions may prevent access to the finest joint refinement. For several physical configurations one can use a direct sum of the corresponding state vectors with a common set of mirror operators, or a mixture with every configuration assigned positive weight. A perfect average score then means a perfect score on every configuration.

**Limits.** A maximally entangled pair with only one fragment permits perfect predictions in every basis by choosing the conjugate basis on the fragment. Those predictors need not be jointly measurable. Two disjoint fragments remove this freedom. Even then, a copied pair of ordinary bits supplies two incomparable coarse measurements. One observer can read either bit. The unique finest observable in that case is the *pair*, with no reason to prefer one bit as time.

## 2. Sharp agreement for approximate records

Let $P_i=|p_i\rangle\langle p_i|$ and $Q_j=|q_j\rangle\langle q_j|$ come from two orthonormal bases of the same clock. Fragment $A$ predicts $P$ by a report $X$ with error $\epsilon$. Fragment $B$ predicts $Q$ by $Y$ with error $\eta$. Only one predictor for each basis is needed, provided they are on disjoint fragments with fixed readouts. The two clock tests can be incompatible. They are evaluated on the same preparation in separate settings. Let

$$
 w_{ij}=\Pr(X=i,Y=j),\qquad c_{ij}=|\langle p_i,q_j\rangle|,\qquad
 K=1+1/\sqrt2 .
$$

**Theorem A.** A single permutation $\pi$ satisfies

$$
 \boxed{\Pr[Y\ne\pi(X)]\le K(\epsilon+\eta).}
$$

The constant is independent of dimension and cannot be reduced. The permutation maximizing agreement can be found by a maximum-weight assignment on the *two reports alone*. It need not be chosen separately for each control setting. Apply the theorem to a mixture of settings with positive weights and fixed bases and readers to obtain one assignment for their weighted mean errors. To claim the same pointwise accuracy on all settings requires separate checks.

### Proof

The joint fragment measurement gives unnormalized positive clock blocks $\tau_{ij}$ of trace $w_{ij}$. For example take the partial trace after applying the square roots of the two effects. Summing out either reader leaves the other reader's statistics with the clock unchanged. There is no joint distribution of the incompatible clock outcomes assumed here.

The largest eigenvalue of $P_i+Q_j$ is $1+c_{ij}$, by restricting to the span of the two vectors. It follows that

$$
 L=\sum_{ij} w_{ij}(1-c_{ij})
 \le \sum_{ij}\operatorname{tr}[(2I-P_i-Q_j)\tau_{ij}]=\epsilon+\eta .
$$

This first inequality is an ordinary two-outcome uncertainty bound. Converting it to a *single consistent relabeling* requires an assignment argument.

**Rounding fact.** If every row and column of $B_{ij}=\max(0,1-d_{ij})$ sums to at most one, then for any nonnegative weights $w_{ij}$, some matching misses total weight at most $\sum w_{ij}d_{ij}$. Pad a rectangular matrix $B$ and the weights with zero rows or columns to a common square size. Complete $B$ to a doubly stochastic matrix by adding $r_i s_j/t$, where $r_i,s_j$ are row and column deficits and $t$ their common total. If $t=0$, no addition is needed. By the Birkhoff–von Neumann theorem one permutation in a convex decomposition has score at least the mean score, which is at least $\sum w_{ij}(1-d_{ij})$. Remove any dummy pairs.

Take $d_{ij}=K(1-c_{ij})$. For a subset of $m$ cells in a row or column, $\sum c_{ij}^2\le1$ by orthonormality. Hence

$$
 \sum(1-d_{ij})\le m-K(m-\sqrt m)\le 1.
$$

For $m\ge2$ the last inequality requires $K\ge1+1/\sqrt m$, maximized at two. The cases zero and one are immediate. Use the subset of positive cells, then the rounding fact. This gives the stronger bound $K L$.

**Attainment.** Use a two-level clock. Take the ordinary basis and the equal superpositions with plus and minus signs. Each overlap magnitude is $1/\sqrt2$. Give every report pair probability $1/4$. Conditional on pair $(i,j)$, prepare the normalized sum of $p_i$ and a phase-adjusted $q_j$ with positive overlap. Each test has conditional success $(1+1/\sqrt2)/2$. The reports are independent fair bits, so every permutation misses half the mass. The bound is exact. Copies of the classical report pair on additional fragments change none of these scores.

### When the basis itself is identified

For each positive row let $r_i=\sum_j w_{ij}$ and $u_i=\sum_j w_{ij}(1-c_{ij})/r_i$. If every occupied row has $u_i<1-1/\sqrt2$, then each has a unique largest overlap $c_{i,j(i)}\ge1-u_i>1/\sqrt2$. Two such rows cannot choose the same column. Moreover the winning entry holds strictly more than half the row mass. If it did not, the row's average overlap would be at most the average of its two largest overlaps, at most $1/\sqrt2$ by Cauchy–Schwarz. For dimension one the conclusion is automatic.

Consequently the assignment is unique on occupied rows and

$$
 \|P_i-Q_{j(i)}\|_{\mathrm{op}}^2
 =1-c_{i,j(i)}^2\le 1-(1-u_i)^2 .
$$

A sufficient test using just aggregate errors is $(\epsilon+\eta)/\min_{r_i>0}r_i<1-1/\sqrt2$. The *rowwise* threshold is sharp by the qubit example. No claim of optimality for the aggregate sufficient test follows. Rare or unseen symbols can otherwise hide badly misaligned basis vectors. Projectors identify rays, leaving the phase of each basis vector undetermined. No clock rate or origin follows.

## 3. Different clocks and intervention predictions

Now allow two different physical clocks with jointly readable symbols $X,Y$. No equality of underlying Hilbert spaces is required. Label a physical change of the apparatus by $a$, with a fixed probe and a defined readout under each change. For example, exchange a specified local term of a stationary Hamiltonian and hold the other terms and the state selection rule fixed. Grouping a table by an observed setting is only evidence about conditioning unless that replacement has been modeled or implemented.

Let $r_i$ and $s_j$ be vectors of probe predictions over the changes when each clock is read alone. An example is a list of conditional outcome distributions, with coordinate blocks multiplied by $\sqrt{\lambda_a}$ for specified positive test weights summing to one. Use only supported predictions. Suppose distinct profiles *within each family* have pairwise distance at least $\Delta>0$, and no two labels in one family have identical profiles. Otherwise first identify labels with identical profiles. This latter step loses information about the original symbols.

**Theorem B.** For any common nonnegative comparison weights $w_{ij}$, some partial one-to-one assignment misses at most

$$
 \boxed{\frac{2}{\Delta^2}\sum_{ij}w_{ij}\|r_i-s_j\|^2.}
$$

The constant two is optimal. With equal numbers of labels the assignment may be taken to be a permutation.

**Proof.** Apply the rounding fact with $d_{ij}=2\|r_i-s_j\|^2/\Delta^2$. For any $m\ge1$ vectors $z_k$ of one family and a point $u$ of the other,

$$
 m\sum_k\|z_k-u\|^2
 =\sum_{k<\ell}\|z_k-z_\ell\|^2+\Big\|\sum_k(z_k-u)\Big\|^2
 \ge m(m-1)\Delta^2/2 .
$$

Thus the sum of $1-d_{ij}$ over any subset of a row or column is at most one.

**Attainment with actual conditional means.** Give each of the following entries probability $1/4$. The probe is a scalar.

| First reading | Second reading | Probe |
| --- | --- | ---: |
| A | U | 0 |
| B | U | 1 |
| C | V | 3 |
| C | W | 4 |

The profile lists are $(0,1,3.5)$ and $(0.5,3,4)$. Here $\Delta=1$, mean squared discrepancy is $1/4$ and every optimal assignment misses $1/2$. Scaling the probe to lie in the unit interval preserves equality.

### What can actually be checked

Let $p_a(i,j)$ be the report law under change $a$. Take $w_{ij}=\min_a p_a(i,j)$, so a comparison never credits a symbol pair under a change where it cannot occur. Set $h_a(i,j)$ to the probe prediction with both readings. Write $r_{ai},s_{aj}$ for the unweighted single-reading predictions. The residuals

$$
 R_X=\sum_{aij}\lambda_a p_a(i,j)\|r_{ai}-h_a(i,j)\|^2,\quad
 R_Y=\sum_{aij}\lambda_a p_a(i,j)\|s_{aj}-h_a(i,j)\|^2
$$

are the improvements in mean squared prediction error from having both readings instead of one, when these are conditional means. The triangle inequality for the weighted Euclidean norm gives

$$
 \sum_{ij}w_{ij}\|r_i-s_j\|^2\le(\sqrt{R_X}+\sqrt{R_Y})^2 .
$$

For any tested setting the same assignment then has error at most

$$
 1-\sum_{ij}w_{ij}+2(\sqrt{R_X}+\sqrt{R_Y})^2/\Delta^2.
$$

The first term prices lost overlap. If one change produces only equal binary labels and another only opposite labels, each can agree perfectly after a different renaming, yet no common renaming works. The common weights then vanish. A direct score on a reference distribution is also possible if all required profiles are specified and supported. Test predictions on independently chosen replacements to avoid rewarding a fit to the very table that defined the profiles.

### Agreement across several clocks

With jointly readable symbols and one common ensemble, let $\pi_{AB},\pi_{BC},\pi_{CA}$ be bijections with error probabilities $d_{AB},d_{BC},d_{CA}$. Then

$$
 \Pr[\pi_{CA}\pi_{BC}\pi_{AB}(X_A)\ne X_A]\le d_{AB}+d_{BC}+d_{CA}.
$$

Indeed if each comparison succeeds the composite fixes the symbol. The same union bound holds around any finite loop. If the sum is smaller than each positive starting-symbol probability, every supported symbol returns unchanged. When all labels have positive mass and this holds on a set of fundamental cycles of a connected graph, choose a reference dial and compose along a spanning tree. Every other edge agrees with that labeling. One global permutation remains free. Pair data from incompatible contexts alone do not provide the joint ensemble needed by this argument.

## 4. What a single hidden record conceals

The same record that can select a measurement basis can make its quantum coherence inaccessible. The following bound does not assume rank-one projectors, a special graph, equal probabilities, a pure total state, or independence of copies.

Let $P_1,\dots,P_d$, $d\ge2$, be a projective clock readout. Hide a single fragment that can report an outcome with error $e$. Give the observer the clock and **everything else**. Write $\rho$ for this reduced state, and $\mathcal D(\rho)=\sum_i P_i\rho P_i$ for the state with interference between different clock readings removed. Let $D(\rho,\sigma)=\tfrac12\|\rho-\sigma\|_1$ be trace distance, the largest change in probability of any binary test.

**Theorem C.** With $a=(d-2)/(d-1)$,

$$
 \boxed{D(\rho,\mathcal D(\rho))\le F_d(e)
 =\frac{a e+\sqrt{a^2e^2+4e(1-e)}}2.}
$$

The bound is sharp for each specified report error. For a best reader the relevant range is $0\le e\le1-1/d$, where the bound increases. In particular when the hidden report is perfect, *no measurement on the rest of the universe* distinguishes the source from its dephased version. For a binary clock $F_2(e)=\sqrt{e(1-e)}$. The maximum success in telling equally likely alternatives apart in one trial is $(1+D)/2$.

**Proof.** Resolve the hidden report and decompose each of its positive conditional blocks into a pure ensemble. Summing the blocks restores $\rho$ by locality. In a unit pure branch $z$ whose guessed symbol is $i$, let $e_z=1-\|P_i z\|^2$. Its mean over all branches is $e$. Temporarily write $t=e_z$.

The matrix $H=|z\rangle\langle z|-\mathcal D(|z\rangle\langle z|)$ is traceless and has at most one positive eigenvalue, since its quadratic form is nonpositive on the orthogonal complement of $z$. Thus its largest eigenvalue $\ell$ is exactly half the trace norm. For a maximizing unit vector $u$, put $b=1-\|P_i u\|^2$, $x=|\langle u,P_i z\rangle|$, and $y=\sum_{j\ne i}|\langle u,P_j z\rangle|$. Then

$$
 x^2\le(1-b)(1-t),\qquad y^2\le bt,\qquad
 \ell\le2xy+y^2-\sum_{j\ne i}|\langle u,P_j z\rangle|^2
 \le 2xy+a b t .
$$

The last estimate uses Cauchy–Schwarz on the $d-1$ other sectors. The resulting upper bound is at most the largest eigenvalue of

$$
 \begin{pmatrix}0&\sqrt{t(1-t)}\\\sqrt{t(1-t)}&a t\end{pmatrix},
$$

by evaluating it on $(\sqrt{1-b},\sqrt b)$. Equivalently $\ell^2-a t\ell\le t(1-t)$. Completing the square gives

$$
 (\ell-a t/2)^2+(1-a^2/4)t^2\le t.
$$

This region is convex, so the mean of the branch distances satisfies the same inequality at the mean error. Trace-norm convexity bounds the actual reduced-state distance by that mean. Taking the upper root proves the result.

**Attainment.** Use a rank-one clock and a uniform classical label $i$ copied to a hidden fragment and at least one exposed fragment. Conditional on it prepare

$$
 z_i=\sqrt{1-e}\,|i\rangle+
       \sqrt{e/(d-1)}\sum_{j\ne i}|j\rangle .
$$

The exposed label makes the reduced alternatives block diagonal in $i$, so the branch distances average exactly. In the span of the guessed basis vector and the uniform superposition of the other vectors, the pure difference matrix has exactly the two-by-two form above. All remaining eigenvalues are nonpositive. For $e\le1-1/d$, the hidden label is an optimal guess. The same construction works as a coherent superposition with the copied labels because tracing out one copy removes all cross terms between labels. For an explicit stationary realization, take the positive operator imposing agreement among the record labels and a conditional penalty $I-|z_i\rangle\langle z_i|$ on the clock in each label sector. Every displayed branch lies in its kernel. The operator is tailored to this example.

**Scope.** Dephasing preserves all probabilities conditional on a given clock reading and can change other tests. It need not preserve a separately prescribed stationary constraint. Disconnecting the physical apparatus generally changes that constraint. The theorem therefore addresses distinguishability of two descriptions with one hidden fragment. It does not by itself compare two different Hamiltonians. See the [recording study](../recording/README.md) for the cost under a specified graph Hamiltonian.

## 5. A counterexample with perfect predictions and no privileged chronology

Choose a finite set $L$ of at least four symbols. No metric, addition or order is assigned. A central register $C$ touches arbitrarily many leaf registers and a probe $S$. A physical replacement indexed by $a\in L$ affects just one term of a commuting Hamiltonian. In the label basis define

$$
 H_a=\sum_k [C\ne A_k]+[S\ne [C=a]] .
$$

Brackets denote zero-or-one diagonal projectors, and $S$ is binary. The inner bracket in the final term is a bit. All terms are local to the indicated pair and nonnegative. The zero subspace has the orthogonal basis

$$
 |i\rangle_C\,|i\rangle_{A_1}\cdots |i\rangle_{A_m}\,|[i=a]\rangle_S,
 \quad i\in L .
$$

Use the normalized projector onto this subspace for every replacement. The energy gap is one. Every leaf is an exact conserved copy of the clock. The probe responds to the replaced local term, and the vector of its predictions over $a$ for symbol $i$ is the $i$-th unit coordinate vector. Distinct profiles are separated by $\sqrt2$. The clock basis is selected up to permutation by Theorem A. Any two leaves give identical intervention predictions and the correct common labeling by Theorem B. The same predictions hold if the leaf or clock used to condition is changed. A uniform pure superposition of the displayed basis vectors is another stationary choice and yields the same local data wherever at least one copy is hidden.

The whole family is covariant under every simultaneous permutation of the symbols and replacement names. This action is transitive on distinct pairs. Any undirected adjacency inferred **equivariantly from these data alone** must therefore contain all distinct pairs or none. Neither is a path or a cycle for $|L|\ge4$. Any invariant distance is constant off the diagonal, so it cannot give a faithful embedding of three or more symbols into the real line with its ordinary distance. There is no invariant strict order except the empty relation. Even an order up to reversal would define an invariant path by joining adjacent symbols, which was ruled out.

This counterexample survives a family of changes of every positive penalty coefficient because the kernel is unchanged. It also survives erasure of any number of copies as long as the readers under discussion remain. Symmetry alone does not exclude a random choice of order in a larger model. It excludes a uniquely determined order from the specified records and tests. A distinguished response profile for every symbol supplies *identity*, not *succession*.

### What would allow less freedom than an arbitrary permutation?

* If a connected path of adjacency is recovered independently from probe data, the label ambiguity on that path reduces to reversal. If a simple cycle is recovered, it reduces to choice of starting point and orientation.
* If the data instead specify a faithful real-line distance up to overall scale, any two coordinate realizations differ by $x\mapsto b\pm c x$, $c>0$. To see this, align the two extreme points of a finite configuration. Each other coordinate is its distance from the left extreme. Without distance information, even an established order leaves all increasing reparameterizations available.
* If different observers have only partly overlapping supports, the matching guarantees apply on those supports. Additional assumptions are needed to infer durations away from the overlap, to distinguish a spatial path from a temporal one, or to identify a causal direction. The [chronology](../chronology/README.md) and [causality](../causality/README.md) studies address different parts of that problem.

## 6. Verification and relation to prior work

[Selection.lean](Selection.lean) proves substochastic completion and rounding from Mathlib's Birkhoff theorem, the two-outcome inequality on complex Hilbert space, Theorem A for arbitrary subnormalized pure vectors indexed by both reports and a decomposition index, and Theorem B for equally sized finite families of unit-separated profiles. The conditional-block construction, optimality examples, scaling and rectangular padding are written proofs. [Visibility.lean](Visibility.lean) proves the scalar reduction, mixing and positive-root steps of Theorem C. The trace-distance reduction and quantum attainment are written proofs. [Symmetry.lean](Symmetry.lean) checks permutation invariance, profile separation and the impossibility of a preferred asymmetric order or neighbor. The exact mirror-algebra argument, rowwise uniqueness and comparisons across interventions are written proofs.

Use Lean 4.24.0 with Mathlib v4.24.0. With the repository's existing cycle-obstruction dependency cache and Lean on the path, run the following from this directory.

```sh
python3 verify.py
```

The verifier builds missing Mathlib modules in a temporary overlay, checks the standalone Lean files and prints theorem axioms. The overlay disappears on exit. Alternatively run each file with `lake env lean` in a Mathlib v4.24.0 project. No source in the underlying research repository needs to be rebuilt or modified.

These notes extend the project's [clock-change study](../../../studies/clock-choice/README.md). That work compares ensembles of a specified density operator through their conditional uncertainties. Here the extra physical information is joint access to fixed fragments or to changed local constraints. Related established results include the following.

* [Riedel, Physical Review Letters 118, 120402 (2017)](https://doi.org/10.1103/PhysRevLett.118.120402) studies when redundant local records select compatible branches. The exact fixed-fragment result above is a restricted algebraic version of that theme.
* [Girolami et al., Physical Review Letters 129, 010401 (2022)](https://doi.org/10.1103/PhysRevLett.129.010401) bound consensus deficits from information about the system in fragments.
* [Sazim et al., Physical Review A 104, 032424 (2021)](https://doi.org/10.1103/PhysRevA.104.032424) discuss the two-projector fine-grained uncertainty relation. Here it supplies the cellwise inequality in Theorem A.
* [Mathlib's Birkhoff theorem](https://github.com/leanprover-community/mathlib4/blob/v4.24.0/Mathlib/Analysis/Convex/Birkhoff.lean) supplies the convex decomposition in the assignment argument.

No exhaustive prior-art search has established whether the three sharp bounds already occur in other forms. No experimental validation or claim of a universal physical origin of time is made.
