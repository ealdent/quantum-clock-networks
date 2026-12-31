# Paper V and the earlier graph trace theorem

**Priority review, 27 December 2026** · [Manuscript at b658ca5](../../papers/signal-information/paper/signal-information.tex) · [Original question](SIGNAL_PRIORITY.md) · [Mixed-state proof notes](MIXED.md)

**Verdict.** I found no earlier source stating the full Holevo optimization or the equivalent pure-state replacement result. I did find a mathematical equivalent of the finite-dimensional optimum. It is a normalized finite-graph case of [Güneysu, Milatovic and Truc, Theorem 2.21(ii), Eq. (18), p. 18](https://arxiv.org/pdf/1306.6062#page=18) (GMT, [2013 preprint](https://arxiv.org/abs/1306.6062), [2014 publication](https://doi.org/10.1007/s11118-013-9381-6)). The equivalence below is my derivation. GMT make no claim about signal ensembles.

Paper V already cites GMT for domination. The closer connection matters for positioning the paper. **An earlier theorem suffices to get the exact value, and the exact value for all instances gives back that trace bound.** The best case for novelty is identifying and solving the information problem, giving a constructive optimizer, and classifying every finite-dimensional optimizer. I would retain the result and explain the reduction explicitly.

## What counts as the same theorem

For a finite set of labels with positive probabilities $p_i$, let $f_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1$ be root fidelity. Set $c_{ij}=0$ on unspecified pairs. [Theorem 7(a)](../../papers/signal-information/paper/signal-information.tex#L706) asserts, for $0\le c_{ij}\le1$,

$$
\sup_{\rho_i\ \mathrm{with}\ f_{ij}\ge c_{ij}}\chi(p,\rho)
=\max_{G=G^\top\succeq0,\ G_{ii}=p_i,\ G_{ij}\ge\sqrt{p_i p_j}c_{ij}} S(G).
\tag{A}
$$

The right side uses real matrices. The left allows arbitrary separable output spaces. Throughout this note logs are natural. The pure case is [Theorem 2](../../papers/signal-information/paper/signal-information.tex#L176). The two-way derivation below concerns the family of all finite-dimensional instances with no fixed dimension cap. For a single label the assertions are immediate. Two standard extensions are explained separately.

Taking $c=f$ in (A) shows that **at the given prior, any ensemble can be replaced by real unit vectors in at most $n$ dimensions with every root fidelity and the Holevo information weakly increased**. Take column $i$ of $\sqrt G$ divided by $\sqrt{p_i}$. Conversely, the replacement by vectors with real nonnegative inner products yields (A) by forming their weighted Gram matrix. A common physical channel, a single replacement for all priors, a smaller dimension cap, and accessible information from one measurement are different requirements.

## The two-way derivation

### 1. Extract the exact trace comparison from GMT

Let $K$ be any real symmetric matrix with $K_{ij}\ge0$ for $i\ne j$. Diagonal entries are arbitrary. Let $U_{ij}=U_{ji}^*$ be independently chosen unitary matrices of the same size on its positive edges. Form blocks $T_{ii}=K_{ii} I$ and $T_{ij}=K_{ij}U_{ij}$ on those edges, zero elsewhere. For arbitrary strictly positive density matrices $\sigma_i$ on the common space, set $B=\bigoplus_i\log\sigma_i$. The trace statement is

$$
\operatorname{Tr} e^{T+B}\ \le\ \operatorname{Tr} e^K .
\tag{B}
$$

Here is why [GMT Eq. (18)](https://arxiv.org/pdf/1306.6062#page=18) gives exactly (B). Work on one connected component. Take a strictly positive top eigenvector $h$ of $K$ with eigenvalue $\lambda$, using Perron–Frobenius after a scalar shift. In the [weighted graph and connection conventions of GMT, §§2.1–2.3](https://arxiv.org/pdf/1306.6062#page=4), use

$$
m_i=h_i^2,\qquad b_{ij}=h_i h_j K_{ij}\ (i\ne j),\qquad b_{ii}=0,\qquad
\Phi_{j,i}=U_{ij},\qquad V_i=-\log\sigma_i .
$$

The vertex degree $\sum_j b_{ij}/m_i$ equals $\lambda-K_{ii}$. Multiplication by $h_i$ takes the weighted Hilbert space unitarily to ordinary coordinates. There the scalar Laplacian $H_0$ is $\lambda I-K$ and the connection Laplacian $H_\Phi$ is $\lambda I-T$. Indeed its off-diagonal block is $-b_{ij}U_{ij}/(h_i h_j)$. Finite graphs with $V_i\ge0$ meet the summability and lower-bound conditions of GMT with $w=0$.

At time one, GMT bound the trace of $e^{-(H_\Phi+V)}$ by the sum over vertices of the scalar return weight $m_i p(1,i,i)$ times $\operatorname{Tr}e^{-V_i}$. Each latter trace is one. The sum is $\operatorname{Tr}e^{-H_0}$. Cancel $e^{-\lambda}$ on both sides to get (B), then sum over components. An isolated vertex gives equality.

**Why the vertex weights matter.** With counting measure and the diagonal correction put into $V_i$, the right side of Eq. (18) can be too large. The choice $m_i=h_i^2$ handles unequal diagonal entries without this loss. A second check uses [GMT Proposition 2.20(i), Eq. (17)](https://arxiv.org/pdf/1306.6062#page=17) with counting measure and scalar potential $-K_{ii}-\sum_{j\ne i}K_{ij}$. It gives $\|(e^T)_{ii}\|\le(e^K)_{ii}$. The [Golden–Thompson inequality](https://arxiv.org/pdf/quant-ph/0209053#page=6) then gives (B) by tracing $e^T e^B$.

### 2. Translate the trace comparison into an entropy bound

Write a finite block density matrix as $X=A^*A$, with block columns $A_i$. Define $p_i=\operatorname{Tr}X_{ii}$, $q_i=X_{ii}/p_i$ and $\rho_i=A_i A_i^*/p_i$. Zero-weight blocks can be handled by continuity. The nonzero spectra of $A^*A$ and $AA^*$ agree. Polar decomposition of the columns gives

$$
\chi=S(X)-\sum_i p_i S(q_i)=H(p)-D(X\Vert\Delta X),\qquad
\|X_{ij}\|_1=\sqrt{p_i p_j}\, f_{ij},
$$

where $\Delta$ keeps only diagonal blocks. Every finite ensemble is obtained by taking $A_i=\sqrt{p_i}\sqrt{\rho_i}$. The entropy identity for that choice is explicit in [Hirche and Reeb, Theorem V.1, Eq. (49)](https://arxiv.org/pdf/1706.09752#page=7).

Choose the unitary polar extensions so that $\operatorname{Re}\operatorname{Tr}(U_{ij}^*X_{ij})=\|X_{ij}\|_1$. No agreement of different polar choices around a cycle is required. Use $\sigma_i=q_i$ in (B). For singular $q_i$ take $(1-\epsilon)q_i+\epsilon I/d$ and pass to the limit in the expectation against $q_i$. Now the [Gibbs variational formula, see Berta, Sutter and Walter, Fact II.2](https://arxiv.org/pdf/1909.02383#page=4), gives

$$
\chi+\sum_i p_iK_{ii}+2\sum_{i<j}K_{ij}\|X_{ij}\|_1
\ \le\ \log\operatorname{Tr}e^K .
\tag{C}
$$

**Reverse implication.** Assume (C) for all ensembles, priors and $K$. Fix arbitrary $T,B$ as in (B) and test any block state $X$. Then

$$
S(X)+\operatorname{Tr}X(T+B)
\le\chi+\sum_i p_iK_{ii}+2\sum_{i<j}K_{ij}\|X_{ij}\|_1
-\sum_i p_i D(q_i\Vert\sigma_i)
\le\log\operatorname{Tr}e^K .
$$

The first inequality uses trace-norm duality and the exact relative entropy correction on each diagonal block. Maximizing over $X$ gives (B). One can simply test $X=e^{T+B}/\operatorname{Tr}e^{T+B}$, which has all $p_i>0$.

### 3. Show that the entropy bound is equivalent to the optimum

For $c_{ij}<1$ there is a strictly feasible matrix $(1-t)\operatorname{diag}(p)+t\sqrt p\sqrt p^\top$ with $\max c_{ij}<t<1$. Strict concavity gives uniqueness. Mixing any singular candidate toward this matrix gives a positive entropy gain of order $-\epsilon\log\epsilon$ on the kernel and at worst a loss of order $\epsilon$ on the old support. Thus $G_*\succ0$.

The derivative when increasing the symmetric pair $ij$ is $-2(\log G_*)_{ij}$. At a lower bound it must be nonpositive, and at a slack pair it vanishes. Thus $K_*=\log G_*$ has nonnegative off-diagonal entries, vanishes on slack pairs, and $\operatorname{Tr}e^{K_*}=1$. Substitution in (C) gives $\chi\le-\operatorname{Tr}G_*K_*=S(G_*)$. The columns of $\sqrt{G_*}$ normalized as above attain equality. This proves (A).

Conversely, apply (A) to the actual thresholds $c_{ij}=f_{ij}$. Some scalar $G$ then has $S(G)\ge\chi$ and $G_{ij}\ge\|X_{ij}\|_1$. For every allowed $K$, the left side of (C) is at most $S(G)+\operatorname{Tr}GK\le\log\operatorname{Tr}e^K$. This proves (C).

In fact, (C) is tight for **every** such $K$ when the prior is free. Take $G=e^K/\operatorname{Tr}e^K$, use its diagonal as $p$, and take its normalized Gram vectors as signals. A scalar shift makes $K$ entrywise nonnegative before exponentiation, so $G$ has nonnegative entries. The Gibbs inequality is then an equality.

So **(A), (B) and (C) are equivalent as families in finite dimensions**. The reverse direction even recovers the finite graph version of GMT Eq. (18) with general site potentials. In ordinary coordinates put $z_i=\operatorname{Tr} e^{-tV_i}$, $\sigma_i=e^{-tV_i}/z_i$, and $K=-tH_0+\operatorname{diag}(\log z_i)$. Then $T+B=-t(H_\Phi+V)$. Apply (B), then scalar-matrix Golden–Thompson to $K$ to obtain $\sum_i (e^{-tH_0})_{ii} z_i$. This argument makes no claim to recover GMT's infinite-graph theory.

**Boundary and dimension.** A unit threshold identifies the two states. Merge such components, sum the priors, take the largest threshold between components, and split identical outputs at the end. For separable spaces use finite-rank compression with one orthogonal flag for discarded mass. Fidelity cannot decrease under that channel. Trace-norm convergence and lower semicontinuity of $\chi$ pass the bound to the limit, including infinite individual entropies. See [Paper V's reduction](../../papers/signal-information/paper/signal-information.tex#L740) and [Shirokov and Holevo, Theorem 1 applied to a constant channel](https://arxiv.org/pdf/1608.02203#page=5). The construction still attains the maximum in at most $n$ dimensions.

## Closest competing claims

| Source | What it settles and where the overlap ends |
|---|---|
| [Jozsa and Schlienz, §5, p. 11](https://arxiv.org/pdf/quant-ph/9911009#page=11) (1999 preprint, [2000 article](https://doi.org/10.1103/PhysRevA.62.012301)) | They explicitly ask for the largest entropy attainable by making the pure signals more parallel. Taking their initial overlap magnitudes as thresholds in (A) answers that question with free output dimension. Their three-signal deformation conjecture on p. 10 is a separate question. |
| [King, Theorem 1(a)](https://arxiv.org/pdf/quant-ph/0302069#page=3) (2003) and [Roga, Fannes and Życzkowski, Lemma 5, Eq. (24)](https://arxiv.org/pdf/1004.4782#page=4) (2010) | The binary bound with unequal priors is old. The latter gives the sharp two-state matrix explicitly. Independently, differentiating King's two-by-two block norm inequality at exponent one from above gives the binary entropy bound. The derivative of the trace of the compressed matrix contributes the diagonal-block entropies. |
| [Roga's thesis, ch. 3](https://arxiv.org/pdf/1108.5065#page=38) (2011), [Fannes, de Melo, Roga and Życzkowski, Conjecture 1](https://arxiv.org/pdf/1104.2271#page=10) (2012), [Zhang, Wu and Fei, Theorem 3.4](https://arxiv.org/pdf/1110.5979#page=5) (2012) | The conjecture evaluates the actual weighted root-fidelity matrix of three states. Zhang and coauthors require compatible polar unitaries. [Propositions 6–7](https://arxiv.org/pdf/1104.2271#page=17) use squared root fidelities for arbitrary pure states and for qubits. Squaring usually violates the required lower bounds. |
| [Fannes and coauthors, Proposition 8, Eqs. (42)–(49)](https://arxiv.org/pdf/1104.2271#page=20) | Successive purifications saturate a chain. The same idea extends to forests as explained below. A single system of purifications need not saturate independent cycles. |
| [trureturing, three-state proof report](https://www.trureturing.org/research/fannes-demelo-roga-zyczkowski-2012-root-fidelity-holevo-bound/) | Reports a Lean proof for three mixed states, with an unfinished audit. If correct it implies the three-label optimum by maximizing over admissible matrices. The report leaves larger ensembles and the equality classification beyond its scope. I did not audit the code. |
| [Pavlov, Sturmfels and Telen, Theorem 5.1](https://arxiv.org/pdf/2211.15490#page=15) and [Pavlov, Theorem 7.1](https://arxiv.org/pdf/2301.10042#page=14) | The maximum-entropy matrix on a strictly feasible affine slice and sparsity of its logarithm have precedents. One-sided constraints add the signs and complementary slackness. These results alone say nothing about replacing complex or mixed signals. |
| [Hirche and Reeb, Theorem V.1 and Remark V.2](https://arxiv.org/pdf/1706.09752#page=7) and [Coles, Metodiev and Lütkenhaus, Eqs. (59)–(64)](https://arxiv.org/pdf/1510.01294#page=10) | The first identifies the block relative entropy with $H(p)-\chi$ and obtains a general lower bound on $\chi$. The second develops a Golden–Thompson dual bound for coherence under linear observations. Inserting a polar lift in that bound and using walk domination directly gives $-\log\max_i p_i$ where one needs $H(p)$. These agree at the uniform prior. |
| [Cheng and Hsieh, Proposition 10](https://arxiv.org/pdf/1506.06801#page=12), [Nasser and Renes, Proposition 1](https://arxiv.org/pdf/1701.03397#page=3), [Nuradha and coauthors, §§5.2–5.6](https://arxiv.org/pdf/2404.16101) | Related results control contraction of ensemble information or aggregate several fidelities into one parameter. They do not optimize every edge bound simultaneously. |
| [Shirokov, 2019](https://arxiv.org/pdf/1703.05671) and [2025 preprint](https://arxiv.org/pdf/2506.05335), [Loomis and coauthors](https://arxiv.org/pdf/1709.08101) | Bounds from distances to a reference or average state, and minimization of resources to simulate a specified classical channel, concern different data or objectives. |
| [Nasreddine, Theorem IV.8](https://arxiv.org/pdf/2605.11024#page=16) and [Akhiiarov and coauthors, Theorem 3.2](https://arxiv.org/pdf/2611.10827#page=8) (2026) | Nasreddine fixes two blocks, a spectral floor and a squared Frobenius norm. The coding preprint takes an infimum involving a constraint on off-diagonal blocks of the **square root** of the Gram matrix. Neither is the trace-norm maximum in (A). |

### Two tests for apparent duplicates

**Trees.** Root each tree. Choose the purification of each child to saturate the overlap with its already chosen parent, with a positive phase. This is the [chain argument](https://arxiv.org/pdf/1104.2271#page=20) applied recursively. Discarding the purifying system cannot increase $\chi$. Average the purified Gram matrix with its complex conjugate to make it real without decreasing entropy. Temporarily leave nonedges free, including their signs. The derivative argument in step 3 gives zero logarithm on these free entries and nonnegative off-diagonal logarithm elsewhere. Exponentiating after a scalar shift makes all entries nonnegative. The relaxed problem therefore has the same optimum. This forest consequence is my inference from the older method.

**Three signals.** Take $|0\rangle,|+\rangle,|1\rangle$ with equal probabilities. The actual weighted fidelity matrix has eigenvalues $2/3,1/3,0$ and entropy $0.636514$ nats. Keep the adjacent overlaps at $1/\sqrt2$ and increase the endpoint overlap from zero to $1/2$. The new weighted matrix has eigenvalues $(5\pm\sqrt{17})/12$ and $1/6$, giving $0.698194$ nats. Thus the optimized bound is strictly looser here. It cannot simply be substituted for the stronger three-state inequality. See also [the manuscript's path example and four-cycle obstruction](../../papers/signal-information/paper/signal-information.tex#L627).

## Which contributions remain strongest

* **Exact optimum and real replacement, Theorems 2 and 7(a).** I found no earlier explicit solution with these quantifiers. The two-way reduction rules out presenting the underlying finite trace inequality as new. Turning it into an attainable signal design answers a specific existing question.
* **Deficiency, Theorem 7(b).** This is useful accounting of where information is lost. It follows immediately by expanding relative entropy against the Gibbs state in the proof of (C) and applying complementary slackness. I would present this as a tool for analyzing equality.
* **Rigidity, Theorem 7(c).** This is the most distinctive additional statement. For subunit thresholds and finite-dimensional outputs, the optimizer on each connected component of the positive multipliers is the optimal real pure family tensored with a common redundant state. Different components live on orthogonal subspaces. This forces at least $n$ output dimensions. See [the equality argument](../../papers/signal-information/paper/signal-information.tex#L760). Equation (18) alone does not state these conclusions.
* **Known ingredients of rigidity.** [Petz, §3.1](https://arxiv.org/pdf/quant-ph/0209053#page=6) gives commutation at equality in Golden–Thompson. [Cavaleri, D'Angeli and Donno, Proposition 8 and Theorem 3](https://arxiv.org/pdf/2001.08490#page=16) use closed-walk traces and unitary representations to characterize graph balance. Paper V first has to force contractions between possibly different supports to be unitaries, then force trivial transport around every cycle and identify the common state. [Polloreno, Theorem 1](https://arxiv.org/pdf/2611.33129#page=4) finds pure quantum parts in a different equality problem for visible compression of a fixed source.

### Suggested manuscript language

> We answer the fixed-prior, unrestricted-dimension optimization question of Jozsa and Schlienz and extend it to mixed states subject to pairwise lower bounds on root fidelity. The resulting finite-dimensional optimization is dual to a normalized finite-graph case of the trace estimate of Güneysu, Milatovic and Truc. We give a real pure-state construction attaining the optimum and characterize all finite-dimensional optimizers when the thresholds are strictly below one.

I would add the weighted-graph substitution after the [existing GMT citation](../../papers/signal-information/paper/signal-information.tex#L355), cite Hirche and Reeb at the block identity, and keep the direct proof for equality. No claim that the question remained open continuously since 1999 is needed.

## Search coverage and checks

The review started from [the earlier literature notes](../../processed/curve-information/Literature.md) and independently checked the main formulas. Equation and page references above use the linked manuscripts. Sources were located through Parallel, web search, arXiv full-text search, OpenAlex citation and keyword searches, and a DataCite cross-check including Zenodo. Public proof projects and theses were included. No manuscript was uploaded.

* **Forward citations.** Twelve [OpenAlex](https://openalex.org/) starting records returned 335 citing records, 299 distinct by OpenAlex ID. Seeds were Jozsa–Schlienz, Roga–Fannes–Życzkowski, Fannes and coauthors, Zhang–Wu–Fei, GMT, Hirche–Reeb, both Pavlov papers, [multi-state correlations](https://doi.org/10.1142/S0219887812600213), [geometric compression](https://doi.org/10.1103/PhysRevA.69.032304), [mixed-state Gram matrices](https://doi.org/10.1007/s10773-021-04908-8), and [multivariate fidelities](https://doi.org/10.1088/1751-8121/adc645).
* **Breadth.** Eighteen additional keyword searches brought the OpenAlex union to 967 IDs, 872 with indexed abstracts. Fourteen arXiv full-text searches returned 138 distinct arXiv IDs. These collections overlap and include unrelated records and different versions of the same work. These are retrieval counts. Only selected papers were read in depth. I filtered titles and available abstracts for plausible matches, then compared the relevant primary statements and proofs. The [Sun and coauthors paper](https://doi.org/10.1007/s10773-021-04908-8) was accessible only at abstract level.
* **Terms.** Searches paired Holevo, conditional entropy, and quantum ensemble with root fidelity, pairwise overlaps, fidelity matrix, Gram matrix, and purification. Further searches used Jozsa–Schlienz deformations, block pinching, Schatten norm compression, relative entropy of coherence, Bhattacharyya parameters, matrix logarithm sparsity, Gibbs manifolds, heat trace, magnetic and covariant semigroups, gain graph balance, and variational trace duality.
* **Algebra checks.** NumPy 2.5.5 with seed 27122026, 120 random real symmetric $K$ on complete graphs and cycles with 3–7 vertices and block sizes 2–4. I checked the weighted Laplacian substitution, polar trace identity, relative entropy correction and inequalities on random block states. I also checked 120 equality cases formed from $e^K/\operatorname{Tr} e^K$ tensored with one state, conjugated by independent vertex unitaries. The largest Laplacian residual was below $3.0\times10^{-13}$ and the absolute equality gaps in (B) on a log scale and (C) were below $5\times10^{-15}$. The derivation supplies the proof. These checks target normalization and sign errors.
* **Limits.** Some citation lists returned fewer records than their headline counts. Indexing delays, titles outside English, unindexed proofs, theses and inaccessible papers remain gaps. I did not rerun third-party formal proofs, audit the Lean archive, or assess priority of all the paper's other results. The absence of an earlier explicit formulation is a bounded search finding.
