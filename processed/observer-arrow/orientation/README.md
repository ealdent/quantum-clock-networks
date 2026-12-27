# A directional quantum link needs a return path

**In a finite closed comparison with complete access to both sections, every directed influence between different laboratories belongs to a directed cycle.** More quantitatively, every cut separating the two laboratories must carry at least that much influence back across the cut. A terminal observer that only receives and never influences anything else is impossible under this test. A one-way link between selected parts is possible. Looking for the missing return distinguishes three possibilities.

* Another physical subsystem carries it.
* The return is visible only to a different quantum observable, such as a relative phase.
* The comparison excludes some physical states or some probes. We can bound the price of that exclusion.

There is no claim that a signal travels in a loop in time. The graph identifies the *same physical laboratory* across two configurations, and an edge tests possible operator dependence. A loop of these dependencies is consistent with a reversible interaction. There is no temporal ordering of the configurations in the assumptions. Unfolding them into copies labelled earlier and later would give a different graph and would introduce the ordering we are trying to derive.

## 1. The test and the assumptions

Consider two orthogonal dial regions $L,R$ of a stationary solution space $\mathcal C$. At either region the material space factors into the same finite laboratories $1,\ldots,n$, with arbitrary finite local dimensions, total dimension $d$. Resolve any extra dial degeneracy as part of the material. No history, preparation, or first reading is specified. Demand that **every** solution sample the regions with fixed positive probabilities $p_L,p_R$. This can be tested by the [sampling criterion](../../../processed/internal-observer/direction/Sampling.md). If $J_L,J_R$ are the amplitude maps from the sector to those regions, polarization gives $J_a^\dagger J_a=p_a I_\mathcal C$. Thus $V_a=J_a/\sqrt{p_a}$ are isometries and

$$
K=V_R V_L^\dagger,\qquad P=K^\dagger K,\quad Q=KK^\dagger,\quad
\alpha=\dim\mathcal C/d .
$$

$K$ identifies *normalized* material amplitudes. It is a partial isometry, unitary exactly at $\alpha=1$. Choosing the other convention gives $K^\dagger$. This comparison need not equal an interaction term of the Hamiltonian. It may encode asymmetric boundary data, correlations or enforced copying as well as couplings. At full coverage it accepts arbitrary old memory data, including states entangled with other cells. At partial coverage the missing fraction $1-\alpha$ is an explicit restriction. Uniform clock probabilities do not rule this out.

Use the normalized Hilbert–Schmidt norm $\|F\|_2^2=\operatorname{tr}(F^\dagger F)/d$. For a set $S$ of laboratories let $X_S$ range uniformly over a complete orthonormal unitary basis there, identity elsewhere. For example, use the powers of cyclic shifts and phase signs on each cell. Use independent $Y_T$ similarly. These averages are algebraic identities for the operator spaces. They require no initialized ancilla. Claiming that a physical observer can actually carry out all the comparisons would require more. The influence strength is

$$
G_K(S,T)=\frac12\,\mathbb E\|[K X_S K^\dagger,Y_T]\|_2^2 .
$$

At full coverage this vanishes exactly when every operator on $T$ pulled back by $K$ commutes with the full algebra on $S$. In a tensor product this says the pulled-back operator acts as identity on $S$. Thus the response on $T$ cannot depend on changing $S$ while leaving the other inputs fixed. Conversely a nonidentity component on $S$ is detectable by varying product density matrices, since their real span contains all Hermitian matrices. One can limit those variations to a neighborhood of the maximally mixed state. The statement concerns existence of a contrast, not its magnitude in a given ensemble. This is stronger than any test of one preferred classical basis.

The baseline facts about [two-party unitary signalling](https://arxiv.org/abs/quant-ph/0102043) and [bipartite averaged commutators and operator entanglement](https://arxiv.org/abs/2007.08570) are established results. The analysis below uses the finite cut identities to obtain the return path, the leakage budget, and explicit tests for these clock sections. No priority claim is made.

## 2. The conserved quantity at a cut

Write $\mathcal E_T$ for the orthogonal projection of an operator onto its component equal to identity on $T$. Averaging $Y_T^\dagger F Y_T$ gives exactly this projection, since the shifts and phase signs kill off-diagonal entries and average the diagonal. Expand the commutator square to get

$$
G_K(S,T)=q_S-\mathbb E_X\|\mathcal E_T(KX_S K^\dagger)\|_2^2,\qquad
q_S=\mathbb E_X\|KX_S K^\dagger\|_2^2
=\|\mathcal E_S(P)\|_2^2 .
$$

The last equality follows by moving $K^\dagger K$ around the trace and averaging $X_S$. The source loss is

$$
\ell_K(S)=\alpha-q_S=\mathbb E_X\|(I-P)X_S P\|_2^2,\qquad
0\le\ell_K(S)\le\alpha(1-\alpha).
$$

Indeed $\mathcal E_S(P)$ contains the scalar component $\alpha I$, so $q_S\ge\alpha^2$. The normalization uses the whole material space. For a state uniform on the allowed input space the average rejection probability is $\ell_K(S)/\alpha$.

Define $D_K(S,T)=G_K(S,T)+\ell_K(S)$. This sum counts attempted changes outside the sector as a **cost**, never as successful signals. It satisfies

$$
 D_K(S,T)=D_{K^\dagger}(T,S),\qquad
 D_K(S,S^c)=D_K(S^c,S).                                   \tag{1}
$$

**Proof by direct contraction.** Write columns of $K$ as $(i,j)$ on $S,S^c$ and rows as $(t,c)$ on $T,T^c$. Reshape its entries to $Z_{(i,c),(t,j)}=K_{(t,c),(i,j)}$. With $d_S,d_T$ the respective dimensions,

$$
 D_K(S,T)=\alpha-
 \frac{\operatorname{tr}[(ZZ^\dagger)^2]}{d\,d_S d_T}.
$$

Indeed the entries after averaging away $T$ before taking the squared norm are proportional to
$\sum_{ik}(X_S)_{ik}\sum_{tj} K_{tc,ij}\bar K_{tc',kj}$.
The unitary-basis second moment is $\mathbb E X_{ik}\bar X_{i'k'}=\delta_{ii'}\delta_{kk'}/d_S$. The partial trace projection contributes $1/d_T$ in squared norm. Summing gives the displayed formula. The reverse comparison interchanges rows and columns of $Z$ and takes complex conjugates. At a complementary cut exchanging $S,T$ simply transposes $Z$ up to permutations. The squared Gram trace is unchanged in either operation and $d_S d_T=d$ at a cut. This proves (1) even for an incomplete sector.

**Two laboratories.** Equation (1) immediately gives

$$
 G_K(S,S^c)-G_K(S^c,S)=\ell_K(S^c)-\ell_K(S).
$$

At full coverage the two strengths coincide. At partial coverage the apparent imbalance is at most $\alpha(1-\alpha)$. This bound is sharp but can be entirely spurious. Take one bit $A$ and two bits in $B$ restricted to their even-parity subspace, with $K=I_A\otimes P_{\rm even}$. Each material bit can be maximally mixed. There is no interaction at all. The raw strengths are $1/4$ and zero because probes on $B$ can leave the sector.

**A stricter check.** Compress both probes to allowed amplitudes and use

$$
 H_K(S,T)=\tfrac12\mathbb E\|Q[KX_S K^\dagger,Y_T]Q\|_2^2 .
$$

Then $0\le G_K-H_K\le\ell_{K^\dagger}(T)$. To see this, the commutator has zero block on $Q^\perp$ against itself. Its two off-diagonal blocks have squared norms bounded by those of $Q Y_T(I-Q)$ and $(I-Q)Y_T Q$, since $\|KX_S K^\dagger\|\le1$ in operator norm. Averaging gives the inequality. Both compressed strengths of the restricted identity example are zero. In general,

$$
 H_K(S,T)\le D_K(S,T)\le H_K(S,T)+2\alpha(1-\alpha).      \tag{2}
$$

Compression alone does not make the compressed probes realizable unitaries. In particular, two physically disjoint observables can cease to commute after compression to a subspace. Equations (1)–(2) make no direction claim in that case.

## 3. A return path and a quantitative test of any proposed ranking

For single laboratories write $D_{ij}=D_K(\{i\},\{j\})$. For nonempty $S,T$,

$$
 \max_{i\in S,j\in T}D_{ij}\ \le\ D_K(S,T)\
 \le \sum_{i\in S,j\in T}D_{ij}.                          \tag{3}
$$

For fixed $S$ expand $KX_S K^\dagger$ in an orthonormal tensor operator basis with identity and traceless factors. Group squared coefficients by exact support $R$. The projection in Section 2 removes precisely those contributions with $R\cap T\ne\varnothing$. Thus $D_K$ is a nonnegative loss plus a sum of nonnegative weights over supports meeting $T$. This proves monotonicity and the union bound in $T$. The first identity of (1) gives the same properties in $S$.

For $i\in S,j\in S^c$ combine (1) and (3) to get the cut certificate

$$
\boxed{D_{ij}\le \sum_{x\in S^c,y\in S} D_{xy}.}          \tag{4}
$$

**At full coverage** every positive edge $i\to j$ has a positive path from $j$ to $i$. Otherwise the set reachable from $j$ has no outgoing weight to its complement containing $i$, contradicting (4). Equivalently every connected component of the graph after forgetting directions is strongly connected before forgetting them. In a proposed linear ranking of all labs with a forward edge of weight $g$, every separating prefix must have at least $g$ in backward edges across it. Feedback can be shared among many links. An individual receiver may still be unable to send directly back to the same source.

**Robust form.** Allow any reported weights $R_{ij}$ with $D_{ij}\le R_{ij}+b$. For compressed probes take $R=H$, $b=2\alpha(1-\alpha)$. For raw probes take $R=G$, $b=\alpha(1-\alpha)$. For $h\ge0$,

$$
4 D_{ij} > n^2(h+b)
\quad\Longrightarrow\quad
\text{there is a return path with every reported step greater than }h.
$$

Take the set reachable from $j$ along such steps. At most $n^2/4$ directed edges leave that set, each with $D$-weight at most $h+b$. Equation (4) excludes $i$ lying outside. The actual cut in (4) gives a tighter test if its size or the individual probe losses are known. Uniform additive measurement error $\epsilon$ can be included by increasing $b$ by $\epsilon$ and lower bounding $D_{ij}$ by the reported forward strength minus $\epsilon$.

**Tight cut example.** With three equal qubits take the relation
$K|a,b,e\rangle=|e,a,b\rangle$.
The full transfer strengths are $3/4$ on the cycle $A\to B\to E\to A$ and zero on its reverse. This saturates (4) for either single-edge cut isolating the endpoints of $A\to B$. It is realized without a clock schedule by the positive energy form $\|\psi_R-K\psi_L\|^2$. The normalized ground projector is uniform on either material section. There is no initialized memory. Interchanging the dial labels and taking the inverse leaves the form unchanged. The cycle is present in the chosen identification of the laboratories. The interaction encodes a spatial permutation and does not create time.


### When do local probes force completeness?

Expand the input projector $P$ in the same orthonormal tensor basis and let $w_R$ be its squared coefficient weight at exact support $R$. Then $w_\varnothing=\alpha^2$ and $\sum_R w_R=\alpha$ since $P$ is a projector. A single-cell projection removes exactly the components whose supports contain that cell. Therefore

$$
\sum_i \ell_K(\{i\})=\sum_R |R|w_R\ \ge\ \alpha(1-\alpha).
$$

At nonzero coverage this says the sum of the average rejection probabilities of single-cell probes is at least the missing fraction $1-\alpha$. **If all cells independently admit all their local reversible probes without leaving the sector, coverage must be complete.** One can then use the return theorem without separately assuming a full input space. The same calculation for $Q$ covers probes on the other section. Merely preserving a pointer basis, or just having a fair pointer marginal everywhere, is insufficient.

The individual losses often resolve more than the rank estimate. Write $\Lambda=\sum_i\big(\ell_K(\{i\})+\ell_{K^\dagger}(\{i\})\big)$. If there is no return path of compressed strengths above $h$ from $j$ to $i$, take the set $T$ reachable from $j$ with that threshold. Then (4) and the two off-diagonal block bounds give

$$
H_K(\{i\},\{j\})\le |T||T^c|h
+|T^c|\sum_{x\in T}\ell_K(\{x\})
+|T|\sum_{y\in T^c}\ell_{K^\dagger}(\{y\})
\le n^2 h/4+(n-1)\Lambda .
$$

Thus a large observed one-way contrast with all return paths silent requires a specific amount of failed probe weight in the full local test. An average taken only over probes that succeeded is not a test of this inequality.

## 4. How much of the return can be hidden?

The cut statistic includes possible dependence on correlations with other inputs. A distinct test asks how much information about one input is available in an output when all other inputs are maximally mixed. At full coverage, form the normalized vector of matrix entries $|K\rangle=d^{-1/2}\sum_{ji}K_{ji}|i\rangle|j\rangle$. This is algebraic bookkeeping. No entangled reference is assumed to be prepared. Partition the two sides into $A,B,E$ and $A',B',E'$, with matching dimensions across the identification. Let $S$ denote von Neumann entropy in bits and $I(F:G)=S(F)+S(G)-S(FG)$.

The two total sides are maximally mixed. Purity gives $S(BA')=S(AB'EE')$. Therefore

$$
\begin{aligned}
\Delta&=I(A:B')-I(B:A')\\
      &=S(AB'EE')-S(AB')\\
      &=S(EE')-I(EE':AB'),\\
2\log_2 d_E-\Delta
      &=[2\log_2 d_E-S(EE')]+I(EE':AB') .
\end{aligned}
$$

Both terms in the last line are nonnegative. Exchanging $A,B$ then gives $|\Delta|\le2\log_2 d_E$. The positive bound is saturated exactly when the two hidden factors together are maximally mixed and independent of $AB'$. A perfect transfer of $q$ quantum bits from $A$ to $B'$ with zero reverse information has $\Delta=2q$ and needs hidden dimension at least $2^q$. The cyclic permutation on three $2^q$-level systems attains it. Hidden dimension alone is insufficient when $EE'$ still carries correlations with the visible pair.

If a fixed readout drops $L_F,L_B\ge0$ bits of forward and backward mutual information, its visible advantage is bounded by $2\log_2 d_E+L_B$. Apparent one-way information can reside in incompatible observables. Nonnegativity of these losses follows for local channels by data processing. It need not hold for selecting successful outcomes. For related mutual-information diagnostics in explicitly driven systems see [the chiral mutual information study](https://arxiv.org/abs/1804.02004).

### A perfect classical arrow with a perfect quantum return

Take two qubits and $K|a,b\rangle=|a\oplus b,a\rangle$. For uniform independent signs, $B'$ reveals $A$, while $A'$ alone reveals nothing about $B$ in the displayed basis. But the phase sign $X_B$ maps precisely to $X_{A'}$. This is visible as an operator identity even though every single qubit of the uniform ensemble is maximally mixed.

In fact any two-qubit unitary sending the displayed $A$ sign perfectly to $B'$ has the form $|a\rangle|v\rangle\mapsto U_a|v\rangle|a\rangle$ after relabeling $B'$. The relative unitary $W=U_0^\dagger U_1$ has an orthonormal eigenbasis. Each basis vector is mapped to the same ray by either $U_a$. Thus the reverse direction transmits a perfect bit in some bases. If the displayed-basis action is a reversible permutation up to phases and its reverse classical sign is hidden for fair $A$, the two $U_a$ use opposite permutations. $W$ is anti-diagonal and both eigenvectors have equal displayed probabilities. The whole return lies in the relative phase.

Even for imperfect transfer the two qubit channels with maximally mixed other input agree up to independent changes of input and output basis. Indeed the [two-qubit canonical decomposition](https://arxiv.org/abs/quant-ph/0011050) factors a general unitary into local unitaries and a middle factor $\exp(i\sum_{k=x,y,z}\theta_k\sigma_k\otimes\sigma_k)$ invariant under exchange of the sites. Exchange swaps the two cross channels of the middle factor, and local basis changes preserve the uniform auxiliary input. Thus any optimized single-bit contrast in one direction has an equally strong reverse. This statement does not require producing perfect distinguishability from a mixed source. In the perfect-operator example, the two inputs $(I\pm t X)/2$ with $0<t<1$ are full rank and give the same nonzero contrast $t$ in the matched outputs. Actually selecting those alternatives remains an additional physical requirement.

## 5. Limits and checks

The return theorem does not exclude irreversible effective order in an open subsystem. It explains why closing a finite reversible accounting over all laboratories removes a strict hierarchy under this test. Restricting the probes to a record basis, allowing unobserved degrees of freedom or using incomplete sections changes the question. Even a complete stationary transfer need not be initiated by an observer. The comparison cannot decide by itself which section came first.

[Return.lean](Return.lean) proves the nonnegative support-weight representation's monotonicity and union bound, cut certificate, two-lab leakage identity and quantitative return path on arbitrary finite graphs given (1). [Overlap.lean](Overlap.lean) proves the complex fourth-order Gram identities behind (1), finite second-moment contraction, loss and information arithmetic, and relative-unitary conjugation identity. The physical reductions, tensor support interpretation, entropy assumptions and canonical decomposition argument are written mathematics outside Lean.

[check.py](check.py) reconstructs the contractions with integers and exact fractions, checks all 208 nonempty two-bit partial permutations and 48 dense rational three-bit maps of every positive rank, and independently evaluates the probe averages on all the two-bit examples and four dense three-bit cases. It also checks the cycle, the parity-support counterfeit and 512 phase-decorated two-bit permutations. The numerical examples do not certify the general physical reductions.
