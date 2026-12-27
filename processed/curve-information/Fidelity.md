# The maximum Holevo information under lower bounds on pairwise fidelity

Research draft. Natural logarithms throughout. This problem concerns the classical information in quantum signals. No clock, Hamiltonian, time parameter or spacetime model is assumed.

## 1. The result

Fix positive probabilities $p_i$ summing to one on $n$ labels. For any undirected graph of pairs give numbers $0\le c_{ij}\le1$. A signal is a density operator $\rho_i$ on a common separable Hilbert space. Define root fidelity and Holevo information by

$$
f_{ij}=\|\sqrt{\rho_i}\sqrt{\rho_j}\|_1,\qquad
\chi=\sum_i p_i D(\rho_i\Vert\bar\rho),\qquad
\bar\rho=\sum_i p_i\rho_i .
$$

Here $D$ is quantum relative entropy. Require $f_{ij}\ge c_{ij}$ on the specified edges. There is no physical dimension cap.

**Theorem 1.** The following single finite convex optimization gives the exact answer, including for mixed states on infinite-dimensional spaces.

$$
\boxed{\sup\chi =
\max\{S(G): G\in\mathbb R^{n\times n},\ G=G^\top\succeq0,\
G_{ii}=p_i,\ G_{ij}\ge b_{ij}:=\sqrt{p_i p_j}\,c_{ij}\quad(ij\in E)\}.}
$$

Here $S(G)=-\mathrm{Tr}(G\log G)$ with $0\log0=0$. A pure real ensemble of dimension at most $n$ attains the maximum. Its scalar Gram matrix, weighted by $\sqrt{p_i p_j}$, is the unique maximizing matrix and has **all entries nonnegative**, including unspecified ones. Uniqueness is for the optimizer of the displayed program. It does not identify all implementations.

In particular, given *any* finite mixed ensemble, one can replace it, for the given prior, by pure states with **no larger pairwise Bures angles and no less Holevo information**. Apply the theorem on the complete graph with the observed root fidelities as lower bounds. The replacement need not be a physical channel applied to the originals. Its pairwise fidelities can be strictly greater.

**Why cycles matter.** One can align purifications edge by edge on a tree. A loop may impose incompatible alignments. Here the polar maps can be chosen independently on every edge, because the trace estimate below works around arbitrary walks. Also, taking entrywise absolute values of a positive matrix can destroy positivity starting at size four. The program never requires taking that operation on the optimizer.

## 2. A certificate valid for every ensemble

Let $K$ be real symmetric with off-diagonal entries nonnegative and zero on unspecified edges. For every such matrix,

$$
\chi\ \le\ \log\mathrm{Tr}\, e^K-\sum_i p_iK_{ii}
          -2\sum_{ij\in E}K_{ij}\sqrt{p_i p_j}\, f_{ij}. \tag{1}
$$

Edges are counted once. Substituting $c$ for $f$ gives a computable upper bound.

**Proof.** First take finite-dimensional states. Use the individual support spaces $H_i$ and operators $A_i:H_i\to H$ equal to $\sqrt{p_i}\sqrt{\rho_i}$ restricted to $H_i$. The block Gram operator $\Gamma=(A_i^* A_j)_{ij}$ on the direct sum has the same nonzero spectrum as $\bar\rho$ since $A A^*=\bar\rho$ for the row operator $A=[A_1\cdots A_n]$. Its diagonal blocks are $p_i\rho_i$ on their supports and $\|\Gamma_{ij}\|_1=\sqrt{p_i p_j} f_{ij}$.

Choose $U_{ij}:H_j\to H_i$ from the polar decomposition of $\Gamma_{ij}$ so $\mathrm{Tr}\,U_{ij}^*\Gamma_{ij}=\|\Gamma_{ij}\|_1$, $\|U_{ij}\|\le1$, $U_{ji}=U_{ij}^*$. Set

$$
T_{ii}=K_{ii}I_{H_i},\quad T_{ij}=K_{ij}U_{ij}\ (i\ne j),
\qquad B=\bigoplus_i \log\rho_i .
$$

All logs here are bounded on the individual supports. The Gibbs variational inequality and Golden–Thompson give

$$
\begin{split}
\chi+\sum_i p_iK_{ii}+2\sum_{ij\in E}K_{ij}\|\Gamma_{ij}\|_1
&= S(\Gamma)+\mathrm{Tr}\,\Gamma(T+B)\\
&\le\log\mathrm{Tr}\,e^{T+B}\\
&\le\log\sum_i\mathrm{Tr}\,\rho_i(e^T)_{ii}
\le\log\mathrm{Tr}\,e^K.
\end{split}
$$

For the last step add $aI$ to both $T,K$ so every scalar entry of $K+aI$ is nonnegative. Each block of $(T+aI)^m$ has norm at most the corresponding entry of $(K+aI)^m$ by induction using matrix multiplication and the triangle inequality. Sum the exponential series and cancel $e^a$. Thus $\|(e^T)_{ii}\|\le(e^K)_{ii}$, as required. This is the finite operator form of a known semigroup domination technique [1].

For separable outputs use the channel $X\mapsto P_m X P_m\oplus\mathrm{Tr}((I-P_m)X)|*\rangle\langle *|$ into an increasing finite subspace plus a common orthogonal flag. The outputs converge in trace norm, fidelities cannot decrease, and lower semicontinuity of relative entropy passes the bound to the limit. This avoids differences of infinite entropies. ∎

**More general block form.** The proof actually applies to any finite-dimensional positive block matrix $\Gamma$ of trace one. Use $p_i=\mathrm{Tr}\,\Gamma_{ii}$, discard zero blocks and take $\rho_i=\Gamma_{ii}/p_i$ in $B$. The left side of (1) becomes $S(\Gamma)-\sum_i p_iS(\rho_i)$ and the edge terms use $\|\Gamma_{ij}\|_1$. Equivalently this gives a lower bound on the entropy increase from erasing the off-diagonal blocks in terms of their trace norms.

## 3. Why the certificate is sharp

First suppose no $c_{ij}=1$. There is a strictly feasible positive definite matrix
$(1-\epsilon)vv^\top+\epsilon\,\mathrm{diag}(p)$ for $v_i=\sqrt{p_i}$ and sufficiently small $\epsilon>0$. Compactness gives a maximum. It has full rank since mixing any singular candidate with the strictly feasible matrix gains a positive term of order $\epsilon\log(1/\epsilon)$ from its zero eigenvalues, while changing contributions of the positive eigenvalues by $O(\epsilon)$. Strict concavity gives uniqueness.

Write $G_*$ for the maximizer. Differentiating $S$ in a symmetric off-diagonal coordinate gives $-2(\log G_*)_{ij}$. Increasing this coordinate by sufficiently little is feasible at every edge, so $(\log G_*)_{ij}\ge0$. Both directions are feasible at a slack edge or on a nonedge, so the derivative there vanishes. Thus

$$
K_*=\log G_*,\qquad \mathrm{Tr}\,e^{K_*}=1,\qquad
(K_*)_{ij}\big((G_*)_{ij}-b_{ij}\big)=0\quad(ij\in E).
$$

The same positive exponential series after a diagonal shift shows $G_*$ is entrywise nonnegative. Substitution in (1) yields $\chi\le-\mathrm{Tr}\,G_*\log G_*$. Conversely the columns of $G_*^{1/2}$ divided by $\sqrt{p_i}$ are real unit vectors with the required root fidelities. Their pure ensemble has average entropy $S(G_*)$. This proves Theorem 1 and shows that minimizing the right side of (1) with $c$ substituted for $f$ is an exact dual.

If $c_{ij}=1$, the corresponding states are identical. Merge each connected component of such edges, sum its probabilities and take the maximum of all required lower bounds between each pair of components. Scalar Gram vectors in that component are identical after normalization by Cauchy–Schwarz. Splitting a merged vector back with the original weights preserves the nonzero spectrum. This proves the result including forced equalities. Alternatively the unmerged dual infimum follows by relaxing all unit thresholds to $1-\epsilon$ and using compactness and monotonicity. For zero-probability labels retain them when they mediate constraints. One may take positive priors converging to the desired prior on the same graph, then use compactness of normalized Gram matrices and continuity of finite-alphabet Holevo information in the prior. Simply deleting a zero-weight intermediary need not work.

## 4. Rigidity, loss and dimensions

With $c_{ij}<1$ and a fixed finite-dimensional ensemble, use $K_*,T,B$ as above, $Z=\mathrm{Tr}\,\exp(T+B)\le1$ and $\Omega=\exp(T+B)/Z$. There is an exact identity

$$
\boxed{S(G_*)-\chi=
2\sum_{ij\in E}(K_*)_{ij}\sqrt{p_i p_j}(f_{ij}-c_{ij})
+D(\Gamma\Vert\Omega)-\log Z .} \tag{2}
$$

All three terms are nonnegative. It follows by expanding $D$ and applying complementary slackness. This also bounds the trace-norm distance of $\Gamma$ from the associated Gibbs state by $\sqrt{2(S(G_*)-\chi)}$ by quantum Pinsker. The Gibbs state in this statement depends on the signal ensemble.

**Equality for finite-dimensional mixed signals.** Form the graph of strictly positive off-diagonal entries of $K_*$. On each connected component the signals at equality are, up to a common isometry, the optimal pure signals tensored with a single redundant density operator. Different components have orthogonal spans.

To verify this, equality forces $Z=1$ and $\Gamma=\Omega$. In the shifted walk proof every closed walk with positive scalar weight has real trace against $\rho_i$ at most one after dividing out its scalar weight. Equality forces one for each such walk individually, since the weights are nonnegative, the sum converges absolutely and $\mathrm{Tr}\,e^{K_*}=1$. A contraction $V$ with $\operatorname{Re}\mathrm{Tr}\,\rho_i V=1$ equals identity on $H_i$, by strict positivity of $\rho_i$ there and equality in Cauchy–Schwarz. The two directions of each length-two return force the polar maps on active edges to be unitary between equal-dimensional supports. The longer loops force their products around cycles to be the identity. Identify the support spaces along a tree. Then $T=K_*\otimes I$ within a component.

Equality in finite-dimensional Golden–Thompson for Hermitian matrices forces commutation [2]. Thus the $\rho_i$ in this gauge agree along every active edge. Now $\Gamma=e^{T+B}$ has blocks $(G_*)_{ij}\sigma$ for a single component state $\sigma$ and zero across components. The synthesis maps with this Gram operator agree up to an isometry on their ranges, giving the claim. Conversely these realizations attain equality. In particular with all $p_i>0$ and all thresholds strictly below one, **at least $n$ output dimensions are necessary** for exact attainment. This last fact also follows directly from $\Gamma=\Omega>0$ on the direct sum.

## 5. Concrete cases

* For two states with angle bound $\theta$, the optimum is the entropy of the binary spectrum with product $p_1 p_2\sin^2\theta$. This recovers the standard result.
* For a uniform prior and a common lower bound $c$ on every pair, averaging over permutations gives eigenvalues $(1+(n-1)c)/n$ once and $(1-c)/n$ with multiplicity $n-1$. These are sharp for arbitrary mixed inputs. For fixed $0<c<1$ the answer diverges like $(1-c)\log n$. A diameter bound alone cannot replace path length.
* For a finite connected vertex- and edge-transitive simple graph with adjacency matrix $A$, degree $d>0$, uniform prior and common threshold $0<c<1$, set $G_\beta=e^{\beta A}/Z(\beta)$, $Z=\mathrm{Tr}\,e^{\beta A}$. Its diagonal is $1/n$. Choose $\beta>0$ from $(\log Z)'=dc$. This derivative increases strictly from zero to $d$ by the adjacency spectral variance and the constant top eigenvector. The normalized edge overlaps are then $c$ by symmetry. Formula (1) gives the exact optimum $\log Z-\beta dc$. This solves cycles of any size, including triangles, and hypercubes for a uniform label.
* On a path with positive adjacent thresholds below one every adjacent constraint binds. If an off-diagonal entry of $K_*$ vanished on such an edge, its deletion disconnects the path. $e^{K_*}$ would then have zero at that edge. So the maximizer is the unique exponential of a real symmetric tridiagonal matrix matching the given diagonal and adjacent entries.

**A caution about exact overlaps.** On a three-label path take uniform weights, specified adjacent overlaps $1/\sqrt2$ and a zero lower bound between the ends. Forcing the end overlap to zero makes the weighted Gram matrix singular. Freeing it makes a positive definite matrix feasible and strictly improves the entropy. Theorem 1 solves the lower-bound problem. It does not prove the distinct conjecture about inserting *exact* root fidelities into a three-state matrix [3].

## 6. Sources and verification boundary

1. Güneysu, Milatovic & Truc, [Generalized Schrödinger semigroups on infinite graphs](https://arxiv.org/abs/1306.6062), especially Theorem 2.21. We give the elementary finite-dimensional domination step explicitly.
2. Petz, [A survey of certain trace inequalities](https://doi.org/10.4064/-30-1-287-298), on equality in Golden–Thompson. Only the equality classification requires this stronger equality statement.
3. Fannes, de Melo, Roga & Życzkowski, [Matrices of fidelities for ensembles of quantum states and the Holevo quantity](https://arxiv.org/abs/1104.2271), especially joint purifications and the chain construction. See [Literature.md](Literature.md) for related and subsequent work.

[Domination.lean](Domination.lean) proves the block power and exponential inequalities for equal-sized blocks in any real Banach algebra with norm-one identity. Rectangular blocks embed on one common space by zero extension, using the original exponential on each support by compression. [Gibbs.lean](Gibbs.lean) proves the finite Gibbs inequality from eigenvalues and doubly stochastic squared eigenbasis overlaps, and the certificate given partition and trace accounting. These files do not formalize singular value decompositions, the translation between matrix and spectral data, Golden–Thompson, optimization, the equality case or limits.
