# Can making signals more alike increase the information they carry?

**There is a direct match to a question in the literature.** [Jozsa and Schlienz, §5, p. 11](https://arxiv.org/pdf/quant-ph/9911009#page=11) ask how much entropy a quantum ensemble can attain if each pair of signals becomes at least as parallel. The [graph theorem](../../processed/curve-information/Fidelity.md) gives an exact finite optimization for that question when the output dimension is free. A separate conjecture on p. 10 is false. The counterexamples below also follow from established entropy bounds. These conclusions concern the arXiv version. The search establishes neither continued open status nor priority.

## The optimization already in the notes

Keep the label probabilities $p_i>0$ fixed. For pure signals the entropy of the average state equals the Holevo information $\chi$, which bounds the information a receiver can recover in one measurement. Set $c_{ij}$ to the magnitude of the original inner product of signals $i,j$. With the weak inequalities in [their condition ENS1 and definition of deformation](https://arxiv.org/pdf/quant-ph/9911009#page=3), the answer in nats is

$$
\max_G -\operatorname{Tr}(G\log G),\qquad
G=G^\top\succeq0,\quad G_{ii}=p_i,\quad G_{ij}\ge\sqrt{p_i p_j}\,c_{ij}.
$$

The real matrix $G$ describes weighted inner products. Its square root supplies optimal pure states in at most as many dimensions as labels. Requiring strict increases when every $c_{ij}<1$ gives the same supremum by mixing $G$ slightly with the matrix of identical signals. A smaller fixed dimension can exclude the optimizer.

The substantive extension in the notes allows mixed signals, with lower bounds on root fidelities on any chosen pairs. The proof aligns each pair separately and bounds the contributions of walks around loops. [Fannes and coauthors, Proposition 8](https://arxiv.org/pdf/1104.2271) already align along a chain. [Güneysu, Milatovic and Truc, Proposition 2.20 and Theorem 2.21](https://arxiv.org/pdf/1306.6062) give related heat kernel bounds. The additional step is identifying a tight information bound and constructing an ensemble that attains it.

## Deductions from the comparison

[Jozsa and Schlienz, Theorem 2 and the conjecture that follows](https://arxiv.org/pdf/quant-ph/9911009#page=10) distinguish two changes. **D1** increases all overlap magnitudes and increases entropy. **D2** decreases both. The test below works whether every pair must change strictly or ties are permitted. The change in entropy is strict. The authors conjecture that both changes are possible even in the exceptional cases with real triple product. The following argument completes the test for three independent pure signals with nonzero overlaps and fixed positive priors. It leaves their theorem intact.

Write $G$ for the original weighted Gram matrix and consider the phase of $G_{12}G_{23}G_{31}$. Changing individual vector phases preserves this product.

* **Nonreal product.** Both changes exist by their Theorem 2(a).
* **Positive product.** Choose phases making all entries positive. D2 exists by their Theorem 2(b). D1 exists exactly when some off-diagonal entry of the matrix logarithm $\log G$ is negative. Indeed the entropy derivative for increasing the symmetric pair $ij$ is $-2(\log G)_{ij}$. Positive definiteness allows a small increase there and smaller increases everywhere else. Conversely, if all these logarithm entries are nonnegative, concavity rules out a gain for any real entrywise increase. For three signals one can replace a competing Gram matrix by its entrywise modulus. This preserves positivity and can only increase entropy, since only the determinant can increase among the characteristic coefficients. See the [pure-state argument after Conjecture 1](https://arxiv.org/pdf/1104.2271#page=11).
* **Negative product.** Choose phases making every off-diagonal entry negative. D1 exists by Theorem 2(b). D2 is impossible. For any candidate $H$ with smaller magnitudes, $|I-H|\le I-G$ entrywise. Multiplying along closed walks gives $\operatorname{Tr}(I-H)^k\le\operatorname{Tr}(I-G)^k$. For any density matrix $X$ the convergent expansion

$$
S(X)=\operatorname{Tr}(I-X)-\sum_{k\ge2}\frac{\operatorname{Tr}(I-X)^k}{k(k-1)}
$$

therefore gives $S(H)\ge S(G)$, even for singular competitors.

For concrete counterexamples use three equally likely unit vectors with all off-diagonal inner products $+1/4$ or all $-1/4$. The positive case has spectrum $(1/2,1/4,1/4)$ and off-diagonal logarithm entries $(\log 2)/3$, excluding D1. The negative case has spectrum $(1/6,5/12,5/12)$, excluding D2. Both have purity $3/8$. These are the upper and lower entropy extremes at that purity from [Berry and Sanders, Corollary 1](https://arxiv.org/pdf/quant-ph/0305059#page=10). Increasing magnitudes increases purity, and both extremal entropies decrease with purity in their respective ranges.

**Optimizing the probabilities still allows a reversal.** An [Atlas Lean contribution](https://github.com/facebookresearch/atlas-lean/pull/50452) reports an equal-prior example with common overlap magnitude rising from $1/2$ to $5/8$ and average spectra changing from $(0,1/2,1/2)$ to $(3/4,1/8,1/8)$. This also answers a second question in §5. Take all signed inner products to be $-1/2$ in the first triple and $+5/8$ in the second. These Gram matrices give those spectra after division by three. Permutations preserve each Gram matrix, so entropy is symmetric in the probabilities and concavity makes uniform probabilities optimal. Capacity thus rises by $\log(32/27)/4$ nats.

## Why the exact fidelity conjecture is different

[Fannes and coauthors, Conjecture 1](https://arxiv.org/pdf/1104.2271#page=10) use the **actual** three-state weighted root-fidelity matrix. The graph optimizer can increase entries and give a looser bound. The [trureturing report](https://www.trureturing.org/research/fannes-demelo-roga-zyczkowski-2012-root-fidelity-holevo-bound/) claims a separate Lean proof, identifies an unfinished audit and asks about extensions beyond three. Its proof was not independently verified here.

**A four-state check derived here.** Even positive definiteness cannot rescue the exact formula in general. Take four equiprobable pure states with unweighted Gram matrix $I+tA$, where $0<t<1/2$ and $A$ is a four-cycle adjacency matrix with one edge negative in both directions. Its eigenvalues are $1\pm\sqrt{2}t$ twice each. Taking entrywise magnitudes gives $1\pm2t,1,1$. Both matrices are positive definite. After division by four, the signed matrix has strictly higher entropy. Indeed for $f(x)=(1+x)\log(1+x)+(1-x)\log(1-x)$ the difference is $[f(2t)-2f(\sqrt2t)]/4$. The quadratic terms cancel and every higher even term is positive. Compare the cycle construction in [Wang and Guo, supplementary Eq. (22)](https://arxiv.org/pdf/2612.22054#page=15). The original conjecture stops at three.

## Two further results worth checking

**Gaussian sensing.** [Sensors, Theorem 3](../../processed/curve-information/Sensors.md) optimizes $\chi$ over locally Bures-Lipschitz encodings under a mean squared speed budget. For one Gaussian variable let $s$ be its variance times the budget on four times squared Bures speed. Translated Gaussian packets attain thermal entropy at mean occupation $(\sqrt{1+s}-1)/2$. The same packets give $\tfrac12\log(1+s)$ in one position readout. The latter ceiling follows from [Efroimovich’s inequality](https://people.eecs.berkeley.edu/~courtade/pdfs/CourtadeLee_Barron2025.pdf#page=6). The stronger claim concerns optimal encoding across arbitrary mixed families. [Górecki and coauthors](https://arxiv.org/pdf/2403.10248) bound information by integrated sensitivity and [Ren, Chen and Guo, Theorem 1](https://arxiv.org/pdf/2607.28961#page=3) treat independent bounded inputs.

**Peak-limited light.** For pure coherent signals on a bounded real amplitude interval, infinite optimal support already follows from [Shirokov’s optimal average state condition](https://arxiv.org/pdf/quant-ph/0510073) and linear independence of distinct coherent states. The [optical notes](../../processed/curve-information/Optics.md) and [carrier proof](../../processed/curve-information/readout/OpticalSupport.md) go further. The unique optimal law gives mass to both endpoints and concentrates on a set of zero logarithmic capacity and Hausdorff dimension zero. Its closure can be larger. Whether the law consists entirely of atoms remains unresolved here. [Tanggara and coauthors, Conjecture 1 and Proposition 3](https://quantum-journal.org/papers/q-2024-01-04-1218/pdf/#page=5) count radii with unrestricted phase. Their conjecture concerns a different alphabet.

## Verification boundary

The [stored Lean audit](../../processed/curve-information/verification.txt) covers [block exponential domination](../../processed/curve-information/Domination.lean), a [Gibbs certificate assuming the partition and trace comparisons](../../processed/curve-information/Gibbs.lean), [scalar thermal inequalities](../../processed/curve-information/Gaussian.lean) and [finite optical estimates](../../processed/curve-information/readout/Alphabet.lean). The graph optimization, continuum reduction, optical support theorem and deductions in this report are written arguments. There was no new Lean build or independent expert review in this comparison.
