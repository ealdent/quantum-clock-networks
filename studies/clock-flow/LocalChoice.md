# Which changes can a resident make?

[Study 26](README.md) · [Deriving the individual laboratories](TwoCosts.md) · [Adding an apparatus](WriteEnergy.md) · [Two-site control](JointChoice.md)

**One-site operations that keep every possible input in the ground space give a strict order in the two-cost model.** A legal basis word can be taken to another with certainty exactly when every bit set in the source is also set in the target. Even a nonzero amplitude is impossible in the other cases, including through intermediate superpositions. A physical requirement on the apparatus [changes this answer](WriteEnergy.md).

For example, with two bits the legal words are $01,10,11$. Both $01$ and $10$ can go to $11$. Neither can go to the other. No ordered list of instants figures in this test. A directed relation on alternatives is already present. Whether it describes a sequence of experiences is a further question.

## A general locality rule

Let the allowed sector of a bipartite system be the span of all product basis vectors $|i,b\rangle$ with $b\in F_i$. A local operation acts on the first index alone. Describe a channel with its outcome labels refined into Kraus matrices $K_u$, with $\sum_u K_u^\dagger K_u=I$. Require preservation of the sector on every legal input, including superpositions.

$$
 \boxed{(K_u)_{ji}\ne0\ \Longrightarrow\ F_i\subseteq F_j.}
$$

This is necessary and sufficient. For necessity apply the map to $|i,b\rangle$ for every $b\in F_i$. The weight outside the sector is a sum of nonnegative squared amplitudes, so every such amplitude must vanish. Sufficiency follows by linearity. The test even handles channels with outcomes discarded. It is independent of the choice of Kraus representation.

For any occupied $i$, inclusion is equivalent to the existence of a legal local channel sending $i$ to $j$ with certainty. Measure the first index in its basis and replace $i$ with $j$, leaving all other labels unchanged. This need not preserve coherences. If a **unitary** is required, the exact condition is $F_i=F_j$. Swapping identical fibres works. To see necessity, let
$$
 T_{ji}=\sum_u |(K_u)_{ji}|^2,\qquad p'=Tp.
$$
For each $b\in F_j\setminus F_i$, the indicator $f_a=1_{b\in F_a}$ never decreases along an allowed entry. Thus
$$
 T_{ji}p_i\le\sum_a f_a(p'_a-p_a)
  =\sum_{a,c}T_{ac}p_c(f_a-f_c).
$$
Every strict move disturbs any stationary candidate population with positive mass at its source. This excludes the move for unital channels, since they fix the uniform population. For a diagonal ensemble on the legal sector the $p_i$ can be taken to be its first-party marginal. In a normalized distribution the shift of this indicator is bounded by the total variation of the marginal. Off-diagonal coherences require more than this population argument.

An empty $F_i$ describes no legal source. The matrix-entry and channel statements about that column are algebraically meaningful, but provide no example of a transition within the sector.

## Return to the two costs

Use the recovered qubit basis in which the $+1$ eigenvector of each $X_d$ is called 0 and its $-1$ eigenvector is called 1. For sign word $s$, write the unnormalized vector
$$
 W_s(j)=\prod_k(-1)^{s_k\,\mathrm{bit}_k(j)} .
$$
These are mutually orthogonal with squared length $N$ and $\sum_s W_s W_s^\dagger=N I$. The constant word $W_0$ spans the excited line. Every other word is legal.

At one site, $F_0$ consists of all nonempty remote words. $F_1$ consists of all remote words. The matrix allowed in one Kraus branch therefore has the form
$$
 M=\begin{pmatrix}\alpha&0\\ \beta&\delta\end{pmatrix}.
$$
There is also a direct test in the original cost coordinates. If $A$ denotes the recovered embedding of $M$ in this sign basis, $P A(I-P)=0$ holds exactly when $M_{01}=0$. It says that all column sums of $A$ are equal. These sums are $M_{00}\pm M_{01}$. The embedding carries complete local channels to complete channels on the full space.

### Arbitrarily many factors and intermediate superpositions

Every nonzero entry in the word basis respects inclusion of the set of 1 bits. The product of any two matrices with this support has the same property. Insert $\sum_s W_sW_s^\dagger/N=I$ between them. If a required 1 is missing at the output, every summand vanishes individually. Sums and conditioning on particular branches cannot help. Conversely, for any allowed pair $s,t$ the product of the local matrix units $|t_k\rangle\langle s_k|$ is a single matrix unit $|t\rangle\langle s|$. Each local unit is a branch of a complete legal channel. For the other input at each site one can always report a different label and prepare 1. The selected branch has probability one on $s$. These particular factors act at distinct sites and commute.

This proves the exact relation for one-site channels and their products. A product here describes an operator or the branch of a hypothetical protocol. We have not assumed that each factor is available to a resident under a closed laboratory Hamiltonian. Neither an actual use of the protocol nor how long it takes follows.

## Can the total energy and state alone determine this order?

Keep $H=NI+P$ and $\rho=(I-P)/(N-1)$ exactly fixed. For **any** permutation $e$ of the words fixing 0, define $U W_s=W_{e(s)}$. Change both terms by conjugation with $U$. Their sum and density are unchanged. The matrix test in [TwoCosts](TwoCosts.md) carries the two-cost laboratories along with $U$. In the original coordinates the new reachability condition for $s,t$ is inclusion for $e^{-1}(s),e^{-1}(t)$.

In dimension four, exchange the target $11$ with the other singleton while fixing the source singleton and the blank. Keep the question about the **original physical vectors** fixed. Now source and target are incomparable in the new coordinates. The former certain change has zero amplitude for every allowed branch. The worlds are related by a symmetry if all questions, including the target, are rotated too. The point is precisely what happens when we hold the question fixed.

## Proof boundary

* [SectorCells](formal/SectorCells.lean), [SectorBalance](formal/SectorBalance.lean) and [SectorUnitary](formal/SectorUnitary.lean) prove the support equivalence, probability rule, complete channels, quantitative disturbance and reversible criterion.
* [SectorBridge](formal/SectorBridge.lean) and [SectorLift](formal/SectorLift.lean) connect the actual cost-coordinate matrices, the forbidden projector, the sign-basis criterion and trace preservation.
* [CostWord](formal/CostWord.lean), [CostSupport](formal/CostSupport.lean), [WordProduct](formal/WordProduct.lean) and [WordWrite](formal/WordWrite.lean) prove the word identities, coherent product obstruction and matrix-unit construction. The inductive construction uses two Kraus labels per site. The support argument for each legal matrix and the product lemma allow arbitrary labels.
* [WordPermute](formal/WordPermute.lean) and [WordAlternatives](formal/WordAlternatives.lean) prove the simultaneous changes, fixed data and explicit disagreement. [static_operations.py](checks/static_operations.py) checks examples in the full matrices.
* The interpretation of Kraus matrices as quantum operations, summing probabilities for discarded outcomes, and physical permission to implement or compose them are distinct from the matrix theorems.
