# Can a static pair of records show a current?

[Study 26](README.md) · [Sharp readings](SharpCurrent.md) · [Stationary jumps](StaticSources.md#does-a-stationary-current-force-jumps)

**Yes.** There are ordinary positive density matrices on two copies with equal local states, stationary under the sum of their two Hamiltonians, that reproduce the entire current on every orthogonal pair of rays. In the example below, no fixed channel acting on the system between two sharp readings can reproduce those same signed differences. The labels of the copies tell us which slot is which. They carry no claim about which one existed first.

## A numerical example with an exact proof

Choose the stationary pair

$$
p=(4,7,9)/20,\qquad E=(0,-1,5)
$$

in a common eigenbasis, with $\rho=\operatorname{diag}p$ and $H=\operatorname{diag}E$. Select one vector $(|ij\rangle-i|ji\rangle)/\sqrt 2$ with the following classical probabilities. Here the italic $i$ multiplying a ket denotes the imaginary unit.

| Ordered pair $(i,j)$ | Probability |
| --- | ---: |
| $(0,1)$ | $1/10$ |
| $(1,2)$ | $6/10$ |
| $(2,0)$ | $3/10$ |

Each vector lies in a single total-energy eigenspace. The mixture $\Omega$ has both marginals $\rho$. Its two-slot Born probabilities obey

$$
\operatorname{tr}\Omega(P\otimes Q-Q\otimes P)
=2\operatorname{Im}\operatorname{tr}(P H Q\rho)
$$

for **every** orthogonal pair of rays. Its [Fourier triple](SharpCurrent.md#six-settings) has current $\sqrt3/9$ on each cyclic edge. Larger absolute scales fail even without requiring stationarity of the joint state. [Lean checks the example, the upper limit and the impossibility of any intervening linear response.](formal/FluxCounterexample.lean)

## Exact criterion for arbitrary finite dimension

A quantum coupling is a positive joint density matrix with prescribed reduced states. We use the standard notion in [Cole, Eckstein, Friedland and Życzkowski, §1](https://arxiv.org/pdf/2105.06922v2#page=3). Our constraint fixes signed probability differences on orthogonal projectors. In [Song and Parzygnat, Eqs. (2)–(4)](https://arxiv.org/pdf/2507.14278v3#page=1) the data for causal compatibility are expectations of **products** of outcomes for Pauli observables. Those expectations and the joint probabilities required by sharp readings here are different tests.

For real skew coefficients $A_{ij}=-A_{ji}$ write $L_A(P,Q)=\sum_{ij}A_{ij}\operatorname{Im}(P_{ij}Q_{ji})$. Take $A_{ij}=\tau(p_iE_j-p_jE_i)$ to test a scaled stationary current. In a joint eigenbasis, finding **one** coupling with both marginals $\rho$ and

$$
\operatorname{tr}\Omega(P\otimes Q-Q\otimes P)=L_A(P,Q)
$$

for all orthogonal rank-one $P,Q$ is equivalent to finding real $g_i$ with

$$
\boxed{\ \sum_j |A_{ij}+g_i-g_j| \le 2p_i\quad\text{for every }i.\ }
$$

This is a finite linear feasibility test, using one auxiliary variable per absolute value. The same criterion works if the answer must commute with $D\otimes I+I\otimes D$ for **every** common diagonal $D$. No joint stationarity assumption enters necessity.

### Necessity

1. Test the energy labels themselves. The real populations $s_{ij}=\Omega_{ij,ij}$ must be symmetric. Their row sums are $p_i$.
2. Rephase the two projectors together with independent fourth roots of unity on every coordinate. These mathematically varied tests leave $L_A$ unchanged. Average the equalities. In a summand $\Omega_{ij,ab}P_{ai}Q_{bj}$ the phases survive only for $(a,b)=(i,j)$ or $(j,i)$. The diagonal contribution cancels by symmetry. The surviving skew is $L_B$ with $B_{ij}=2\operatorname{Im}\Omega_{ij,ji}$.
3. The [triangle criterion](SharpCurrent.md#which-stationary-pairs-even-have-a-current) applied to $B-A$ gives $B_{ij}=A_{ij}+g_i-g_j$. Positivity gives $|B_{ij}|\le s_{ij}+s_{ji}=2s_{ij}$. Summing proves the stated bound. This includes joints with arbitrary extra coherences.

### Sufficiency

Set $B_{ij}=A_{ij}+g_i-g_j$. For each pair of distinct labels, take the following block in order $|ij\rangle,|ji\rangle$.

$$
\frac12\begin{pmatrix}|B_{ij}|& i B_{ij}\\-i B_{ij}&|B_{ij}|\end{pmatrix}.
$$

Put $p_i-\sum_j |B_{ij}|/2$ on $|ii\rangle$. All unspecified entries vanish. Each two-dimensional block has eigenvalues $0,|B_{ij}|$. The remaining diagonal entries are nonnegative by the test. The two partial traces are both $\rho$ and the blocks only mix equal total energies. The skew is $L_B$. Subtracting $g_i-g_j$ changes no orthogonal test since the row and column sums of $\operatorname{Im}(P_{ij}Q_{ji})$ vanish. This construction also works for higher-rank orthogonal projections.

## Consequences

* **Three levels.** Put $t=A_{01}+A_{12}+A_{20}$. For normalized $p$, the condition reduces to $|t|\le \min(1,2(1-\max_i p_i))$. Indeed, the absolute values of the three edge coefficients sum to at least $|t|$ and each pair incident on $i$ sums to at most $2p_i$. Conversely, reserve at least $\max(0,|t|-2p_i)$ on the edge opposite $i$. These minima sum to at most $|t|$, so distribute the remainder and use a common sign. The resulting three coefficients have the correct triangle sum.
* **Unoccupied levels.** One zero population $p_k=0$ forces every coefficient incident on $k$ to vanish after the adjustment. Thus the other adjusted coefficients are uniquely $A_{ki}+A_{ij}+A_{jk}$. If two unoccupied levels have different energies and any level is occupied, this is impossible at nonzero $\tau$.
* **An arbitrarily small scale.** Conversely, if every unoccupied level has the same energy $E_*$, choose $g_i=-\tau p_i E_*$. Then all entries incident on unoccupied levels vanish. Scale the finitely many remaining entries down until they fit. With no empty levels take $g=0$. A pure eigenstate with a nonzero current therefore fails this test, while every full-rank state passes for sufficiently small $|\tau|$.

## What this does and does not explain

This result says which ordered **correlations** are compatible with a static state. It supplies neither the two copies from the original pair nor physical access to all of the specified probes. Reading the first factor as the past would add an interpretation. Exchanging the two factors reverses the signal without changing either marginal. A time-independent state can encode the same oriented statistic that one might have wanted to use as evidence of physical motion.

## Verification

* [Joint probabilities](formal/FluxRecord.lean), [population symmetry and positivity](formal/FluxBalance.lean), [rephasing](formal/FluxRephase.lean) and [extraction](formal/FluxExtraction.lean).
* [Necessity and conservation](formal/FluxBudget.lean), [explicit stationary density](formal/FluxCoupling.lean) and [if and only if](formal/FluxEquivalence.lean).
* [Three-level elimination](formal/FluxTriangle.lean), [zero-weight rows](formal/FluxVacancy.lean), [nonzero scale](formal/FluxDark.lean) and [specific example](formal/FluxCounterexample.lean).
* [Numerical cross-check](checks/joint_current.py) maximizes the scale by linear programming, constructs the density, checks positivity, both marginals and stationarity, and compares the two-slot Born calculation directly with the current. Additional tests average arbitrary coherences. The optimization checks finite examples independently of the proof.
