# What can a stationary constraint tell us about time?

**A cyclic product can express a consistency condition.** It says how a state must agree with itself around a loop. To infer that a clock was read and that a later device used the result, one also needs a physical preparation, an allowed intervention and a readable memory. The closest mathematical comparisons concern which of these ingredients each construction supplies.

## From diagonal perturbations to an order

For a finite Hermitian matrix $H$, the coefficient of $\prod_{i\in S}t_i$ in $\det(H+\operatorname{diag}t)$ is the principal minor on the complementary sites. Even this entire polynomial is unchanged by transposition. For irreducible matrices, a sequence of cut-transposes and diagonal equivalence characterizes equality of all corresponding principal minors. A cut here has rank-one cross blocks. [Chatterjee et al., Theorem 1.1 and pp. 3–4](https://arxiv.org/pdf/2410.01961v1#page=3)

**Why the reference site matters.** Use coordinates where the unperturbed null vector equals one on each probed site, including the reference. Delete the reference row and column, invert the remaining matrix assuming it is nonsingular, and restrict this inverse to the other probed sites to obtain $K$. Write $T=\operatorname{diag}(t_i)$ for their detunings and $e$ for the all-ones column. Normalize the reference amplitude to one. The other probed amplitudes solve $x=e-KTx$, so the reference detuning needed to restore zero energy is $-f$, where $f=e^\dagger Tx$. Define

$$
f=e^\dagger T(I+KT)^{-1}e,\qquad D=\det(I+KT),\qquad
B=\begin{pmatrix}0&e^\dagger\\ e&K\end{pmatrix}.
$$

Block elimination and the rank-one determinant identity give

$$
\det(I+B\operatorname{diag}(-u,T))
=\det(I+(K+uee^\dagger)T)=D+uDf.
$$

The **whole response near zero** therefore determines all principal minors of the bordered matrix $B$. The polynomial has degree at most one in each variable. Its constant coefficient is 1, the coefficient of $u$ is zero and every $ut_i$ has coefficient 1. In any factorization, variables must split between factors. The mixed coefficients force every $t_i$ into the factor containing $u$. Thus $D$ and $Df$ are coprime, and the reduced fraction for $f$ fixes both because $D(0)=1$. The proof works on each restricted subset.

**Which comparisons distinguish a cycle?** Equal spectra for all principal triples of a Hermitian matrix of size at least five allow a constant upper triangle with conjugate lower triangle, or $i$ times a skew sign matrix, up to permutation, diagonal phases, shift and scaling. The second possibility admits arbitrary tournaments. [Attas, Boussaïri and Souktani, Lemmas 3.1 and 3.3 and Theorem 3.2](https://arxiv.org/pdf/1907.05817v2#page=5) Related classifications use sums of products around cycles. [Huang and Oeding, Theorems 3.6 and 3.9](https://arxiv.org/pdf/1510.02515v2#page=13)

In the response above, suppose $K_{ij}=h+ib s_{ij}$ off the diagonal, with $s_{ij}=-s_{ji}=\pm1$. Orient each pair $i\to j$ when $s_{ij}=1$. The coefficient of $t_it_jt_k$ in $e^\dagger TKTKTe$ sums six open paths. It equals $6h^2+2b^2$ when the arrows fit one linear order and $6h^2-6b^2$ when they form a directed triangle. The distinction survives at $h=0$, where removing the diagonal of $K$ leaves a skew matrix with vanishing odd determinants. Among four or more sites some vertex has two outgoing or two incoming edges, giving an ordered triple. Thus equality across triples at $b>0$ excludes every directed triangle and forces transitivity. This identifies the **existence** of an ordering. For a common diagonal, every relabelling of that order gives the same scalar response, since each minor of $B$ depends only on the subset size and whether it contains the reference.

## From an order to a product

* **Exact scalar precedent.** Sierra assumes ordered sites and a kernel $g+i\eta\,\operatorname{sign}(n-m)$. Subtracting neighboring equations and matching the endpoints gives $\prod_n(\epsilon_n+i\eta/2)/(\epsilon_n-i\eta/2)=(g+i\eta)/(g-i\eta)$. Scalar factors can be permuted freely. [Sierra, §V, Eqs. (78)–(84)](https://arxiv.org/pdf/math/0510572v2#page=22)
* **Matrix steps.** In a periodic first-order system $v'=rv$ with the value at a jump defined by the mean of its two limits, an atom $A$ of the matrix measure $r$ gives $(I-A/2)v^+=(I+A/2)v^-$. For skew-Hermitian $A$ this is a unitary Cayley step. If $r$ consists solely of finitely many such atoms per period, a nonzero periodic solution requires a nonzero fixed vector of the ordered product. This specialization uses a given periodic coordinate. [Campbell and Weikard, §§2–3, Hypothesis 3.2](https://arxiv.org/pdf/2301.07212v1#page=6)
* **Time discretization and wiring.** The same rational map approximates the exponential to second order for a supplied time increment. [Donís Vela et al., Eq. (2.6)](https://arxiv.org/pdf/2201.02235v3#page=6) Quantum feedback networks also compose noncommuting Cayley factors and eliminate internal connections by Schur complements under invertibility assumptions. Their wiring specifies which output feeds which input. [Gough, Theorem 3 and Proposition 5](https://arxiv.org/pdf/1605.02641v2#page=10)

**What extra access would reveal the order?** Suppose the same response formula holds for block detunings on a probe, with $K$ acting only on sites. Set $T_i=xX$ and $T_j=yY$ for Pauli matrices $X,Y$. Expanding the inverse at zero gives

$$
[xy]f=-h(XY+YX)-ib s_{ij}(XY-YX)=2b s_{ij} Z.
$$

The two signs have the same pair of eigenvalues. Telling them apart from this coefficient requires a calibrated probe axis or equivalent information. The scalar experiment alone supplies neither that axis nor the physical ability to apply the two couplings.

## What carries the records?

| Construction | Physical input and scope |
| --- | --- |
| Stationary histories | An ideal translation clock, ordered triggers and initially ready memories reproduce sequential outcome probabilities in a generalized stationary state. [Giovannetti, Lloyd and Maccone, Eqs. (1)–(2), (44)–(46)](https://arxiv.org/pdf/1504.04215v3#page=6) A finite Feynman clock can encode an ordered circuit in a ground state. Its hopping terms also implement the inverse gates on backward steps. [Nagaj, §II, Eqs. (3)–(8)](https://arxiv.org/pdf/0908.4219v3#page=3) |
| Interventions | Histories with multiple clocks can include independently chosen operations by postulating each agent's time of action and input and output roles. [Baumann et al., §IV A, postulate U.3](https://arxiv.org/pdf/2105.02304v2#page=9) In a continuous clock model with finite bandwidth, explicitly coupling the memory can make the conditional equation depend on other clock readings. The discrete alternative uses a different constraint. [Hausmann, Schmidhuber and Castro-Ruiz, Eqs. (15)–(16), (25), Appendix D](https://arxiv.org/pdf/2308.10967v4#page=6) |
| Flux and scattering | Conjugating a stationary solution of a real Schrödinger equation reverses its probability currents while preserving position densities. [Schild, pp. 9–11](https://arxiv.org/pdf/1808.04643#page=9) Stationary detector amplitudes can sum over encounter orders, with the incoming detector state fixed by boundary conditions. [Halliwell, Eqs. (2.18)–(2.25), §3C](https://arxiv.org/pdf/gr-qc/0008046v2#page=12) A 2026 preprint extracts a crossing duration and finite probe transitions in a specified positive-frequency sector with an incoming ground channel and chosen sections. [Berkimbayev, Eqs. (47)–(50), (56)–(58)](https://arxiv.org/pdf/2608.19261v1#page=4) |

**Exact switching is a strong demand.** Under a fixed self-adjoint Hamiltonian bounded below, the probability of a fixed positive effect in a unitary orbit either vanishes identically or is nonzero almost everywhere. Apply the same result to the complementary effect for perfect retention. The theorem concerns evolution under that generator. Spatial conditioning, isolated sample times and small errors require separate arguments. [Hegerfeldt, Theorem 2](https://arxiv.org/pdf/quant-ph/9809030v1#page=6) A finite clock can approximate a controlled gate over a specified window under a time-independent Hamiltonian with a prepared clock packet. [Woods, Silva and Oppenheim, Result 4](https://arxiv.org/pdf/1607.04591v4#page=9)

## Can static data supply a flow and an irreversible record?

For a Gibbs state, modular flow recovers Hamiltonian evolution with time rescaled by inverse temperature. Identifying modular flow with physical time in general is a further hypothesis. [Connes and Rovelli, p. 14 and Eqs. (42)–(44)](https://arxiv.org/pdf/gr-qc/9406019v1#page=14)

A stronger reconstruction starts with nested observable algebras $N\subset M$ and a common cyclic and separating vector. Assume $\Delta_M^{it}N\Delta_M^{-it}\subseteq N$ for $t\le0$. The modular operators then determine a positive translation generator. Its translations $\gamma_s$ preserve the vector state $\omega$, carry $M$ into itself for $s\ge0$ and satisfy $\gamma_1(M)=N$. The one-sided inclusion is an input. [Araki and Zsidó, Theorem 2.1](https://arxiv.org/pdf/math/0412061v3#page=7)

Two limitations follow. First, a flag $R\in M$ satisfying $\gamma_s(R)\ge R$ must obey equality, since the positive difference has zero expectation in a faithful state. Second, there are explicit examples where $M\cap N'=\mathbb C I$. No informative flag in $M$ then commutes with **every** later observable in $N$. Commutation with a selected subset is weaker. [Lechner and Scotford, Definition 2.3 and Theorem 4.3](https://arxiv.org/pdf/2111.03172v1#page=10)

Starting instead with a persistent sequence of records, one can assign duration $-\sigma\log p$ to an outcome of conditional probability $p$ under probability-only dependence, additive refinement and regularity. The sequence and calibration still need physical justification. [Martellini, 2026 preprint, Assumption II.1 and Theorem IV.1](https://arxiv.org/pdf/2607.25307v3#page=5)

This is a selective comparison of mathematical assumptions. It establishes neither publication priority nor experimental validation.
