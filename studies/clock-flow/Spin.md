# How well can finite matter imitate the shift?

[Study 26](README.md) · [One-sided response](Arrow.md) · [Finite errors](WeakTests.md)

A finite system can **beat the infinite one-sided ceiling on every specified finite list of consecutive returns**, if we optimize the system for that list. A different full-rank finite example matches the infinite maximum exactly and sends a signal back at a later test. The distinction between one fixed system and changing systems is observable.

## 1. Exact price of a finite test

Use the real forms, the skew contraction $R$, the positive defect $C$, $T=C-R$, $U=-T^2$, and $s_k=\langle b,RU^ka\rangle$ from [Arrow](Arrow.md). The vectors have norms at most one. Let $N\ge0$ be the number of silent returns. Put
$$
m=N+2,\qquad t=\frac{\pi}{2m},\qquad h=\cos t,\qquad p=h^m.
$$

Then the exact answer is
$$
\boxed{\ \max\{|s_{-1}|: s_0=\cdots=s_{N-1}=0\}=\frac{1}{2p}\ }.
$$

| Silent returns $N$ | 0 | 1 | 2 | 8 | 100 | All |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Largest signal | 1 | .769800 | .686292 | .565940 | .506085 | .5 |

The finite excess above $1/2$ is $\pi^2/(16m)+O(m^{-2})$. The unrestricted maximum includes states with a pure component. Section 4 specifies the effect of requiring full rank.

**Mathematical precedent.** The sharp scalar constant $p$ is the 1979 [Lachance–Saff–Varga extremum](https://www.math.kent.edu/~varga/pub/paper_113.pdf#page=1) for the constant term of a polynomial of degree at most $m-1$ that vanishes at 1 and is bounded by one on the circle. See also [Bergman and Rubin, Eq. (8)](https://arxiv.org/pdf/2309.02047#page=3). Here is a direct two-row proof within the response problem, with explicit optimal qubit states and a converse for finite systems. We assign no priority to the polynomial constant.

Write $V=-U=T^2$, $b_*=UTb$, $M_k=\langle b_*,V^k a\rangle$. Then
$$
M_k-M_{k+1}=2(-1)^k s_{k-1}.
$$
The constraints give $M_1=\cdots=M_{m-1}=r$. Write $D=M_0-r=2s_{-1}$. Starting at $(x_0,y_0)=(a,0)$ use the following algebraic recursion $m$ times
$$
\binom{x_{j+1}}{y_{j+1}}=
\begin{pmatrix}h&-\sin t\,V\\ \sin t&hV\end{pmatrix}
\binom{x_j}{y_j}.
$$
It preserves the sum of squared norms. It is a way of evaluating polynomials, with no intervention at an intermediate step. The first component is $P(V)a$ where $P$ has degree at most $m-1$, constant term $h^m$, and $P(1)=\cos(mt)=0$. Thus
$$
\langle b_*,x_m\rangle=pD,\qquad |pD|\le1.
$$
For clarity, the same polynomial attains the classical scalar extremum. The reverse inequality for that extremum follows by applying any candidate polynomial to the attaining example below. The argument does not need an extremal polynomial theorem as a premise.

## 2. The attaining system

For $j=1,\ldots,m-1$ set
$$
\beta_j=\frac{j\pi}{m},\qquad
\theta_j=\arccos\frac{\cos\beta_j}{h},\qquad
w_j=e^{2i\theta_j},\qquad
\mu_j=\frac{\sin^2\beta_j}{m h^2\sin^2\theta_j}.
$$
Each label $j$ holds a single qubit. Choose $d_j=\theta_j$ modulo $\pi$ with $|d_j|\le\pi/2$. The state is the classical mixture of $\rho_{d_j}$ from [Arrow, §4](Arrow.md) with probabilities $\mu_j$. The two binary observables in block $j$ are
$$
a_j=X(1),\qquad b_j=X(-e^{-3id_j}P_j),\qquad P_j=(-1)^j e^{im\theta_j}.
$$
Now $V$ multiplies by $w_j$, and $b_*$ has coefficient $P_j$ on that plane. The Cauchy–Schwarz step in the upper bound can be sharp.

Here are two checks of the formulas.

**Normalization.** For $\beta=\beta_j$, the second-order sine recurrence telescopes to
$$
2(h-\cos\beta)\sum_{k=1}^{m-1}\cos(kt)\sin(k\beta)=\sin\beta.
$$
The endpoint terms use $\cos(mt)=0$ and $\sin(m\beta)=0$. Multiply by $\sin\beta$ and sum in $j$. The discrete sine columns are orthogonal with squared norm $m/2$, giving
$\sum_j\sin^2\beta_j/(h-\cos\beta_j)=mh$. Average this expression with its reflection $j\mapsto m-j$ and divide by $mh$. This proves $\sum_j\mu_j=1$.

**Moment test.** Define
$$
F(k,l)=\sum_{j=1}^{m-1}
\sin\beta_j\,\frac{\sin(k\theta_j)}{\sin\theta_j}\sin(l\beta_j).
$$
For $1\le l<m$, $F(k,l)=0$ when $0\le k<l$ and $F(l,l)=m/(2h^{l-1})$. Indeed the first two rows follow from zero and the sine orthogonality. The recurrence
$h(F(k+1,l)+F(k-1,l))=F(k,l+1)+F(k,l-1)$
and the zero boundary columns prove both claims by induction. Extend to negative $k$ by oddness. Direct subtraction of the two cosine moments gives
$$
M_k-M_{k+1}=\frac{2}{mh^2}F(m-1-2k,m-1).
$$
This is $1/p$ at zero and vanishes for $1\le k\le m-2$. No limit is required.


## 3. What is uniquely determined?

Take positive equality. Then $b_*=x_m$, $y_m=0$, and both ports have unit norm. On the cyclic subspace of $a$, write $V$ as multiplication by $z=e^{2i\theta}$. The lower entry of the first column of the $m$th power in §1 is
$$
Y(z)=\sin t\, e^{i(m-1)\theta}\,\frac{\sin(m\beta)}{\sin\beta},
\qquad \cos\beta=h\cos\theta .
$$
This follows by dividing the matrix by $e^{i\theta}$ and applying its determinant-one characteristic equation. For $0\le\theta<\pi$ the denominator is nonzero. Its $m-1$ roots are precisely the $w_j$. At each root the full power equals $P_j I$. Thus the spectral measure of $a$ is supported there, and the detector phase is fixed.

The masses are forced too. The moments are real by conjugate symmetry. For each root multiply its unknown mass by $\overline{P_j}(1-w_j)$. The first $m-1$ moments of these quantities are $1/p,0,\ldots,0$. The distinct nodes give an invertible Vandermonde matrix. Section 2 already provides a positive solution, hence all nodes occur with exactly those masses. This only fixes the part visible from the given ports. There can be unrelated spectators or extra multiplicities.

The number of responding real directions has a useful sharp lower bound. Take the $N+1$ vectors $U^j R a$ and test them against $U^i U b$, $0\le i,j\le N$. The upper triangle above the diagonal vanishes and the diagonal equals $s_{-1}$. These vectors are independent even for a smaller nonzero signal. In finite dimensions a real skew form has even rank. Consequently
$$
\operatorname{rank}_{\mathbb R} R\ \ge\ 2\lceil(N+1)/2\rceil .
$$
In the attaining construction the terms at $j$ and $m-j$ have identical real moments. Merge such pairs into one plane with doubled weight. Use the middle plane once if present. This attains the rank bound on the specified off-diagonal space, including the binary readouts. It also gives the same rank on the full observable algebra of the classical direct sum if the algebra is taken block by block. The diagonal observables are null for $c$. A tensor product of all the qubits would describe a different algebra.

## 4. Faithfulness and finite imitation

If $N$ is odd, all optimal blocks have two strictly positive eigenvalues. For even $N$ the node $w=-1$ is necessary and gives $C=0$ on that component. A faithful finite density matrix on a full matrix algebra or finite direct sum cannot have this component. In an eigenbasis the relevant speeds are ratios $(p_i-p_j)/(p_i+p_j)$ of positive eigenvalues, of magnitude strictly below one.

The same number is a **supremum** over faithful finite states. To see this, approximate any pure optimal block by a full-rank one. Observed return errors go to zero continuously. For $N>0$ they can be canceled exactly by a mixture of vanishing total weight. Choose $N$ distinct angles with $0<d_j<\pi/2$. At a chosen angle the return vector is
$\Re(\xi(1,U_j,\ldots,U_j^{N-1}))$,
$U_j=-e^{2id_j}$, with $\xi$ any complex number of modulus $|\sin d_j|$ when the binary detector phase varies. These vectors span $\mathbb R^N$ since a real polynomial of degree less than $N$ vanishing at all $U_j$ is zero. They are closed under negation. Solving in a real basis and using signs gives nonnegative correction weights of total size $O(\|\text{error}\|)$. Normalize the combined weights. For $N=0$ there are no constraints to correct.

An even simpler example answers whether **the ideal value** $1/2$ proves an infinite clock. Fix $M\ge1$. Use $M$ equally weighted blocks with
$$
d_j=(j+1/4)\pi/M\pmod{\pi},\quad |d_j|<\pi/2,\quad j=0,\dots,M-1,
\qquad a_j=X(1),\quad b_j=X(-e^{-3id_j}).
$$
No block is pure. Now $M_k$ is the real part of the mean of $e^{2ikd_j}$. It is zero for $1\le k<2M$ and equals $-1$ at $2M$. Thus $s_{-1}=1/2$, the first $2M-2$ returns vanish and $s_{2M-2}=-1/2$. A finite list of returns can certify size and near-orthogonality. It cannot certify absence of any later return.

## Proof map

* [Rotary](formal/Rotary.lean), [TwoRows](formal/TwoRows.lean), [Silence](formal/Silence.lean), [Companion](formal/Companion.lean), [ReturnError](formal/ReturnError.lean) and [Unfiltered](formal/Unfiltered.lean) prove the two-row identities, energy, finite upper bound, and equality $b_*=x_m$, $y_m=0$.
* [Standing](formal/Standing.lean), [SineModes](formal/SineModes.lean), [ProbeMass](formal/ProbeMass.lean), [MixedModes](formal/MixedModes.lean), [SpinPorts](formal/SpinPorts.lean), [SpinFilter](formal/SpinFilter.lean) and [OptimalSpin](formal/OptimalSpin.lean) prove normalization and attainment for every $N$. [QubitState](formal/QubitState.lean) and [BinaryMixture](formal/BinaryMixture.lean) include the density matrices, traces and physical binary observables. [SignalRank](formal/SignalRank.lean) proves the independent-vector bound.
* The spectral uniqueness argument after the two-row equality, parity improvement, folding, and faithfulness analysis are written proofs. [arrow.py](checks/arrow.py) tests the original Pauli traces, reconstructs the filter from the state and checks delayed returns.
