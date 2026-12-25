# Can a switch select a direction of flow?

**One clock link can couple a switch and a carrier so that the same stationary law allows zero flow and two opposite flows.** The sign comes from a physical phase in the coupling and the state of the controller. The closed system need never choose between these possibilities. No position reading even distinguishes them. [Section 4](#4-removing-conservation-of-the-switch) lets the activation bit itself flip at the contact. A perfect record that preserves the bit then costs at least 50% failure on the original ground-space test.

The test here is stationary probability current, an observable inferred from phase coherence and a calibrated interaction. It can rule out a claim of net flow across a link. Circulation alone cannot establish a sequence of events, transfer of a message or a preferred future. This extends [the ring calculation in §72](../../../../studies/formal/EMERGENCE.md) to a controlled interaction and an ambiguity about which law the state determines.

## 1. Where current could reveal activation

On a finite graph let $H_{uv}=H_{vu}^\dagger$ be matrix blocks of a Hermitian constraint, with any internal registers, and $H\psi=E\psi$. Use units $\hbar=1$ and define the link observable by its expectation

$$
J_{uv}=-2\,\mathrm{Im}\langle\psi_u,H_{uv}\psi_v\rangle.
$$

This sign convention agrees with the repository for hopping $-1$. Hermiticity gives skew symmetry and the eigenvalue equation gives zero row sum. Summing rows inside any set cancels the internal terms. Thus **every bridge has zero current**, including every link of the [earlier switch tree](../../intervention/graph/README.md). This holds for arbitrary carrier dimension and mixtures of stationary eigenstates. It also holds separately in a sector that the interaction preserves. Postselecting an arbitrary detector outcome need not give a stationary sector.

More generally, fix a common stationary vector of two candidate laws. Suppose the laws can differ on a set of undirected links $B$, and on any diagonal terms. The current difference is balanced and supported on $B$. It vanishes on every bridge of $B$. If the uncertain links form a forest, the current is uniquely determined by this vector and the calibrated links, by successively balancing at leaves. One uncertain link cannot change the current **with the vector fixed**.

The forest criterion is sharp as a guarantee over models. On a connected graph take a uniform vector and the graph Laplacian $L$ with unit weights. For any real skew matrix $A$ supported on $B$ with zero row sums, take

$$H_\pm=L\pm i\epsilon A.$$

Both annihilate the uniform vector. On its orthogonal complement $L$ is strictly positive by the sum of squares of neighboring differences. Hence $|\epsilon|\|A\|$ smaller than the first positive eigenvalue preserves the exact ground space. The spectra agree by conjugation. The currents are $\mp 2\epsilon A_{uv}/|V|$. Every cycle in $B$ permits a nonzero choice, and every balanced pattern occurs up to overall scale. This also works with a full carrier ground space. Tensor both operators with identity and conjugate both by the same position-dependent unitaries. Diagonal rescaling on both sides by $1/\sqrt{\pi_v}$ before conjugation gives any positive clock weights, with current scaling adjusted accordingly. One can match every measurement of the ground state, including all joint measurements with a reference, while disagreeing on a current inferred using different couplings. A device calibrated to the actual law is extra information.

## 2. A real constraint with a single controlled link

Use a ring of $n\ge3$ clock configurations, an activation bit with projector $Q=|1\rangle\langle1|$, a program qubit with Pauli operator $Y$, and a carrier qubit with Pauli operator $Z$. Put $D=Q\otimes Y\otimes Z$. Write $0,\dots,n-1$ as coordinates around the ring. The distinguished edge is a physical contact, with no requirement to traverse the ring. Choose $0<\alpha<\pi$, $\theta=\alpha/n$. Suppress identity factors. Take

$$
H_{jj}=2I-2(1-\cos\theta)Q,\quad
H_{j,j+1}=-I\quad(0\le j<n-1),\quad
H_{n-1,0}=-\exp(i\alpha D),
$$

with adjoints on reverse links and zero elsewhere. This is a **real symmetric** matrix in the computational basis since $Y$ is imaginary. The switch-only energy shift tunes the two settings into the same ground space. There is one joint contact, potentially a many-body term, with no externally scheduled pulse. No metric locality beyond the given position graph and registers is implied.

In sector $D=r\in\{0,+1,-1\}$, direct substitution gives orthonormal waves

$$
\chi_{r,k}(j)=n^{-1/2}\exp[i(r\alpha+2\pi k)j/n],\qquad
E_{r,k}=2\cos(r\theta)-2\cos((r\alpha+2\pi k)/n)
$$

for $k=0,\ldots,n-1$. The smallest angular distance to a multiple of $2\pi$ occurs uniquely at $k=0$, since $|r\alpha|<\pi$. Thus $H\ge0$, and its entire kernel consists of $\chi_r=\chi_{r,0}$ tensored with the corresponding internal eigenspaces, allowing all superpositions. Both carrier amplitudes are free. In a sector with $Q=q$ and $Y=y$, the relative carrier rotation at position $j$ is $\exp(ijqy\theta Z)$. This is a constraint on amplitudes at different positions. No position is declared an initial one.

Each oriented edge, including the contact, has

$$
J_{j,j+1}=\frac{2}{n}\sin(r\theta).
$$

All positions are uniform in every branch. An unbiased mixture of positive and negative sectors has zero net flow. Complex conjugation exchanges them, leaving the real law fixed. Reversing the coordinate convention reverses the sign convention for the link phase. The correlation of the program axis with the direction at the contact is supplied. A carrier with equal $Z$ populations has zero net current even for a definite activated program. The nonzero flows above compare **different vectors of the same law**. They respect the forest result.

The sign ambiguity can also be realized on this very ring if the calibration away from the contact is dropped. In each sector keep $\chi_r$ and replace the diagonal by $2\cos t$ and every oriented edge, including the closing one, by

$$H_{uv}(t)=-\exp(i[t+(u-v)r\theta]).$$

Here $u-v$ is the ordinary integer difference of the labels. Conjugating away the phases of $\chi_r$ leaves uniform hopping $-\exp(it)$. For $t=r\theta,-r\theta,0$ the ground space is identical, but the currents are respectively the original, reversed and zero. The first two have identical energy spectra and all three have unit hopping magnitude. Only the original enforces the specified control confinement for nonzero $r$. No ground-state test alone discovers that confinement.

## 3. The cost of setting or reading the switch

A definite branch $r$ has product form $\chi_r\otimes|a_r\rangle$. A device allowed arbitrary operations on the internal registers but no operation on the clock can hit sector $r'$ **and** satisfy the unchanged constraint with probability at most

$$
z^2=|\langle\chi_r,\chi_{r'}\rangle|^2,\qquad
z=\frac{|\sin((r-r')\alpha/2)|}{n|\sin((r-r')\alpha/(2n))|}\quad(r\ne r').
$$

The clock marginal stays fixed. Preparing the requested internal register state saturates the bound on a known sector. For off to on with fixed $Y,Z$ a bare flip suffices to attain this probability. This tests a proposed operation, without supplying an actor that initiates it.

Conversely give a reader the entire clock, with no access to the other registers, and let it guess between two equally probable branches. Take all trials, no filtering. Let its correct guess probability be $(1+s\eta)/2$, where $s=\sqrt{1-z^2}$ and guesses are named to give $0\le\eta\le1$. Test membership in the original ground space on the returned state, ignoring the private readout memory. The smallest possible mean probability of failure is

$$
\boxed{L_{\min}=\frac{1-\sqrt{1-s^2z^2(1-\sqrt{1-\eta^2})^2}}{2}.}
$$

Thus **exact preservation forces random guessing**, even with coherent access to all positions. Measuring conserved program and carrier labels directly would evade the premise. The binary tradeoff is a known result of [Buscemi and Sacchi, 2006](https://doi.org/10.1103/PhysRevA.74.052320). The reduction to ground membership follows because the unchanged internal register singles out exactly one allowed clock ray. A finite algebraic derivation follows below.

For $n=3$, $\alpha=\pi/2$, the two nonzero branch currents are $\pm1/3$ per edge. All rows use pairs of definite sectors with equal prior probability. A reading of position alone scores 50% in both.

| Sectors compared | Clock overlap | Best internal-only setting probability | Best clock-only guess | Minimum failure at best guess |
|---|---:|---:|---:|---:|
| Off and positive | $(1+\sqrt3)/3$ | 82.93% | 70.66% | 3.67% |
| Positive and negative | $2/3$ | 44.44% | 87.27% | 6.61% |

An unknown mixture of activation signs is a different discrimination problem. The example shows how a local interaction can correlate a switch with a flow. It does not explain a spontaneous change of the switch. All three labels $Q,Y,Z$ commute with $H$.

## 4. Removing conservation of the switch

Keep the same clock and registers. Let the activation bit flip at the contact and let its two values determine whether the contact involves the carrier. Set $\beta=\alpha/(2n)$. Use the same ordinary links as before, but choose

$$
H_{jj}=2\cos\beta\,I,\qquad
H_{n-1,0}=-
\left(|0\rangle\langle1|_Q\otimes I+
      |1\rangle\langle0|_Q\otimes e^{i\alpha Y\otimes Z}\right).
$$

Include the adjoint as always. This real interaction has **no conserved activation bit** and needs no energy compensation between its values. The two microscopic contacts are at the same clock edge. Only one couples to the carrier. Their placement in the matrix explicitly supplies the conditional coupling.

For fixed $Y Z=r=\pm1$ (the product on separate registers), relabel the configurations by $m=j+nq$ with $q=0,1$. They form a ring of $2n$ sites with a single phase $r\alpha$ on the closing link. Section 2 gives the ground wave $e^{imr\beta}/\sqrt{2n}$ and a current $r\sin\beta/n$ on every oriented edge. Across the first contact it contributes this much to the increase of the bit. Across the second it contributes the negative. The two flows cancel exactly. A coarse observer of $q$ sees no net transfer, and a measurement of the clock alone cannot tell which $q$ half it is in for fixed $r$, since the two normalized clock waves differ by an overall phase. No agent has to flip the bit from outside to write down this eigenstate.

**A readable bit has a price.** Can one put a record of the bit into a separate memory while returning a ground state? For a pure ground vector $\Psi$, the normalized halves $\Psi_b=\sqrt2\,\Pi_b\Psi$ are the calibration states of the detector, where $\Pi_b$ selects $q=b$. Suppose the detector preserves each bit value on these states. Otherwise it could discard the system and prepare it afresh. Let $p\ge1/2$ be its success at guessing the bit on the two equally likely calibration states. On the **original coherent vector** the probability of failing the same ground-space check is at least

$$
\boxed{\frac{1-\sqrt{1-(2p-1)^2}}{2}.}
$$

In particular, a perfect copy costs **50%**. Partial copies attain every point of the bound. The calibration halves are mathematical tests of accuracy. Neither is posited as a preparable stationary state by itself.

**Proof.** Write the ground isometry as $(V_0+V_1)/\sqrt2$, where $V_b$ embeds the logical data into half $b$. They are isometries by the wave formula, including for superpositions of $r$. Resolve the detector into branches indexed by $i$, refining the guess $g_i=\pm1$ by any private outcomes. Denote the unnormalized returned vectors for the two calibration states by $u_i,v_i$, with squared norms $a_i,b_i$ respectively summing to one. They remain in their bit sectors. Then $2p-1=\sum_i g_i(a_i-b_i)/2$ with positive guess naming bit zero. The ground probability is

$$
\tfrac14\sum_i\|V_0^\dagger u_i+V_1^\dagger v_i\|^2
\le \tfrac12(1+\sum_i c_i),
\quad c_i=\mathrm{Re}\langle V_0^\dagger u_i,V_1^\dagger v_i\rangle.
$$

Since $c_i^2\le a_i b_i$, the vectors $(g_i(a_i-b_i)/2,c_i)$ have lengths at most $(a_i+b_i)/2$. Their sum has length at most one, proving the bound. A controlled pointer with amplitudes $(\sqrt p,\sqrt{1-p})$ and $(\sqrt{1-p},\sqrt p)$ leaves the two halves in place and attains equality. The memory is a private register with no additional constraint. This is a limit on a proposed measurement, not a derivation of its occurrence.

### Allow errors in preserving the bit

The obstruction has an exact extension to detectors that can rewrite the bit. Let $d\le1/2$ be the average probability of returning the wrong bit on the same two calibration states, without conditioning on a guess. Allow access to every register for this upper bound. Put

$$
x=1-2d,\qquad y=2p-1,\qquad
r_*=\max\{0,xy-\sqrt{(1-x^2)(1-y^2)}\}.
$$

Then the **sharp minimum failure on the coherent vector** is $(1-\sqrt{1-r_*^2})/2$. A detector can avoid failure exactly when $x^2+y^2\le1$. A perfect record with a 1% bit error still costs at least 40.05% failure (rounded). At 50% bit error a perfect record is compatible with complete return, as one could simply replace the bit.

**Upper bound on return.** Purify the detector, writing $u,v$ for its orthonormal outputs on the two calibration states. The coherent test output is $w=(u+v)/\sqrt2$. Put $t=(u-v)/\sqrt2$. Let $B$ be the returned bit sign and $M$ the guess sign on a separate pointer, both $+1$ for zero. They commute and square to identity. Then

$$x=\mathrm{Re}\langle t,Bw\rangle,\qquad
y=\mathrm{Re}\langle t,Mw\rangle,\qquad
r=\langle w,BM w\rangle.$$

Project $Bw$ and $Mw$ orthogonally off $t$ using the real inner product. Cauchy–Schwarz gives $|r-xy|\le\sqrt{(1-x^2)(1-y^2)}$, hence $|r|\ge r_*$. Every unit vector in the original ground space tensored with the pointer and environment has equal probabilities for the two signs of $BM$, since the compression of $B$ to the ground space is zero. Its squared overlap with $w$ is therefore at most $(\sqrt{1+r}+\sqrt{1-r})^2/4$. Maximizing over those vectors proves the claim.

**Attainment.** Identify the two embedded logical halves via $V_b$, keeping the logical input unchanged. On the bit and pointer choose a real unit vector $w$ with nonnegative amplitudes and probabilities $(1+r_* b m)/4$ for signs $b,m=\pm1$. Each marginal is unbiased. Projection onto equal bit amplitudes at each pointer value gives exactly the claimed optimal return. Both $Bw$ and $Mw$ are orthogonal to $w$ and have mutual inner product $r_*$. Choose a real unit vector $t\perp w$ with inner products $x,y$ against them. For $r_*<1$ its projection onto their span has squared norm
$(x^2+y^2-2r_*xy)/(1-r_*^2)\le1$ by construction, and one spare dimension supplies any remainder. At $r_*=1$ take $t=Bw=Mw$. Map the two calibration halves to $(w\pm t)/\sqrt2$ with the same embedded logical data. This is an isometry on both halves for **every** logical input. It may require global control. When $d=0$ the simple pointer above already attains the result locally.

**Countercheck with a memory in the physical law.** A different question permits a perfect record. Include a register $R$ and use the Hamiltonian
$$
H'=C\left(H\otimes I_R + I\otimes |1\rangle\langle1|_R\right)C^\dagger,\qquad
C|q,m\rangle=|q,m\oplus q\rangle.
$$
This is a change of constraint, with no time sequence assigned to $C$. The ground vectors carry the bit and its matching copy. Only the contact changes both registers, and the diagonal penalty enforces agreement. The currents are unchanged when evaluated with the transformed link operators. Discarding the copy returns a state with exactly half its weight in the original ground space. If one instead asks whether the augmented state belongs to the augmented ground space, the answer is certain. This separates an encoded record from a new measurement that preserves the original constraint.

The bit can therefore participate in a genuine off-diagonal coupling with equal and opposite contributions to its value, even at one contact. The law still carries a sign label $YZ$ and supplies the local phase. The exact solution neither creates a record of an act nor distinguishes a decision from an equilibrium circulation.

## 5. Finite proof of the readout bound

Choose phases and a basis in the two-dimensional span so the alternatives are $(\sqrt A,\pm\sqrt B)$ with $A=(1+z)/2$, $B=(1-z)/2$. A reader can map any leaked output back into that span without lowering fidelity or changing the guesses. Split complex Kraus matrices into real and imaginary parts and retain the same guess for each. Completeness follows by taking the real part of the original completeness equation. Guess and return probabilities are unchanged for these real inputs. Thus it suffices to bound a finite list of real matrices $K_i=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ with guess $g_i=\pm1$.

Suppress $i$ on the entries. Define

$$
\begin{aligned}
x&=a^2+c^2,&y&=b^2+d^2,&h&=ab+cd,&k&=ad-bc,\\
S&=Ax+By,&T&=Ax-By,&
f&=(Aa+Bd)^2+AB(b+c)^2.
\end{aligned}
$$

Completeness gives $\sum x=\sum y=1$ and $\sum h=0$. The mean disturbance is $1-\sum f$ and the normalized guessing advantage is $\eta=\sum g_i h_i$. Since $h^2+k^2=xy$, the triangle inequality gives $\eta^2+(\sum k)^2\le1$. Direct expansion gives a second identity

$$
(2f-S)^2+s^2(T-zk)^2+
[z(2Aac+2Bbd)-s^2(ab-cd)]^2=S^2.
$$

Drop the last square, then sum the two-component vectors using the triangle inequality. Their lengths sum to at most $\sum S=1$. Since $\sum T=z$ and $\sum k\le t=\sqrt{1-\eta^2}$, this proves $(2\sum f-1)^2+s^2z^2(1-t)^2\le1$.

For equality start with $K_+=2^{-1/2}\left(\begin{smallmatrix}1&\eta\\0&t\end{smallmatrix}\right)$ and $K_-=ZK_+Z$. These obey completeness. Rotate the output of the first matrix so that the pair consisting of $2f-S$ and the last bracket in the identity becomes its length and zero. This is always possible because a real output rotation rotates that pair by twice the angle. Take the second matrix to be the $Z$ conjugate of the rotated first. The column products and determinants are unchanged. Each contribution now has $S=1/2$, $T=z/2$, $k=t/2$ and the two retained vectors coincide, proving attainment.

[Reading.lean](Reading.lean) verifies the cut identity, finite-sum inequalities, the binary branch bound, the bit-preserving bound and rotation algebra. [check.py](check.py) checks the triangle and activation waves and currents over $\mathbb Q(\sqrt3,i)$ and the readout identities on rational grids. The physical reductions, imperfect bit preservation theorem, general ring spectrum and construction of alternative laws are written arguments. No originality or experimental claim is made.
