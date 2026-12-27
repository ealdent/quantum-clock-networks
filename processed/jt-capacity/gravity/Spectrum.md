# An exact answer for a reader with a specified old spectrum

This result separates the resource supplied by gravity from the resource supplied by the memory. It concerns a conserved scalar marker and an initially marker-independent reader. The [parity recorder](Record.md) is a different experiment in which the distinction is initially in their correlation.

## The answer

Work in the [complete ordinary exterior](README.md) with the pressure restriction. A binary input is represented by one of two constant additive marker actions. The whole reader has the same state $\rho$ in both hypotheses at section $R$, including any local controls and labels. Its eigenvalues are $\lambda_1\ge\cdots\ge\lambda_n$. Define
$$
 \Gamma(\rho)=\sum_{i=1}^{\lfloor n/2\rfloor}(\lambda_i-\lambda_{n+1-i}),\qquad
 \mathcal B(R)=\frac1{2\epsilon}\int_R^\infty
 [p_r(J)-2p_r(J/2)]\,dr,\qquad J=\Delta/2.
$$
For equal odds the following is the **supremum of success on a conserved binary display** over admissible marker values, reader cost axes and passive contacts in the additive model on one fixed radial branch,
$$
\boxed{\displaystyle P_{\rm best}=\frac12+\frac{\Gamma(\rho)}2\,
 \sin\!\big(\min\{\mathcal B(R),\pi/2\}\big).}
$$
The upper bound also holds for an arbitrary final readout and additional local reader generators independent of the marker, including local derivative couplings under the same action ceiling. The lower bound needs only additive rest costs. The detector can be designed around the old state's eigenbasis. If even that basis is unknown there is no assertion of uniform attainment. The optimizing readout is a fixed material axis for the chosen branch. Its other-orientation version is the conjugate design, unlike the exact binary parity test and signed alphabet, which use one common design.

The display is a conserved sharp projector on a tail, with zero ideal recheck disagreement. In general the whole reader still has transverse coherence. An exactly diagonal *local* display can realize the same optimum with a mixed internal label and correlated extensions of the spectrum, as specified below. The theorem gives a supremum. When the maximum geometric phase is small, the limiting Lagrangian would use zero rest cost or place a contact at infinity. The approximating devices have strictly positive total cost and a finite contact radius.

### 1. Spectrum-sensitive bound

Write $U_0,U_1$ for the two reader unitaries. For **every** unit vector $v$, the angle between $U_0 v$ and $U_1 v$ is bounded by $\alpha=\min\{\mathcal B(R),\pi/2\}$. This follows from the [parameter-length bound](Transfer.md) applied to a pure reader, or by subtracting the two generators in their relative frame and centering the difference. For the latter proof the spectral width of $p_r(x_1+j_M)-p_r(x_0+j_M)$ is exactly the mixed difference $C_{AM}$ of the extreme eigenvalues, bounded by the integrand defining $\mathcal B$ before division by $2\epsilon$. No assumption on the actual input state enters this vector inequality.

For a rank-$k$ projection $P$ expand in any orthonormal basis of its range. The half trace norm of $U_1 P U_1^\dagger-U_0 P U_0^\dagger$ is at most $k\sin\alpha$ by summing pure-state distances. Applying the same argument to $I-P$ reduces $k$ to $\min(k,n-k)$. Decompose the old density into nested projections $P_k$ onto its top $k$ eigenvectors, with $\lambda_{n+1}=0$. The triangle inequality now gives
$$
\begin{aligned}
 d_{\rm out}
 &\le \sum_{k=1}^n(\lambda_k-\lambda_{k+1})\min(k,n-k)\sin\alpha\\
 &=\Gamma(\rho)\sin\alpha .
\end{aligned}
$$
The identity follows by summing differences of the triangular weights, which rise by one on the top half, vanish in slope at the unpaired middle and fall by one on the bottom half. This step holds for **any two unitaries** satisfying the vector angle bound. The gravity calculation supplies the angle.

### 2. Simultaneous attainment in every spectral pair

Pair eigenvectors $i$ and $n+1-i$. In each pair choose the symmetric and antisymmetric combinations as the low and high cost modes. The old Bloch vector is transverse to this cost axis with unnormalized length $\lambda_i-\lambda_{n+1-i}$. An unpaired central eigenvector is a spectator. Give all pairs the same costs $m_0,m_1$ and markers $0,d$. After transport the two transverse angles in each pair differ by
$$
 \Theta=\frac1\epsilon\int_R^{T_{\rm lock}}
 [p_r(d+m_1)-p_r(d+m_0)-p_r(m_1)+p_r(m_0)]\,dr.
$$
Reading along the chord between the two output directions gives probability difference $(\lambda_i-\lambda_{n+1-i})|\sin(\Theta/2)|$. Take the direct sum of these positive-side projectors. All pairs contribute with the same sign. A common scalar phase and the middle level have no effect.

Here is a sequence of actual locking devices. Take $0<\eta<J/3$, $m_0=\eta$, $m_1=J/2$, $d=J/2-\eta$ through a large radius $T>R$. Keep $m_1$ fixed and raise $m_0$ to $m_1$ by the law
$$
 m_0(r)=\eta\exp\!\left[
 \log(m_1/\eta)\,S\!\left(\frac{\log(r/T)}{L}\right)\right],
 \qquad L=\log(m_1/\eta),
$$
where $S$ is the [cubic stop](Record.md). Its logarithmic slope is in $[0,3/2]$, so both pressure inequalities hold. The lock radius is $T e^L$. At equality both cost axes disappear. Use a small fixed splitting in the report basis thereafter, for instance add $\eta P\,S(r/T_{\rm lock}-1)$ to the reader cost, with $P$ the answer projector. This respects $j\le J$, $0\le rj'\le2j$ and acts only on the memory. The integrated phase before the lock determines the axis once, during the mathematical design. No field equation selects the axis by inspecting data during the run.

As $T$ increases and $\eta$ decreases, $\Theta/2$ tends to $\mathcal B$ by dominated convergence using the [integrable envelope](README.md). If $\mathcal B>\pi/2$, choose a finite design overshooting $\pi/2$ then reduce $d$ continuously until $\Theta=\pi$. The answer end is unbounded in proper length. The chosen cost on that end commutes with the display, preserving its probabilities exactly for every approximant. This proves the formula, including the trivial case $\Gamma=0$.

### 3. A classical reduced state and the accounting for memory

A conserved projector alone does not force both output densities to be diagonal in its basis. To achieve that stronger property let $Z$ be the sign along the chord in each two-dimensional block, with either sign on the middle level. Use a uniform hidden bit $b$ and old state
$$
 \tilde\rho=\tfrac12\sum_{b=0}^1 |b\rangle\langle b|\otimes Z^b\rho Z^b.
$$
Conjugate the reader cost in block $b$ by the same $Z^b$. The marker never couples directly to the label. The post-contact cost is independent of $b$. Ignoring the label now pinches the state in the sign basis and leaves all sign probabilities unchanged. There were no coherences between different pairs. This gives exact diagonality of the visible memory for both alternatives throughout the locked end. The old state is full rank whenever $\rho$ is. The extension has spectrum $\lambda_i/2$ repeated twice and the same $\Gamma$, including for odd $n$. It changes the physical reader and its old correlations. No external dephasing channel or pure label is used.

There is also a sharp example with no additional hidden system beyond a single mixed reference. For a memory qubit and an internal sign $B$ use $(I+\gamma Z_B X_M)/4$ with $0<\gamma<1$. Both separate states are exactly maximally mixed and $\Gamma=\gamma$. The two blocks have opposite transverse biases. Use the same cost axes in both blocks and multiply the memory chord sign by $Z_B$. This aligns the two probability differences and realizes the trace-distance formula. At $\Theta=\pi$ the two outputs are diagonal in that report basis. For smaller phases the explicit pinching extension above suffices if diagonality is required.

If the entire independent reader is maximally mixed then $\Gamma=0$, so no choice of interaction strength can give any information in this model. If only its parts are maximally mixed, old correlations can supply a nonzero $\Gamma$. At fixed nonzero $\Gamma$ a sufficiently weak gravitational interaction still prevents accurate reading. The two restrictions multiply, and each is necessary. Nothing here demonstrates an ability to produce a new low-entropy resource from equilibrium.

### 4. Late-radius limit and checks

At $r\to\infty$,
$$
 r^2 p_r(j)\ \longrightarrow\
 \int_0^j\frac{2k\,dk}{\sqrt{\Delta^2-4k^2}}
 =\tfrac12(\Delta-\sqrt{\Delta^2-4j^2})
$$
by domination up to $J$ using the integrable zero of the denominator. Hence
$$
 \mathcal B(R)\sim\frac{(\sqrt3-1)\Delta}{4\epsilon R},\qquad
 P_{\rm best}-\tfrac12\sim\frac{\Gamma(\rho)(\sqrt3-1)\Delta}{8\epsilon R}
$$
for nonzero $\Gamma$. The ability to obtain a fresh binary answer decays even after optimizing over all these passive devices.

[Spectrum.lean](Spectrum.lean) checks the full finite summation from the rank-$k$ estimates to $\Gamma$, the middle-component case and spectral-pair arithmetic. [check.py](check.py) verifies 576 rational saturation examples. The quantum norm estimate, physical realization, limiting argument and classical extension are written proofs.
