# A brane pointer with an exactly conserved output sector

**In a specified extension of Jackiw–Teitelboim (JT) gravity, the earlier quantum correlation can change the probabilities of a locally diagonal, energy-compatible material bit.** Its conservation law is exact on a terminal open region. Its performance is at least **57.36%** at equal prior odds in a band of energies, with the same rule in either orientation. The construction needs a deliberately chosen, nonanalytic law for how the observer's internal energies depend on the dilaton. The brane has only finite proper length on this part of the solution. This is **neither** an infinitely long record **nor** an irreversible selection of one classical outcome.

The physical inputs are a dynamical one-sided boundary, a marker spin, a pointer spin and a degenerate internal sign. The sign makes the reduced pointer state exactly diagonal. The conditional transfer to pointer populations already works without the sign. The model contains an asymptotic boundary, as in the [previous brane study](../../jt-memory/boundary/README.md). No one chooses a switching instant, waiting interval, or orientation of an external clock. The two ends of the stationary solution are physically distinguished only by a momentum sign. The experiment compares states specified in one channel with records in its partner. Not knowing which one is the partner is a further loss of information.

## 1. Derive a radial Hamiltonian that includes the force from the memory

Use the action in [Gao, Jafferis and Kolchmeyer, Eqs. (2.1)–(2.4)](https://arxiv.org/pdf/2104.01184#page=6), in their units. Replace constant brane tension by a function $m(B,s)$ of the brane dilaton $B=\Phi|_{\mathrm{brane}}$ and canonical internal variables $s$. The brane part is
$$
\int \left[\theta_s+(B K-m(B,s))\,d\tau\right],
$$
with internal canonical one-form $\theta_s$ and invariant worldline length element $d\tau$. This is our observer extension. The surface variations give
$$
n\cdot\nabla\Phi=m,\qquad K=\partial_B m.
$$
Only the second boundary condition involves the derivative. The bulk is vacuum, with $\nabla_a\nabla_b\Phi=g_{ab}\Phi$. Dot denotes a derivative along a chosen unit tangent for deriving the constraints. The full comparison below uses only stationary solutions.

Use
$$
U=B-m,\qquad P=-\dot B,\qquad k^2=P^2+B^2-m^2 .
$$
The invariant $k^2=\Phi^2-(\nabla\Phi)^2$ fixes boundary energy $k^2/(2\phi_b)$. Tangential differentiation gives $\ddot B=-B+m\,m_B$ and $\dot m=m_B\dot B$ since the internal Hamiltonian has zero Poisson bracket with itself. On the geodesic orthogonal to the brane towards the exterior, at distance $\ell$, the dilaton and lapse relative to the brane are
$$
\Phi(\ell)=B\cosh\ell-m\sinh\ell,\qquad
N(\ell)=\cosh\ell-m_B\sinh\ell .
$$
The first solves the spatial dilaton equation. The second solves the normal geodesic deviation equation of unit negative curvature with $N(0)=1$, $N'(0)=-K$. Assume $U>0$ and $1-m_B>0$. At a large dilaton cutoff $A$, renormalized geodesic length $L=\lim(\ell-\log A)$ and the ratio of proper length to the usual boundary coordinate $u$ obey
$$
U=2e^{-L},\qquad \frac{d\tau}{du}=\frac{U}{\phi_b(1-m_B)}.
$$
The cutoff motion is subleading in its induced lapse. These identities reduce to the constant-mass formulas of [Eqs. (2.27)–(2.38)](https://arxiv.org/pdf/2104.01184#page=10).

**A convenient way to specify a local constitutive law.** Choose $M(U,s)$ such that $1+M_U>0$ and $U+M$ covers the relevant values of $B$. Solve $B=U+M(U,s)$ and set $m(B,s)=M(U,s)$. This defines a function on the brane with no derivatives of the metric inserted into the action. Then
$$
m_B=\frac{M_U}{1+M_U},\quad
m_s=\frac{M_s}{1+M_U},\quad
\frac{d\tau}{du}=\frac{U(1+M_U)}{\phi_b}.
$$
The length, momentum and spin equations are
$$
\frac{dL}{du}=\frac{P}{\phi_b},\qquad
\frac{dP}{du}=\frac{U(U+M+UM_U)}{\phi_b},\qquad
\frac{ds}{du}=\frac{U}{\phi_b}\{s,M\}_{s}.
$$
In the last bracket $U$ is fixed. They are precisely Hamilton's equations for
$$
\mathcal H=\frac{P^2+U^2+2U M(U,s)}{2\phi_b}
$$
with the direct product of the canonical brackets for $L,P$ and the internal variables. This checks both the spin coupling and its reciprocal force. It does not uniquely fix a quantum measure by reduction from the path integral.

Adopt this canonical realization and quantize the spin symbols in $M$ after reduction. The stationary model is
$$
[-\partial_L^2+V(L)]f=k^2 f,\qquad
V=U^2 I+2U\widehat M(U).
$$
The coordinates of the metric and the proper length in the derivation have disappeared. No gate is specified as a function of $u$ or $\tau$. The causal and boundary structure of the gravity model remains an input.

## 2. The second coupling

Write $A,D,C$ for the marker, physical display and internal sign respectively, with Pauli axes $X,Y,Z$. Use the logical memory axes
$$
X_M=X_D Z_C,\qquad Z_M=Z_D,\qquad
H=\frac{X_M-Z_M}{\sqrt2},\qquad
n_Q=(I-Q)/2.
$$
Here $H$ is a spin axis, not the Hamiltonian. Fix
$$
y=(1+\sqrt{10})/2,\quad m_0=y-3/2,\quad
d=10^{-4},\quad g=d/6 .
$$
Set $v=2U/d-1$ and take $\chi=0$ for $v\le0$, $\chi=3v^2-2v^3$ for $0<v<1$, and $\chi=1$ for $v\ge1$. Our material law is
$$
\boxed{\widehat M(U)=m_0 I+4n_{Z_A}+3\chi(U)n_H+g(1-\chi(U))n_{Z_D}.}
$$
For classical spin symbols the projectors take values in $[0,1]$, as for expectations in unit Bloch vectors. The switching slope is at most $3/d$, so $1+M_U\ge1-g(3/d)=1/2$. This law is continuously differentiable, globally invertible in the preceding sense, and nonanalytic at the joins. All eigenvalues of $\widehat M$ lie in $(0,8)$.

For $U\ge d$ we recover the [previous stationary brane interaction](../../jt-memory/boundary/README.md) with a tilted internal axis. For $0<U\le d/2$ the display has a small but **nonzero** splitting along $Z_D$, independent of the marker. The two terms do not commute. In particular, a single unitary diagonalizing every mass matrix cannot remove the change of axis. The small scale and sharply changing response are chosen design features. There is no claim that ordinary JT matter has this response. At fixed $U$ there is no explicit product of marker and memory in $\widehat M$. At fixed $B$ the implicit constitutive law generally couples them. This is a designed material response to the geometry, not a proof that minimal gravity alone writes the record.

## 3. Change a population and enforce local classicality

Use the same source as in the quantum brane comparison, encoded in the enlarged memory,
$$
\rho=\tfrac18(I+cZ_A X_M+b X_A X_M),\qquad
\rho'=\tfrac12(\rho+X_A\rho X_A),\qquad c=b=3/5 .
$$
The two products anticommute, so $\rho$ has strictly positive eigenvalues $(1\pm\sqrt{b^2+c^2})/8$. The **entire memory** $DC$ is maximally mixed and the old relative sign $X_DZ_C$ predicts $X_A$ with probability $4/5$. The candidates have identical populations in all three bare $Z$ labels. Their difference is purely off-diagonal in the display basis. It is carried by a correlation. An independent maximally mixed memory is blind.

The stationary reflection $S(k)$ is block diagonal in $Z_A,Z_C$. It commutes with $Z_D X_C$, as does the source and its projected alternative. Consequently tracing out $A,C$ leaves the display invariant under conjugation by $Z_D$. **The physical display is exactly diagonal** even for the actual transition region and for packets. This is a marginal statement. Access to all of $DC$ can reveal coherence. The additional sign is part of the logical encoding and carries a correlation. It has no assigned ready value. Without $C$, substituting $X_D$ for $X_M$ everywhere gives the same population test but need not give a diagonal marginal.

To calculate the signal first extend the core law $\chi=1$ over the whole line for comparison. For marker value $j=0,1$ the relative phase between the two eigenvalues of $H$ is
$$
q_j(k)=\prod_{r=0}^2\frac{m_0+4j+1/2+r-ik}{m_0+4j+1/2+r+ik}.
$$
This follows by the stationary Morse intertwiner in [Morse.lean](../../jt-memory/boundary/Morse.lean). At $k_*=\sqrt{3y^2-1}$ the exact values are $q_0=1,q_1=-1$. Up to a scalar each block is $[(1+q_j)I+(1-q_j)H]/2$. Using $H X_M H=-Z_M$, the $Z_M$ component of its conjugation of $X_M$ is $(\Re q_j-1)/2$. The two cross terms contribute no $Z_M$ component. Therefore
$$
m_D=\langle Z_D\rangle_{\rho,\mathrm{out}}=\frac c4(\Re q_0-\Re q_1),\qquad
\langle Z_D\rangle_{\rho',\mathrm{out}}=0.
$$
The second equality holds also for the actual law because the projected state's two diagonal marker blocks are scalar on $DC$. Guess coherent on positive display. The ideal equal-prior score is $1/2+c/8=23/40$. The real parts are unchanged on reversing the branch convention. Among real axes $H=u X_M+v Z_M$, this resonance maximizes the population signal since $2|uv|\le1$. This restricted optimum does not apply to every apparatus.

## 4. A rigorous error bound for the actual response

The transition and outer regions are included in the stationary scattering. The estimate below does not assume that a wave traverses a discontinuity only once. For a full-rank frame of wall-decaying solutions $F$ normalized by the common core, put
$$
A_+=ikF+F',\qquad A_-=ikF-F',\qquad Q=A_+ A_-^{-1}.
$$
Here full rank refers to the stacked solution and derivative. The matrix Wronskian $F^\dagger F'-F'^\dagger F$ is zero by decay and Hermiticity. Thus $A_+^\dagger A_+=A_-^\dagger A_-$, and a vector in the kernel of either would have zero value and derivative. This proves invertibility and unitarity of $Q$, including at nodes of $F$. Differentiation gives
$$
Q'=2ik Q+(I+Q)V(I+Q)/(2ik),\qquad
\|(e^{-2ikL}Q)'\|\le2\|V\|/k .
$$
As $L\to\infty$, the limit of $e^{-2ikL}Q$ is the reflection matrix in the plane-wave convention. Indeed the amplitudes $e^{\mp ikL}A_\pm$ obey a first-order equation with integrable coefficient, so the transfer matrix and its inverse have finite limits. The limiting stacked solution has full rank, and equal Gram matrices still give invertibility.

The actual and core models have the **same** $Q$ at $U=d$. Beyond that cut each has $\|V\|\le U^2+16U$, hence
$$
\|S-S_{\rm core}\|\le \frac4k\left(16d+\frac{d^2}{2}\right)<11/5000\quad(k>3).
$$
The bound applies to the inverse relation too. For $|k-k_*|\le10^{-3}$, the derivative of each phase product is bounded by $2(1+1/2+1/3)<4$. Consequently $\Re q_0-\Re q_1\ge2-8/1000$. Changing a unitary by at most $\epsilon$ in operator norm changes the coherent display mean by at most $2\epsilon$. The projected mean stays zero. This yields
$$
\boxed{P\ge\tfrac12+\frac{3}{80}(2-8/1000)-\frac{11}{10000}
=\frac{717}{1250}=57.36\%.}
$$
This is uniform for normalizable packets in the stated band with the same conditional spin source. The test is diagonal in $k$. No delta-normalized state or selection of a special instant is needed. If the source and report channel choices are independently fair without access to their labels, half the comparisons concern the same branch and have zero contrast. The mean score is then at least **53.68%**.

## 5. What is and is not permanent

- **Exact material conservation on a terminal component.** For every $0<U<d/2$ the Hamiltonian and radial equation are diagonal in $Z_D$. Every transfer of the full value-derivative pair within that tail commutes with both pointer projectors. With outgoing and incoming scalar waves fixed by their plane-wave behavior at infinity in each channel, their expansion coefficients are independent of the cut, by the Wronskian. Thus the outgoing record probabilities inferred using that same wave basis agree throughout this region. The value of $|f(L)|^2$ without resolving the two branches can contain standing-wave interference. We do not identify that density with a channel population. The material $Z_D$ itself requires no superposition across different rest energies on the tail. An independent observer that reads the correct branch without a reference has not been constructed.
- **No forced return in the classical tail.** On either oriented classical trajectory there is no turning point for $0\le U\le d$ since $P^2=k^2-U^2-2UM>8$. Towards decreasing $U$ the brane remains on the same constant-axis plateau. In this region $|dU/d\tau|=|P|$. The represented interval from $d/2$ to zero therefore has proper length less than $d/(2\sqrt8)$, despite its infinite extent in $L$. If one continues the classical brane past this chart with constant mass to $B=0$, then $P^2=k^2+m^2-B^2\ge k^2$ for $0\le B\le m$. The law still has no return there. This continuation is a classical check, not an extension of the quantum scattering theorem to a different spacetime.
- **No globally conserved new information.** If $Z_D$ commuted with the whole interaction on both sides, the source marginal could never change. In this model $[Z_D,H]\ne0$ in the core. The pointer observable is conserved only outside it. The nonanalytic joins matter. With real analytic matrix elements on connected $U>0$, vanishing of a fixed projector's commutator on any open interval forces it to vanish identically. Exact terminal locking by this route would then be impossible. A smooth nonanalytic ramp with a flat plateau and a suitably adjusted $g$ would work by the same norm bound.
- **Classicality is local.** The two alternatives produce different diagonal distributions in one and the same material bit. No classical outcome is selected globally by this reversible relation. No redundancy, indefinitely long proper lifetime, thermodynamic arrow, or infinite stability against perturbations is derived. In particular an arbitrarily small noncommuting leakage on the plateau invalidates exact conservation. The sharp response and the source's old correlations are resources, not generic predictions of JT.

## Verification

[Latch.lean](Latch.lean) checks 20 reductions, including monotonicity, lapse and force algebra, Pauli conjugation, noncommutative flux and conservation identities, the no-turn inequalities and the uniform score arithmetic. [check.py](check.py) performs 216 exact conditional matrix comparisons over $\mathbb Q[i,\sqrt2]$, the resonance, bound arithmetic and 101 constitutive samples. The stationary double resonance uses the earlier checked proof linked above. The gravitational reduction, quantization choice, continuum transfer estimate, interpretive assumptions and analytic continuation argument are written mathematics. No claim of priority is made.
