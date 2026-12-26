# A local clock with indefinitely many records

[Study 26](README.md) · [Sustained bound](Sustained.md) · [Records and interventions](Records.md) · [Checks](checks/sustained.py)

A clock can have one normalizable stationary state per input, a fixed spectral gap, unitary operations that vary between readings, and positive weight on every finite record length. A very simple nearest-neighbor law attains the best possible asymptotic weight. Its two adjustable parameters are the weight of the first reading and the energy ratio. Neither depends on the number of gates the observer wants to use.

## The model

Choose $0<a,q<1$. Put $t=(q+q^{-1})/2$, and let $U_j$ be arbitrary unitaries on a payload Hilbert space $\mathcal K$. The clock and payload space is $\ell^2(\mathbb N;\mathcal K)$. Use the abbreviations
$$
D_j=a+(2-a)q^{2j},\qquad f_0=1,\quad f_j=\tfrac12\quad(j\ge1).
$$
The operator from site amplitudes to bond amplitudes and the stationary Hamiltonian are
$$
(QX)_j=d_j U_j X_j-b_j X_{j+1},\quad H=Q^\dagger Q,
\qquad
\begin{aligned}
d_0^2&=(1-a)(1-q^2)/(2q),\\
d_{j+1}^2&=q D_j/(2D_{j+1}),\\
b_j^2&=f_j D_{j+1}/(qD_j).
\end{aligned}
$$
Use the positive square roots. Here $Q$ denotes a difference operator, not the excited projection in the preceding article. All coefficients are bounded since $d_j^2+b_j^2=t$. Hence $Q$ is a bounded operator on the whole space.

Every zero mode is given by
$$
X_j=\sqrt{p_j}\,U_{j-1}\cdots U_0 u,\qquad
p_0=a,\qquad
p_{j+1}=\frac{2a(1-a)(1-q^2)q^{2j}}{D_jD_{j+1}}. \tag{1}
$$
Empty products are identities. The proof only uses $d_j^2p_j=b_j^2p_{j+1}$ and the telescoping identity
$$
\sum_{j>n}p_j=\frac{2(1-a)q^{2n}}{D_n}=b_n^* .
$$
Thus $W:u\mapsto X$ is an isometry. Conversely $HX=0$ forces $QX=0$, and all coordinates follow from $X_0$. An arbitrary number of later records is compatible with finite total probability. There is no positive probability of being at a site beyond every finite reading.

## The energy check

Rotate the sites by the known products in (1) and the bonds by the corresponding products through $U_j$. This removes the gates from $Q$. This change of basis is for the energy calculation. The payload observables are held fixed in interpreting (1). If all material observables were changed with the basis one could describe a constant payload instead.

The dual law $QQ^\dagger$ is independent of $a$. Its diagonal is $t$. Its links are $-1/\sqrt2$ at the first bond pair and $-1/2$ thereafter, since $b_j^2d_{j+1}^2=f_j/2$. This is multiplication by $t-\cos\theta$ in the uniform cosine basis $1,\sqrt2\cos\theta,\sqrt2\cos2\theta,\ldots$. Alternatively apply
$$
2\sqrt{f_j/2}\,|\langle y_j,y_{j+1}\rangle|
\le f_j\|y_j\|^2+\tfrac12\|y_{j+1}\|^2
$$
and use long constant and alternating packets supported far from the left boundary. The spectrum lies in $[t-1,t+1]$ and attains both edges. On the orthogonal complement of its kernel $Q^\dagger Q$ is unitarily equivalent to this dual law by the polar decomposition. More directly, $Q^\dagger(QQ^\dagger)^{-1/2}$ is an isometry onto that complement. Thus
$$
\gamma=t-1=\frac{(1-q)^2}{2q},\qquad
\Lambda=t+1=\frac{(1+q)^2}{2q}.
$$
Multiplying $H$ by one positive constant sets any desired overall energy scale. The projection onto site zero and the projections beyond each $n$ satisfy the distance hypothesis by tridiagonality. Equations (1) and the spectral calculation prove attainment of the [fixed-clock limit](Sustained.md) with the original value of $q$.

## An exact finite version

For sites $0,\ldots,m+1$, use rows $0,\ldots,m$ of $Q$. Change only $b_m^2$ to
$$
b_m^2-q f_m=\frac{f_m a(1-q^2)}{qD_m}>0.
$$
The new last probability is $b_m^*$, the entire old tail. All other probabilities and all the available conditional payloads are unchanged. The dual law has one diagonal change by $-q f_m$. The last unused allowance in the preceding quadratic estimate is $f_m\|y_m\|^2$, so the band remains valid even for $m=0$. This is also a direct way to approximate the infinite clock by finite laws without using asymptotic estimates for spectra.

[HalfLaw](formal/HalfLaw.lean) proves normalization by an actual infinite sum. [FreeDual](formal/FreeDual.lean) checks the coefficients and both boundary conditions. [DualGap](formal/DualGap.lean) and [HalfGap](formal/HalfGap.lean) prove the finite quadratic inequalities for arbitrary vectors, covering every finitely supported dual vector of the half-line. [Endless](formal/Endless.lean) proves the link equations, uniqueness, normalization and finite endpoint for an arbitrary sequence of real Hilbert-space isometric equivalences. Complex unitaries are included by forgetting the complex structure. Extension by density, the spectral argument on the infinite space and the physical identifications are given here.

## What the payload can do

For a concrete closed model take a finite controller, a system, settings and countably many finite cells with a distinguished blank state. The Hilbert space generated from a blank reference by finitely many cell changes suffices. Each gate can read a setting, interact with the system and put an outcome into a fresh cell. For finite-dimensional instruments, the map on the blank subspace is
$$
|\psi\rangle|0\rangle\ \longmapsto\
\sum_{r,\alpha} K^{(s)}_{r\alpha}|\psi\rangle\,|r,\alpha\rangle,\qquad
\sum_{r,\alpha} K^{(s)\dagger}_{r\alpha}K^{(s)}_{r\alpha}=I.
$$
It extends to a unitary by completing orthonormal bases. Subsequent gates may use recorded values as controls while preserving them. Two independent pointers can be written by copying an orthogonal label. This does not copy unknown quantum states. For any finite depth, conditioning on the corresponding clock coordinate gives the usual probability of the record string, obtained by multiplying the appropriate Kraus operators in their gate order and summing squared norms over the hidden indices. Every site beyond the last write gives the same old record probabilities if all later gates preserve their projectors. The same is true of the coarse tail event. The calculation involves finite strings only. It requires no normalizable vector with infinitely many written cells.

This construction tests the strongest interpretation of a persistent record. The same stationary solution contains arbitrarily long readable strings with correlations appropriate to a branching experiment. The half-line, the preparation of blank cells, the assignment of the local gates and the rule to condition on a site supply structure. Equation (1) does not give an internal observer a way to replace one setting of an already complete history at no cost. [Records](Records.md) addresses that distinction. The inverse result [Sustained §5](Sustained.md#5-recovering-early-states-from-late-success) can force the occupied line from separation and a probability law. It does not force the gates to write memories, or establish actual passage.
