# Clocks that approach the gravitational scaling

This note asks how many geometric sections can be distinguished from internal matter alone. The [permanent recorder](Record.md) asks a separate question about writing a stable marker value. An observer carrying the same permanent report throughout an interval cannot infer the section from that report.

## 1. Elementary oscillatory estimate

For phases $\phi_k$, $k=0,\ldots,D$, suppose the increments $d_k=\phi_{k+1}-\phi_k$ are nondecreasing and in $[d,\pi]$ with $d>0$. Put $z_k=e^{i\phi_k}$ and
$$
 w_k=(e^{id_k}-1)^{-1}=-\tfrac12-\tfrac i2\cot(d_k/2).
$$
Sum $z_k=w_k(z_{k+1}-z_k)$ by parts. The imaginary parts of $w_k$ are monotone and their real parts are constant. With $x=d_0/2,\ y=d_{D-1}/2$,
$$
 \left|\sum_{k=0}^{D-1} z_k\right|
 \le \tfrac12(\csc x+\csc y+\cot x-\cot y)
 =\tfrac12(\cot(x/2)+\tan(y/2))
 \le 2/d+1/2\le 4/d .
$$
The final phase at $D$ is an auxiliary number only. The same proof applies to decreasing phases by complex conjugation. This bound uses no assumption of random phase cancellation.

## 2. Ordinary constant levels, one fixed readout

Take the [exterior](README.md), $u=1/r$, and an inverse-radius interval of width $w>0$ within $[0,1/a]$, with limiting endpoints permitted. Introduce $D=1+\lceil 2\Delta w/\epsilon\rceil$ constant action levels
$$
 j_k=\Delta(1/4+k/(8D)),\quad k=0,\dots,D-1 .
$$
They obey $p_{\rm matter}=\rho$ and are regular on the whole exterior. They constitute a chosen finite spectrum. The estimates also hold when embedded as a conserved sector with no leakage. A set of independent rotor pairs of zero total shift charge can realize this spectrum in the sector with exactly one excited pair, by choosing the two inertia coefficients in pair $k$ to sum to $j_k$ for momentum numbers $(1,-1)$.

Use one endpoint as the section specifying the old correlations. This is a boundary datum. Include both possible signs of the radial orientation among the hypotheses. Label signed offsets in inverse radius by $z=\pm|u-u_{\rm ref}|$ with the two zeros identified. In the momentum basis the relative phase between two candidates is an integral of $p_{1/u}(j_k)/(\epsilon u^2)$. For opposite signs the two integrals add. For equal signs one integrates the difference interval. After possibly exchanging candidates the relevant length in $u$ is $|z-z'|$.

On the band $1/4\le j/\Delta\le3/8$, $7/9\le W\le4$. For the upper bound use $Bu^2+\Delta u^2/2\le1$ and $j^2u^4/4\le\Delta u^2/2$. The lower bound follows by dropping positive terms. Hence $1/2\le W^{-1/2}\le6/5$ and this rate increases with $j$. Integrating the rate over a step $\Delta/(8D)$ shows that the increments of the phase difference across the modes are nondecreasing and lie in
$$
 \left[\frac{\Delta|z-z'|}{16D\epsilon},\ \frac{3\Delta |z-z'|}{20D\epsilon}\right]\subset (0,\pi] .
$$
By §1 the magnitude of the normalized overlap for equal amplitudes is at most $64\epsilon/(\Delta|z-z'|)$. Choose
$$
 N=1+\left\lfloor\frac{\Delta w}{512\epsilon}\right\rfloor
$$
unsigned sections, equally spaced including the endpoints if $N>1$. The $2N-1$ signed candidates have overlap at most $1/(8n)$ at index separation $n$. Their squared off-diagonal sums per row are at most $1/16$. The [square-root decoder proof](Record.md) therefore gives at least $15/16$ success on each pure candidate with one fixed readout and no sign input. Merge the two signs of each offset. A one-section test is trivial.

Use the old mixed state
$$
 \frac1D\sum_{\ell=0}^{D-1}|\ell\rangle\langle\ell|\otimes
 \left[(1-\nu)|f_\ell\rangle\langle f_\ell|+\nu I/D\right],\qquad
 f_\ell(k)=D^{-1/2}e^{2\pi i k\ell/D},\qquad \nu=1/50 .
$$
The label is a conserved internal degeneracy. Both marginals are exactly maximally mixed, and the joint state is full rank. This assumes valuable correlations. The readout is the single block-diagonal measurement obtained by conjugating the decoder by the fixed phase character in each label block. Its worst-case success is at least $147/160$. The conditional reference could have any common known offset, absorbed in the fixed decoder. No clock origin is determined by the field equations.

With $w$ a fixed fraction of $1/a$, the lower and [upper](README.md) counts both grow as $\Delta S$. A statement about bits requires taking a logarithm. In fact the accessible information at large scale is $\log(\Delta S)+O(1)$ nats for a suitable prior and allowed states. Here is the refinement needed to get additive rather than multiplicative accuracy. Set $\nu=\min(1/50,1/N)$, still full rank. For the pure code, the **error entropy** needs a little care since a bound on total error alone is insufficient. The same decoder works. We bound the probability of a large mistake directly.

For the ordered signed code let $V$ and $G$ be as in the [decoder proof](Record.md). Partition into consecutive blocks of $n$ indices and pinch $G$ to its block diagonal $B$. For $M=2N-1$ signed candidates ($M=2N$ in the permanent construction), the pointwise $1/(8|i-j|)$ bound gives
$$
 \|G-B\|_{\rm HS}^2/M\le C(1+\log n)/n .
$$
Indeed for distances $d<n$ at most $d\lfloor(M-1)/n\rfloor$ pairs cross a boundary in one direction, and for larger distances at most $M$ pairs contribute at each distance. For positive matrices, using eigenbases on the two sides,
$$
 \|\sqrt G-\sqrt B\|_{\rm HS}^2
 =\sum_{ij}|\sqrt{g_i}-\sqrt{b_j}|^2|\langle i|j\rangle|^2
 \le\sqrt M\|G-B\|_{\rm HS}
$$
by $|\sqrt x-\sqrt y|^2\le|x-y|$ and Cauchy–Schwarz. Thus the probability of displacements of at least $n$ for uniform signed candidates is at most $C'\sqrt{(1+\log n)/n}$. This also bounds either orientation with a uniform unsigned prior up to a factor of two. The square-root decoder has no amplitude outside its candidate basis on pure code states. Merging the signs can only reduce the displacement.

The resulting signed integer error $E$ has uniformly bounded $\mathbb E\log(1+|E|)$ by summing the tail on dyadic scales. Its entropy is bounded by comparing to a fixed distribution proportional to $(1+|E|)^{-2}$. The noise component costs at most $h(\nu)+\nu\log N$ in conditional message entropy by revealing its mixture flag in the chain rule. Hence $I\ge\log N-O(1)$, matching the logarithmic [upper estimate](../ticks/README.md). The same block proof applies to the permanent alphabet. It works for fixed $\nu>0$ with coefficient $1-\nu$ in the lower bound. The additive-constant version uses a family with decreasing noise. All norms labeled HS are Hilbert–Schmidt norms.

## 3. Exact orthogonality with tailored spectra

A different design almost saturates the orthogonal-count bound without relying on a large oversampling factor. Set $J=\Delta/2$. For each fixed $0<\lambda<1$ use the unique action profile satisfying
$$
 p_r(j_\lambda(r))=\lambda p_r(J).
$$
These are engineered functions of local density tuned to the two vacuum masses. The pressure restriction is a nontrivial check. Let $z=r^{-2}$, $F(k,z)=W(k,\sqrt z)^{-1/2}$ and extend $F(0,z)=0$. Then
$$
 p_r(j)=z\int_0^j F(k,z)\,dk,\qquad
 \ell(k)=z\,\partial_z\log F=-\frac{Bz+k^2z^2/2}{2W}.
$$
For $0<k\le J$, $F$ increases with $k$, $\ell$ decreases and $-1\le\ell\le0$. Let $\bar\ell$ be the $F$-weighted average on $[0,J]$. Implicit differentiation gives
$$
 -z\frac{dj_\lambda}{dz}
 =\frac{\int_0^{j_\lambda}F(\ell-\bar\ell)\,dk}{F(j_\lambda,z)}
 \in [0,j_\lambda].
$$
The lower bound follows by comparing the weighted means on a prefix and on the whole interval. The upper follows from $|\ell-\bar\ell|\le1$ and monotone $F$. Consequently $0\le rj_\lambda'\le2j_\lambda$. All differentiations are at positive finite radius with continuous extensions of the integrands at $k=0$.

Use $D$ equally spaced values of $\lambda$ in a fixed band of width $q<1$. Let $A=\epsilon^{-1}\int_R^T p_r(J)\,dr$. Candidate sections separated in this integrated coordinate by $2\pi(D-1)/(Dq)$ give orthogonal Fourier vectors for up to $D$ labels. Hence one can place $D$ such labels if $A\ge 2\pi(D-1)^2/(Dq)$. For a fixed orientation and $q$ close to one, the count approaches half the length upper bound $1+A/\pi$ in the large-$A$ regime. With unknown orientation one can instead use $2N-1\le D$ signed candidates and merge signs. The old noisy Fourier-label state above replaces perfect orthogonality by success at least $1-\nu$. Exact decoding cannot hold for full-rank states on a common finite space.

## 4. What the uninitialized memory condition costs

For any marker-independent old reader state $\rho$ of dimension $d$ subject to conditional unitaries and any fixed decoder, $N$ equally probable inputs satisfy
$$
 NP_{\rm correct}\le d\|\rho\|_{\rm op},\qquad
 I\le \log d-S_{\rm vN}(\rho).
$$
The first inequality follows by replacing each conditional state by $\|\rho\|_{\rm op} I$ in the success sum. The second follows from the entropy of the average and invariance of the conditional entropies. In particular a completely mixed, uncorrelated reader cannot work. With maximally mixed individual parts, the second resource is exactly the total correlation. For the noisy Fourier construction the resource is $\log D$ minus the entropy of $(1-\nu+\nu/D,\nu/D,\ldots,\nu/D)$, asymptotically $(1-\nu)\log D-h(\nu)+o(1)$ for fixed noise. The same expression holds for the cyclic shift and phase labels in the permanent construction when the entire reader is counted. In both cases a change of joint basis could expose a low-entropy relative degree of freedom. No claim of recording from thermodynamic equilibrium is warranted.

The conditional-unitary argument also applies to section labels on a common unitary orbit. The binary parity source in [Record.md](Record.md) is a different experiment with preexisting marker–memory correlations. The simple independent-reader bound does not apply to that localization task.

The estimates and constructions in this note are written proofs. [Record.lean](Record.lean) checks scalar ingredients for the square-root measurement, error and kernel bounds.

## 5. Exact quantum information on the far end

The [short-curve theorem](../ticks/README.md) has a tight physical application here. Use the quantum information of the ensemble, $\chi=S(\bar\rho)-\mathbb E S(\rho_x)$ in finite dimension, with unrestricted prior. This is an upper bound on classical information in a single measurement. Specify one radial branch and optimize over allowed old full-rank states, dimensions and devices. In the following table $L$ is fixed by the geometry.

| Hidden quantity | Available system | $L$ |
|---|---|---|
| Section on $[R,\infty)$ | Internal matter, fixed measurement frame and mass coupling only | $L_*=(2\epsilon)^{-1}\int_R^\infty p_r(J)\,dr$ |
| Conserved additive marker value | Independent reader, with all its internal reference systems, at one common section | $\mathcal B=(2\epsilon)^{-1}\int_R^\infty[p_r(J)-2p_r(J/2)]\,dr$ |

For either row, if $L\le1/16$ then
$$
 \sup\chi=h(\sin^2(L/2)),\qquad
 \log2-h((1-\sin L)/2)\le\sup I_{\rm single}\le L^2/2.
$$
For the upper bounds apply the [state length estimate](README.md) or the [parameter length estimate](Transfer.md), respectively. For the lower bounds choose two equally likely endpoints and two extreme cost modes. In the first case use constant costs approaching $0,J$, in the second the balanced additive levels in [Spectrum.md](Spectrum.md) before the report locks. With equal amplitudes, the angle between the two output rays approaches $L$. In place of a pure input use the full-rank two-mode noisy Fourier state of §2 with its old label, taking the positive noise to zero. The two orthogonally labeled blocks contribute the same information, since a constant diagonal sign relates them. Taking finite sections tending outward and using continuity of finite-dimensional entropy gives the supremum. The pure balanced mixture of endpoints has eigenvalues $(1\pm\cos L)/2$. The equal-prior binary chord measurement induces the symmetric error $(1-\sin L)/2$. These are limiting capacities. They are not a statement about every fixed full-rank old state or about a classical display preserving all quantum information.

At fixed geometry as $R\to\infty$, $L_*\sim\Delta/(4\epsilon R)$ and $\mathcal B\sim(\sqrt3-1)L_*$. Consequently even optimizing over devices, the single-read capacity is asymptotic to $L^2/2$ and the quantum bound is asymptotic to $(L^2/2)\log(1/L)$. The latter logarithm cannot be treated as readable information in a single sample.

