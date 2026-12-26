# A localized writer matching the size law

[Study 26](README.md) · [Quantum transmission](Broadcast.md) · [Velocity windows](Velocity.md)

Fix $d\ge2$ and an error target $0<\epsilon<1$. Use $d-1$ species of the same free massive scalar in one spatial dimension, mass $m>0$. This is a single model for **all** reader apertures below. It is the scalar case of the [flat example](Undamping.md). In the conventions there the two null momenta are $\lambda$ and $m^2/(4\lambda)$, so $H^2-P_{\rm sp}^2=m^2$ on one particle. The vacuum wedge with its two standard inclusions is the same input to the [clock recognition tests](CausalLine.md).

For every $0<\beta\le1/2$ there is a writer of radius $R$ of the matrix-unitary kind used in [Broadcast](Broadcast.md), such that
$$
RE\le C_{d,\epsilon}/\beta ,
$$
and for all sufficiently large $T$ the diamond with center $(T,0)$ and radius $w=\beta T$ allows entanglement fraction at least $1-\epsilon$. No relay or intervening action is used. For $\epsilon\le1/8$ and $\beta$ small, the lower bound there gives $RE\ge (1-R/T)/(320\beta)$. Thus the power of $\beta$ is sharp. We do not optimize the constants or the waiting time.

## The target packet

Use $k=m\beta/4$, a smooth real even unit $L^2$ profile $h$ supported strictly inside $(-1,1)$, and $f_k(p)=k^{-1/2}h(p/k)$. Its group velocities have modulus at most $\beta/4$. Write $f_j$ for the same profile in species $j$. The ideal isometry sends logical 0 to the field vacuum and $j=1,\ldots,d-1$ to $-i\,a^*(f_j)\Omega$. All these states have exterior vacuum in the [velocity factorization](Velocity.md) with $l=-\beta,\ r=\beta$. A decoder on the inside Fock factor is perfect. Hence there are arbitrarily accurate physical decoders at all sufficiently late dates for this fixed code.

To couple the input qudit to the field use the ideal generator on the relevant finite subspace
$$
G=\sum_{j=1}^{d-1}\bigl(|0\rangle\langle j|\otimes a^*(f_j)
+|j\rangle\langle0|\otimes a(f_j)\bigr).
$$
The pairs $|j,\Omega\rangle,\ |0,1_j\rangle$ are invariant swaps and $|0,\Omega\rangle$ is fixed by the evolution. At angle $\pi/2$ the input has been transferred while the qudit ends in $|0\rangle$. The generator need only be used on this finite subspace to compare evolutions.

## Both quadratures in one bounded room

Fix a small approximation tolerance $\eta$ depending only on $d,\epsilon$. There are **real local** directions $u_j,v_j$ in the one-particle localization subspace of the writer with
$$
\|u_j-f_j\|+\|v_j-if_j\|\le\eta,\qquad
\|\omega^{1/2}u_j\|+\|\omega^{1/2}v_j\|\le C_\eta\sqrt m,\qquad R=A_\eta/k .
$$
Here $\omega(p)=\sqrt{m^2+p^2}$. To prove it, take real slice data with Fourier transforms $\omega^{1/2}f_k$ for $u$ and $\omega^{-1/2}f_k$ for $v$. They are real in position since the packets are real and even. Before cutting off, the reconstruction $\omega^{-1/2}\widehat f+i\omega^{1/2}\widehat g$ gives the two desired directions separately. In the variable $p/k$ the two profiles, apart from the normalization and factors $m^{\pm1/2}$, are
$$
(1+(k/m)^2 s^2)^{\pm1/4}h(s).
$$
Their inverse transforms form a uniformly Schwartz bounded family since $0<k/m\le1/8$. Cut them off smoothly for $|kz|<A_\eta$, equal to one on the central half. The discarded scaled $H^1$ norms go to zero uniformly. Restoring factors, the energy-weighted error in $u$ is the ordinary data error, and for $v$ it is the norm of $\omega$ times the second Fourier error. In the scaled variable $\omega/m\le1+|s|$, so both are at most $\eta\sqrt m/2$ for sufficiently large $A_\eta$. Since $\omega\ge m$ the ordinary errors are as claimed. Use separate species for the directions.

## An exact local unitary of finite energy

Use $\phi(u)=a^*(u)+a(u)$ and $W(u)=e^{i\phi(u)}$. Replace $a^*(f_j)$ in the off-diagonal generator by
$$
\frac{S_\lambda(u_j)-i S_\lambda(v_j)}{2},\qquad
S_\lambda(u)=\frac{W(\lambda u)-W(-\lambda u)}{2i\lambda}
$$
and use the adjoint in the other direction. Call the resulting bounded self-adjoint local matrix $B$. For fixed $\lambda>0$, $C=\exp(-i\pi B/2)$ is an **exact** unitary in the required local matrix algebra. No nonlocal finite-rank cutoff has been applied to $C$.

On vectors with at most one particle the error in replacing a quadrature by the corresponding local one is $O(\eta)$ from the creation and annihilation norm bounds. The additional finite-difference error is at most $\lambda^2\|\phi(u)^3\xi\|/6$ by scalar spectral calculus. Successive actions visit sectors up to four particles, giving a uniform constant for bounded $\|u\|$ since $\|a^*(u)\|_{n\to n+1}\le\sqrt{n+1}\|u\|$. Hence on the ideal trajectory the generator error is at most $C_d(\eta+\lambda^2)$ in norm. Differentiate the comparison between the two evolutions to see that the final vector error, including an entangled reference, is at most $(\pi/2)C_d(\eta+\lambda^2)$. Choose both tolerances small once. The Bell probability after any decoder changes by at most the vector error. Combining with the asymptotically perfect decoder proves the claimed fidelity.

For completeness, the energy estimate does not follow from this norm comparison. Each Weyl displacement obeys
$$
\|\sqrt H\,W(u)\xi\|\le \|\sqrt H\,\xi\|+\|\sqrt\omega\,u\|\|\xi\| .
$$
Indeed $\|\sqrt H\,\xi\|^2=\int \omega(p)\|a(p)\xi\|^2\,dp$ summed over species. Commuting $a(p)$ through $W(u)$ adds the scalar displacement $iu(p)$. Use the triangle inequality and pass from finite analytic vectors to the form domain by closedness. Matrices on the ancillary qudit commute with $H$. Expand $B$ into its finite list of matrix coefficients times Weyl operators. Thus for constants $L,M$ depending only on $d,\epsilon$,
$$
\|B\|\le L,\qquad \|\sqrt H\,B\xi\|\le L\|\sqrt H\,\xi\|+M\sqrt m\,\|\xi\| .
$$
Iterating on the unit initial vector with vacuum field bounds the energy seminorm of the $n$th power by $n L^{n-1}M\sqrt m$. The exponential series therefore converges in the form domain, with final seminorm at most $(\pi/2)e^{\pi L/2}M\sqrt m$. Squaring and using $R=4A_\eta/(m\beta)$ proves the upper bound.

This realizes one chosen aperture per source preparation. Sending a narrower velocity packet when asking for a smaller reader changes the input. It does not contradict the loss of all information for a **fixed** preparation and a shrinking fractional aperture. The field realization and its analytic estimates are written proofs.

[PacketEnergy](formal/PacketEnergy.lean) checks the norm and energy recurrences, the exponential partial-sum bound and inverse-aperture scaling. The [numerical test](checks/velocity.py) cuts off the two initial quadratures, measures their energy-weighted errors and propagates the packets for five apertures. It does not simulate the infinite field algebra.
