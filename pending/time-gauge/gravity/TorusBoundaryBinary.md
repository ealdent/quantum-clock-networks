# Resolving two candidate log scales

The [full-interval clock](TorusBoundary.md) estimates an unknown scale from many copies. A separate question is how close two *specified* alternatives can be while a single binary test still distinguishes them. Here the resource is a single use of the evolution with a tailored input, followed by a yes/no rank-one measurement. We first leave the maximum occupation unrestricted.

## Resolution of order \(\hbar\)

`binary_scale` in [TorusBoundaryBinary.lean](TorusBoundaryBinary.lean) uses the same window and quantization as the full-interval result. There are \(a,C>0\) independent of \(\hbar\), the wave widths and the shear width. Fix the frame and a tolerance \(\varepsilon>0\). One finite list of preparation and detector pairs works for every pair \(r,t\in[s-a,s+a]\) with
\[
 t-r\ge C\hbar .
\]
Choose a member from the list **using the two candidates**. Its yes probability is \(>1-\varepsilon\) at \(r\) and \(<\varepsilon\) at \(t\). Both kets have finite support in neutral occupations. The list may change with the frame and tolerance. This is a single-copy discrimination statement. The result for a fixed interval is informative as \(\hbar\downarrow0\), and can be vacuous for \(C\hbar>2a\).

The other direction holds for **every** unit input and unit rank-one detector. Write \(g=|-4/c|\) and take \(M\) from the uniform bound on the clipped symbol. `contrast` gives
\[
 \hbar\,|p(r)-p(t)|\le 2g(|M|+1)(t-r),\qquad r\le t.
\]
Thus an error below \(\varepsilon<1/2\) at both candidates requires \(t-r\ge (1-2\varepsilon)\hbar/(2g(|M|+1))\). This proves the scale in \(\hbar\) for this test class. The constants are sufficient bounds and have not been optimized. No universal bound in seconds, mean occupation estimate or constraint on the energy of a real detector follows.


## From the Einstein interaction to a spectral statement

Write \(\sigma\) for the nonzero signed coefficient chosen in `signed_exists`. Compactness of the scale interval gives a common strictly positive minimum \(m\) of \(\sigma\Delta H\) at the \(+1\) spectator sign. The opposite sign has a strictly positive signed difference as well. If \(G_\pm\) are the two integrated energies, the alternating difference of
\[
 (x,y,z)\mapsto G_+(x,y,z)-G_-(x,y,-z)
\]
is \(\Delta G_++\Delta G_-\). Consequently at least one of the eight sign choices has a change of action across the half turn of magnitude at least \(d(t-r)\), where \(d=m/(8|\sigma|)>0\). This is `variation`. It works separately on each subinterval with one common \(d\).

[The packet estimate](TorusRaySpectrum.md) places every phase along that continuous arc in the approximate point spectrum of \(U(r,t)\). When \(g\,d(t-r)/\hbar\ge2\pi\), the arc covers all phases. `spectrum_window` proves on the **physical** Hilbert space
\[
 \operatorname{spec}U(r,t)=\{w:|w|=1\},\qquad
 \|U(r,t)-z\,\mathrm{Id}\|=1+|z| \quad (z\in\mathbb C).
\]
The argument supplies approximate eigenvectors. Spectral type and the existence of exact eigenvectors are open here.

Take approximate \(+1\) and \(-1\) unit vectors and choose their relative phase so their inner product is real and nonnegative. Their sum has norm at least one and is orthogonal to their difference. On the normalized sum the return probability can therefore be made arbitrarily small. Transport back to the shared preparation point \(s\) and approximate both kets in the dense finite-support subspace. Strict inequalities persist. The set of separated pairs is compact, so a finite subcover yields the list. The lower bound follows by comparing to a constant vector along the short evolution and bounding the change of a Born probability.

For background, [Acín](https://arxiv.org/abs/quant-ph/0102064) studies distinguishability of unitary operations and [Becker, Datta, Lami and Rouzé](https://arxiv.org/pdf/2006.06659#page=3) treat energy-constrained unitary discrimination. Here the distinctive step is deriving an arc from the reduced Einstein Hamiltonian after the charge projection and spatial limit. The argument uses no ancillary space. The upper bound samples the exterior plateau and does not assume a bound on preparation cost. In particular, it cannot establish an intrinsic time scale of general relativity or independence of the continuation.
