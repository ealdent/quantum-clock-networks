# Local quantum dynamics in the volume clock

Does the [crossing measure](GowdyVolumeCrossing.md) give enough information to construct wavefunctions for a fixed geometric volume? In the signed theory the answer is yes, using the amplitudes in its [positive current](GowdyVolumeCurrent.md). Probabilities alone would lose the phases.

Take any norm-continuous, bounded-at-each-area wave operators $P(b),C(b)$ of the [area evolution](GowdyVolumeFlow.md). Write $C=B^\dagger B$ with $B:E\to F$ continuous in operator norm. One choice is the [positive square root](GowdyVolumeChartRoot.lean) on $E$. Set $\alpha=3/4$. At log volume $c$ the two amplitudes are functions of log area $b$,

$$
 f(b,c)=\sqrt\alpha\,\mathcal F[U(0,b)X](c),\qquad
 g(b,c)=B(b)\,\mathcal F[U(0,b)(X/k)](c).
$$

These formulas hold first on a dense set of finite-band data with $X/k\in L^2$, with Fourier phase $e^{-ikc}$. [The differential equations](GowdyVolumeChartEquation.lean) there are

$$
 i\partial_c
 \begin{pmatrix} f\\g\end{pmatrix}
 =
 \begin{pmatrix}
 (P-i\partial_b)/\alpha & B^\dagger/\sqrt\alpha\\
 B/\sqrt\alpha & 0
 \end{pmatrix}
 \begin{pmatrix} f\\g\end{pmatrix}.
$$

Only $f$ is differentiated in area. In particular we never differentiate $B$. The area current in this description is $\|f\|^2/\alpha$ and the density is $\|f\|^2+\|g\|^2$. The local conservation identity is in [GowdyVolumeChart.lean](GowdyVolumeChart.lean).

## Exactly which pairs come from histories

The [map $J_c$](GowdyVolumeUnitaryExtension.lean) extends by isometry from initial area data to $L^2(db; E\oplus F)$. For any Borel set of areas it [intertwines](GowdyVolumeUnitaryEvent.lean) the crossing projection with multiplication by the indicator. Thus it also reproduces the complex matrix elements between distinct states. Its [exact range](GowdyVolumeUnitaryRange.lean) is

$$
  \{(f,g): g(b)\in\overline{\operatorname{ran} B(b)}\ \text{for almost every } b\}.
$$

This condition allows arbitrary first components. To prove sufficiency, take a pair orthogonal to every image. Localize it to Borel sets and test against [two packets](GowdyVolumeSpan.lean), proportional to $k$ and $k^2$ on $[-1,1]$. Rational launches and rational Fourier modulations suffice by continuity. Parity isolates each component independently. The first must vanish and the second must be annihilated by $B^\dagger$ almost everywhere. [The null-set argument](GowdyVolumeUnitaryKernel.lean) uses the essentially separable ranges of the functions being tested, so the range formula works even without assuming a separable wave space.

The space of allowed pairs is closed and independent of $c$. On it [the evolution](GowdyVolumeUnitaryData.lean) $J_d J_c^{-1}$ is unitary, composes and depends only on $d-c$. [Its strong derivative](GowdyVolumeUnitaryMove.lean) on $kX\in L^2$ equals $-i J_c(kX)$.

For $B=\sqrt C$, absence of zero modes almost everywhere is [sufficient for the full pair space and necessary when $E$ is separable](GowdyVolumeUnitaryFull.lean). The [unsubtracted cyclic rotor](GowdyVolumeUnitary.lean) passes that test for $N\ge2$, $m\ge3$, nonzero first mesh and nonzero $\hbar$. The lower spectral bound need not be uniform in area. The argument uses signed $k$ on the full line. A single orientation has a further restriction. This conclusion concerns the reduced model at each resolution and gives no continuum limit by itself.
