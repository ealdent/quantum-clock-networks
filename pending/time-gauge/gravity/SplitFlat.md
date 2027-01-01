# How much fluctuation can the flat vacuum tolerate?

Flat data mean the identity metric and zero momentum, on the three-torus with unit constant smearing. Each metric is displaced about the identity. Each field has the same fluctuation multiplier \(d\), so \(\hbar=d^2\). The state \(\Omega\) is the original Fourier oscillator vacuum. Let \(H_{N,d}\) denote this particular Wick-ordered ADM normal on a grid with \(N=n+1\) sites in each direction, \(M=N^3\), \(h=2\pi/N\). The target zero is justified independently by [the flat symbol](SplitFlatPair.lean).

For every \(N\ge21\), every real \(d\), and every complex number \(c\), Lean proves

\[
 \|(H_{N,d}-cI)\Omega\| \ge
   \frac{3}{128\pi^2} d^2\sqrt M\, N^2.
\]
For \(d^2M\le1\) it also proves \(\|H_{N,d}\Omega\|\le A d^2\sqrt M\,N^2\) with a grid-independent \(A\). Thus on **any** refining sequence,

\[
  H_{N,d}\Omega\longrightarrow 0\quad\text{in norm}
    \quad\Longleftrightarrow\quad \hbar N^{7/2}\longrightarrow 0.
\]

Allowing an arbitrary scalar subtraction at each step leaves this existence criterion unchanged. At fixed nonzero \(\hbar\) the norm diverges even after that subtraction. See [lower bound](SplitFlatLower.lean), [equivalences](SplitFlatSharp.lean) and [fixed scale](SplitFlatExample.lean). Sharpness here refers to the power of \(N\). The prefactor in the lower bound need not be optimal.

## Which part of gravity is detected?

* Put a diagonal polarization \((0,1,-1)\) at \(x\), then another three mesh steps along the first axis. The [mixed derivative](SplitFlatPair.md) of the actual curvature stencil is \(3/(8Mh^2)\). The polarization is transverse to the separation and traceless. A pulse localized at one site is **not** a projection onto the physical transverse-traceless Hilbert space.
* The [displaced vacuum identity](SplitFlatVac.md) relates one Wick block to its classical evaluation. [Integration by parts](SplitFlatWard.lean), applied [twice](SplitFlatDouble.lean), gives each of the two contractions a factor \(d M/2\). [Locality](SplitFlatLocal.md) eliminates all single-site terms. Thus [each two-particle overlap](SplitFlatResponse.lean) equals \(3d^2M/(32h^2)\).
* The [orthogonal packets](SplitFlatGram.md) have norm \(M\). Bessel's inequality across all \(M\) centers yields the stated lower bound. It holds also for subtraction of **any** vector orthogonal to all those packets. A counterterm with the same separated overlap needs a separate test.
* For the other direction, [the constant and linear parts cancel](SplitFlatCancel.md), including the periodic sum in the curvature term. [Expanding the displaced product](SplitFlatDegree.md) leaves degrees 2 through 10. [Orthogonality and finite overlap](SplitFlatEnergy.md) bound the norm of each degree and hence the sum. The smallness condition eventually holds whenever \(\hbar N^{7/2}\to0\).

At \(\hbar=N^{-7/2}\), [the order-22 test](SplitSemiCritical.md) passes at **zero** background while the positive flat metric retains an order-one response. The comparison is between two tests in this regulator. It does not identify the two backgrounds or imply that one test controls all quantum states. None of these arguments derives the cutoff prescription from first principles or rules out a change of vacuum or of ordering.
