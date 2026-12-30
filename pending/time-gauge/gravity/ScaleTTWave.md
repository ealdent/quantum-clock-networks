# A six-site cubic test for every positive lattice scale

Import `ScaleTTWave` and use the namespace `ADM.Quantum.ScaleTT`. For any integer \(n>0\), `waveSites n hn` contains both catalog polarizations at
\[
  (3n,0,0),\qquad (0,4n,0),\qquad (3n,4n,0).
\]
Each site has sine and cosine coordinates. The witness uses only the cosine coordinate. The third ray is \(-k_3\), whose cosine agrees with the one at \(k_3\).

## Statement

Let \(S\) be any finite regulator containing these six sites. For a frame \(b\) and log scale \(r\), assume
\[
  b.\mathrm{width}(i)^2=e^{2r}|k_i|/2
\]
on the six sites. Let \(x\) be `waveCoord hn hS a d e` and \(p_{ij}=b.\mathrm{width}(i)^2 x_{ij}\). Write \(H=\mathrm{field}(x)\) and \(P=\mathrm{dual}(r,\mathrm{field}(p))\). Then `wave_value` proves the exact equality
\[
  \mathrm{kineticCubic}(H,P)+\mathrm{curvatureCubic}(H)
   =-\frac{1103}{100}\,n^2\,a d e.
\]
Here the plus sign is part of the requested cubic test. The real Hamiltonian coefficient `LatticeReduced.cubic` is \(e^r(\mathrm{kineticCubic}(H,P)-\mathrm{curvatureCubic}(H))\). Passing from this test to a vacuum matrix element is a separate step.

For a global calibration `h`, use `wave_nonzero hn hS b r h`. In the minimal regulator take `hS := Finset.Subset.refl (waveSites n hn)`. For the exact value and vanishing outside the six sites, use `wave_witness hn hS b r (fun i _ => h i)`. Both witnesses take all three amplitudes equal to one.

## Calculation

`field_rayCosine` expands each explicit TT matrix \(A\) from `EinsteinVertexModes` in the catalog basis with coefficients \(\langle \mathrm{pol}_j,A\rangle/2\). Hence \(H=a W_1+d W_2+e W_3\), with \(W_i(u)=A_i\cos(k_i\cdot u)\). In `wave_dual`, the \(e^{-2r}\) from the dual cancels \(e^{2r}\) from the widths. The coefficients of \(P\) are \(3na/2,4nd/2,5ne/2\).

A signed resonance with a repeated wave would require the third wave to have zero frequency or twice the repeated frequency. The interval \([3n,5n]\) excludes both. The proof removes these terms from the trace and the ordered Einstein expansion. For the six remaining permutations, the averaged trace is \(-1/4\), since the matrix trace is \(-1\) and the cosine product averages to \(1/4\).

The kinetic term therefore has coefficient \(-(3\cdot4+3\cdot5+4\cdot5)/4=-47/4\) in units of \(n^2ade\). The metric Hessian multiplies each TT mode by \(|k|^2/2\). Pairing it with \(H^2/2\) with the sign from `metricMixed_eq` gives \(+(3^2+4^2+5^2)/8=50/8\). By `curvature_change`, the affine curvature coefficient is \(697/100-50/8=18/25\). Adding this to \(-47/4\) gives \(-1103/100\).

## Lean modules

- `ScaleTTWaveSites` proves membership, cardinality, disjointness across scales, frequency bounds, coordinate synthesis and the dual formula.
- `ScaleTTWaveTrace` proves Fourier selection, the general weighted triple contraction and the Einstein cubic on the full sum.
- `ScaleTTWaveValue` evaluates the kinetic term, Hessian correction, affine curvature and their required combination.
- `ScaleTTWave` gives the chart-level equalities and existence theorem.
