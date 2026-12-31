# Launch energy for an occupied gravitational packet

In `ADM.Quantum.Osgood.Quadratic`, fix the atlas window and the positive shear width. Write \(h=\beta.\mathrm{hbar}\), and let the traveling widths satisfy \(b_i=e^s\sqrt{K_i/2}\). For every \(L\ge 1\) with \(e^{-L}\le h\), uniformly for every vector of norm at most one supported in total particle number at most \(N\), the theorem `launch_sharp` gives
\[
  \int E_0(z)^2 |{\cal A}x(z)|^2\,d\nu(z)
   \le [C h L(L^3+N)]^2 .
\]
Here \(E_0\) is the actual full clipped symbol `Noise.meter β ρ w 0`. The integral is `square`, so it also accounts for the part of the multiplication operator outside the Gaussian analysis range. The estimate holds before restriction to neutral vectors. It allows entanglement, infinitely many occupied configurations in superposition and arbitrarily high momenta. The constant is independent of the vector, \(h,L,N\). The weaker `launch` packages the same estimate as \([C h L^4(N+1)]^2\).

For a set of \(d\) distinct oscillators put \(R=\sum |z_i|^2\). Summing the exact coordinate moments gives \(\int R|{\cal A}x|^2\le(d+N)\|x\|^2\). Multiplication by \(\overline{z_i}\) corresponds to a raised state supported up to \(N+1\). Apply the first inequality to each such state and sum to get \(\int R^2|{\cal A}x|^2\le(d+N+1)^2\|x\|^2\). Both steps use Hilbert space sums and almost-everywhere identities, with no independence assumption on the occupied-state measurement law.

At launch the position and momentum cross terms cancel in the raw matched pair. Radial clipping can only reduce each positive contribution. With the position mass included, a retained pair costs at most \(8e^{-2s}hK_i(|z_+|^2+|z_-|^2)\). The five shear modes have a fixed coefficient times \(h|z_i|^2\). The retained dimension plus one is at most \(6918 L^3\) by the lattice cube bound. The discarded positive energy is at most a constant times \(e^{-L}\) for every label by `cut_cost`. Together these give \(E_0\le C h L(1+R)\), which yields the displayed result.

This is an initial moment estimate. Propagation uses the separate quadratic comparison theorem. The proof requires the matched traveling widths and the stated particle bound. It assumes no positive-time moments.
