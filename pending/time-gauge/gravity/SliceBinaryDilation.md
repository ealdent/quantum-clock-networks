# High frequencies do not uniformly remove half-line measurement noise

Import `SliceBinaryDilation` and open `ADM.Slice.BinaryCell`.
The physical space is the positive Fourier subspace of \(L^2(\mathbb R)\).
Let \(P\) be the exact gate of \((-\infty,0]\), \(J\) the inclusion,
\(Q=J^\dagger P J\), and \(D=Q-Q^2\). The same \(D\) is obtained for
the complementary gate \(1-Q\).

## A fixed frequency ratio

`high_band` proves that for each \(R>1\) there is \(c_R>0\)
such that for **every** \(B>0\) there is a unit \(x_B\) with
\[
 \mathrm{supp}\,\widehat{Jx_B}\subseteq[B,RB],\qquad
 B<\langle x_B,H x_B\rangle<RB,\qquad \|H x_B\|\le RB,
 \qquad \langle x_B,D x_B\rangle=c_R\le\|D x_B\|.
\]
Fourier support is up to null sets. `band_smooth` makes every such
orbit smooth in Hilbert norm. Indeed the generator preserves the band,
and the derivative is the translate of \(-iH x\). No lower bound on
\(c_R\) as \(R\downarrow1\) is asserted.

Start with a unit vector supported in frequency on \([1,R]\). Positive
time dilations \(f(t)\mapsto T^{-1/2}f(t/T)\) preserve the Hardy subspace
in both directions. They commute with \(P\) because the sign of \(t\)
is unchanged. Consequently `Q_resize` and `noise_constant` give exact
invariance of both the noise expectation and its vector norm. Choose
\(T=1/B\). Strict positivity at the initial vector follows from the
previously proved `Gate.strict`.

## Sharp uniform bound

`noise_tail_iff` and `variance_tail_iff` prove that for any \(B>0\)
the supremum over unit vectors in all finite bands \([B,L]\),
\(L>B\), of either \(\|D x\|\) or \(\langle x,D x\rangle\)
is exactly \(\|D\|\). The statements use equivalences of upper bounds
and do not require the supremum to be attained. `near_norm` gives the
smooth finite-band norm witnesses explicitly as existences.

`band_dense` exhausts the positive Fourier line by finite intervals
away from zero. The point at frequency zero has measure zero. Dilation
moves each interval above the desired cutoff without changing the
output norm. `tail_bound_iff` formulates this argument for any bounded
linear map whose output norm is dilation invariant. For the variance
apply it to the leakage map \(P J-JQ\), whose squared norm is \(\|D\|\).

This is compatible with `Gate.small` in `SliceBinaryCellPacket` for
modulating a fixed waveform. Here the waveform changes by dilation as
the lower frequency increases. No comparison at fixed absolute bandwidth
or with a constant energy budget follows.
