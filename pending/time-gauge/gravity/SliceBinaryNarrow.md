# Narrow spectral windows for the half-line gate

In `ADM.Slice.BinaryCell`, let `P` be multiplication by the indicator of
the negative half-line, `J = Hardy.embed`, and `Q = J† P J`. For every
unit positive-frequency state whose Fourier transform vanishes almost
everywhere outside `[B,B+w]`, with `B > 0` and `w ≥ 0`,
`narrow_sqrt` and `narrow_leak_sqrt` give

\[
 \|(Q-Q^2)x\| \le \sqrt{2w/B},
 \qquad \|(1-JJ^*)PJx\| \le 2\sqrt{2w/B}.
\]

The bounds hold uniformly over the entire spectral window. The weaker
`narrow` and `narrow_leak` share the common upper bound
\(2(w/B+\sqrt{2w/B})\).

## Proof

Write \(V(t)=e^{iBt}U(t)\) for translation with the carrier removed,
and \(\psi=Jx\). The phase estimate gives
\(\|V(t)\psi-\psi\|\le tw\) for \(t\ge 0\).
At the half-line boundary \(PV(t)P=PV(t)\). Thus
\[
 \|V(t)P\psi-P\psi\|^2 =
 2\operatorname{Re}\langle\psi-V(t)\psi,P\psi\rangle\le 2tw .
\]
This identity avoids a separate triangle estimate for the moving boundary.

Set \(v=P\psi\) and average \(V(t)v\) over \(0\le t\le 1/B\).
The average \(a\) lies within \(\sqrt{2w/B}\) of \(v\).
Its carrier derivative \(d=B(V(1/B)v-v)\) has Fourier transform
\(i(B-r)\widehat a(r)\). Since \(B-r\ge B\) at negative frequencies,
\(\|(1-JJ^*)a\|\le \|d\|/B\le\sqrt{2w/B}\). Projection and the
triangle inequality give the leakage bound. This step needs no
differentiability of the truncated state.

Finally \(z=(1-JJ^*)PJx\) obeys
\(JJ^*(2P-1)z=2J(Q-Q^2)x\). Reflection \(2P-1\) preserves norm, so
`defect_le_leak` gains a factor of one half. This proves uniform
convergence when relative bandwidth tends to zero. A lower carrier
cutoff alone does not suffice, as shown by `ADM.Slice.BinaryCell.high_band`
in `SliceBinaryDilationBand`. No optimality of
these upper constants is asserted.
