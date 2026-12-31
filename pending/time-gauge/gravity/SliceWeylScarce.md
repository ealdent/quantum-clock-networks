# Scarcity of translation-neutral energy levels

In the two-polarization radiative Fock space let \(A(B)\) count every occupation of energy at most \(B\), and let \(Z(B)\) count those of zero total spatial momentum. Zero-frequency labels are excluded and the vacuum is retained. The theorem `ADM.Slice.Tidal.Fock.Thermal.scarce_above` gives, for any fixed real allowance \(M\), any fraction \(d>0\), and any lower cutoff \(L\), a \(B\ge L\) with
\[
 Z(B+M)<d\,A(B).
\]

For each neutral occupation, append \(j=0,\ldots,N-1\) identical positive first-axis unit quanta. The resulting first charge component is exactly \(j\). Removing these quanta therefore recovers the original occupation, even when that label was already occupied. The resulting injection gives \(N Z(B+M)\le A(B+M+N)\).

Choose \(N\) with \(Nd>4\) and \(D=M+N>0\). At inverse temperature \(s=\log(2)/D\), the Gibbs estimate bounds \(e^{-sB}A(B)\) above, while this quantity is positive for nonnegative \(B\). It cannot double at every step of length \(D\) above \(\max(L,0)\). At a step where it fails to double, \(A(B+D)<4A(B)\), proving the claimed scarcity.

This is an arbitrarily high sequence of windows with arbitrarily small ratios. The proof does not claim that the ratio converges along all cutoffs, or constrain allowances that grow with the cutoff.
