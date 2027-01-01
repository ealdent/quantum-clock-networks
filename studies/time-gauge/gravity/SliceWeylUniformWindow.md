# A uniform energy window from finite-time tracking

`ADM.Slice.Tidal.Fock.Thermal.window_mass` applies to a unit vector \(v\) in the radiative Fock space. On a fixed interval \([l,r]\) of length \(\Delta>0\), suppose
\[
 \|U(t)v-c e^{-iEt}v\|\le b,\qquad 0\le b,\qquad b^2<1+|c|^2.
\]
The complex constant \(c\) need not have unit modulus. The theorem does not require neutrality, a finite energy expectation, or a sign for \(E\).

For a component with energy \(a\ne E\), integrating its squared phase error gives a lower bound
\(\Delta(1+|c|^2)-4|c|/|E-a|\). This follows from the two boundary terms of the complex exponential primitive in `component_lower`. Integrate finite occupation sums first, using the pointwise error bound, then take the limit of their nonnegative weights. For every \(M>0\), `window_estimate` gives
\[
 H_M(1-W_M)\le\Delta b^2,\qquad
 H_M=\Delta(1+|c|^2)-4|c|/M,\qquad
 W_M=\Pr_v\{|a-E|\le M\}.
\]
Choose \(Z=\Delta(1+|c|^2-b^2)/2\), \(M=(4|c|+1)/Z\). Then \(H_M\ge\Delta b^2+Z\). Thus `band_mass` gives \(W_M\ge Z/H_M>0\) with constants independent of \(E\) and \(v\). `window_mass` applies inclusion to bound `Low.weight (E+M) v` from below by the same number.

A time-dependent common scalar requires its own approximation by a constant on a nonempty interval. These results alone impose no such regularity.
