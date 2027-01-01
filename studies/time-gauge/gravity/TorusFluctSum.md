# Weighted physical derivatives of the Einstein clock

Import `TorusFluctSum` for `ADM.Quantum.Osgood.Noise.einstein_sum`.
For a fixed `Window u a`, one nonnegative constant works for every
`d ∈ domain s a` and every finite set of sites, including the empty set.
The sum always includes the five homogeneous shear bands. The estimate
uses physical basis vectors before applying any clipping Jacobian.

Write \(r=d.1\), \(z=-e^r/c\), \(H=\mathtt{clockJet}\ u\ d\),
\(V=\mathtt{vacuumJet}\ d\), and \(E=\mathtt{vacuumEnergy}\ (\mathtt{weaken}\ d)\).
For each band, let \(K_b=\mathtt{bandFreq}\ b\) and let \(|L|_b\)
denote `magBand L b`, the sum of absolute position and momentum readings.
The theorem proves
\[
  \sum_b \left(K_b^2 |H-zV|_b^2 + K_b^{-2}|V|_b^2\right) \le C E .
\]

The oscillator identity gives \(H-zV=\mathtt{vacuumRemainder}\ u\ d-z\,\mathtt{massJet}\ d\).
The mass term has position readings \(2x\) and zero momentum readings.
With \(\lambda_b=\mathtt{lapWeight}\ b\), the inequalities
\(K_b^2\le 1+\lambda_b\le 2K_b^2\) control both the weighted mass
term and the inverse-weighted vacuum gradient by the band energy
\[
  E_b=(1+\lambda_b)\|x_b\|^2+4e^{-4r}\|p_b\|^2 .
\]
Here \(K_b=1\) and \(\lambda_b=0\) on shears. Bounding each real
reading's finite sum separately gives \(\sum_b E_b\le 2E\).

Take \(B\) from `actual_remainder w`, \(T=\mathtt{timeBudget}\ s\ a\)
and \(S=5+\sum_i\mathtt{summand}\ i\). After squaring and weighting,
the remainder costs at most \(B^2\mathtt{sizeTT}(d)^2 K_b^{-10}\).
Using \(K_b\ge 1\), `sum_bandFreq` bounds the sum of \(K_b^{-4}\) by
\(S\), and `comoving_bound` bounds \(\mathtt{sizeTT}(d)^2\) by \(TE\).
The proof takes
\[
  C=\left(16\left((e^{s+a}/c)^2+2+T\right)+2B^2\right)(2+ST).
\]
