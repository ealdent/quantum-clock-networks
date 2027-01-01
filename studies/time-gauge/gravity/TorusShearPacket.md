# Finite packets on a homogeneous shear

Import `TorusShearPacket` and use the namespace
`ADM.Quantum.AntiWick.Infinite.Packet`. The theorem `exists_shear_packet`
gives one normalized, exactly neutral family for each shear \(g\in\mathrm{Fin}\,5\)
and each \(z\in\mathbb C\setminus\{0\}\). Its label has value \(z\) at
\(\mathrm{inl}\,g\) and zero everywhere else. The family satisfies
`Localized` for the full product topology and is orthogonal to the vacuum
at every parameter. At the zero label, `vacuum_localized` gives the constant
vacuum family.

## The state and its support

For \(h>0\), write \(w=z/\sqrt h\), \(x=|w|^2\), and
\(N=\lfloor e x\rfloor+1\). In the full occupation Hilbert space take

\[
  v_h=\sum_{n=1}^{N} e^{-x/2}\frac{w^n}{\sqrt{n!}}\,|n_g\rangle,
  \qquad \psi_h=\frac{v_h}{\|v_h\|}.
\]

Here \(|n_g\rangle\) has exactly \(n\) quanta in shear \(g\) and none
elsewhere. Each such occupation has zero translation momentum. The
one-particle coefficient is nonzero, so normalization works even when
\(x\) is small. `Shear.packet` uses its value at \(h=1\) for \(h\le0\).
`Shear.packet_bound` gives \(nh\le e|z|^2+h\) on the support for every
positive \(h\). Thus \(K=e|z|^2+1\) works throughout \(0<h\le1\).

## Why localization survives the cutoff

For every finite section \(S\), let \(u_{S,h}\) be the coherent source
at the restricted label divided by \(\sqrt h\), inserted with vacuum
outside \(S\). The complex coefficients in `Shear.source_entry` agree
for all \(S\). Consequently `Shear.raw_eq` identifies the same \(v_h\)
as the orthogonal projection of each \(u_{S,h}\) onto the retained
occupations.

Write \(p_x(n)=e^{-x}x^n/n!\). Above \(N\),
\(p_x(n)=e^{-x}e^{ex-n}p_{ex}(n)\le e^{-x}p_{ex}(n)\).
Summing this bound and adding the vacuum mass gives
\(1-\|v_h\|^2\le2e^{-x}\). The normalized overlap is \(\|v_h\|\), so
`Shear.packet_distance` proves

\[
  \|\psi_h-u_{S,h}\|^2=2(1-\|v_h\|)\le4e^{-x}.
\]

Every product neighborhood contains a ball on some finite section.
The section can include additional shear and wave coordinates. The existing
Gaussian tail estimate controls the source probability outside that ball.
A test bounded by one gives an anti-Wick operator of norm at most one, so
its expectation changes by at most \(2\|\psi_h-u_{S,h}\|\). Both errors
vanish as \(h\downarrow0\), uniformly over the tests in `Controls`.
The neighborhood selects the section used to estimate the error. The state
itself only depends on \(g,z,h\).
