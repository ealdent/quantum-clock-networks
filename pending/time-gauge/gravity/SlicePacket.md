# Spatial packets without a translation-invariant mode

For any complex Hilbert space \(E\), `Packet.Space E` is
\(\ell^2(\mathbb Z^3\setminus\{0\},E)\). `U E d` acts by \(e^{i k\cdot d}\)
on mode \(k\), giving a strongly continuous unitary torus action.
Every nonzero mode reverses under some translation, so `U_fixed` excludes
nonzero fixed vectors. `separable E` proves separability for separable inputs.
The space and representation are independent of the radius.

For the normalized circle box of half-width \(0<R\le1\) imported through
`SliceWaveSharpCone`, put \(s_R(k)=\prod_j|\widehat{\mathrm{box}}_R(k_j)|^2\).
The translating packet is \((\zeta_R(x)v)_k=\sqrt{s_R(k)}e^{i k\cdot x}v\).
`move`, `overlap` and `norm_sq` prove exact covariance and
\[
 \langle\zeta_R(x)v,\zeta_R(y)w\rangle
 =\kappa(R,x,y)\langle v,w\rangle,\qquad
 \|\zeta_R(x)v\|^2=((\pi/R)^3-1)\|v\|^2.
\]
Reflection makes the kernel real. If the largest half-chord exceeds \(R\),
the boxes are disjoint in at least one coordinate. The full correlation
vanishes by Parseval, so deleting the zero mode of weight one leaves exactly
\(-1\) (`outside`). `scalar` uses \(E=\mathbb C,v=1\). Invalid radii return
zero. No spacetime field equation or evolution is assumed here.
