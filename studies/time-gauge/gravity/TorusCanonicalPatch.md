# Five local positions recover the clock

Import `TorusCanonicalPatch` and open `ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum`.
For every scalar profile, tidal slot and radius \(R>0\), `patch_decoder`
chooses a single scan, five marked positions of norm less than \(R\), a
positive coupling and one decoder. They work throughout the closed log-scale
window \([-a,a]\), for arbitrary launch scale \(s\), \(a\ge0\) and
\(c\ne0\). The tolerance is uniform in time and in the input vector.

## Reconstruction

Set \(q=\min(R,\pi)/2\). The existing `scan_at` gives two nonzero
couplings \(A,B\) and a position map with prescribed phases. At epoch
\(\tau\) the mean at position \((x,y)\) in those phase coordinates is

\[
 M(x,y)=\tfrac23[A\cos(\tau-x)+B\cos(\sqrt2\tau-y)].
\]

Use \((0,0),(q,0),(-q,0),(0,q),(0,-q)\) in that order. For the first axis,
write \(M_0,M_+,M_-\) for the central and signed means. The two differences

\[
 \frac{2M_0-M_+-M_-}{1-\cos q},\qquad
 \frac{M_+-M_-}{\sin q}
\]

are \(4A/3\) times \(\cos\tau,\sin\tau\), respectively. The second
axis gives the same identities with \(B,\sqrt2\tau\). This is the exact
identity `Scan.patch_exact`. It applies to the same two-mode input at all
five positions.

## Errors

The measured code is \(\sin(\kappa M)\) with
\(\kappa=(\pi/4)/[\tfrac23(|A|+|B|)]\). Its arguments lie within
\([-\pi/4,\pi/4]\) at every epoch. The mean-value theorem gives an inverse
factor \(1/[\kappa\cos(\pi/4)]\) there. The position-dependent factor in
`Scan.patchPhases_le` is

\[
 L(q)=\max\{2/(1-\cos q),1/\sin q\}.
\]

`Scan.patch_nearest` chooses a least sup-distance fit on the compact ideal
curve. It makes no inverse-sine domain assumption on noisy inputs. Combining
the two-mode clock estimate with the triangle inequality gives
`patch_bound`. If every channel error is at most \(d\), the time error is
at most
\[
 2\,\mathrm{amplification}(s,c,a)\,
 \max\{3/|A|,3/|B|\}\,L(q)\,d/[\kappa\cos(\pi/4)].
\]
The bound grows as the patch shrinks. These are deterministic statements
about five supplied readings. They do not presume that noncommuting
measurements can be read simultaneously on a single system.
