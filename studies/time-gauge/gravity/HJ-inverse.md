# Equal-time tensor widths and an ultraviolet threshold

At a fixed scale factor \(a>0\), let \(k>0\) be a tensor mode frequency and \(c\ne0\) the signed expansion parameter. Write

\[
z=\frac{4k}{|c|a},\qquad
K(c,a,k,d)=\frac{ca^3}{8}y_d(z),\qquad
y_d(z)=\frac{z^2(\cos z+d\sin z)}
{\cos z+z\sin z+d(\sin z-z\cos z)}.
\]

The datum \(d\) can depend on \(k\). Admissibility means \(c\,\mathrm{Im}\,d>0\), exactly the condition \(\mathrm{Im}\,K>0\) for a normalizable single-mode Gaussian.

## Inverting a width

The real fractional linear map \(d\mapsto y_d(z)\) has determinant \(z^3>0\) and preserves each open half-plane bijectively. For any nonreal \(w\), its inverse is

\[
d=\frac{w(\cos z+z\sin z)-z^2\cos z}
{z^2\sin z-w(\sin z-z\cos z)}.
\]

[HJInverse.lean](HJInverse.lean) proves the denominator is nonzero and the inverse works both ways in `halfPlane_bijective`, `y_inverse` and `inverse_y`. [HJFit.lean](HJFit.lean) applies this with \(w=8K/(ca^3)\). For each target \(K\) with positive imaginary part, `fit_unique` gives a unique admissible datum at any specified \(c\ne0\).

## Matching an entire collection at one time

For any other \(c'\ne0\), apply that inverse separately at each frequency to keep the full complex width fixed. In [HJImitation.lean](HJImitation.lean), `imitate_exact` proves exact equality. For \(cc'>0\), the normalized profiles \(y_d(z)/z\) also coincide. Hence `imitate_uv` preserves convergence to \(p=\pm i\) along any frequencies tending to infinity. In particular `imitation_exists` starts with the constant admissible reference \(p\) and gives a family at \(c'\) reproducing its complex widths for all \(k>0\), with the same ultraviolet limit. Leading ultraviolet convergence alone leaves \(|c|\) undetermined.

## The sharp order of reflection

Fix \(p^2=-1\) with \(c\,\mathrm{Im}\,p>0\) and \(cc'>0\). Define

\[
\rho_p(d)=\frac{|d-p|}{|d+p|},\qquad
\delta=\frac{(|c'|-|c|)a}{4},\qquad
W(d,z)=\frac{d\cos z-\sin z}{\cos z+d\sin z}.
\]

Admissibility excludes \(d=-p\). The quantity \(\rho_p\) is invariant under \(d\mapsto W(d,z)\). Since \(z/y_d(z)=1/z-W(d,z)\), equal widths imply \(W(d',z')-W(d,z)=\delta/k\). For the reference \(d=p\), [HJFitReflection.lean](HJFitReflection.lean) proves the exact identity `fit_reflection`

\[
\rho_p(d')=\frac{|\delta/k|}{\sqrt{4+(\delta/k)^2}}.
\]

[HJFitDecay.lean](HJFitDecay.lean) strengthens this to any admissible reference family with \(k\rho_p(d_k)\to0\). If the widths agree eventually on any samples \(k\to+\infty\), `fit_impedance_limit` and `fit_rate_general` give

\[
k\big(W(d'_k,z'_k)-p\big)\longrightarrow\delta,\qquad
k\rho_p(d'_k)\longrightarrow\frac{|\delta|}{2}
=\frac{a}{8}\big|\,|c'|-|c|\,\big|.
\]

Thus `fit_fast_iff` identifies \(c\) at known \(a\) and fixed sign if both families obey the stronger decay condition. An \(O(1/k)\) bound permits exact imitation, whereas \(o(1/k)\) rules it out for distinct expansion rates.

These are mode-level, equal-time statements about complete complex Gaussian widths. The stronger decay assumption is additional physical input. The results do not show that it must hold, that a variance alone determines the complex width, or that the fitted families define a common field-space vacuum or the same evolution at other times.
