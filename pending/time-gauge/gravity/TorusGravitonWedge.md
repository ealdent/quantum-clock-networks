# Uniform cancellation in a lattice wedge

Import `TorusGravitonWedge` and open `ADM.Quantum.Osgood.Pair`.
For integer \(n\ge1\) the sites in `wedge n` have polarization 0 and
forward momenta
\[
 (n^4+1+j,\ n^5+y,\ n^5+z),\quad
 0\le j<n^2,\qquad 0\le y,z<n^5.
\]
Every site represents a pair of opposite traveling waves. The choice
depends only on \(n\). In particular it does not depend on the branch
of the expansion, the elapsed log scale or the oscillation frequency.

## Count and scale

Write \(S_n=\mathrm{wedge}(n)\), \(R=n^5\) and
\(\omega_i=\mathrm{siteFreq}(i)\). Then
\[
 |S_n|=n^{12},\qquad R\le\omega_i\le4R,\qquad
 |S_n|/R^2=n^2,\qquad
 \sum_{i\in S_n}(\omega_i/|S_n|)^2\le16/n^2.
\]
These are `wedge_card`, `wedge_freq`, `wedge_counts` and
`wedge_variance`. The corresponding limits are `wedge_high`,
`wedge_ratio` and `wedge_variance_zero`. Every site has positive second
coordinate, so `wedge_disjoint` excludes overlap with any finite set on
the first axis. Distinct \(n\) even give disjoint sets by their separate
first-coordinate ranges (`wedge_distinct`).

## Cancellation with explicit constants

For \(0<\delta\le|\lambda|\le L\), \(2L/n\le\pi\), and any additive phase
\(\theta\), `wedge_cos_bound` gives
\[
 \left|\frac1{|S_n|}\sum_{i\in S_n}\cos(\lambda\omega_i+\theta)\right|
 \le \frac{L+4\pi/\delta}{n}.
\]
Use `wedge_cos (L:=L) hδ hε` or `wedge_sin (L:=L) hδ hε` for the uniform
eventual estimates at tolerance \(\varepsilon>0\). `wedge_shift` allows
arbitrary shifts. `wedge_cos_uniform` gives `TendstoUniformlyOn` directly.

The argument works row by row at fixed \(y,z\). Put \(X=n^4+1\) and let
\(b\) be the exact frequency at \(j=0\). The slope \(p=X/b\) lies between
\(1/(4n)\) and \(2/n\). The identity
\[
 \omega_j^2-(b+pj)^2 = j^2-(pj)^2
\]
proves \(0\le\omega_j-b-pj\le j^2/b\le1/n\). The total absolute
cosine error per row is at most \(Ln\). For the arithmetic progression
of phases with step \(x=\lambda p\), multiplication by \(2\sin(x/2)\)
telescopes the cosine sum into two boundary sines. Jordan's inequality
on \(|x|\le\pi\) gives an absolute bound \(\pi/|x|\le4\pi n/\delta\)
on this sum. Divide by \(n^2\) entries per row. This estimate needs
neither independence of the phases nor a continuum density of states.

## Zero phase and scope

`wedge_cos_zero` gives the unshifted mean 1 at zero phase.
`wedge_near_zero` bounds its distance from 1 by \(4n^5|\lambda|\).
Cancellation of the unweighted cosine cannot hold uniformly up to zero.
With a factor of \(\lambda\), `wedge_cos_weighted_bound` and
`wedge_weighted` restore a uniform bound
\((L^2+4\pi)/n\) on \(|\lambda|\le L\) for \(2L/n\le\pi\).

The variance estimate is a sum of squared deterministic weights.
To translate it to a measurement variance one must still control the
covariances in the actual state. The subleading propagation law and
the inference of a signed expansion rate are separate inputs.

## Verification

Seven modules were checked incrementally in Lean 4.24.0 with
`-j2 --trust=0 -DwarningAsError=true`. All 30 axiom checks reported
only `propext`, `Classical.choice` and `Quot.sound`. Existing imports
are `TorusGravitonBase` and `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`.
