# A cubic vacuum amplitude grows even at matching width

Import `ScaleTTUV` in `ADM.Quantum.ScaleTT`. Fix \(r\) with
`Inside s u.t ((r,0,0) : Input S)` for a finite lattice chart \(u\).
Write \(a=e^r\) and \(d=\text{b.unit}>0\), so \(\hbar=d^2\). Let \(n>0\)
be an integer, and assume `waveSites n hn ⊆ S`. These six sites contain
both polarizations on each of the three forward rays with frequencies
\(3n,4n,5n\).

`matrix_uv_supported` proves that if \(w_i^2=a^2|k_i|/2\) on these
six sites, some normalized occupation \(\mu\) with three particles,
all on these sites, satisfies
\[
  |\mathrm{matrix}_{\mu,0}|^2 \ge C(r,d)n,\qquad
  C(r,d)=\frac{(3309/400)^2\,d^6}{6\cdot45^3\,a^4}>0 .
\]
The constant is uniform in the other sites and their widths. It is
a lower bound whose numerical value has not been optimized.
`matrix_uv` drops the support clause. `matrix_uv_instant` applies
the result to `Frame.instant`. `matrix_uv_of_two_zero` only assumes
that all vacuum-to-pair entries vanish, using `matrix_two_zero_iff`
to infer the calibration.

## Why the power is linear

1. `ScaleTTUVDirection` uses polarization Parseval. For each unit
   polarization tensor, the sum of the absolute catalog coefficients
   is at most \(\sqrt 2\). A single cosine coordinate \(x_i\) contributes
   \(|x_i|w_i/d\) to the sum of the two circular direction norms.
   Thus for `waveCoord hn hS 1 1 1` the complex direction satisfies
   \(\|z\|_1\le 3\sqrt2\,W/d\) whenever all six widths are at most \(W\).
   At matching width this gives \(\|z\|_1^2\le45a^2 n/d^2\).
2. `ScaleTTUVContraction` bounds the occupation factorial weight by
   \(\sqrt6\), including repeated modes. The triangle inequality
   bounds the absolute ordered contraction by
   \(\sqrt6\,\|z\|_1^3\max_{\mu} |\mathrm{matrix}_{\mu,0}|\)
   over triples on the support of \(z\).
3. `matrix_wave_bound` in `ScaleTTUVExtract` combines these inequalities
   with `triple_matrix_contraction` before imposing any width condition.
   At matching width `wave_value` gives the sum of kinetic and curvature
   cubic terms as \(-1103n^2/100\). The absolute contraction equals
   \(3309\,a n^2/400\). Squaring and dividing gives the bound above.

This is a finite-matrix statement at any scale belonging to the particular
chart. The growing entries are vacuum amplitudes of the specified coherent
kernel. An infinite-cutoff operator, a common chart interval, and time
evolution are separate questions.
