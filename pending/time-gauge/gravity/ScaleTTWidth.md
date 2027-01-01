# A uniform obstruction for arbitrary diagonal widths

Import `ScaleTTWidth` and open `ADM.Quantum.ScaleTT`. Fix the epoch \(r\)
and canonical unit \(d>0\), with \(a=e^r\) and \(\hbar=d^2\).
For every integer \(n>0\), take any finite regulator \(S\) containing
`waveSites n hn`, any positive diagonal widths \(w_i\) in a frame with
`b.unit = d`, and any chart \(u\) satisfying
`Inside s u.t ((r,0,0) : Input S)`.

`width_obstruction` proves there is a normalized vacuum-column entry
\(M_{\mu,0}=\text{matrix}\ b\ u\ r\ \mu\ 0\) with two or three particles,
all on these six sites, such that
\[
 |M_{\mu,0}|^2\ \ge\ C(r,d)n,\qquad
 C(r,d)=\min\!\left\{\left(\frac{d^2}{5000a}\right)^2,
                       \frac{6d^6}{54^3a^4}\right\}>0.
\]
`width_uniform` chooses \(C\) before quantifying over \(n,S,b,u\).
The widths may therefore change independently with the cutoff, including
on previously included sites. The numerical constants are conservative.

## Why a pair or a triple must be large

Write \(D_i=a^{-2}w_i^2-|k_i|/2\) for `Frame.widthDrift`.
`width_dichotomy` gives the two separate bounds below.

1. If some site in the shell has \(|D_i|\ge n/5000\), its opposite pair
   has amplitude
   \[
     -\frac{d^2}{a}D_i\left(1+\frac{a^2|k_i|}{2w_i^2}\right).
   \]
   Thus `width_pair_far` gives squared modulus at least
   \((d^2/(5000a))^2 n^2\).
2. Suppose all six errors satisfy \(|D_i|\le t=n/5000\). Use
   `waveCoord hn hS 1 1 1`. Each normalized catalog polarization has
   components bounded by \(\sqrt2\), and Parseval bounds the sum of the
   two absolute expansion coefficients on each ray by \(\sqrt2\).
   Consequently `width_momentum_error` bounds the change of the dual
   momentum by \(6t\) in every component at every point. The metric
   and the matched momentum have respective bounds \(3\) and \(6n\).

   The curvature term is unchanged. Each kinetic trace has 27 summands.
   Subtracting one momentum slot at a time in the two traces gives
   `WidthBound.kinetic_sub`. For the real cubic value \(E\) this yields
   `width_cubic_error` and `width_cubic_near`,
   \[
     |E+1103n^2/100|\le 972t(12n+6t),\qquad E\le-8n^2.
   \]
   The error estimate holds for any common bound \(t\). The sign estimate
   uses \(t=n/5000\).

   Since \(|k_i|\le5n\) on the shell, \(w_i^2\le3a^2n\) there.
   Applying `matrix_wave_bound` from `ScaleTTUVExtract` gives a supported
   triple with
   \[
     (6an^2)^2\le (3aE/4)^2
       \le 6(54a^2 n/d^2)^3 |M_{\mu,0}|^2.
   \]
   This proves the linear squared-modulus bound in `width_triple_near`.

The result concerns finite coherent-kernel matrices wherever the stated
chart condition holds. It assumes a common positive unit and diagonal
widths. It does not establish a common chart interval, construct a
continuum operator, or address general mode-mixing transformations.
