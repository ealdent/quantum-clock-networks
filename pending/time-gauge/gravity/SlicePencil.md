# Local commutation fixes the horizontal coupling

Import `SlicePencil` for the continuity result or `SlicePencilGap` for the
quantitative extension. All results are in `ADM.Slice`. The operators act
on a complex Hilbert space.

Let \(M(t)=W+tY+t^2 Z\). Assume that \(M(t)\) is self-adjoint and the
triple \(M(t),M(-t),M(0)\) commutes for sufficiently small \(t\).
Assume \(A\) is norm continuous at zero and commutes with \(M(t)\) at
each nearby \(t\). `Pencil.coefficients` proves that \(A(0)\) commutes
with \(W,Y,Z\). `Pencil.all` gives commutation with \(M(r)\) at every
real \(r\). The coupling need not be self-adjoint.

## Why no modulus is needed

For a fixed \(S=a_tM(t)+b_tM(-t)+c_tM(0)\), the three exponential
factors of \(e^{irS}\) are unitary. Each commutes with its own local
coupling. For example, replacing \(A(t)\) by \(A(0)\) in a commutator
with \(e^{ir a_t M(t)}\) costs at most \(2\|A(0)-A(t)\|\). Adding
the three errors gives
\[
\|[A(0),e^{irS}]\|\le
2\|A(0)-A(t)\|+2\|A(0)-A(-t)\|.
\]
`Pencil.three_bound` gives this estimate independently of all three
coefficients and of \(r\). `Pencil.extract` takes the limit and
differentiates in \(r\) at zero. The coefficients may diverge as rapidly
as necessary. In particular the first and second centered differences
extract \(Y\) and \(Z\).

## Metric and sharp discontinuity

For a symmetric inverse metric \(G\), the tilt covector \((1,-tp)\)
produces an exact quadratic pencil. `tilt_pencil` applies the extraction
along each line and polarizes. If \(A(p)\) commutes with its own tilt
contraction near the horizontal slice, then \(A(0)\) commutes with
every \(G(u,v)\). `tilt_pencil_along` allows a different continuous
coupling on each line through the same horizontal value.

`tilt_pencil_gap` needs no continuity. If \(A\) commutes with the
horizontal contraction but fails to commute with some \(G(u,v)\), there
are \(p\) and \(\delta>0\) such that at **every** \(t\ne0\), for any
\(B,C\) commuting with their respective contractions at \(tp,-tp\),
\[
\|A-B\|+\|A-C\|\ \ge\ \delta.
\]
This version assumes self-adjoint and mutually commuting diagonal probes
at all tilts. The estimate follows by exact interpolation at \(1\) and
one fixed noncommuting phase.

These are bounded-operator statements. They do not cover unbounded
couplings, weak continuity, or families of noncommuting metric probes.
