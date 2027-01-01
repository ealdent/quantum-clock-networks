# Bandwidth of a clock on the positive-frequency subspace

Import `SliceBandwidthLower` after compiling `SliceBandwidthLowerEdge`.
The namespace is `ADM.Slice.Bandwidth`.

Let \(x\) be a normalized Hardy state whose Fourier transform vanishes
almost everywhere outside \([B,B+w]\). Fix \(d>0\), \(T>4d\) and
\(e\leq 1/2\). The hypothesis `Confidence.Event.Pairs` permits a separate
binary test for each two possible times in \([-T/4,T/4]\) separated by
more than \(2d\). It bounds the equally weighted average of the two
errors by \(e\). This includes a single clock with a uniform error guarantee.

Write \(k=\pi dT/(T-4d)\) and \(L=\log(1/(4e(1-e)))\).
For the mean frequency \(\mu\), `edges` gives both inequalities
\[
 \mu-B\ge L/(2k),\qquad B+w-\mu\ge L/(2k).
\]
Adding yields `width_both`, \(w\ge L/k\), independent of the carrier \(B\).
The estimate from the lower edge alone is \(w\ge L/(2k)\).
`error_floor` proves \(\exp(-kw)\leq 4e(1-e)\). In particular \(e=0\) is
impossible. This last statement uses positivity of the fixed-state
error floor to avoid a spurious endpoint from totalized real division
and logarithm.

## Argument

Finite spectral support gives membership in the domain of the generator.
`recentered` applies the isometric pullback of the Fourier wave function
along either \(r\mapsto B+r\) or \(r\mapsto B+w-r\). Both new spectra lie
in \([0,w]\). Their means are exactly the two distances above. Their
return amplitudes differ from those of \(x\) at lag \(t\) or \(-t\)
only by a phase. Hence the original pairwise distinguishability bound
controls both moduli on the open lag window \(2d<|t|<T/2\). Applying the
harmonic estimate for generator-domain states separately to both packets
gives the inequalities. The proof requires no transport of the original
measurement, no extra differentiability assumptions and no fixed value of
the lower band edge. It does not establish optimality of the constant.
