# Relative phase across a sharp branch split

`ADM.Slice.Branch.Coherent` uses an orthogonal projection \(P\) on a
complex Hilbert space and two unit preparations \(x,y\).
Let \(u=\mathrm{normalize}(x+y)\) and \(v=\mathrm{normalize}(x-y)\).
The yes effect `select u` acts by \(z\mapsto\langle u,z\rangle u\).

## Exact and approximate statements

`exact_pair` assumes \(Px=x\) and \(Py=0\).
Both phases are unit, they are orthogonal, and every bounded
\(L\) commuting with \(P\) has identical complex expectation on
the two. This covers any measurement whose effects all commute with
the projection. The rank-one projection \(A=\text{select}(u)\)
accepts \(u\) and rejects \(v\) with certainty. Its commutator norm
is \(1/2\), the largest possible for two orthogonal projections.

For \(\|Px-x\|,\|Py\|\le\varepsilon\), `cost` proves

\[
 |\langle u,Lu\rangle-\langle v,Lv\rangle|
 \le 2\|LP-PL\|+8\|L\|\varepsilon .
\]

Indeed moving \(P\) between the two arms bounds each off-diagonal
matrix element by \(\|LP-PL\|+2\|L\|\varepsilon\).
The two squared norms before normalization are within
\(4\varepsilon\) of two. Rescaling both quadratic forms gives the estimate.

When \(\varepsilon\le1/16\), `contrast` gives unit preparations,
acceptance probability one on \(u\), acceptance at most
\(16\varepsilon^2\) on \(v\), and

\[
 1/2-6\varepsilon \le \|AP-PA\|\le1/2 .
\]

The upper bound follows by expanding the commutator of the two
reflections \(2A-1\) and \(2P-1\). It is independent of the arms.

## Physical preparations

`packets` uses the time-zero consequence of `Branch.Split` on the
actual neutral Hilbert space. One small-Planck threshold works for
every relative phase origin. For fixed signs, `limit` proves uniform
vanishing discrepancy on the entire unit ball of the commutant,
rank-one contrast tending to one, and commutator norm tending to one
half. If the prepared arms are known, `align` rotates the second arm
so their overlap is real. The two balanced phases around that chosen
origin then admit exact rank-one discrimination at every sufficiently
small positive Planck parameter.

`SliceBranchCoherentClock` gives two full finite-law tests.
`Contrast.povm` bounds the sum of absolute probability differences by
\(8\varepsilon\) for *any* finite POVM in the commutant. The estimate
survives a growing number of outcomes. It assigns each effect the
sign of the corresponding difference in probability.

Independently, `direct` uses `Reads` to show the full bin laws of the
actual late measurement become indistinguishable uniformly over
\(|t|\le D\) and **any two** relative phases, for equal branch weights.
This assumes that the resolution tends to infinity. `signs` gives the
original two signs, and `prepare_signs` identifies them with the
existing normalized preparation convention. The direct comparison
does not insert a sharp measurement at launch.

The readout depends on the preparations and is a bounded operator
on the physical space. The calculation does not supply an experimental
implementation or imply that the projection preserves slice constraints.
The independent geometric commutant test determines which operators are
compatible with a chosen family of generators.
