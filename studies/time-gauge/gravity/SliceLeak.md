# Compression and the initial intertwining error

Import `SliceLeak`. The main estimates are in `ADM.Slice.Leak` for complete
complex Hilbert spaces and an isometry \(J:E\to F\). They apply to the
operators of `SliceSpeed` without a finite-dimensionality hypothesis.

Write \(C_A=J^*AJ\), \(L_A=(1-JJ^*)AJ\). These are `ADM.Slice.compress J A`
and `ADM.Slice.leak J A` by definition and `Leak.leak_eq`. For commuting
self-adjoint \(A,B\), the imported `compress_commutator_eq` gives
\[
[C_A,C_B]=L_B^* L_A-L_A^* L_B.
\]
`Leak.defect` proves that \(C_{A^2}-C_A^2\) is self-adjoint, nonnegative on
every vector and has norm exactly \(\|L_A\|^2\).

If \(\|A\|,\|W\|\le1\), `Leak.bound J ha hb hc hA hW hα hβ hε hδ`
gives
\[
\|[Y,W]\|\le 2\alpha\beta+2(\varepsilon+\delta)
\]
from upper bounds on \(\|L_A\|,\|L_B\|,\|Y-C_A\|,\|W-C_B\|\) respectively.
`variance_bound` accepts the corresponding bounds on the two intrinsic
defects. `one_bound J ha hb hc hB hα hβ hε` needs only \(\|B\|\le1\) and
gives \(\|[Y,C_B]\|\le2(\varepsilon+\alpha\beta)\) for arbitrary \(Y\).

For the single initial error \(D=AJ-JY\), use `mismatch J A Y`.
`mismatch_sq` gives the vector identity
\[
\|Dx\|^2=\|L_A x\|^2+\|(Y-C_A)x\|^2.
\]
Consequently `arbitrary_initial` bounds \(\|[Y,C_B]\|\) by \(4\|D\|\)
for any \(Y\) and a self-adjoint contraction \(B\) commuting with self-adjoint \(A\).

For self-adjoint \(A,Y\), `initial_eq` uses cancellation directly
\[
[Y,C_B]=J^*BD-D^*BJ.
\]
Thus `initial J ha hy hc` gives \(\|[Y,C_B]\|\le2\|D\|\|B\|\) for any
bounded \(B\) commuting with \(A\). `initial_contraction` specializes to
\(\|B\|\le1\). `initial_target` adds at most
\(2\|Y\|\|W-C_B\|\) to compare with \([Y,W]\). No second intertwining,
continuity in time, or invariance of the embedded range is assumed.
These are operator inequalities. An application to a clock still requires
its own commutator lower bound and the proposed commuting comparison.
