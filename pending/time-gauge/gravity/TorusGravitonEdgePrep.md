# One finite input for several travelling-wave phases

Import `TorusGravitonEdgePrep` and open `ADM.Quantum.Osgood.Pair.Edge`.
For any finite set \(S\) of wave sites, phases \(|z_i|=1\) for \(i\in S\),
and integer \(N\ge 0\), `exists_prepared S z N hz` gives one neutral
vector \(x\) with `h : Prepared S z N x`. Values of \(z\) outside \(S\)
are unrestricted. The empty set uses the physical vacuum.

## Adding one site

Starting with the vacuum, `Prepared.insert` adds a site \(i\) whose two
modes are still empty. The operator sum `prepareAt` sends the current vector
\(y\) to
\[
 \sum_{n=0}^N \frac{z_i^n}{\sqrt{N+1}}\,E^i_{n0}y .
\]
Here each restricted matrix unit puts \(n\) quanta in both travelling
modes at \(i\) and leaves the spectator occupations unchanged.
`prepareAt_row` recovers the coefficient times \(y\) by applying
\(E^i_{0n}\). Orthogonality of the rows gives `prepareAt_inner`, and
commutation at distinct sites gives `prepareAt_other`. Thus every previously
prepared table persists when the next site is added.

`h.unit` and `h.finite` certify unit norm and finite occupation support.
For every nonzero coefficient, `h.support` gives `PairBox.paired`,
`PairBox.cap` and `PairBox.only`. The signs have equal counts, each
count is at most \(N\), and all modes outside the selected pairs are
empty, including the homogeneous modes. `h.bound p` therefore bounds
every finite partial sum of the occupation mean at mode \(p\) by \(N\),
independently of the number of sites.

## Exact table and taper losses

For \(i\in S\), write \(X_{nm}=\langle x,E^i_{nm}x\rangle\).
`h.table i hi n m` gives
\[
 X_{nm}=\mathbf 1_{\{n,m\le N\}}\frac{\overline{z_i}^{\,n}z_i^m}{N+1}.
\]
For \(N<L\) let \(w_j=(L-j)/L\) on \(0\le j<L\) and
\(M_d=\sum_{j<L} w_j X_{j,j+d}\).
`h.rotated hi hL d` gives
\[
 \operatorname{Re}(\overline{z_i}^{\,d} M_d)
   =\frac{1}{N+1}\sum_{\substack{j\ge0\\j+d\le N}}w_j .
\]
The sum is empty for \(d>N\). The adjacent diagonal drops the last
term of the diagonal average. `h.loss_eq hi hL` proves
\[
 1-\operatorname{Re} M_0=\frac{N}{2L},\qquad
 1-\operatorname{Re}(\overline{z_i}M_1)
   =\frac{N}{2L}+\frac{w_N}{N+1}.
\]
`h.moments hi hL` bounds these losses by \(N/L\) and
\(N/L+1/(N+1)\), respectively. At \(N=0\) the losses are zero and one.
The bounds concern the prepared input, before evolution or measurement.
