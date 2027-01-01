# Counting isolated indices on periodic grids

Import `SplitPack` and open `ADM.Split.Pack`. For an ordered tuple
\(x:\mathrm{Fin}\ k\to\mathrm{Site}\ n\), put \(S=\mathrm{count}\ n=(n+1)^3\),
\(L=\sqrt S\) and \(s(x)=|\mathrm{isolates}(x)|\). Index \(i\) is isolated if no
other index has a center in the periodic radius-four ball around \(x_i\).
Repeated entries count as neighbors. The definition and its membership rule
are available separately from `SplitPackBase`.

For every fixed \(k\) the following bounds hold on **every grid**. The proofs
work with \(B=2^k((k+1)17^3)^k\) and \(C=(k+1)B\).

| Theorem | Estimate |
| --- | --- |
| `count_level` | \(\#\{x:s(x)=s\}\le B L^{k+s}\) |
| `weighted_tail` | \(\sum_{x:s(x)\ge r} S^{-s(x)}\le C L^k/L^r\) |
| `weighted_sum` | \(\sum_x S^{-s(x)}\le C L^k\) |

For each index \(i\), let \(N_i\) contain the indices whose centers lie in
its radius-four ball, including \(i\) itself. Choose a largest set \(D\)
of indices with pairwise disjoint \(N_i\). Each selected neighborhood
contains at least two indices unless its center is isolated. Summing over
the disjoint sets gives \(2|D|\le k+s(x)\). Maximality makes every
neighborhood meet a selected one. The periodic triangle inequality then
places each center within eight lattice steps of some selected center.

There are at most \(2^k\) choices of \(D\) and \(S^{|D|}\le L^{k+s(x)}\)
assignments of sites to it. Their radius-eight balls together contain at
most \((k+1)17^3\) distinct sites, even when periodic offsets coincide.
Selecting all \(k\) entries independently from this union gives the stated
upper bound. This argument includes the empty tuple. Weighting level
\(s\) by \(S^{-s}\) leaves \(B L^k/L^s\), and there are at most \(k+1\) levels.

After division by \(L^k\), the part with at least one isolated index is
bounded by \(C/L\). Applying this estimate to a moment requires a separate
bound on each ordered product with the indicated power of \(S^{-1}\).
The counting results impose no commutativity or independence condition.
