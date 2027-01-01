# A weakly vanishing detector for the flat uniform normal

Write $L=n+1$, $N=L^3=\mathrm{count}(n)$ and $h=2\pi/L$. In the fixed occupation Hilbert space use
$$u_n = (N\sqrt N)^{-1}\sum_x \mathrm{embed}(\mathrm{packet}(x)).$$
For $n\ge20$ the translated packets have Gram matrix $N^2 I$, so $\|u_n\|=1$.

For each fixed polynomial $v$ the projection of any one packet onto $v$ has an absolute bound independent of the site and grid. To see this, move the two symmetric fields to the right in the inner product. Since the two sites differ, the product is a sum of four Wick words with zero cross contraction. In a vacuum matrix element the frame recursion leaves only derivatives of the external polynomial. Its set of variables is finite, and every sampled three-dimensional Hartley wave has absolute value at most eight. Induction on word length gives the bound for every grid. Consequently $|\langle u_n,\mathrm{embed}(v)\rangle|\le C_v/\sqrt N$. Density and the unit norm give weak convergence to zero against every Hilbert vector.

For arbitrary real $d$ and complex $c$, the exact response in this direction is
$$\left\langle u_n,\mathrm{embed}\big(\mathrm{displacedNormal}(n,d)1-c1\big)\right\rangle
= \frac{3}{128\pi^2}d^2\sqrt N\,L^2.$$
The scalar term disappears since each packet is orthogonal to the vacuum. A norm-convergent family has vanishing projection on these moving unit vectors. Thus its scaling must satisfy $d^2\sqrt N\,L^2\to 0$, including along any grid map tending to infinity. This argument establishes necessity only.

Import `SplitFlatExit`. The main results in `ADM.Split.FlatPair` are `u_norm`, `u_weak`, `u_moving`, `u_response`, `exit_necessary` for arbitrary filters, and `flat_exit` for the full sequence. Replay order is `SplitFlatExitWord`, `SplitFlatExitBound`, `SplitFlatExitUnit`, `SplitFlatExitWeak`, `SplitFlatExit`.
