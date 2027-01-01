# Exact flat-metric normal constraints

Import `SplitAxialData` and open `ADM.Split.AxialData`. For a real constant \(p\) and three independent profiles \(v,a,b\), the data have metric \(I\) and momentum

\[
P=t\begin{pmatrix}
p&0&0\\
0&v/2+a&b\\
0&b&v/2-a
\end{pmatrix}.
\]

At every site, both finite normal stencils give the lapse sample times
\(t^2[p^2/2-pv+2(a^2+b^2)]\). Every metric difference vanishes. The off-diagonal entry contributes twice in the full contraction. This is an exact evaluation for every grid size and every real \(t\).

For \(p\ne0\), set \(v=p/2+2(a^2+b^2)/p\) pointwise. `data p a b t` implements this choice on any grid. `read_normal` and `read_normalEdge` give pointwise zero for every smooth lapse. Conversely, for `general p v a b t` the two `grid_normal_iff` and `grid_normalEdge_iff` results each characterize vanishing for every lapse by \(t=0\) or this precise choice of \(v\). The proof tests the grid with smooth finite Hartley sums supported on a single site after sampling.

`smooth p a b t` uses arbitrary smooth periodic \(a,b\). Its restriction is exactly the finite data. Even with \(v\) left free, either finite normal evaluates to the sample of its continuum expression. `energy_iff` gives the same criterion for the ordinary vacuum ADM energy density at the admissible flat metric, whose volume weight is one. The continuum results `gen_iff` and `gen_edge_iff` characterize vanishing against all smooth lapses.

These results concern the normal constraint alone. The profiles can depend on all three coordinates. Solving the shift constraints requires a separate argument.
