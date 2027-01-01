# Uniform coefficient and support bounds for the split normal

Import `SplitCost`. The results are in `ADM.Split.Cost`.

The function `mass` sums the absolute real coefficients of all terms of the literal word expansion, including repeated words. With \(N=n+1\), `mass_bounds` gives one \(C>0\), independent of the site and grid, satisfying

\[
 \mathrm{mass}(\mathrm{expand}_n(K,s))\le C,\qquad
 \mathrm{mass}(\mathrm{expand}_n(U,s))\le C N^2.
\]

Here \(K\) and \(U\) are `SplitADM.kinetic` and `SplitADM.potential` before smearing and summing over the grid. The estimate uses the exact multiplication of masses for a Cartesian product of terms. A centered difference at positive integer radius \(a\) has coefficient magnitude \(N/(4\pi a)\) on each side. Each curvature product has at most two differences. The corresponding word lengths are bounded by ten and eight, respectively, including terms with zero coefficient.

For every nonzero term, `kinetic_local` and `potential_local` place all letters within two periodic grid steps of the center **in each coordinate**. This implies the original first-coordinate property `inside`. In fact the earlier `fit_kinetic` gives exact on-site support for the kinetic term. The estimates above hold on every grid, even if offsets coincide on small grids.

The finite set `neighborhood x` has at most \(5^3=125\) sites. If words centered at \(x\) and \(y\) have even one common site, `common_letter` places \(y\) in `overlaps x`, a radius-four set of at most \(9^3=729\) candidate centers. The theorem `sum_overlaps_le` bounds the ordered double sum by \(729 N^3 M\) for any array bounded above by \(M\ge 0\) and zero outside those neighborhoods. To use them in a norm estimate one must separately show which terms vanish when supports are disjoint.
