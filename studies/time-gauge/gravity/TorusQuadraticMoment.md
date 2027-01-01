# Uniform second particle moment for the quadratic core

Import `TorusQuadraticMoment` in `ADM.Quantum.Osgood.Quadratic`. The finite
active set A is fixed, but the evolution acts on the entire ambient Fock
space. No restriction on spectator modes is made.

For cutoff N the positive diagonal `W N` has eigenvalue
\(1+\min(N,|\mu|)\). Its squared norm on a vector is the corresponding
second moment (`W_mass`). Write \(U_N(r,t)\) for
`(corePath s c A N).evolve 1 r t`. For both endpoint orders in
\([-a,a]\), `W_time` proves

\[
  \|W_N U_N(r,t)x\| \le e^{K |t-r|}\|W_N x\|,\qquad
  K = \sum_{i\in A} 2|\mathrm{gain}_i|(e^a+e^{3a}).
\]

The diagonal terms commute with the weight. Both incoming and outgoing
numbers of a nonzero pair transition are at most N. The increment of
the weight is exactly two for creation and minus two for annihilation.
The link coefficient is bounded by one plus its lower occupation number.
Reindexing the squared norms therefore gives
\(\|[W_N,H_N]x\|\le K\|W_N x\|\). Differentiating the squared weighted
norm cancels the skew-adjoint part and gives the rate \(2K\). Two-sided
Gronwall gives the estimate. `W_growth` supplies a single positive constant
for the whole window. If the initial support is capped at n, `W_cap` gives
\(\|W_N x\|\le (n+1)\|x\|\) independently of N.

For an error operator and its adjoint annihilating occupations through n,
`W_boundary` gives an inverse factor \((n+1)^{-2}\) in each matrix element,
for \(n\le N\). For the actual quadratic ladder defect from `TorusQuadraticCCR`,
`defect_weight` gives a uniform bound
\(D\|W_N x\|\|W_N y\|/\sqrt{N+1}\) when \(N\ge8\).
`defect_vanish` applies this to propagated, initially capped vectors,
uniformly in both times, active site and sign. The constant depends on
the active set, the clock parameters and the time window. This proof
does not take a limit in the active sites.
