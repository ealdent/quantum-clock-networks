# Uniform errors for ordered products

Import `SplitSemiTail` and open `ADM.Split.Semi`. The functions `raw` and
`predicted` use the same list of Lie trees in the given order. The first
uses displaced Wick operators and divides each bracket by the prescribed
Planck parameter d². The second uses lattice Poisson brackets at x.

`Span` expands the operator and classical symbol together with identical
real coefficients. At a leaf these are precisely the coefficients of the
expanded grid block. At a fork, bilinearity of both brackets multiplies
the masses of the two subtrees. Each divided bracket stays inside its
monomial test. The passage to the full expression introduces no additional
inverse powers of d. Ordinary ordered products work in the same way.

`product_estimate` multiplies the test error by the product of all leaf
masses on any grid. `product_bound` replaces that factor by a power of
j+1 for all sufficiently large j. The test level `productLevel w` and
power are fixed by the finite list. The statement includes the empty
product. It requires a common error bound on the indicated tests at the
given configuration and state. Choosing an amplitude to achieve those
test bounds is a separate step.
