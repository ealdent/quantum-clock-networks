# Vanishing fluctuation amplitude on a fixed grid

Import `SplitSemiEval` and open `ADM.Split.Semi`. Suppose each elementary
field on a complex vector space is the sum of a scalar tending to its
classical coordinate and a fixed endomorphism multiplied by a real
amplitude tending to zero. For a regular operator with symbol p,
`Regular.eval_map` proves convergence on every fixed vector v after
any complex linear map L to a normed space. The limit is p(q) times L(v).

The induction in `Regular.eval_varying` allows the test maps to converge
pointwise on fixed vectors. For a product, compose each test with the left
operator. Its pointwise limit follows by the first induction hypothesis.
Apply the second to this new test and the right operator. The proof
requires no norm on the initial space or bounds on the operators.

`Regular.eval_embed` specializes to norm convergence in the occupation
Hilbert space. `regular_product` covers finite ordered lists, including
the empty list. `Regular.eval_gram` gives the joint Gram limit for two
regular products. `Regular.eval_covariance` gives zero after subtracting
the respective classical values on both sides.

The grid and products are fixed in these statements. Simultaneous
refinement requires a separate choice of the fluctuation scale.
