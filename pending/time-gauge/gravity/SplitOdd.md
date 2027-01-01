# Exact Wick brackets for odd translation stencils

Import `SplitOdd` and open `ADM.Split.Repeat`. On every periodic grid, for a
real stencil \(a\) indexed by lattice displacements, `exact_iff_odd` proves

\[
 (\forall Q,\ \mathrm{Exact}(\mathrm{Fock}\ n,\mathrm{kernel}\ a,Q))
 \quad\Longleftrightarrow\quad
 (\forall x,\ a(-x)=-a(x)).
\]

Here \(Q\) ranges over all finite lattice charts in the ADM tensor slots.
The theorem `odd_exact a h Q` gives the forward calculation from
oddness. The operator commutator is exactly the single cross contraction.
Equivalently, multiplying the commutator by \(-i\) gives the Wick
quantization of the lattice Poisson bracket. A chart obtained from a
previous lattice bracket is again eligible.

## Cancellation

For one momentum and one position, the quadratic Wick expansion leaves
two ordered double contractions after subtracting the single contraction.
In the first orientation, replacing a position by momentum multiplies
the contraction by \(-i\). In the reverse orientation it multiplies it by
\(+i\). The two deletion operators commute. Therefore exchanging the two
site and slot labels while leaving the momentum first preserves each
double contraction and hence the entire remainder (`word_exchange`).

Both tensor projections preserve this exchange symmetry
(`axis_exchange`). Reindexing the periodic sum by a translation shows
that a hop and its reverse have identical remainders
(`residual_hop_neg`). The odd coefficients cancel them in the operator
algebra, before any choice of matrix elements. The argument includes
displacements equal to their own negatives.

## Necessity

The theorem `odd_of_two_tests` uses just the averaged DeWitt contraction
and its lattice Poisson bracket with the kernel. If both brackets are
exact, the second commutator after multiplication by \((-i)^2\) is a Wick
polynomial with no constant term. Its vacuum expectation vanishes.
The independently computed `kernel_square` evaluates that same quantity
as

\[
 \frac94\,\mathrm{count}(n)\sum_x (a(x)+a(-x))^2.
\]

The prefactor is positive, so the stencil is odd. No zero-mean assumption
is needed for the converse. This classification concerns exactness on
each finite grid. Continuum consistency of a chosen stencil and convergence
of regulated observables require separate estimates.
