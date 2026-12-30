# From a parity-odd symmetric operator to a self-adjoint extension

Let `A` be a densely defined symmetric complex Hilbert-space operator and
`P` a linear unitary involution. Assume the graph is invariant under
`(x,y) ↦ (Px,−Py)`. No closedness, spectral gap, or analytic-vector hypothesis
is imposed. In Lean these are exactly `ParityCayley.Data A P`.

## Construction

For a graph point `(x,y)`, set `m = x−iy` and `w = P(x+iy)`. Symmetry gives
equality of the inner products of any pair of inputs and the corresponding
twisted outputs. Parity interchanges `m` and `w`. Consequently all sums
`m+w` are orthogonal to all differences `m−w`. Reflect in the closed span
of the sums, with negative sign on its orthogonal complement. The reflection
`J` sends `m` to `w`. Thus `U = P J` sends `x−iy` to `x+iy`.

Use this equation for arbitrary pairs as the new graph. Its symmetry follows
from unitarity. A vertical member must be orthogonal to the original dense
domain and hence vanishes. For any `u` the graph contains
`((u+Uu)/2,(Uu−u)/(2i))`. Testing the adjoint equation against all such
pairs forces membership in the same graph. The resulting `h.op` satisfies
`h.extends_operator`, `h.selfAdjoint` and `h.parity` for `h : Data A P`.
Self-adjointness here uses Mathlib's actual Hilbert adjoint of `LinearPMap`.

## Choice and uniqueness

The sign of the implementer can matter even when its grading is fixed.
Replacing `P` by `−P` gives `h.flip.op`, still odd under the original `P`.
On the orthogonal complement of the original `x−iAx` range, the two
unitaries act by `−P` and `P`, respectively. The following conditions are
equivalent by `h.unique_iff`, `h.closure_iff` and `h.flip_eq_iff`.

* The range of `x ↦ x−iAx` is dense.
* Every self-adjoint extension equals `h.op`.
* The graph of `h.op` is the closure of the original graph.
* The two parity prescriptions coincide.

These results leave the dense-range test to any concrete application.

## Rational family

For a fixed extension `T = h.op`, the unitary `h.cayley b` is determined by
`U_b (x−ibTx) = x+ibTx`. Both signs of the nonzero resolvent input are
onto. The family is strongly continuous, with `U₀ = 1`, `U_{−b} = U_b⁻¹`
and `U_b P = P U_{−b}`. At zero its strong derivative is `2iT` with
precisely domain `dom T`. Indeed the midpoint and the scaled difference
quotient form an exact graph pair, so the converse follows from closedness.
Every orbit is differentiable away from zero. A Cayley scale itself carries
no assumed additive time law. In particular, these operator results alone
do not select a self-adjoint boundary condition for an application, a
physical clock reading, or the dynamics of an unreduced constrained theory.
