# Exact evolution from the parity extension

For `h : ParityCayley.Data A P`, let `T = h.op` be the self-adjoint
extension in [ParityCayley.md](ParityCayley.md). With the same rational
unitaries, define

    W(t)x = lim_{n→∞} (U_{−t/(2n)})ⁿ x.

`h.evolve t` is this limit. It is unitary, strongly continuous and satisfies
`W(t+s)=W(t)W(s)`, `W(0)=1`, `W(−t)=W(t)⁻¹` and `W(t)P=PW(−t)`. The exact
group law holds in the limit. A single rational step generally has an
addition error.

## Proof and accuracy

The steps commute and preserve the full graph of `T`. The averaging map
`R=(1+U₁)/2` has dense range equal to the domain. Hence `R²` has dense
range in the square domain, with density here taken in the ambient space.
On vectors in the square domain, one step and any equal subdivision
differ by at most `t² ‖T²x‖`. Commutation lets this estimate add over steps.
A common refinement of two positive subdivision counts gives a Cauchy
sequence, and the error of composition tends to zero by the same argument.
Isometry and density extend both results to all vectors. In particular,

    ‖W(t)x − (U_{−t/(2n)})ⁿ x‖ ≤ t² ‖T²x‖ / n     (n > 0).

`h.evolve_uniform` proves convergence uniformly for time in a bounded
interval for each vector. The estimate is for vectors in the square
domain and gives no operator-norm rate.

The graph is invariant, and the domain displacement is bounded by
`|t| ‖Tx‖`. Midpoint regularization by `(1+U_b)/2` for small nonzero
`b` lets the quadratic remainder prove the derivative on the whole
domain. Conversely, differentiation of the invariant inner product
against a domain vector gives the adjoint equation. Thus
`h.evolve_derivative_iff` and `h.evolve_differentiable_iff` identify
the generator exactly as `−iT` with domain `dom T`.

## What determines the dynamics

`h.evolve_unique_iff` proves a sharp criterion for the original test domain.
Among unitary groups with strong derivative `−iA` there, uniqueness holds
exactly when the original `x−iAx` range is dense. For a dense range, the
adjoint equation of any competing group extends by continuity to the
closed graph. Differentiating cross inner products then forces agreement.
Otherwise the two opposite signs of parity give distinct groups, both
preserving the same reversal law and agreeing on the initial tangent.
These results concern evolution for a chosen operator and supplied real
parameter. The identification of a physical clock, and the dense-range
test for any specific model, remain separate.
