# Exact evolution under a time-dependent bounded Hamiltonian

Import `TorusUnitary`. In `ADM.Quantum.TorusUnitary`, `Path E` consists
of a family `H : ℝ → E →L[ℂ] E` on any complex Hilbert space, a proof
`continuous : Continuous H` in operator norm, and
`hermitian : ∀ t, IsSelfAdjoint (H t)`. Pointwise boundedness suffices.
The family may grow without bound as time goes to infinity.

For `A : Path E`, `A.U κ s t` is a bounded operator and
`A.evolve κ s t` is the same function bundled as a surjective complex linear
isometry. The argument `s` is the initial time and `t` the final time.
The real parameter \(\kappa\) is supplied by the chosen time and unit
conventions. The verified equation is
\[
 \partial_t U_A(s,t)=-i\kappa H_A(t)U_A(s,t),\qquad U_A(s,s)=1 .
\]
`U_derivative` gives the operator norm derivative. `schrodinger` gives
the equation on every vector. `solves_iff` shows that every strongly
differentiable vector solution on the real line comes from this evolution.
`Solves.unique` applies locally on open convex intervals.

The argument adapts the earlier finite-matrix continuation in
`ScaleQuantumExistence` to the Banach space of bounded operators.
Picard existence gives a short time interval independent of the initial
operator. Conservation of the complex pairing proves uniqueness on
vectors, hence on operators. Overlap uniqueness and connectedness patch
the local solutions over all of \(\mathbb R\). `cocycle`, `U_adjoint`
and `U_reverse_derivative` give exact composition, time reversal by
adjoint, and the derivative in the source time.

For \(Z_A=-i\kappa H_A\), `duhamel` identifies the exact operator-valued
integral, with either orientation of the interval,
\[
 U_A(s,t)-U_B(s,t)=
 \int_s^t U_B(r,t)[Z_A(r)-Z_B(r)] U_A(s,r)\,dr.
\]
It follows that the norm of the difference is bounded by \(|\kappa|\)
times the integral of \(\|H_A-H_B\|\) on the unoriented interval.
In particular a uniform bound \(\delta\) on the Hamiltonian
difference \(\|H_A-H_B\|\) gives \(|\kappa|\delta |t-s|\).
See `integral_comparison`, `comparison` and `interval_comparison`.
`U_agree` shows that any two norm-continuous self-adjoint extensions
from a closed scale interval give exactly the same evolution between
times inside it.

`uniform_graph` takes uniform operator convergence of the Hamiltonians
on a closed bounded interval along any filter, such as inclusion of
finite sets of modes. It proves uniform convergence of the propagators
and their final-time derivatives in operator norm, with both endpoints
free in that interval. `evolve_tendsto` also accepts converging initial
vectors. These results require actual norm convergence of the inputs.
A bound on each norm alone does not supply that hypothesis.

The neutral anti-Wick space is an instance of the Hilbert-space
assumptions. This argument supplies evolution for the specified paths.
It does not claim existence of an unbounded unsmeared Hamiltonian or
identify a unique quantization or time choice.
