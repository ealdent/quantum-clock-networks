# Group averaging an additional clock equation

Import `GravRig`. The results are in `ADM.Quantum.GravJoint.Rig`.

## What is supplied

Use the stationary test domain of `GravStationary`, including its integrated
gravitational Chern–Simons label θ in a fixed periodic frame. The original
normal and spatial equations are imposed on this restricted domain at
Λ = 0 and a critical interaction with u(0) = u′(0) = 0. Write P for the
packet map into the joint space of `GravJoint`. The priors on variance
T and θ are independent copies of exp(−t) dt on t > 0.

Write c = 3/2, x = log T and τ = x/c. The corrected metric rate A acts on
packets by −ic(T∂T + (1−T)/2). We **add** a constraint

    Cₖ = A + kθ,      k real.

The original equations leave k undetermined. A zero, positive or negative
coupling is allowed. The results below concern this additional choice.

## Actual packet averaging

The unitary chart V acts by (Vψ)(x) = w(x)ψ(exp x), with
w(x) = exp((x−exp x)/2). Set

    (V Wₖ(a) ψ)(x) = exp(−ik aθ/c) (Vψ)(x−a).
    ηₖ(p) = ∫ exp(ik xθ/c) (VPp)(x) dx.

Each polynomial packet gives an L¹ and L² Hilbert-valued history. The
transported translation group is strongly continuous. The metric-rate
convention is Wₖ(−cs) = exp(is Cₖ). Unitary conjugation of the closed rate
by exp(−ikτθ) gives a self-adjoint generator extending the actual added
test operator. It has no normalizable eigenvector. We do not need or assert
essential self-adjointness on the polynomial test domain.

The matrix coefficient on the left below is absolutely integrable, and

    ∫ ⟨Pp, Wₖ(a)Pq⟩ da = ⟨ηₖ(p), ηₖ(q)⟩.

The Lebesgue normalization is in a, the amount of log T translation.
The proof reuses `Gowdy.History` for general Hilbert-valued translations.
The graph of p ↦ (Pp,ηₖ(p)) is dense in the entire product of the two
Hilbert spaces. In particular the averaging norm cannot be recovered
from a continuous extension in the original norm.

For the polynomial density step, shift the log coordinate by log 2 and
multiply by m(x) = exp(x) exp(−exp(x)/4). This maps a shifted polynomial
packet to another polynomial packet. Since m is bounded and in L²,
the map and its subsequent average are continuous on L². Multiplication
by m/(m+1/(n+1)) recovers any L¹ ∩ L² history in both norms by dominated
convergence. This transfers the full history graph density to the test
packets without assuming any nonvanishing special-function transform.

See `chart`, `generator_iff`, `generator_packet`, `generator_selfadjoint`,
`overlap_integrable`, `group_average`, `graph_dense` and `eta_constraint`.

## Exact quotient

Let N be the original algebraic sum of the normal and spatial images.
The averaged form has radical **exactly** N + Cₖ Test. Its vector-space
quotient is ℂ[θ]. The proof eliminates a power of T at a time, since the
coefficient of the highest next power in Cₖ is the nonzero constant ic/2.
The averaged image is precisely q(θ)gₖ(θ) for polynomial q, where gₖ is
the averaged constant packet. Cyclicity forces gₖ to be nonzero almost
everywhere. Thus the polynomial label is unique and its norm uses
|gₖ(θ)|² exp(−θ) dθ. The completion is the full gravitational L² space.

Insertion of θ descends to polynomial multiplication and A descends to
−kθ. Multiplication by T fails to preserve the new null space. In fact
the added constraint applied to the constant packet is null, while its
image under the original variance detector has nonzero averaged norm.
An absolute variance reading therefore cannot be applied directly as an
observable on this second quotient.

See `eta_kernel`, `radical`, `polynomialQuotient`, `amplitude_theta`,
`amplitude_rate`, `rigging_weight`, `reduced_dense` and `variance_obstruction`.

## Time-labelled observations

Each reference vector f gives the unique physical history
ψ(τ) = exp(−ikτθ)f. Each reading is unitary on the averaged quotient.
For f in the energy domain, i∂τψ = kθψ in Hilbert norm. The transported
lift of a bounded gravitational observable at a chosen τ commutes with
every Wₖ(a). This uses the larger L¹ ∩ L² test domain, since arbitrary
bounded observables need not preserve polynomial packets.

A unit reference f = 1 is available in the completion. This choice is
distinct in definition from using gₖ. For a coherent projector onto
exp(−ibθ), the Born probability at τ is 1/(1+(kτ−b)²). Offsets zero and
one recover the signed product kτ. This experiment assumes the initial
amplitude and access to coherent projections across θ.

For k ≠ l the two polynomial radicals are incomparable on the same
original tests. Yet multiplication by exp(−i(l−k)τθ) intertwines the two
groups on the full joint Hilbert space and commutes with every sharp log T
and θ event. The induced identification of physical spaces agrees at τ = 0.
At other readings it rotates the gravitational amplitude by that same
phase. The extra coupling becomes distinguishable when one holds the
coherent measurement convention fixed. The diagonal labels alone do not
supply that convention.

See `all_readings`, `lifted_commutes`, `measured_average`, `signed_readout`,
`different_kernel`, `rephase_action`, `identify_read` and `calibrated_rate`.
