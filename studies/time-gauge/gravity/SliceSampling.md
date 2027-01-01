# Finite sampling of a continuous frame family

In `ADM.Slice.Sample`, let `ht : Direct.Symbolic b S T` and let ψ be any packet in
`Shift.H` (complex L² on the real line). A measurable finite tag partitions the
packet into orthogonal cells. For representatives rᵢ, `SliceSamplingBase` defines

    atom(A) = ∑ᵢ T(b.p(rᵢ), A) · Pᵢ ψ.

This is an element of the Hilbert-valued test domain. `post_proj_atom` recovers
the ith summand exactly. `atom_ae` identifies its value at η almost everywhere
with T(b.p(r_{tag(η)}), A) ψ(η). The tensor used in this sum sends a scalar
test Φ to Φ · ψ by a fixed bounded linear map. Consequently `tensor_generator`
intertwines every admissible directional generator on a single tensor, with
the same real generator parameter.

`Sample.atom_limit_ae` (in module
`SliceSampling`) permits different finite label spaces, measurable tags and
representatives at every n. Assume only that the sampled parameter
b.p(r_{n,tagₙ(η)}) converges to b.p(η) almost everywhere. For each fixed
surface A, the sampled values converge in L² norm to the actual representative
of the direct bundle tensor. `atom_limit` accepts convergence everywhere.
Continuity on the compact parameter range bounds all scalar values at A by
a common C_A. The squared error is therefore bounded by 4 C_A² |ψ|²,
integrable even on the full line. `Sample.packet_limit` applies
dominated convergence after choosing a common full-measure set for the
countably many L² identities.

The estimate is for each surface separately. It supplies neither uniform
convergence over surfaces nor convergence of arbitrary unbounded generators.
