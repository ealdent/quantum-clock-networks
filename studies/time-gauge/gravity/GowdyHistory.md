# The history constraint for reduced Gowdy evolution

## Input and clock

Take a complex Hilbert space E and a jointly strongly continuous
family of unitaries U(r,s), with U(s,s) the identity and
U(s,t)U(r,s) = U(r,t). In the Gowdy specialization, E is the fixed
space of the residual spatial circle on the paired nonzero modes, and
U(r,s) is the already reduced propagator from area exp(r) to exp(s).
The clock label is log area. This fixes the Lebesgue averaging measure
ds, equivalent to dA/A on positive areas.

This construction parametrizes a given reduced quantum dynamics. It
assumes that reduction and choice of area clock. It does not derive
them from the unreduced constraint algebra.

## A translation constraint

The kinematical space is K = L²(ℝ,ds;E), with joint transformations

    (W(a)ψ)(s) = U(s−a,s) ψ(s−a).

Multiplication by U(0,s) is unitary on K and conjugates translations
to W. Hence W is a strongly continuous unitary group. A translation
invariant L² history must vanish. Fubini handles exceptional null sets
that may depend on the translation parameter.

## Averaging and the physical norm

On the dense W-invariant domain of L¹ ∩ L² tests define

    ηψ = ∫ U(s,0) ψ(s) ds.

For any two tests the matrix coefficient is absolutely integrable and

    ∫ ⟨ψ,W(a)φ⟩ da = ⟨ηψ,ηφ⟩.

After changing frame, a shear reduces integrability to the product of
the two L¹ norms. Fubini gives the identity. The averaged form is
positive and its null space is ker η. The map η is onto, as witnessed
by transporting a constant vector over a unit interval. The algebraic
quotient by ker η, with the averaged inner product, is a complete
Hilbert space.

Every fibre of η is dense in the kinematical L² topology. Spreading
a fixed integral over a longer interval makes its L² norm arbitrarily
small. Thus the averaging graph is dense, and the inherited L²
quotient seminorm vanishes. The physical norm uses the averaged form.

## Reading a physical state

At each clock value s, the unitary evaluation of a quotient class is

    read(s)[ψ] = U(0,s)ηψ = ∫ U(s−a,s) ψ(s−a) da.

Here the pointwise integral uses transported representatives. It is
independent of the L² representative used in the integral. The
evaluated solution satisfies the joint constraint at every slice, and
every such solution comes from a unique physical class.

For a bounded fibre operator B at reading r, its kinematical lift
acts almost everywhere by

    (Bᵣψ)(s) = U(r,s) B U(s,r) ψ(s).

It commutes with every W(a), preserves the test domain and descends
to the quotient. The descended operator is conjugate to B by read(r).
Thus time-labelled predictions are gauge invariant under the joint
constraint, even when B does not commute with reduced evolution.

## Gowdy specialization

`GowdyHistory` specializes the quotient at positive area A by
`atArea A = read(log A)`. The transition between any two slices is
exactly `Physical.evolve`. A single physical class prepared as the
vacuum at area S yields `Physical.state S A` at every A.
`GowdyHistoryEvents` lifts and descends all squared-amplitude
projections and identifies their probabilities with those of the
reduced history. The chosen reading and preparation area enter
explicitly. This does not by itself establish a probability
distribution over clock labels.
