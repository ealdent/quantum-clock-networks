# A local vacuum solution with a shear clock

Import `TorusHomogeneous` and open `ADM.Quantum.TorusAtlas.Homogeneous`.
The entry point `nonstationary s hc j hδ` constructs an atlas and a gauge,
a nonzero homogeneous momentum of magnitude less than any prescribed
δ > 0 in the chosen shear slot j, and a smooth solution on an open time
interval around zero. The assumptions are a reference log scale s and a
branch c ≠ 0. The cosmological constant is 3c²/16. For an existing atlas,
`clock_exists` gives the same conclusion and `Clock.spacetime` works for
every normalized gauge of that atlas.

## Why the finite solution is exact

Both oscillatory components of `Pure` states are zero. Translation through
half a wavelength reverses any prescribed standing mode and fixes such a
state. Differentiating equality of the actual reduced Hamiltonians on
the two lines kills both canonical first derivatives in that mode
(`wave_zero`). This argument covers every wave number and polarization.

The empty wave section retains the scale, all five homogeneous metric
shears and their five conjugate momenta. The finite ODE gives a smooth
solution from any homogeneous datum in the ball. The inserted curve
satisfies the infinite rate tests at every time, stays on the vacuum
constraints and solves the exact equations at **every** finite cutoff.
`Trajectory.finite_unique` gives equality with any finite solution through
the same datum on a connected open overlap. `Trajectory.unique_pure`
gives uniqueness among homogeneous differentiable solutions of the
infinite rate tests. The proof uses no norm-density assumption about
finite sections of the weighted sequence space.

## Reconstruction

`adm_of_rate` is also available independently of homogeneity. It takes
a smooth atlas path obeying the vacuum constraints in a neighborhood,
its derivative and the reduced tests at the point. Differentiating the
projected momentum includes the derivative of the scale factor.
`Gauge.full_iff` then gives the full pointwise metric and shifted momentum
equations. `ADMAt.physical_momentum` restores the derivative of
π = P + c dVol. For every smooth symmetric A, `ADMAt.physical_balance`
identifies the derivative of the averaged pairing with A as minus the
normal Hamiltonian's metric variation at fixed π, plus the Lie transport
term. A can have arbitrary trace and divergence.

On these solutions the metric and both momenta are spatially constant.
Translation covariance and uniqueness of the zero-mean gauge force
spatially constant lapse N and zero shift, with cN < 0. The bilinear
form `line` is smooth in time and space, spatially periodic, symmetric
and nondegenerate. The spatial subspace is positive definite, and the
orthogonal time direction has squared length −N². `proper` integrates
|N| along a fixed spatial coordinate. Its value is independent of spatial
point and normalized gauge, and `Trajectory.proper_line` checks the rate
against the metric itself.

## A reading independent of the scale

For the fixed trace-free orthonormal basis tensor Bⱼ use

    Rⱼ(q) = 3 avg(Bⱼ : q) / avg(δ : q).

It equals the jth free metric coordinate. At zero shear and momentum
p = (−4/c)α in direction j, its initial log-scale velocity vanishes at
α = 0 and has α derivative (−4/c)²·2 exp(−3s) there. Small positive α
therefore gives strictly positive initial speed v₀ on either branch.
On a sufficiently short interval the reading starts at zero and, for
two ordered times, satisfies

    v₀ Δt / 2 ≤ ΔRⱼ ≤ 2 v₀ Δt,
    (476/125) Δt ≤ |c| Δproper ≤ (524/125) Δt.

Here t is elapsed log scale. `Clock.proper_bounds` directly bounds the
reading change between (125/1048) v₀ |c| Δproper and
(125/238) v₀ |c| Δproper.

`Clock.no_relabel` excludes identification of two different readings by
a positive constant rescaling and a coordinate map with a lift x ↦ x + X(x)
and a smooth right inverse of the same form, for smooth periodic X. For
a constant positive metric, averaging a diagonal pullback component
kills the linear gradient terms. The quadratic term is strictly positive
if the corresponding row of dX is nonzero. Applying the same inequality
to the right inverse forces dX = 0. The chain rule proving the inverse
pullback law is included.

This is a classical solution in the vacuum ADM formulation. The proof
does not recompute the spacetime Ricci tensor. It gives local existence
and a local geometric clock on this homogeneous sector. It leaves open
general inhomogeneous evolution, global continuation, changes of
foliation and large torus mapping classes. The reference basis fixes the
lattice axes. A monotone reading on a solution does not select a quantum
clock or a distinguished time direction.

## Verification

Each module was checked incrementally with Lean 4.24.0, `-j2 --trust=0
-DwarningAsError=true`. Principal results use only `propext`,
`Classical.choice` and `Quot.sound`. A valid dependency order, with
the common prefix `TorusHomogeneous`, is Wave, Pair, Regular, ADM,
Physical, Lift, Trajectory, Finite, Kick, Read, Gauge, Clock, Diffeo,
Relabel, Proper, Spacetime, then the unsuffixed module.
