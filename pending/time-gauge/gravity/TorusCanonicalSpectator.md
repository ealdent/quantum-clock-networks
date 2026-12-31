# An independent local gravitational signal

The module `TorusCanonicalSpectator` uses the namespace
`ADM.Quantum.Osgood.Quadratic.Canonical.Spectrum.Spectator`.
For each two-line scan, `exists_local` produces a single bounded, self-adjoint
contraction B using the imaginary quadrature of the ordered unitary product

    V = localUnitary(q,d,l,0,0) localUnitary(q,d,-l,0,y)
    B = (V - V†)/(2i).

The displacement y lies in the joint kernel of the two spatial wave covectors.
The Weyl exchange phases for the two kicks therefore cancel for all driver
strengths and all epochs. The operator identity `commutes` implies
`independent`, the exact scan-blindness condition of `TorusCanonicalOverlay`
on every input. It makes no assumption of statistical independence of
measurement outcomes.

A nonzero coordinate of y singles out another unit wavevector. A diagonal
electric tidal component transverse to it has nonzero coupling to some
polarization. For the resulting frequency-one line F, the derivative at zero
strength of C = ⟨F,BΩ⟩ equals the difference of the two one-particle
amplitudes. It is nonzero by the spatial character at y. All sufficiently small
nonzero strengths work. The chosen strength is fixed before taking any limit.

The compact set `family F` is the full unit sphere in the complex span of the
vacuum and that one-graviton state. The response on every member is given by
`state_signal`. On balanced states it is

    center + |C| cos(epoch(s,c,t) − r).

For phase r = epoch(s,c,0) + π/2, the initial derivative is
|C| (−4/c) exp(−s), nonzero for c ≠ 0. The orthogonal state with phase
r + π has the same initial reading and the opposite change. The theorem
`distinct` separates these two inputs for every sufficiently small nonzero t.

For a clock window of positive width, `patch` constructs the array and signal
together with centers inside any prescribed radius. With both profile widths
at most half that radius, `patch_support` also puts every smearing inside the
open periodic half-chord ball. The construction concerns the free tidal fields
and the scan driver. Applying it to a reduced nonlinear apparatus uses the
separate transfer and calibration theorems. It does not assert exact locality of
an implementing finite apparatus, or independence from arbitrary disturbances.

Each public theorem has an axiom audit under serial Lean with trust level zero
and warnings as errors. The only reported axioms are propext, Classical.choice
and Quot.sound.
