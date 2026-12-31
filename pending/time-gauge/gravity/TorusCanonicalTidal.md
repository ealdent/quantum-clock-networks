# Geometric normalization of the finite tidal readout

Import `TorusCanonicalTidal`. The namespace is
`ADM.Quantum.Osgood.Quadratic.Canonical.Weyl`. The main operator theorems
are `finite_calibration`, `between_packet` and `evolve`. They are statements
on the common number domain `Quadratic.regular` in the ambient Fock space.
They use the same finite metaplectic transform as `Canonical.install`.

## Clocks and coordinates

Write H = −c/4 with c ≠ 0, a = exp(s+t), τ = (s+t)/H and ω = siteFreq i.
The clock `proper s c t` has unit scale at τ = 0. The existing conformal
time and relative rotation obey

    η(τ) = −1/(Ha),
    elapsed s c t = η(τ) − η(s/H),
    ωη(τ) = wave s c t i + launchPhase s c i,
    launchPhase s c i = −gain s c i.

These follow from `eta_eq`, `elapsed_eq`, `angle_from_launch` and
`launchPhase_eq`. At s = 0 the launch conformal time is −1/H.
The ket rotor is exp(−iθ). Creation coefficients turn by its conjugate.
Theorems `packet_turn` and `tetrad_transfer` keep both endpoints explicit.

For matched width b = exp(s)√(ω/2), the real Hamiltonian solution of
`DeSitter.solution` satisfies x = (C − HaD/ω)/a and P = aωD/2.
With Q = √(ω/2) C and P₀ = √(ω/2) D, `solution_row` gives

    (b x, P/b) = (exp(−t) Q − d P₀, exp(t) P₀),
    d = 1/gain s c i = H exp(s)/ω.

This is exactly the standing real-linear map obtained from the two
coefficients of `Canonical.geometry`, namely sendA d t and sendB d t.
Theorems `calibrated` and `calibrated_one` use the very same
`Mode.unitSolution` as the Weyl curvature readout. The theorem `unique`
fixes the map pointwise when it must match all real initial data for
these fixed coordinates, clock and widths. It makes no uniqueness
assertion about the coordinates or the implementing unitary.

## Why the two traveling signs matter

The actual `Clip.rawQ/P`, after restoring the Fourier envelope, give
the complex standing pair with overall factor √(2ℏ), where ℏ = β.unit².
For z₊ = z (.inr (i,true)) and z₋ = z (.inr (i,false)), the normalized
lowering coordinates in `raw_plane` are

    a_sin = (z₊ + z₋)/√2,       a_cos = −i(z₊ − z₋)/√2.

Here `TensorForm.shift 0` gives the sine and `shift 1` gives the cosine.
The geometric convention b₊ = (a_cos − i a_sin)/√2 therefore gives
b₊ = −i z₊ and b₋ = i z₋. Thus creation *coefficients* in the chart
carry +i for true and −i for false. This equals `Fock.Convention.factor`
with its existing wave labels. Theorems `traveling_standing`, `signed`
and `signedField_eq` verify the signs in both directions. The two
opposite phases commute with the pair calibration by `pair_phase`.
The rephasing is included exactly once in `packetField` via
`Fock.Convention.packet`. No extra factor of two occurs.

## Operators

Let Uₜ = meter s c A t. The inverse calibration, in the direction of
`install_direction`, conjugates the free Q and P₀ to

    √(ω/2) [a x + (2H/ω²) P],      [√(2/ω)/a] P.

Theorem `geometric_plane` is a vector identity on the number domain,
with x and P here denoting physical standing operators. The operators
remain on the ambient space because a single linear field changes
translation charge. The scalar electric and magnetic formulas in
`component_eq` are verified against `Mode.electric_canonical` and
`Mode.magnetic_canonical` for both normalized solution columns.
They use respectively ω²x/2 + HP/a and P/a², multiplied by the
appropriate standing wave and polarization tensor or its turn.

Write Wₜ for the finite sum of `localField` at proper time τ. Each site
includes both quadratures, the even Fourier smearing area and the
orthonormal-frame factor a⁻². Let Φ(η) be the corresponding sum of
`packetField`, containing both creation and annihilation. For all
regular inputs v, `finite_calibration` and `evolve` give

    Wₜ Uₜ v = Uₜ [√ℏ/(2a³) Φ(0) v],
    Wₜ Vᵣₜ Uᵣ v = Vᵣₜ Uᵣ [√ℏ/(2a³) Φ(elapsed(t) − elapsed(r)) v],

where Vᵣₜ = `Quadratic.propagate s c A r t`. The second formula is
proved through the exact metaplectic comparison, including cancellation
of its scalar phase. For the absolute choice of origin, `packet_transfer`
uses the free initial rotation by the launch phase and yields Φ(η(τ)).
Theorems `finite_calibration_one` and `tetrad_one` specialize to s = 0.

The statements hold for every finite set A, positive matched Planck
frame, c ≠ 0 and arbitrary log times. They concern the linearized
quadratic propagator. There is no assertion here that an unbounded
field is itself a bounded physical observable, that the nonlinear
flow has an exact infinite-dimensional implementer, or that the
unclipped coordinate formulas persist through large nonlinear clipping.
