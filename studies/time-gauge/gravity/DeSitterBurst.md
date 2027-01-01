# Switched three-wave data on the physical Hilbert space

Import `DeSitterBurst` and open `ADM.Quantum.HJ.Flow.DeSitter.Torus`.
The theorems are in `Burst`. They take complex transition coefficients
as input. No instantaneous operator, time-window estimate or choice of
cubic coupling is assumed to exist.

## Lattice and counting

`Ordered e` sorts the two positive sites of a `Triad` by the catalog e.
An excitation is labeled by two positive and one negative circular
quantum, and its opposite reverses all signs. The pattern determines
the ordered triad. Opposite orientations cannot alias any positive
triple. The resulting family is orthonormal, including on the completed
translation-fixed Hilbert space. Only distinct forward rays are covered.
Coincident rays and a homogeneous mode require separate analyses.

The sum K = kₐ + kᵦ + k_d uses all three frequencies. The map
g ↦ ((a,b), polarization of d) is injective because p_d = pₐ + pᵦ.
Hence ∑ K⁻⁸ is bounded by a product of two convergent three-dimensional
fourth-power sums, with only a finite extra polarization factor. This
keeps the complete angular multiplicities. `summable` proves that
|B_g| ≤ C/K⁴ implies ∑ |B_g|² < ∞. This is a sufficient estimate.

## Reconstruction

`synth e c t B` is the unconditional Hilbert sum of

    B_g (excited_g(t) − opposite_g(t)).

`iff_square` proves convergence exactly for square-summable data.
As with any Lean `tsum`, use `synth` with a convergence proof.
`coefficient` and `opposite_coefficient` recover B_g and −B_g.
`weak_sum` gives the tested sum against any physical vector.
`norm_sq` gives 2∑ |B_g|². `evolves` and `continuous` prove exact
transport and continuity for fixed B under free evolution. If the
coefficients depend on a window, this transport is at fixed window.

`exists_iff` characterizes when there is any Hilbert vector with both
sets of amplitudes. `pythagoras` identifies the norm of its unconstrained
remainder, so the synthesized vector is the unique minimum-norm
realization of these data. `reordered_pair` proves invariance of all
pairings between synthesized states when the coefficients are relabeled
under a different catalog. This is an equivalence of transition data.

## Cutoffs and limits

`tail_sq` equals twice the sum of squared moduli over the omitted ordered
triples. `distance_sq` gives the same formula for differences of two
datasets. `synth_tendsto` upgrades coefficientwise convergence under a
common square-summable majorant to norm convergence, and
`synth_tendsto_decay` specializes this to a common C/K⁴ estimate.
Neither result infers convergence when the uniform bound is lost.
