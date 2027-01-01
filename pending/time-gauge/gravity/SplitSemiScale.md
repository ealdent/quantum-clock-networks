# Exact scaling of the zero-background ADM normal

Import `SplitSemiScale` and open `ADM.Split.Semi`. For any grid index, real
amplitude `d`, and lapse `f`, `normal_scale` proves the operator identity

    H_d(f) = d^10 K(f) + d^8 V(f).

Here K and V use the original Wick family and include the lattice average
and the lapse. The potential V retains the sign in `SplitADM.potential`.
The family on the left simultaneously scales all coordinate and momentum
fields by d and the contraction by d². For ℏ = d² the powers are ℏ⁵ and ℏ⁴.
The result holds on every algebraic Fock vector, including when d = 0.
`normal_scale_action` uses the cutoff indexing of `W.action`.
`normal_scale_family` holds for any Wick family over a complex algebra.

`displaced_zero_word` counts contractions in the word recurrence. Every
contraction removes two letters and supplies two powers of d.
`kinetic_length` and `potential_length` certify all terms of nonzero
coefficient before Wick quantization. The zero terms introduced by finite
sums impose no length condition. Smearing preserves the lengths.

This is a finite-grid identity at zero classical background. For a nonzero
background lower powers can occur. Any simultaneous cutoff and semiclassical
limit requires estimates on the unscaled terms as the grid changes.
