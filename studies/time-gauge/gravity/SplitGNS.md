# A Hilbert dilation of the microscopic lapse histories

Import `SplitGNS` and open `ADM.Split.Finite.GNS`. The dilation uses the
complete complex Hilbert space `K`. Each smooth lapse f labels an isometric
linear embedding `η f` of the original occupation Hilbert space. The defining
identity `inner_η` is

    ⟨η f x, η g y⟩ = exp(−variance(g−f)/2) ⟨x,y⟩.

The unitary `T h` sends `η f x` to `η (h+f) x`. The translates of the initial
copy `η 0` have dense linear span by `orbit_dense`, so the dilation is minimal.
The theorem `compression` gives the Gaussian multiplier on returning to any
fixed copy,

    (η f)* T h (η f) x = exp(−variance(h)/2) x.

## Construction

* `SplitGNSBase` assigns a vector of the original Hilbert space to each of
  finitely many lapses. At cutoff j it adds their single-step path outputs.
  The double sum of limiting overlaps is the limit of these Gram forms by
  `form_limit`. Positivity follows from the nonnegative squared norms before
  taking the limit. Mathlib's separated completion identifies all vectors
  at zero distance and supplies the Hilbert space.
* `SplitGNSSeed` embeds a single vector at each lapse and proves density.
* `SplitGNSTranslate` adds h to each lapse. This preserves the form because
  the kernel depends only on differences. The action extends continuously
  to the completion. Translation by −h is its two-sided inverse.
* `SplitGNSSum` proves `sum_overlap` and `sum_norm` for arbitrary fixed finite
  complex superpositions of ordered histories with separate input vectors.
  Applying a further path to each side induces the corresponding translations
  by `sum_translated`. In each case the lapse attached to a path is its
  duration-weighted sum `effective`.
* `SplitGNSStrong` proves strong continuity of each real one-parameter group
  `t ↦ T (t • h)`. First compute the displacement on one copy. Then use
  linearity, density and the isometry bound on the completion.
* `SplitGNS` proves faithfulness and the stronger `strong_iff`. Strong
  convergence to `T h` is equivalent to vanishing variance of the lapse
  difference. One nonzero input in any one copy detects this convergence.

The translations commute. These statements describe the Gaussian microscopic
scaling limit at fixed finite histories. They give no convergence of the original
unitaries in operator norm, no uniform control for growing path lengths and
no representation of the full noncommuting ADM dynamics.
