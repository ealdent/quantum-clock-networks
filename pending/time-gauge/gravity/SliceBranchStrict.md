# Strictness of the two-launch meter

Import `SliceBranchStrict` and use `ADM.Slice.Branch.meter_strict a ρ j p₁ p₂ h hv`.
For every nonzero neutral vector \(v\),

\[
  \left|\operatorname{Re}\langle v,M_hv\rangle\right|<\|v\|^2 .
\]

The analytic proof needs neither finite occupation support nor a finite
energy moment. It holds for every real parameter in Lean, in particular
for the experimental regime \(a>0,\ h>0\).

* `meter_disk` gives a positive radius about zero in the \(j\)-th shear
  coordinate on which the absolute symbol is at most \(3/4\), independently
  of the momentum flag or any of the other coordinates.
* `Strict.basis_positive` proves that every individual occupation monomial
  has strictly positive squared norm almost everywhere for the product
  Gaussian law. Each monomial only uses finitely many coordinates.
* `Strict.radial_strict` uses `Charge.radial_mixture` to remove cross terms
  in the expectation of a positive radial test. For a test of positive
  support measure, any nonzero coefficient gives a strictly positive term
  in the convergent nonnegative series.
* `Strict.strict_of_disk` applies this to a constant times the indicator
  of the disk. Its expectation lower-bounds the gap from either endpoint,
  including for a detector that is itself not radial.

In particular the meter has no eigenvectors at either endpoint.
The proof gives pointwise strictness and makes no uniform lower bound
on the gap over the full unit sphere. Applying continuous functional
calculus to finite-outcome effects is a separate step.
