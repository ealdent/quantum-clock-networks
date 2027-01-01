# Vacuum separation of ordered symbols

Import `SliceRodVacuum`. In `ADM.Slice.Rod`, `plane_open` gives positive mass to every nonempty open set under the normalized complex Gaussian. Its density is integrable and strictly positive. The proof of `law_open κ` takes a finite cylindrical neighborhood inside an arbitrary nonempty product-open set and uses the exact finite-product formula for its probability. This applies to every mode type κ, with no fictitious volume measure on the infinite product.

For bounded continuous translation-invariant real symbols on the physical labels, `vacuum_integral` identifies the real vacuum expectation with the product integral. The empty occupation ket is the fixed unit vector `AntiWick.Infinite.vacuum`, with norm given by `vacuum_unit`. If g ≤ f pointwise, `physical_mono` gives the weak order on every physical input. Strict inequality at a single label implies strict inequality on the common vacuum by `vacuum_gap`. Equivalently `vacuum_eq_iff` says the ordered symbols agree everywhere if and only if this single expectation agrees.

This relies on order, continuity, boundedness and the actual product topology. It does not claim that a single expectation separates arbitrary unordered symbols or that the strict vacuum gap has a universal numerical size.
