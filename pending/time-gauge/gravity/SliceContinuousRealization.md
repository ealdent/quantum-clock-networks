# Realizing the continuum meter with genuine constraint operators

All theorems below are in `ADM.Slice.ContinuousMeter.Realization`. The finite and direct-integral constructions are independent.

## Finite samples

`finite_acts` realizes `Acts` by the actual `Multi.gen` and `Multi.raised` endomorphisms on the sampled common domain. It allows any finite nonempty sample from a compact label space, any positive self-adjoint weights summing to the identity, any covector, and any real Planck parameter. The extra zeroth-order term is zero. The sample need not cover the parameter space. The common-jet hypotheses in `Acts` ensure that all sampled operations are defined there.

`classification` combines this with the finite-family result. For nonzero Planck parameter the full hypersurface algebra is exact precisely when the weights are compatible in the sense of `Cone.Compatible`. Overlapping weights must correspond to identical oriented normals on the common sampled patch. `mesh_acts` realizes the approximating readouts of the partition construction. Convergence of readouts alone gives no exact bracket at finite mesh.

## Direct integral

For a `Direct.Bundle b` the band is the compact subtype of the underlying real parameter interval. `Integral.index b` maps the real variable into the band. `Integral.instrument b` acts by multiplication by the pulled-back continuous real function on complex L² of Lebesgue measure on the real line. `instrument_mul` proves multiplicativity.

`Integral.acts` realizes the same tests on the invariant `Direct.full b site` using the direct `gen` and `raised` operators, with zero zeroth-order term. `Integral.exact_bracket` is the actual endomorphism identity. The proof of the rank-one action has to justify evaluating a fiberwise formula on a moving diagonal. For a fixed label an L² derivative agrees almost everywhere with the scalar derivative, via a subsequence of the difference quotients. A countable dense family of labels and continuity in the band then give one common exceptional null set for the formula. Repeated symbolic differentiation and the previously proved bracket supply the continuity needed for the raised action. `Integral.smooth` records the family's smooth regularity.

## Spectrum and Einstein shear

`Integral.spectrum_eq` says that a continuous surjection from the real line onto a compact parameter space realizes the entire range of each continuous real function as its real operator spectrum. Localized unit vectors give approximate eigenvectors. A continuous reciprocal supplies the inverse outside the range.

For every admissible launch and fixed gauge, `Integral.onto`, `shear_eq`, `shear_spectrum` and `shear_interval` identify this instrument with the actual shear operator at time zero and prove that its spectrum contains a nondegenerate interval. `shear_no_finite` proves that no fixed finite list of sampled values and operator weights can reproduce the readings of **all** continuous functions of that signal. The separating polynomial vanishes on the list and is nonzero at an omitted spectral value. This permits approximation, and makes no claim against matching the first moment alone. These are kinematical and constraint-domain statements for the given history bundle. They do not select a history or establish autonomous clock evolution.
