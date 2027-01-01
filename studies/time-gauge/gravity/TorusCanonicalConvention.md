# One fixed conversion of the traveling modes

Import `TorusCanonicalConvention`. The declarations live under
`ADM.Slice.Tidal.Fock.Convention`.

The chart uses the sine slot first and the cosine slot second. Its
normalized standing amplitudes follow from `Clip.rawQ` and `Clip.rawP`,

\[
a_s=(z_++z_-)/\sqrt2,\qquad a_c=-i(z_+-z_-)/\sqrt2.
\]

The geometric annihilation amplitudes are
\((a_c\mp i a_s)/\sqrt2=\mp i z_\pm\). Thus the creation coefficients
take the conjugate factors. In `Fock.waveLabel`, true is the forward
ray. The conversion uses \(+i\) on true and \(-i\) on false. The coordinate
calculation explains the input convention. The proofs in this module
begin with those factors and the signed mode labels.

* `V_ket` and `V_slots` multiply by the product of all occupied factors,
  counting multiplicity. `V_ground`, `V_flow` and `V_spatial` prove that the
  unitary fixes the vacuum and commutes with the free motion and translations.
* `VCore` is a unitary on the invariant finite-particle core with its
  inherited norm. `V_raise` and `V_lower` exhibit the respective phases.
  `V_radiation` and `V_field` intertwine the full field for any square-summable
  creation packet that vanishes at zero momentum. Neither the packet nor
  the input needs finite mode support.
* `convert B` is \(VBV^{-1}\). It preserves the norm, products, adjoints and
  strong continuity of families. `V_physical_ket` phases the input before
  the neutral carrier embedding, leaving reserve particles outside the
  product. `observation_family` supplies the free comparison for preparation
  \(J_R Vx\) and finite instrument encoding \(VBV^{-1}\), with independent
  carrier and label thresholds.

The field identity is on the common core. The uniform comparison concerns
bounded operations and does not pass an unbounded field through a limit.
