# Mean projection and exact spatial translations

Import `SplitRepair`. For a smooth vector field X, `ADM.SplitADM.meanShift X`
is the constant field of its three torus averages. The repaired expression
`shiftFix X` uses the existing shift on X minus its mean and the centered
stencil on its mean. `DFix X` is the corresponding tree leaf.

* `ADM.Split.grid_shiftFix` and `W.fixedAction` prove real linearity on raw
  lattice data and on the polynomial core at each cutoff. Mean-zero inputs
  keep their old operators. The continuum integrands and limiting forms
  coincide for every field by `val_shiftFix` and `W.shiftFix_form`.
* `W.brackets_fix` gives all three ADM pair limits. Pure spatial trees with
  arbitrary bracketing and either choice of leaf have exact cutoff brackets
  and the expected iterated vector-field limit by `W.SpatialWord.safe` and
  `W.SpatialWord.limit`. Each spatial word contains one momentum and one
  coordinate. A contraction preserves this property, and the two possible
  double contractions cancel in the commutator.
* `shiftFix_exact` gives exactness against every chart for a constant field.
  `W.Safe.wrap_fix` and `W.Safe.wrap_limit` allow any fixed list of these
  translations outside a safe tree. `W.wrap_perm` allows reordering them at
  every cutoff, even on an arbitrary inner tree. A hop shifts momentum and
  coordinate in opposite directions with opposite signs. Reindexing the
  finite sum proves commutation of all convolution generators.
* `W.translations_normal` yields iterated lapse derivatives. With uniform
  lapse any nonempty list has zero limit in all fixed polynomial matrix
  elements, including the former divergent triple (`W.repaired_triple`).
  `Repeat.shiftFix_trace` gives exact vacuum cancellation after any number
  of homogeneous trace derivatives for one outer translation and a safe
  inner tree. In particular `Repeat.fixed_trace_zero` kills the original
  eighth-order diagnostic at each cutoff.

`shiftFix_exact_iff` reduces exactness for an arbitrary field against a given
chart to the original shift on its mean-zero component. The proofs give no
blanket assertion for arbitrary mixed trees. The domain criterion is
unchanged. By `W.shiftFix_iff` a nonzero polynomial has a bounded column
exactly for constant vector fields, represented by `W.shiftFix_generator`.
