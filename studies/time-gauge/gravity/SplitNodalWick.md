# Exact displaced Wick tests on a fixed grid

Import `SplitNodalWick` and open `ADM.Split.NodalWick`. For every real lattice configuration x and real fluctuation amplitude d, `leaf x d e` identifies the Fock vacuum expectation of the displaced Wick leaf with the actual lattice value of e.

For d nonzero the commutator is divided by i d². The displaced covariance is the original grid covariance times d². Its antisymmetric part contributes exactly i d² times the lattice Poisson kernel. `divided` gives the operator identity on the polynomial domain whenever higher contractions cancel.

* `dd x hd X Y` and `dd_commutator x hd X Y` give the vacuum expectation of two nodal spatial shifts as their finite Poisson bracket. They hold for every grid size. The first uses the raw Lie tree and the second uses the operator commutator explicitly.
* `dc`, `cc`, `dc_centered` and `cc_centered` cover the mixed and normal pairs for the edge and centered stencils on grids with n at least 20. All grids n = W.index j satisfy this bound.
* `SafeAt.operator` and `SafeAt.expectation` work for any Lie tree with single-contraction identities at the displaced family. `SafeAt.probes` preserves this property under any finite list of additional linear commutators.

The original `W.Safe` tests the undisplaced family at the prescribed cutoffs. This proof checks the shifted and scaled family directly using the grid covariance and support conditions. It establishes the finite Poisson bracket, leaving comparison with an independently discretized continuum generator as a separate question.
