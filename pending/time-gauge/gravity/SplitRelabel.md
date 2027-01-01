# Covariance of the completed Gaussian translation representation

Import `SplitRelabel`. The API is in `ADM.Split.Finite.GNS`. Given an additive bijection A of smooth real lapses and a proof hA that it preserves `Moment.variance`, `relabel A hA` is a complex-linear isometric equivalence of the completed space K.

* `relabel_η` sends η(f)x to η(Af)x. `relabel_zero` fixes the initial copy pointwise. `relabel_T` and `relabel_conjugate` implement the covariance of every translation T(f).
* `relabel_refl`, `relabel_trans`, `relabel_symm` and `relabel_faithful` give a faithful unitary representation. The composition convention `A.trans B` applies A first. `relabel_product` gives the affine group law, with translation f + A(g) in the product T(f)U(A)T(g)U(B).
* `exists_unique_relabel_iff` characterizes the lift fixing the initial copy pointwise. In fact `variance_of_copy_intertwiner` proves necessity of variance preservation if a unitary intertwiner takes just one nonzero vector from one η copy to any single η copy.
* `relabel_strong_iff` characterizes strong convergence to any given lift along an arbitrary filter by variance(Bᵢf − Af) → 0 for each fixed lapse f. `relabel_identity_iff` specializes this to the identity, `relabel_moving` allows a norm-convergent input, and `relabel_joint_iff` gives joint continuity for any topological parameter space.

The finite-family Gaussian form depends only on lapse differences through the variance, so reindexing leaves the form unchanged. This gives an isometry through the seminorm quotient and its completion. The inverse reindexing gives its inverse. The converse uses exact displacements, unitarity and a nonzero comparison vector.

This is a statement about the completed Gaussian representation. It does not assert finite-cutoff spatial covariance. The necessity result here uses a hypothesis about single-copy vectors and does not address arbitrary intertwiners that mix all copies.
