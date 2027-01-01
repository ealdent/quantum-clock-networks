# Stationarity of the local field throughout a common orbit

Import `SlicePatch` and open `ADM.Slice`. Let \(U\) be a strongly continuous unitary group on a complex Hilbert space. Suppose \(\neg\mathrm{Attains}(U,r,e)\) for one time and one real number. This says that one energy expectation is missing among normalized differentiable states. A one-sided energy bound is enough.

For a bounded-operator field \(F(x)\) at launch, `PatchAt G g U F t` requires the slice box and graph hypotheses and a local reading agreeing spatially almost everywhere with \(U(-t)F(x)U(t)\). Assume this for a set of times of positive Lebesgue outer measure. The set need not contain launch, and the local representatives do not need joint spacetime measurability. The common event fields and the single unitary group are essential inputs.

## Conclusions checked in Lean

* `PatchAt.stationary` and the explicit family version `stationary_on` apply on a separable Hilbert space when each scalar matrix element of the launch field is a.e. measurable and the field is self-adjoint a.e. They prove
  \[
  \text{for almost every }x,\quad \forall t\in\mathbb R,\qquad [F(x),U(t)]=0.
  \]
  One exceptional set works for all times. The point operators must be bounded individually. No global cap, spatial integrability, or regularity in time is required of the field. `stationary_countable` admits a countable choice of event systems.
* `PatchAt.pointwise` needs only spatial continuity of all launch matrix elements and self-adjointness a.e. in addition to the geometric and group hypotheses. It removes both separability and the exceptional set, including at the boundary of the marked cell.
* `fixed_ae` identifies any chosen covariant representative with the launch field a.e. at each selected time. The representative's exceptional set may depend on time. `stationary_slice` gives equality everywhere on the box for two weakly continuous representatives.
* `unrestricted` and `family_unrestricted` give the contrapositive. Actual motion at one spatial point for a weakly continuous launch field, or a change on a non-null region for a measurable family in a separable space, forces every real energy expectation at every time. This is a numerical-range statement, without an eigenvalue claim.

## Proof

1. For a vectorwise measurable field with a square-integrable cap, `WeakDensity.transport` derives the same control at any represented time. Conjugation by the unitary commutes with the vectorwise integral over every measurable patch. Each patch therefore supplies a `WeakFits` orbit. The quiet-orbit theorem and `Orbit.freeze` force every such integral to commute with every time translation.
2. Equality of all patch integrals implies \(F(x)U(t)v=U(t)F(x)v\) a.e. for each fixed test \((t,v)\). On a separable space, countably many tests dense in \(\mathbb R\times E\) suffice by joint continuity of the action. For a field without a uniform cap, `PatchAt.levels` constructs simultaneous measurable versions of the norm levels from a countable dense family of vectors. The proof applies step 1 separately on those levels and exhausts the box.
3. Under weak continuity, compactness and two applications of uniform boundedness provide the cap. For each fixed input vector the image lies in the closed linear span of its images at countably many dense spatial points. This follows by testing orthogonal vectors and using continuity. Measurability in that separable subspace supplies vectorwise integrability even if the full space is nonseparable. Each individual scalar equation then extends from a.e. to every point by the full support of Lebesgue measure on the box.

## Why separability matters for merely measurable fields

Here is an analytic counterexample outside the formal proofs. Use \(\ell^2(\mathbb T^3)\otimes\mathbb C^2\), with counting measure on the index of marked torus points. Take \(U(t)=I\otimes\mathrm{diag}(1,e^{-it})\) and \(F(x)=|x\rangle\langle x|\otimes P_+\), where \(P_+\) projects onto \((1,1)/\sqrt 2\). Every vector has only countably many nonzero site components. Thus each fixed vector sees the zero field almost everywhere, and all patch operators vanish. Yet every point operator moves and the generator is bounded. Operators at distinct torus points commute. The diagonal inverse event metric with entries \((-I,I+F_t(x),I,I)\) and its inverse with second entry \(I-F_t(x)/2\) satisfy the cross-event commutation test for separated points. This field fails spatial weak continuity. The distinction concerns the quantifier order between the exceptional set and the vector tests.
