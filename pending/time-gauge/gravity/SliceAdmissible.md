# Measuring a metric using only globally admissible surfaces

Can the sharpness theorem survive if both test points must lie on **one
embedded spacelike slice**? Yes, for the following explicit class.
No independent prescription of timelike separated jets is required.

## Statement

In `ADM.Slice.LocalAction` let `Torus.U F δ` consist of smooth lifts
\(A:\mathbb R^3\to\mathbb R\times\mathbb R^3\) with
\(A(x+2\pi e_i)=A(x)+\delta_i\), whose first jets are in the common
spacelike patch at every point. Impose `SmoothFamily F` and deck
periodicity of that patch and the normals. The subclass `Torus.EU F δ`
requires a constant \(c_A>0\) with
\(\|A(x)-A(y)\|\ge c_A\|x-y\|\). This gives closed topological
embeddings on the cover and the deck quotient. The bound can vary with
the surface. It is a sufficient condition.

Fix a nonempty compact parameter space, a positive normalized readout
\(D\) on one complex Hilbert space and nonzero \(\hbar\). For either
class \(S\), use the following two hypotheses.

* `Paired S F D h` asks for separated two-site tests at zero and each
  other site modulo the periods. The periodic plateaus and operator
  domains may depend on the pair. The normal generators and their
  commutator have the stated first-order actions on the test domain,
  including the product probes. The commutator action includes the
  actual tangential bracket. Its vanishing on sections flat to first
  order suffices for the proof.

* `Marks S F D h` supplies one-site tests for every gradient at
  zero. The pulse is smooth and periodic. Its value is zero there.
  There is a unit-lapse generator, a pulse generator and the specified
  raised shift. Domains are invariant under these operators and contain
  the centered affine probes. Everything here except the geometry,
  readout and scale can vary with the gradient. The two families need
  agree only on the stipulated action rules. See the
  [definitions](SliceAdmissibleActionBase.lean) and
  [bracket calculation](SliceAdmissibleAction.md).

[`Torus.EU.classify` and `Torus.U.classify`](SliceAdmissibleTorusClass.lean)
prove the equivalence
\[
  \text{all centered one-site tests vanish on } S
  \quad\Longleftrightarrow\quad
  f\in D^\sharp\quad\text{for every continuous real }f
  \text{ constant on the accessible joint fibers}.
\]
Two labels share a fiber when they give identical \(g(A(0))\) and
\(n(j_0 A)\) for every \(A\in S\). Precomposing a lift by any spatial
translation preserves both classes. [`Same.all`](SliceAdmissibleTranslate.lean)
therefore recovers the fiber condition at *every* site. A sharp reading
commutes with **every** operator in the range of \(D\), even those
attached to functions that are not determined by this geometry.

## Why the tests have enough freedom

[Compactness of one torus cell](SliceAdmissibleTorus.md) supplies a
uniform margin around the jets of each individual lift. A sufficiently
short straight deformation along each smooth periodic lapse and shift
stays within the class. The [embedding bound](SliceAdmissibleEmbed.md)
also survives any perturbation of sufficiently small first derivative.


Take the second site \(y_k=\pi e_0/(k+1)\).
[Periodic perturbations](SliceAdmissibleRipple.md) prescribe small
independent changes of the two slopes while preserving the values at
both sites. The norm bound on their first jets is independent of \(k\).
The two-site calculation gives commutation for the measured normals at
those two jets. As \(y_k\to0\), the second event tends to the first
and both slopes are still freely chosen in a fixed neighborhood.
[`Reach.commute`](SliceAdmissibleReach.lean) now gives commutation on
a whole neighborhood of pairs of tangents at one event. The one-site
law is available throughout it. [`Reach.tests`](SliceAdmissibleLocal.lean)
supplies exactly the hypotheses of the [signed plane argument](SliceSigned.md).
Joining sharp functions proves the result. No uniform second derivative
bound for the ripples is asserted.

## The Einstein detector

For the spatial deck \(\delta_i=(0,2\pi e_i)\), suppose the horizontal
slice at \(t\) belongs to the class. [`horizontal_up`](SliceAdmissibleField.lean)
recovers the inverse spatial metric from the vertical derivative of the
normal, jointly continuously in the label and spatial point. Inverting
this operator recovers the spatial block \(q_{ij}=g((0,e_i),(0,e_j))\).
[Periodicity](SliceAdmissiblePeriod.lean) follows by differentiating
the normal translation identity on the common open patch. These entries
form a smooth periodic [tensor](SliceAdmissibleTensor.lean) with
strictly positive mean trace.

The [integrated reading](SliceAdmissibleMean.lean) in units of the
positive radius \(a\) is
\[
 f_{j,t}=\frac{\operatorname{avg}\langle B_j,q\rangle}
 {a\operatorname{avg}\operatorname{tr}(q)/3}.
\]

Here \(B_j\) is one of the five marked constant traceless tensor
directions. [`scaled_read` and `Sharp.commutes`](SliceAdmissibleSpatial.lean)
identify this as a continuous function of the label determined entirely
by the recorded metric. The latter commutation uses fixed \(D\).
The [reduced quantization](SliceSymbolMetric.md) uses **the same metric
functional** at every clipped label. This equality of formulas does
not identify the two quantum representations.

For a concrete application, [`Torus.EU.band_separating`](SliceAdmissibleEinstein.lean)
specializes the equivalence to the marked vacuum shape band. The spatial
entry in direction zero at the central slice is
\(e^{2s}(1+\xi\sqrt2/2)\), so all label functions have to be sharp.
[`Realize.Shape.realization`](SliceAdmissibleRealize.lean) gives
nontrivial domains, actual operators, both normal orientations and
a spectral interval. See the [realization notes](SliceAdmissibleRealize.md).

The equivalence concerns the stated test identities under the other
action hypotheses. It does not produce general constraint operators
for an arbitrary spacetime or show that every physical Hilbert space
must carry this representation.
