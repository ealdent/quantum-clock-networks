# The stationary scalar channel at zero cosmological term

The normal equation can remove the potential and still leave a nontrivial scalar observable. The key is to retain both families of integrated half-densities in the **test space**. All results below concern the previously defined contact-subtracted ADM operators on this space.

## The domain and the geometric limit

Write \(v=\sqrt{\det q}\). The labels are all negative dilation weights and the two families

\[
  C_f = I[f\sqrt v\,\phi],\qquad
  E_f = I[f\sqrt v\,u(\phi)].
\]

Here \(I\) is the normalized torus average. At top weight we allow any label with the same integrated value at every configuration as one of these generators. Take the complex polynomial domain that they generate. Assume \(u(0)=u'(0)=0\), formalized as vanishing of the value and slope on the flat zero-scalar configuration. This includes \(u(\phi)=m^2\phi^2/2+k\phi^4/24\) for any \(m,k\), in particular \(k>0\). The cosmological parameter is zero.

For each smooth real profile \(h\), evaluated at arbitrary sign, the actual positive metrics and real fields

\[
  q_t=e^{4t/3}\delta,\qquad \phi_t=e^{-t}h
\]

satisfy \(C_f=I[fh]\) identically and \(E_f\to 0\) as \(t\to+\infty\). Indeed the latter is the difference quotient at zero of the integrated potential on the flat scalar line, whose derivative vanishes. Every lower label of weight \(d<0\) is a finite flat-line value approaching its value at zero times \(e^{4dt/3}\). This works simultaneously for all polynomials without a topology on their coefficients.

Consequently pointwise limits on these configurations define a surjective, complex-linear, multiplicative and conjugation-preserving map to scalar cylinder polynomials. It preserves the full pointwise order. Equality of the original waves implies equality of limits. The right inverse simply inserts the scalar observables. No joint profile outside \(E=0\) is required.

## The constraints

* Pair contractions of admitted labels have strictly negative weight. The kinetic operator maps into the domain and disappears under every linear map killing all insertions of lower labels. The proof only uses the stated property of pairs and the kinetic double commutator.
* After those insertions disappear, the actual normal operator is multiplication by \(E_N\). Its projection vanishes for every lapse. The field-dependent shift in the normal bracket vanishes under **every** linear map killing normal images, before any assumption of spatial invariance.
* Spatial transport descends to ordinary half-density transport on scalar polynomials. The local spatial null theorem forces lower insertions to disappear under any amplitude annihilating all spatial images. This step uses algebraic separation for arbitrary complex target spaces.
* The joint solution therefore factors uniquely through the variance polynomial \(\Omega\), the composition of the limit map and the half-density moment polynomial. Its kernel is exactly the algebraic sum of the actual normal and spatial images. The quotient is linearly isomorphic to \(\mathbb C[X]\). For example \(\Omega(C_f)=0\) and \(\Omega(C_f C_g)=X I[fg]\). In particular the image sum is **not an ideal**. Multiplying arbitrary representatives does not define an operation on this quotient.

## Positivity and what survives

For a joint amplitude, positivity on squares and positivity on all pointwise nonnegative tests are equivalent. The proof restricts the amplitude to the scalar section, applies the half-density moment representation, then uses the order-preserving geometric limit. With unit normalization the exact family is

\[
  J(p)=\int_{[0,\infty)}\Omega(p)(s)\,d\mu(s),
\]

where \(\mu\) is a probability measure with all moments finite. Only the moments of \(\mu\) are determined on this domain. Every fixed variance \(s\ge0\) occurs, and these Gaussian amplitudes already separate the whole linear quotient. The first scalar moment is zero, while the second moment of the unit smear can be any nonnegative number. A mixture of two variances obeys the same equations. Factorization of the squared observables for even one orthogonal normalized pair is equivalent to a single Gaussian.

These are positive linear **amplitudes** and a statement about geometric order. The limiting curve need not solve the classical constraints. Its parameter is a scaling parameter, and this calculation supplies neither a physical time evolution nor a claim that the full, unrestricted ADM test algebra admits these states.

## Lean entry points

All names are in namespace `ADM.Quantum.Stationary`. Import `HalfStationarySeparation` for the full result.

| Module | Key statements |
| --- | --- |
| HalfStationaryBase | `quartic_critical`, `Admits.cross`, `scalar_at` |
| HalfStationaryLimit | `clock_value`, `energy_limit`, `low_limit` |
| HalfStationarySurface | `surface_limit`, `surface_order`, `surface_mul`, `scalar_right` |
| HalfStationaryKinetic | `Lowering.kinetic_silent`, `Lowering.kinetic_mem` |
| HalfStationaryNormal | `split_normal`, `normal_zero`, `normal_iff` |
| HalfStationarySpatial | `lift_transport`, `spatial_at`, `spatial_null` |
| HalfStationaryPhysical | `bracket`, `Normal.structure_zero`, `physical_joint`, `joint_factor` |
| HalfStationaryQuotient | `constraints_eq`, `quotient`, `not_ideal` |
| HalfStationaryStates | `joint_ordered`, `joint_states`, `gaussian_state`, `gaussian_clock` |
| HalfStationarySeparation | `quartic_clock`, `gaussian_separation`, `ordered_separation`, `not_single_scale`, `one_pair_iff` |

## Verification

The ten modules passed incremental Lean 4.24 checks with `-j2 --trust=0 -DwarningAsError=true`. A combined import and `#print axioms` audit of all 125 public declarations, including 99 theorems, reported only `propext`, `Classical.choice` and `Quot.sound`. The external module dependencies are `HalfClassificationRay`, `TwoTransport`, `HalfDualSymmetry`, `HalfMoments` and `HalfMomentsRigidity`.
