# First-order rigidity of binary weights

Import `SliceLocalTilt`, namespace `ADM.Slice.Local.Slope`. This builds on
`SliceLocalSlopeAuto` and the shared smooth test domain specified by
`Acts`. Its operators \(K_k,L_k\) implement the unit lapse and
\(2+\sin x_k\) with the given correction \(B,2B\) at the marked point.
As before, all weights and corrections are evaluated at the current jet.
The proof uses no additional continuity of those operators.

## Exact equivalence on centered tests

For \(h\ne0\) assume the two generators for each \(k\) are endomorphisms
of that domain and obey the stated action laws. Suppose \(Q(w)\) is
symmetric on the complex inner product fiber for every admissible \(w\).
`exact_iff` proves that the three centered-probe bracket equations hold
on all admissible surfaces if and only if at every common jet \(z\) with
\(n_0(z)\ne n_1(z)\) one has

\[
 Q(z)^2=Q(z),\qquad
 D_w[Q(w)v]_{w=z}\big(0,\ell\otimes n_i(z)\big)=0
 \quad (i=0,1,\ \ell\in X^*,\ v\in E).
\]

Here \(\ell\otimes n_i\) sends \(u\) to \(\ell(u)n_i\). The necessity
theorem `tilt_zero` allows the two endomorphisms to be chosen separately
for each test. `tilt_zero_sa` accepts `IsSelfAdjoint` on a complete fiber.
`tilt_zero_contrast` extends the derivative conclusion to any metric
contrast, including a jet at which the normals coincide, using continuity
of the strong derivative and nearby jets with nonzero response.

## Derivation

For \(z=j_0R\), let \(\Delta_i(\ell)=(0,\ell\otimes n_i(z))\),
\(T_i v=D[Q(\cdot)v]_z\Delta_i(dx_k)\), and
\(\alpha=m(n_0(z))-m(n_1(z))\). Use the centered section
\(\Phi(A)=m(A(0)-R(0))v\). The pulse minus twice the unit lapse
induces exactly \(\Delta_i(dx_k)\) on the jet, by `advance_jet`.
The event stays fixed and \(\Phi\) vanishes along that variation.
`Acts.advance_deriv` differentiates the variable-minus-frozen generator
on it. Because the difference in weights vanishes at the base jet,
only the value of the normal contrast multiplies its derivative.
`Acts.correction` gives the difference between actual and frozen
commutators. Once `projective_auto` has eliminated the frozen defect,
`Acts.tilt_defect` yields

\[
 ([K_k,L_k]-\mathrm{raised}_k)\Phi(R)=
 h^2 \alpha \big(Q(z)T_0v+(I-Q(z))T_1v\big).
\]

With distinct normals some \(m\) makes \(\alpha\ne0\). Projecting onto
the two complementary ranges forces \(Q T_0=0\) and
\((I-Q)T_1=0\) on all vectors. Nearby idempotence follows by applying
`projective_auto` again, since a normal difference is open. For each
branch let \(P\) be its projection along the corresponding tilted line.
Differentiate
\(\langle P(t)x,P(t)y\rangle=\langle x,P(t)y\rangle\).
Both derivative terms on the left vanish by symmetry and \(P P'=0\).
Taking \(x=P'(0)y\) proves \(P'(0)y=0\). `projected_zero` and
`separate_tilt` need only derivatives on fixed vectors. `Cone.expand`
then extends the coordinate result to all covectors.

For the converse, `Acts.exact_of_tilt` uses the displayed defect when the
normals differ. With equal normals the frozen response vanishes. At a
metric contrast the automatic vector smoothness gives cancellation.
With equal metrics as well, uniqueness up to sign and continuity of the
normals make them equal on all nearby slopes at the same event, so the
weight need not even be continuous there. `Acts.same_still` and
`Acts.same_exact` treat this case.

The equivalence assumes a common invariant smooth section domain. It
does not construct such a domain for arbitrary variable weights, establish
the bracket for all sections, or rule out dependence on the event or on
slope directions outside the ones tested.
