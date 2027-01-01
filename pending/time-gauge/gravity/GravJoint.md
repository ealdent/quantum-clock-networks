# Completing the stationary quotient in two labels

Fix an interaction and critical profile accepted by `GravStationary`. Write
\(T\) for the residual scalar variance and \(\theta\) for the integrated
gravitational Chern–Simons label. Choose the same independent prior
\(d\mu(x)=e^{-x}\mathbf 1_{x>0}\,dx\) on each. Positive support in
\(\theta\) is a choice of prior. The earlier real-label states permit
either sign. Both priors are diffuse probabilities.

For a test \(p\), let \(P_p\in\mathbb C[T][\theta]\) be
`GravStationary.universal u r p`. The packet lies in
\(L^2(\mu_T;L^2(\mu_\theta;\mathbb C))\). Its representative is
\[
   \Psi_p(t)(w)=P_p(t,w)=\mathrm{gaussian}(u,r,w,\sqrt{t})(p)
\]
for almost every \(t\) and then almost every \(w\). Thus
`inner_packet` is the iterated integral of the conjugated first
amplitude times the second. The seed has norm one.

* `GravJointSpace` evaluates polynomial coefficients first. Single-label
  square integrability and a finite sum prove membership. Injectivity of
  the single-label representation first recovers the polynomial in
  \(w\) almost everywhere in \(t\), then each coefficient polynomial.
* `GravJointTensor` proves \(J(f(T)g(\theta))=WJ(f)\otimes WJ(g)\)
  with exact inner products and norms.
* `GravJointDense` contracts the inner factor against all countably
  many monomials. Orthogonality to all products forces each contraction
  to vanish. Intersect the countably many full-measure sets and apply
  single-label totality once more.
* `GravJoint` combines this with the algebraic stationary quotient.
  The exact null space on tests is the span of the simultaneous normal
  and spatial constraint images. The induced map `embed` is injective
  with dense range, so the Hilbert space is the completion of the
  quotient in this induced norm.

This choice of positive inner product does not select a unique measure
or a time evolution. The quotient is linear. Arbitrary products of
test representatives need not descend, as shown by
`GravStationary.not_ideal`.
