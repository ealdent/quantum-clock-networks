# A spatially varying vacuum slice and a local gravitational clock

Work on the torus with period \(2\pi\), normalized coordinate mean \(\langle\cdot\rangle\), scale \(a=e^s\), and the signed branch \(c=-4H\ne0\), \(\Lambda=3H^2\). The spatial axis numbered 1 in the slicing calculation has Lean index 0. Write
\[
 f=p\cos x^0,\qquad m=\langle f^2\rangle=p^2/2,\qquad \lambda=6/(6+m).
\]

## Exact initial data

`Stripe.stripe_near` applies to every sufficiently small nonzero real \(p\) in every supplied infinite atlas at \((s,-4H)\). The explicit sufficient hypotheses for the correction are \(|p|\le 1/40000\) and membership in the chart ball. The former is a conservative estimate used by the uniqueness argument. Continuity supplies the latter near zero. The seed has zero free metric perturbation. Its free momentum uses the standing TT cosine and a constant TT shear proportional to \(p^2\). The gauge correction is determined by the atlas.

With \(P=\pi-c\,dV(q)\) and \(A=q^{-1}K\), Lean gives
\[
 q=a^2I,\qquad P=Ha\,\mathrm{diag}(0,f-f^2/2,-f-f^2/2),\qquad
 A=H\,\mathrm{diag}(1+f^2/2,1+f,1-f).
\]
The proof checks the scalar and vector equations directly, verifies the complementary splitting, uses local uniqueness to identify the actual \(u.P,u.Z\), and shows that all three residual charges vanish. In the flat gauge decomposition the complementary term is
\[
 Z=Ha\left[(m/6-f^2/2)I+\mathcal L_{(\eta/4,0,0)}I\right],\qquad
 \eta=m\sin x^0\cos x^0,\quad \partial_0\eta=f^2-m.
\]
For every normalized atlas gauge the lapse and shift satisfy
\[
 HN=\lambda,\qquad Y=(-\lambda\eta/2,0,0),\qquad
 \partial_0Y^0=\lambda(m-f^2)/2,\qquad \langle Y\rangle=0.
\]
The shift is nonzero. The normalized velocity \(a^{-2}(\dot q-2q)\) has constant axial entry \(2\lambda m/3>0\) and transverse diagonal difference \(4\lambda f\). The scalar \(\operatorname{tr}A=H(3+f^2/2)\) is already nonconstant. These are exact quantities at launch.

## Intrinsic and spacetime diagnostics

At the crest \(x=0\) one has \(f=p\). At the node \(x=(\pi/2,0,0)\) one has \(f=0\). For the mixed **spatial** Ricci tensor \(R\), the value at launch is zero and its first time derivative is
\[
 \dot R=a^{-2}\lambda f\,\mathrm{diag}(0,1,-1).
\]
`Stripe.intrinsic_limit` gives \(\operatorname{tr}(R^2)/t^2\to 2(a^{-2}\lambda f)^2\). Thus the spatial scalar is strictly larger at the crest than the node for every sufficiently small nonzero time, in either time direction. This step uses only the ADM jet at launch.

`Stripe.tidalSquare_eq` identifies the normal observer’s electric tidal matrix from the actual four-dimensional connection. Its squared contraction at launch equals \(H^4(2f^2+7 f^4/2+f^6/2)\). A stronger test removes the observer dependence. For the reconstructed spacetime, define
\[
 C^i{}_{jkl}={}^{(4)}R^i{}_{jkl}-H^2(\delta^i_k g_{lj}-\delta^i_l g_{kj}).
\]
On the Einstein solution this is Weyl curvature. `Stripe.spacetime_gap` uses the full contraction with the spacetime metric and its inverse and proves
\[
 C^a{}_{bcd}C_a{}^{bcd}\big|_{\rm node}<0<
 C^a{}_{bcd}C_a{}^{bcd}\big|_{\rm crest}.
\]
In the diagonal frame at launch every component with an even number of normal indices vanishes at the node, with one odd component equal to \(-a^2Hp\). At the crest every odd component vanishes, with one even component equal to \(-a^2 H^2p^2\). Hence the indefinite contraction has the two strict signs. This rules out interpretation as an unusual slicing of constant curvature or as a mere change of observer at one event. The coordinate names crest and node select witnesses. The sign difference itself requires no preferred coordinates.

## A signed clock made from gravitational fields

The spatially averaged reading in `Stripe.reading` is
\[
 \mathcal T(q,\pi)=H\left\langle \sqrt{\det q}\,R^i{}_j A^j{}_i\right\rangle
 = H\left\langle\pi^{ij}R_{ij}
      -\tfrac12 (\pi^{ij}q_{ij})(q^{kl}R_{kl})\right\rangle .
\]
Here \(H\) labels the chosen branch and orients the reading. The coordinate mean includes the fixed normalization \((2\pi)^{-3}\). No lapse, shift, crest marker, fiducial Fourier wave, or elapsed-time parameter occurs in the formula. On the stripe the reading vanishes, and the derivative of the integrand is \(2H^2a\lambda f^2\). Thus
\[
 \dot{\mathcal T}(0)= H^2 a\lambda p^2>0.
\]
`Stripe.curvature_clock` proves strict monotonicity on an open interval about launch. The proof controls the derivative of the averaged reading by joint smoothness and compactness of the periodic cell, even though the pointwise first variation vanishes at the nodes. The calibration is local and it degenerates as \(p\to0\).

`Stripe.reading_shift` checks finite translation invariance for the true metric and momentum. For an arbitrary smooth vector field the metric derivative is the Lie derivative and the momentum derivative is the Lie derivative of a contravariant density. The actual inverse and Ricci variations then give the density transport law in `Stripe.density_drag`, whose integral vanishes by periodicity. `Stripe.spatial_constant` works on any smooth spatial gauge path satisfying these jet equations, including paths outside the chosen atlas. `Stripe.separates` excludes spatial gauge equivalence in either tested sense for two distinct times on a sufficiently short interval. No connectedness theorem for the full diffeomorphism group is assumed.

## Scope

The initial data, their constraint correction, and the normalized gauge calculation are unconditional once an atlas is supplied and the amplitude is sufficiently small. The evolution claims are implications for a smooth solution of the full infinite reduced Hamilton equations on an open connected interval containing launch. `Stripe.development` invokes the established Noether result to supply the ADM equations from the single constrained initial slice. `Stripe.einstein_stripe` checks the entire spacetime Einstein equation with \(\Lambda=3H^2\) and the Weyl sign difference.

This package does not prove existence of that inhomogeneous trajectory, a uniform clock range, or a quantum realization of the clock. The spatially invariant clock is a local choice of time for the reduced trajectory. It changes under normal evolution, so using it as a clock still requires specifying the slicing and a relational observation.
