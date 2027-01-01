# What must change on a detector in an expanding vacuum?

The [fixed-mode algebra](TorusQuadraticOuter.md) evolves between any two scale readings. Distinct readings give disjoint representations when the detector keeps the same canonical variables. We can still ask whether a detector **calibrated to the geometry at the measurement event** sees ordinary propagating modes. Lean gives a positive answer for the limiting algebra and a separate obstruction to preparing the corresponding vacuum.

## Instantaneous data

Take the signed branch \(H=-c/4\ne0\), logarithmic reference scale \(s\), offset \(t\), proper duration \(t/H\) along the homogeneous background and nonzero comoving frequency \(\omega_i\). In launch oscillator units put
\[
 k_i=e^{-s}\omega_i/H,\qquad
 S_i(t)=\begin{pmatrix} e^{-t} & -1/k_i\\ 0 & e^t\end{pmatrix}.
\]
The scale at the event is \(e^{s+t}\). The rule uses the reference scale, the current scale and the signed expansion rate. It contains no oscillator phase accumulated along a trajectory. In the two traveling directions the first row of the ladder transformation is
\[
 a_\pm\mapsto (\cosh t+i/(2k_i))\,a_\pm+
                (-\sinh t-i/(2k_i))\,a^\dagger_\mp .
\]
The inverse transformation reads out the free variables. Dropping the momentum term would change the predicted vacuum already at launch. The inverse-frequency factor makes this a mode-by-mode operation. It does not establish that such a detector can be built with compact spatial support.

## Why the factorization has content

All names below are in `ADM.Quantum.Osgood.Quadratic.Canonical`. `Calibrated` prescribes both unbounded ladder rows on the number domain, leaves the other sites and the five shears untouched and requires preservation of regularity and neutrality in both directions. Existence is independent of the factorization being tested.

* `TorusCanonicalResonant` and `TorusCanonicalPulse` use two auxiliary gains \(k,2k\) with respective angles \(2\pi,4\pi\) on one auxiliary interval \(r\). The rotation terms disappear. The first pulse followed by the inverse of the second realizes the shear of strength \((e^r-1)/(2k)\). The proof tunes \(r,k\) to any positive strength, uses inversion for negative strengths, and combines a resonant rescaling with a shear for any requested \(S_i(t)\). These are existence witnesses in Hilbert space, with no assumption that one can tune gravity in the experiment.
* `acts_many` combines finitely many pair actions. `Acts.phase` fixes the result up to a **single** scalar of unit norm on the entire ambient space. `observe_on` proves directly that two implementations with the same rows on a detector's modes give the same measurement, independent of their actions on other modes. This uses the complementary occupation matrix algebras. Thus `Scheme.closed` is an isometric star automorphism of the completed detector algebra.
* `splitting` checks both complex Bogoliubov coefficients of the independent quadratic Hamiltonian. `frame_factor` then proves for every finite support \(A\)
\[
 U_A(0,t)\,D_A(0) = z\,D_A(t) R_A(t),\qquad |z|=1,
 \quad \theta_i(t)= k_i(1-e^{-t}).
\]
Here \(D_A\) is **any** calibrated implementer, and \(R_A\) multiplies an occupation by the phase \(\exp(-i\sum_i n_i\theta_i)\) on those sites. `continuousDial` chooses a continuous representative. `preferred` proves equality of its detector action with the instantaneous prescription.

## Which limit is measured?

Put \(\Gamma_t(P)=D_A(t)^*P D_A(t)\) on finite instruments, extended by norm continuity. `closed_exact` states for **every** \(P\) in the completion, with \(\mathcal R_{r,t}=R(t)R(r)^*\),
\[
 \Gamma_r\!\left(\alpha_{r,t}(\Gamma_t^{-1}P)\right)
   = \mathcal R_{r,t}^* P\,\mathcal R_{r,t}.
\]
Both endpoints may vary. [The global rotation](TorusCanonicalRotation.md) is a single unitary on the physical Hilbert space. The neutral carrier adds a common fee phase that cancels in a measurement and a recoil error that has to be controlled. The [nonlinear result](TorusQuadraticTwoPoint.md) applies directly for each fixed instrument at two fixed readings. Uniformity for a changing instrument needs a further argument.

The [launch obstruction](TorusCanonicalSingular.md) rules out representing the fully calibrated vacuum by a normal state in the original Fock space. There is no contradiction with the equation for \(\Gamma\). These are automorphisms of a measurement algebra, and the equation does not require a global implementing unitary for either \(\Gamma_r\) or \(\Gamma_t\).

Finally, `install` itself uses the requested reading. The [stationary detector](TorusQuadraticControl.md) uses a [separate high-frequency clock](TorusQuadraticPointer.md) and a [finite positive partition](TorusQuadraticBernstein.md) to approximate the same operation without supplying that reading. Its inputs still include the chart and signed branch. The resolution, occupation and preparation assumptions are physical costs. This does not establish that scale time, the branch or a local reference frame is available to any observer.
