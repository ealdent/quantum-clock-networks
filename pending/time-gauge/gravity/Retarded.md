# Scalar normal responses and the smooth-configuration obstruction

The results in this note are Lean statements in `ADM.Quantum.Retarded`. Names of modules refer to the gravity source directory. The large-volume parameter used here labels configurations. A separate calculation treats nested commutators.

## A finite measurement identity on the test space

Write \(I\) for normalized torus integration, \(v=\sqrt{\det q}\), \(\sigma=\sqrt v\), \(C_f=I[f\sigma\phi]\) and \(H_r\) for the existing contact-subtracted ADM normal with lapse \(r/\sigma\). The normal and the probes accept independent prescribed half-density profiles. Let
\[
 V_{r,f}=-[H_r,M_{C_f}],\quad
 W_{s,r,t}(f,g)=V_{t,g}V_{r,f}H_s1 .
\]
On an integrated local atom, the first commutator is exactly the integrated variation
\[
 \delta q=-\frac{rf\phi}{4v}q,\qquad \delta\phi=\frac{rf}{v}.
\]
The theorem `response_atom` uses the two components of the ADM momentum and the actual half-lapse kinetic operator. Both the lapse coefficient and the vector field vary when the commutator is used twice.

On every smooth configuration, for all profiles, every admitted interaction and arbitrary \(\Lambda\), the theorems `polarization`, `density_at` give
\[
\begin{split}
 &W(af,bg)+W(bf,ag)-W(abf,g)-W(f,abg)\\
 &=2 I\!\left[srtfg\, v^{-3/2}
       (1+\phi^2/8)\,q^{-1}(da,db)\right].
\end{split}
\]
This is the action on the seed. The proof uses the local Palatini identity from [Conformal.md](Conformal.md). The curvature contribution is \(+\phi^2/8\) in the parenthesis. The scalar gradient contributes the 1. The undifferentiated scalar potential and cosmological term drop out. There is no field equation or assumption about small perturbations.

## Two weak tests

Fix any prescribed \(s\ne0\), including lapses with zero mean. Take all three lapse profiles equal to \(s\), put \(f=s,\ g=1\) and \(a=b\). The resulting detector
\[
 d_{s,a}=2 I[s^4v^{-3/2}(1+\phi^2/8)q^{-1}(da,da)]
\]
is strictly positive on **all** configurations for a single \(a\) chosen from \(\sin x^0,\cos x^0\). Choose a point where \(s\ne0\) and use whichever profile has nonzero gradient there. This choice needs no metric and no information about the sampling law.

Let \(U=H_s1\), \(T(f,g)=M_{C_g}V_{s,f}U\), and \(p=2T(as,a)-T(a^2s,1)-T(s,a^2)\). The kinetic part satisfies \(K_s p=-d_{s,a}\). For a complex eigenvalue \(\lambda\), the real parts of just two residuals
\[
 (H_s-\lambda)(U-\bar\lambda\,1),\qquad (H_s-\lambda)p
\]
cannot both be integrable with zero mean under any nonzero countably additive positive measure sampling smooth configurations. The first is \(|U-\lambda|^2\), forcing equality almost everywhere. The second then has strictly negative real part. The test operator is allowed to be unbounded. No integrability of the volume is used. The Lean statement `two_tests` quantifies over arbitrary measurable sampling spaces.

The corollary `cyclic_no_law` uses only a complex subspace containing the seed and stable under that one normal and multiplication by the six probes with smears \(1,a,a^2,s,as,a^2s\). In particular, closure under products of arbitrary tests is unnecessary. The distinct theorem `square_null` concerns an algebraic square-positive eigenfunctional on a test algebra. It forces the same detector to have value zero. It does not force the functional to vanish on every test.

## How much information is lost

With all half-lapses fixed at profile one in the chosen chart, take \(V=V_{1,1}\). The following three families separate any two off-shell smooth configurations.

1. \(VC_f\) reads the moments of \(A=d(1-3\phi^2/16)\), \(d=1/\sigma>0\).
2. \(V^2 C_f\) reads the moments of \(-3d^3\phi(1+3\phi^2/16)/16\).
3. The polarized responses at \(g=1\) determine \(B=d^3(1+\phi^2/8)q^{-1}\) by varying \(a,b,f\).

All smooth smears are used in the separation statement. The torus frame is obtained by linear combinations of sines and cosines. No values at a spatial point are assumed supplied. The determinant satisfies
\[
 \det B=d^{10}\left[d(1+\phi^2/8)\right]^3
       =d^{10}\left[(5d-2A)/3\right]^3 .
\]
At fixed \(A\) this expression increases strictly with \(d\) on the admissible range. After recovering \(d\), the first response fixes \(\phi^2\), the second resolves the sign, and \(B\) fixes \(q\). This proof also covers \(A=0\).

For \(\Lambda=0,\ u(0)=u'(0)=0\), **all three families lie in the joint constraint image sum** in [GravStationary.md](GravStationary.md). Their surfaces already vanish before Gaussian averaging, as follows from transport and the multiplicative surface law. The theorem `constraint_separates` proves that this linear kernel separates any two smooth configurations. The theorem `strict_in_constraints` gives an everywhere strictly positive member. The hidden information cannot be obtained by evaluating the physical quotient. This distinguishes off-shell spatially covariant tomography with transported profiles from a gauge-invariant observable or a physical time law.

## Lean modules

| Import | Main statements |
| --- | --- |
| RetardedField, RetardedLocal | `V_lapse`, `V_curvature`, `V_lap`, `split` |
| RetardedPolar, RetardedPotential, RetardedCoefficients | `pol_lap`, `pol_local`, `pol_geom`, `pol_matter` |
| RetardedSymbol, RetardedExtract | `symbol`, `response_atom`, `principal`, `polarization`, `density_at` |
| RetardedPositive, RetardedLaw, RetardedCyclic | `trig_detector`, `kinetic_trial`, `two_tests`, `cyclic_no_law`, `square_null` |
| RetardedTrace, RetardedTomography, RetardedRecover | `first_detects`, `second_detects`, `third_detects`, `identify` |
| RetardedInvisible, RetardedSeparation | `surface_zero`, `invisible`, `strict_in_constraints`, `constraint_separates` |

## Proper-lapse response at finite volume

At the chosen configuration \(z=(q,\phi)\), set the three external lapse profiles \(s,r,t\) to \(\sigma(z)\) **after** forming the commutators. Write \(Y_z(f,g)\) for the resulting value of \(W\). Each lapse is then one at the evaluation point. Its coefficient still varies inside the commutator. Replacing the prescribed profiles by field variables before differentiating changes the answer.

Let \(U=u+2\Lambda\). A prime is the certified scalar derivative from `Chern.nextInteraction`. The exact local potential contribution is \(I[fg\,M(\phi)]\), where
\[
 M(\phi)=U''(\phi)-\frac{3}{16}\left(1+\frac{3}{16}\phi^2\right)U(\phi).
\]
The two first-derivative terms in \(U'\) cancel. This holds for every admitted interaction. The symbol \(M(\phi)\) denotes the actual local field read from the interaction.

For the remaining part put \(a=f/\sigma,\ b=g/\sigma,\ B(a,b)=v q^{-1}(da,db)\) and \(J=v R_q\). Define the real numbers
\[
\begin{aligned}
 E_0 &= I[B(a,b)-fg R_q/16],\\
 E_2 &= I\!\left[\tfrac18\phi^2 B(a,b)
       +\tfrac9{16}\phi\{aB(b,\phi)+bB(a,\phi)\}
       +\tfrac{17}{32}abB(\phi,\phi)-\tfrac7{256}\phi^2 abJ\right],\\
 E_4 &= I[\tfrac7{512}\phi^2 ab B(\phi,\phi)].
\end{aligned}
\]
The theorem `geometric_exact` follows by integrating the differentiated curvature and scalar-gradient terms by parts on the torus. In particular, the curvature coefficient in \(E_0\) is negative.

## Fixed scalar half-density and the first metric correction

For \(t\in\mathbb R,\ \epsilon=e^{-t}\), take
\[
 z_t=(\epsilon^{-4/3}q,\epsilon\phi).
\]
Then \(\sigma_t=\sigma/\epsilon\), so \(h=\sigma_t\phi_t\) is fixed. The parameter \(t\) labels configurations. No normal evolution equation is imposed. For all \(t\), `proper_path` proves
\[
 Y_{z_t}(f,g)=I[fg\,M(\epsilon\phi)]+
       \epsilon^{4/3}(E_0+\epsilon^2 E_2+\epsilon^4 E_4).
\]
The interaction term can be evaluated at the unscaled metric and scalar \(\epsilon\phi\). For zero scalar this reduces exactly to \(M(0) I[fg]+\epsilon^{4/3}E_0\).

The limit through the first metric order is
\[
 Y_{z_t}(f,g)=
 \omega^2 I[fg]+\epsilon\,\ell I[fg\phi]+\epsilon^{4/3} E_0
 +o(\epsilon^{4/3}),
 \quad
 \omega^2=U''(0)-\tfrac3{16}U(0),\qquad
 \ell=U'''(0)-\tfrac3{16}U'(0).
\]
Here \(\omega^2\) is a signed coefficient. It can be zero or negative. The proofs differentiate integrated interactions twice on the actual scalar line and apply `HJ.quadratic_limit`. They do not require analytic dependence of the potential. For \(u=m^2\phi^2/2+c\phi^4/24\), \(\omega^2=m^2-3\Lambda/8\) and \(\ell=0\), including arbitrary \(c\) and nonzero initial scalar. The error statement is pointwise for each fixed smooth datum and probe pair. There is no uniform estimate over modes or over rough fields.

Apply the same four-term polarization to \(E_0\), using scalar profiles \(A,B_0\) in the two slots. Its value is \(2I[fg\,q^{-1}(dA,dB_0)]\). It determines the whole inverse metric by the torus frame argument. In particular `agree_iff` gives the sharp statement
\[
  \forall f,g,\ Y_{z_t}(f,g)-Y_{\tilde z_t}(f,g)=o(\epsilon^{4/3})
  \quad\Longleftrightarrow\quad
  q=\tilde q\quad\text{and}\quad(\ell=0\ \text{or}\ \phi=\tilde\phi).
\]
The comparisons use the same interaction, cosmological constant and coordinate probes. They refer to metric components in the chosen frame.

### Equal-time scalar commutator

For a fixed ordinary profile \(N\), choose \(r_t=\sigma_t N\) at the evaluation point and put \(P_{t,N,f}=i[H_{r_t},M_{C_f}]\). The theorem `kick_exact` gives, on every polynomial wave \(p\),
\[
 \big([P_{t,N,f},M_{C_g}]p\big)(z_t)=
 -i\left(I[Nfg]-\tfrac3{16}\epsilon^2 I[Nfg\phi^2]\right)p(z_t).
\]
The leading coefficient has the canonical sign. This follows from `response_br`, an equality of operators on the whole polynomial domain. The limit also holds along any varying waves whose point evaluations converge. This is a pointwise statement with no Hilbert-space or operator-topology assumption.

## Why the limit gives new data

At a stationary zero with \(\Lambda=0\), each proper test lies in the joint constraint span and already has zero surface. For a mass and quartic interaction its actual off-shell value at \(f=g=1\) tends to \(m^2\). This exhibits a finite discrepancy for nonzero mass.

There is a separate obstruction at the next order, including zero mass. The theorem `no_history_predictor` allows any function of the probe pair, \(t\), and the **entire** histories of \(\sigma_t,\phi_t,\theta_t\) and all proper-test quotient classes, where \(\theta_t\) is the Chern–Simons value. No such function predicts all \(Y_{z_t}\) with error \(o(\epsilon^{4/3})\), even at fixed initial scalar profile, unit volume density and zero Chern–Simons value. The two explicit initial metrics are \(\mathrm{diag}(1,1,1)\) and \(\mathrm{diag}(1,2,1/2)\). Their inputs coincide for all \(t\). The theorem `agree_iff` forces a difference of the prescribed order in some probe pair. This rules out recovery from those data, including nonlinear processing. A construction using additional metric-sensitive data changes the premise.

The metric response evaluates finite words on the seed. The additional double commutator acts on the full polynomial domain. Neither result establishes a Hilbert-space representation of a limiting canonical algebra or physical time evolution. In particular, \(\omega^2>0\) alone does not furnish a Hilbert-space oscillator or a clock.

| Import | Main statements |
| --- | --- |
| RetardedProper, RetardedProperScale | `proper_eq`, `lapse_unit`, `path_channel`, `proper_scale` |
| RetardedProperPotential, RetardedProperLocal, RetardedProperExpansion | `coupling_exact`, `geometric_core`, `geometric_exact` |
| RetardedProperPath, RetardedProperZero | `proper_path`, `frequency_eq`, `proper_zero_scaled` |
| RetardedProperLine, RetardedProperLimit | `integralLine_taylor`, `proper_limit`, `linearCoefficient_eq`, `correction_limit` |
| RetardedProperContact | `response_br`, `kick_is`, `kick_exact`, `kick_limit` |
| RetardedProperQuartic | `quartic_frequency`, `quartic_limit`, `quartic_correction` |
| RetardedProperRecover, RetardedProperIdentify | `polar_correction`, `correction_detects`, `linear_limit`, `agree_iff` |
| RetardedProperExamples, RetardedProperStationary | `distinct_slice`, `properTest_mem`, `critical_limit`, `no_history_predictor` |
